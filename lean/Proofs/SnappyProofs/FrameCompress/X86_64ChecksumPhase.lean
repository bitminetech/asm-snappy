import SnappyProofs.FrameCompress.X86_64ChunkChecksum
import SnappyProofs.FrameCompress.X86_64ImagePreservation

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent ContainsByte read_saved_word word_write_frame)
open Snappy.ReadLength.X86_64 (Access)

def checksumWord (bytes : ByteArray) : Val :=
  (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64

def checksummedMemory (cpu : Cpu) (base : Val) (bytes : ByteArray) : Mem :=
  (((cpu.mem.writeSize .q cpu.regs.rsp (cpu.regs.rbx + cpu.regs.r15)).writeSize
    .q (cpu.regs.rsp + 8#64) cpu.regs.rax).writeSize
    .q (cpu.regs.rsp - 8#64) (base + 169#64)).writeSize
    .q (cpu.regs.rsp + 16#64) (checksumWord bytes)

private theorem stackWordApart (stack : Val) (writeOffset readOffset : Nat)
    (different : writeOffset + 8 ≤ readOffset ∨ readOffset + 8 ≤ writeOffset)
    (within : writeOffset ≤ 24 ∧ readOffset ≤ 24) :
    ∀ i < 8, ¬ContainsByte (stack - 8#64 + BitVec.ofNat 64 writeOffset) 8
      (stack - 8#64 + BitVec.ofNat 64 readOffset + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, collides⟩
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at collides
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (stack - 8#64)).mp collides)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : readOffset + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : writeOffset + j < 2 ^ 64)] at offsets
  omega

private theorem keptWord (m : Mem) (stack value : Val) (readAt writeAt : Nat)
    (different : writeAt + 8 ≤ readAt ∨ readAt + 8 ≤ writeAt)
    (within : writeAt ≤ 24 ∧ readAt ≤ 24) :
    (m.writeSize .q (stack - 8#64 + BitVec.ofNat 64 writeAt) value).readSize
      .q (stack - 8#64 + BitVec.ofNat 64 readAt) =
    m.readSize .q (stack - 8#64 + BitVec.ofNat 64 readAt) :=
  word_write_frame (stackWordApart stack writeAt readAt different within)

private theorem descriptor_after_checksum (cpu : Cpu) (base : Val) (bytes : ByteArray) :
    (checksummedMemory cpu base bytes).readSize .q cpu.regs.rsp = cpu.regs.rbx + cpu.regs.r15 ∧
    (checksummedMemory cpu base bytes).readSize .q (cpu.regs.rsp + 8#64) = cpu.regs.rax := by
  generalize stack : cpu.regs.rsp = sp
  have zeros : sp - 8#64 + 8#64 - 8#64 = sp - 8#64 + 0#64 := by bv_omega
  have first : sp - 8#64 + 8#64 = sp := by bv_omega
  have second : sp - 8#64 + 8#64 + 8#64 = sp - 8#64 + 16#64 := by bv_omega
  have fourth : sp - 8#64 + 8#64 + 16#64 = sp - 8#64 + 24#64 := by bv_omega
  unfold checksummedMemory
  rw [stack, ← first, second, fourth, zeros]
  constructor
  · rw [keptWord _ _ _ 8 24 (by decide) (by decide), keptWord _ _ _ 8 0 (by decide) (by decide),
      keptWord _ _ _ 8 16 (by decide) (by decide), read_saved_word]
  · rw [keptWord _ _ _ 16 24 (by decide) (by decide), keptWord _ _ _ 16 0 (by decide) (by decide),
      read_saved_word]

def crcSchedule (p : Placement) (position : Nat) (payload : ByteArray) :
    List Snappy.Crc32c.X86_64.Event :=
  let core := crcBase p.code
  let sp := p.localBase - 8#64
  Snappy.Crc32c.X86_64.entryEvents core sp p.localBase ++
    (Snappy.Crc32c.X86_64.loopEvents core sp (p.source + BitVec.ofNat 64 position)
      0xffffffff#32 payload.data.toList ++
      Snappy.Crc32c.X86_64.suffixEvents core sp (p.localBase + 16#64))

structure ChecksumEntry (s : Invocation) (start width : Nat) : Prop where
  callee : ∃ ready : Cpu, Snappy.Crc32c.X86_64.CallInput ready (chunkBytes s start width) ∧
    ready.rip = crcBase s.place.code ∧ ready.regs.rsp = s.place.localBase - 8#64 ∧
    ready.regs.rdi = s.place.localBase ∧ ready.regs.rsi = s.place.localBase + 16#64 ∧
    Snappy.Crc32c.X86_64.startWord ready = s.place.source + BitVec.ofNat 64 start ∧
    (Snappy.Crc32c.X86_64.lengthWord ready).toNat = width ∧ start + width ≤ s.place.input.size

structure ChecksumPhase (s : Invocation) (before finish : Cpu) (start count : Nat)
    (head : List (List Access)) (middle : List Observation) : Prop where
  output : AfterChecksum s finish start count
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .rsp → finish.regs.get r = before.regs.get r
  mask : finish.mem.readSize .q (s.place.localBase + 16#64) = checksumWord (chunkBytes s start count)
  memory : CellsOutside before.mem finish.mem s.place.stack.contains
  exactMemory : finish.mem = checksummedMemory before s.place.code (chunkBytes s start count)
  argumentTrace : head = checksumCallTrace s.place.code s.place.localBase
  leafTraceLength : middle.length = 10 * count + 13
  entry : ChecksumEntry s start count
  schedule : middle.map Observation.accesses = (crcSchedule s.place start (chunkBytes s start count)).map checksumAccesses

theorem replay_checksum_phase {s : Invocation} {cpu : Cpu} {start count : Nat}
    (entry : Entry s) (before : BeforeChecksum s cpu start count) :
    ∃ ready finish head middle, LocalPath s.place.code cpu ready head ∧
      LinkedPath s.place.code ready finish middle ∧ ChecksumPhase s cpu finish start count head middle := by
  have callTarget : canonical (crcBase s.place.code) = true := by
    have h := entry.code_target (region := s.place.checksum)
      (by simp [Placement.codeRegions]) (i := 0) (by change 0 < 68; decide)
    simpa [Placement.checksum] using h
  have avoid : ∀ i < 478, ∀ off ∈ [0#64, 8#64],
      ¬ContainsByte (cpu.regs.rsp + off) 8 (s.place.code + BitVec.ofNat 64 i) := by
    intro i inside off member hit
    have within : cpu.regs.rsp + off ∈ checksumSlots s.place := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [before.stack, checksumSlots]
    exact entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) _
      (checksum_slot_inside within hit) ⟨i, inside, rfl⟩
  obtain ⟨ready, head, args⟩ :=
    replay_crc_arguments before.wrapper before.pc before.live callTarget avoid
  obtain ⟨finish, events, checked, pc, sp⟩ := Checksum.invoke args (before.available entry)
  have actual := checked.path
  rw [args.pc] at actual
  obtain ⟨middle, linked, _, observe⟩ := checksum_linked actual checked.live
  have written : finish.mem = checksummedMemory cpu s.place.code (chunkBytes s start count) := by
    rw [checked.mem, args.output, args.memory]
    rfl
  have apart : CellsOutside cpu.mem finish.mem s.place.stack.contains := by
    rw [written]
    unfold checksummedMemory
    have ownsByte (word : Val) (known : word ∈ checksumSlots s.place)
        (addr : Val) (hit : ContainsByte word 8 addr) : s.place.stack.contains addr :=
      checksum_slot_inside known hit
    exact (((CellsOutside.store (width := .q) (src := cpu.regs.rsp)
      (ownsByte _ (by simp [before.stack, checksumSlots]))).trans
        (CellsOutside.store (width := .q) (src := cpu.regs.rsp + 8#64)
        (ownsByte _ (by simp [before.stack, checksumSlots])))).trans
        (CellsOutside.store (width := .q) (src := cpu.regs.rsp - 8#64)
        (ownsByte _ (by simp [before.stack, checksumSlots])))).trans
        (CellsOutside.store (width := .q) (src := cpu.regs.rsp + 16#64)
        (ownsByte _ (by simp [before.stack, checksumSlots])))
  have source : finish.mem.readSize .q s.place.localBase = s.place.source + BitVec.ofNat 64 start := by
    rw [← before.stack, written, (descriptor_after_checksum cpu s.place.code _).1, before.source, before.position]
  have length : (finish.mem.readSize .q (s.place.localBase + 8#64)).toNat = count := by
    rw [← before.stack, written, (descriptor_after_checksum cpu s.place.code _).2, before.length]
  have keep : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi →
      r ≠ .r8 → r ≠ .r9 → r ≠ .rsp → finish.regs.get r = cpu.regs.get r := by
    intro r a b c d e f g h
    have fixed := congrArg (fun cpu => cpu.regs.get r) checked.frame
    have kept := args.kept r h b d e
    cases r <;> first | contradiction | exact fixed.trans kept
  refine ⟨ready, finish, _, middle, head, linked, ⟨⟨pc, checked.live, sp.trans before.stack, ?_, ?_, ?_,
    source, length, ?_, before.chunkBound, before.inputBound, before.scratchBound⟩, keep, ?_, apart, written, ?_, ?_, ?_, ?_⟩⟩
  · exact (keep .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans before.scratch
  · apply apart.wrapper before.wrapper
    exact fun a hit touched =>
      entry.separatedStack s.place.wrapper (by simp [Placement.borrowed, Placement.codeRegions]) a touched hit
  · apply apart.encoder before.encoder
    exact fun a hit touched =>
      entry.separatedStack s.place.encoder (by simp [Placement.borrowed, Placement.codeRegions]) a touched hit
  · apply apart.payload before.sourceBytes
    exact fun a hit touched => entry.separatedStack s.place.payload (by simp [Placement.borrowed]) a touched hit
  · rw [← before.stack, written, checksummedMemory, read_saved_word]
  · rw [before.stack]
  · have counted := congrArg List.length observe
    simp only [List.length_map] at counted
    rw [counted, checked.length, chunk_size before.inputBound]
  · refine ⟨⟨ready, Checksum.input args (before.available entry), args.pc, ?_, ?_, ?_, ?_, ?_, before.inputBound⟩⟩
    · rw [args.stack, before.stack]
    · rw [args.descriptor, before.stack]
    · rw [args.output, before.stack]
    · rw [Checksum.source_word args, before.source, before.position]
    · rw [Checksum.count_word args, before.length]
  · have view := checked.schedule
    unfold Snappy.Crc32c.X86_64.schedule at view
    rw [args.pc, args.stack, args.descriptor, args.output, Checksum.source_word args,
      before.stack, before.source, before.position] at view
    exact observe.trans (congrArg (List.map checksumAccesses) view)

end Snappy.FrameCompress.X86_64
