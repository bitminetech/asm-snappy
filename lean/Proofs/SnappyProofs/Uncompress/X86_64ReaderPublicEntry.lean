import SnappyProofs.ReadLength.PublicPreamble
import SnappyProofs.Uncompress.X86_64ReaderPair
import SnappyProofs.Uncompress.X86_64Expected

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (containsOffset distinctAddresses readAfterStore)
open Snappy.GetUncompressedLength.X86_64 (prefixState prefixInstructions readOtherWord)
open Snappy.UncompressBlock.X86_64 (eraseMemory)

theorem public_parse {left right : Invocation} (same : PublicEq left right) :
    SnappyReference.readLength left.place.bytes = SnappyReference.readLength right.place.bytes := by
  rw [← Snappy.ReadLength.reference_take_five left.place.bytes,
    ← Snappy.ReadLength.reference_take_five right.place.bytes, same.preamble]

theorem public_count {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) : inputCount left = inputCount right := by
  apply BitVec.eq_of_toNat_eq
  exact a.count.trans (same.length.trans b.count.symm)

private theorem public_offset {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) :
    left.cpu.mem.readSize .q (left.place.header.base + 8#64) =
      right.cpu.mem.readSize .q (right.place.header.base + 8#64) := by
  have base := congrArg Snappy.ReadLength.X86_64.Region.base same.header
  have source := congrArg Snappy.ReadLength.X86_64.Region.base same.input
  apply (BitVec.add_right_inj left.place.header.base).mp
  exact a.payloadOffset.trans (source.trans (b.payloadOffset.symm.trans (congrArg (· +
    right.cpu.mem.readSize .q (right.place.header.base + 8#64)) base.symm)))

theorem public_reader_contract {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) :
    Snappy.ReadLength.X86_64.publicEq (readerStart left) (readerStart right) := by
  have words := setupLocals a
  have other := setupLocals b
  refine ⟨?_, ?_, same.input, ?_, ?_, same.length, same.preamble, ?_⟩
  · exact congrArg readerBase same.code
  · exact congrArg (fun frame => (⟨frame + 8#64, 16⟩ : Snappy.ReadLength.X86_64.Region)) same.frame
  · exact congrArg (fun frame => (⟨frame + 24#64, 16⟩ : Snappy.ReadLength.X86_64.Region)) same.frame
  · exact congrArg (fun frame => (⟨frame, 8⟩ : Snappy.ReadLength.X86_64.Region)) same.frame
  · exact words.2.2.trans ((congrArg (· + 41#64) same.code).trans other.2.2.symm)

def readerProjection (start : Invocation) : Cpu :=
  let initial := start.cpu
  let sourceOffset := initial.mem.readSize .q (start.place.header.base + 8#64)
  let flags := Flags.add .q sourceOffset start.place.header.base
    (Flags.sub .q (initial.regs.rsp - 8#64) 32#64 initial.flags)
  let registers := { initial.regs with
    rax := inputCount start
    rbx := start.place.output
    rdi := start.place.slot 8
    rsi := start.place.slot 24
    rsp := start.place.frame }
  { (eraseMemory initial) with
    rip := readerBase start.place.code
    regs := registers
    flags := flags }

set_option maxHeartbeats 2700000 in
theorem reader_projection_exact {s : Invocation} (entry : Entry s) :
    eraseMemory (readerStart s).cpu = readerProjection s := by
  have pc : s.cpu.rip + 18446744073709549776#64 = readerBase s.cpu.rip := by
    unfold readerBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  have target : canonical (readerBase s.cpu.rip) = true := by
    simpa [entry.pc] using entry.layout.readerValid.2 0 (by change 0 < 79; decide)
  have slot8 : s.cpu.regs.rsp - 40#64 = s.place.slot 8 := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot40 : s.cpu.regs.rsp - 8#64 = s.place.slot 40 := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot0 : s.cpu.regs.rsp - 48#64 = s.place.frame := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot24 : s.place.slot 8 + 16#64 = s.place.slot 24 := slot_add s.place 8 16
  have apart := entry.stackSeparate s.place.header (by simp)
  have header8 := header_contains_word entry (offset := 8) (by decide)
  have header16 := header_contains_word entry (offset := 16) (by decide)
  have saved := readOtherWord s.cpu.mem (value := s.cpu.regs.rbx)
    (word_separate_from_stack entry entry.headerValid header8 apart (offset := 40) (by decide))
  let memory := s.cpu.mem.writeSize .q (s.place.slot 40) s.cpu.regs.rbx
  have oldCount := readOtherWord s.cpu.mem (value := s.cpu.regs.rbx)
    (word_separate_from_stack entry entry.headerValid header16 apart (offset := 40) (by decide))
  have newCount (pointer : Val) := readOtherWord memory (value := pointer)
    (word_separate_from_stack entry entry.headerValid header16 apart (offset := 8) (by decide))
  simp [readerProjection, readerStart, readerState, readerPreparation, prefixState, prefixInstructions,
    readerCall, eraseMemory, step, Cpu.stopped, entry.running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readMem,
    Cpu.writeMem, Regs.get, Regs.set, Value.writeView, Flags.addResult, Flags.subResult,
    Ea.addr, Ea.offset, Size.bytes, BitVec.add_assoc, BitVec.sub_sub, pc, target]
  rw [entry.headerArg, entry.outputArg, entry.pc, slot8, slot40, slot0, slot24, saved]
  dsimp only [memory] at newCount
  rw [newCount, oldCount]
  simp [inputCount]

theorem public_reader_projection {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) : eraseMemory (readerStart left).cpu = eraseMemory (readerStart right).cpu := by
  rw [reader_projection_exact a, reader_projection_exact b]
  have rsp := congrArg (fun c : Cpu => c.regs.rsp) same.cpu
  change left.cpu.regs.rsp = right.cpu.regs.rsp at rsp
  have hbase := congrArg Snappy.ReadLength.X86_64.Region.base same.header
  dsimp only [readerProjection]
  rw [public_offset a b same, hbase, rsp, public_count a b same, same.code, same.output, same.frame]
  have registers := congrArg Cpu.regs same.cpu
  change left.cpu.regs = right.cpu.regs at registers
  have flags := congrArg Cpu.flags same.cpu
  change left.cpu.flags = right.cpu.flags at flags
  rw [registers, flags, same.cpu]
  simp [Placement.slot, same.frame]

theorem same_written_bytes (place : Placement) (left right : Mem) (writes : List (Nat × Val))
    (address : Val)
    (written : ∃ row ∈ writes, ∃ lane < 8, address = place.slot row.1 + BitVec.ofNat 64 lane) :
    (storeStack place left writes).read address = (storeStack place right writes).read address := by
  have compare (next : Nat × Val) (a b : Mem) (same : a.read address = b.read address ∨
      ∃ lane < 8, address = place.slot next.1 + BitVec.ofNat 64 lane) :
      (a.writeSize .q (place.slot next.1) next.2).read address =
        (b.writeSize .q (place.slot next.1) next.2).read address := by
    by_cases hit : ∃ lane < 8, address = place.slot next.1 + BitVec.ofNat 64 lane
    · obtain ⟨lane, inside, rfl⟩ := hit
      change (a.writeN _ _ 8).read _ = (b.writeN _ _ 8).read _
      rw [Snappy.Crc32c.X86_64.write_inside a _ _ 8 lane inside (by decide),
        Snappy.Crc32c.X86_64.write_inside b _ _ 8 lane inside (by decide)]
    · change (a.writeN _ _ 8).read _ = (b.writeN _ _ 8).read _
      rw [readAfterStore, readAfterStore]
      · exact same.resolve_right hit
      · exact fun lane inside eq => hit ⟨lane, inside, eq⟩
      · exact fun lane inside eq => hit ⟨lane, inside, eq⟩
  have promote (a b : Mem) (other : List (Nat × Val)) (eq : a.read address = b.read address) :
      (storeStack place a other).read address = (storeStack place b other).read address := by
    induction other generalizing a b with
    | nil => exact eq
    | cons row rest ih =>
      exact ih _ _ (compare row a b (.inl eq))
  induction writes generalizing left right with
  | nil => obtain ⟨row, member, _⟩ := written; cases member
  | cons row rest ih =>
    obtain ⟨p, member, lane, bound, addr⟩ := written
    rcases List.mem_cons.mp member with sameRow | later
    · subst p
      exact promote (left.writeSize .q (place.slot row.1) row.2)
        (right.writeSize .q (place.slot row.1) row.2) rest (compare row left right (.inr ⟨lane, bound, addr⟩))
    · exact ih _ _ ⟨p, later, lane, bound, addr⟩

theorem public_reader_bytes {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) (address : Val) (lane : ReaderLanes (readerStart left) address) :
    (readerStart left).cpu.mem.read address = (readerStart right).cpu.mem.read address := by
  have count := public_count a b same
  have input := congrArg Snappy.ReadLength.X86_64.Region.base same.input
  have bx := congrArg (fun cpu : Cpu => cpu.regs.rbx) same.cpu
  change left.cpu.regs.rbx = right.cpu.regs.rbx at bx
  have writes : setupWrites left = setupWrites right := by
    simp only [setupWrites, count, input, bx, same.code]
  have written (slot : Nat) (value : Val) (present : (slot, value) ∈ setupWrites left)
      (i : Nat) (small : i < 8) (location : address = left.place.slot slot + BitVec.ofNat 64 i) :
      (readerStart left).cpu.mem.read address = (readerStart right).cpu.mem.read address := by
    rw [(setupWords a).2.2.2.2.2.2, (setupWords b).2.2.2.2.2.2, ← writes]
    have stores : storeStack right.place right.cpu.mem (setupWrites left) =
        storeStack left.place right.cpu.mem (setupWrites left) := by
      simp [storeStack, Placement.slot, same.frame]
    rw [stores]
    exact same_written_bytes left.place left.cpu.mem right.cpu.mem (setupWrites left) address
      ⟨(slot, value), present, i, small, location⟩
  rcases lane with ⟨i, small, addr⟩ | ⟨i, small, inside, addr⟩ | ⟨i, small, addr⟩
  · change address = left.place.slot 8 + BitVec.ofNat 64 i at addr
    by_cases first : i < 8
    · exact written 8 left.place.input.base (by simp [setupWrites]) i first addr
    · apply written 16 (inputCount left) (by simp [setupWrites]) (i - 8) (by omega)
      rw [addr, slot_add, slot_add]
      rw [show 8 + i = 16 + (i - 8) by omega]
  · change address = left.place.input.base + BitVec.ofNat 64 i at addr
    change i < left.place.bytes.length at inside
    let byte := left.place.bytes[i]'inside
    have leftByte : left.place.bytes[i]? = some byte := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
    have eq := congrArg (fun bytes : List UInt8 => bytes[i]?) same.preamble
    simp only [List.getElem?_take, ite_eq_left small] at eq
    have rightByte : right.place.bytes[i]? = some byte := eq.symm.trans leftByte
    rw [addr, setupPayload a leftByte, input, setupPayload b rightByte]
  · change address = left.place.frame + BitVec.ofNat 64 i at addr
    apply written 0 (left.place.code + 41#64) (by simp [setupWrites]) i small
    simpa [Placement.slot] using addr

end Snappy.Uncompress.X86_64
