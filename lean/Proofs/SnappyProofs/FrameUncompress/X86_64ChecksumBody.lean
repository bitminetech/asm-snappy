import SnappyProofs.FrameUncompress.X86_64ChecksumSetup
import SnappyProofs.FrameUncompress.X86_64ChecksumReturn
import SnappyProofs.FrameUncompress.X86_64LoopCursor

namespace Snappy.FrameUncompress.X86_64.Checksum

open X86
open Snappy.ReadLength.X86_64 (Access distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readWordBits validSubregion)

theorem readDwordAfterStore (m : Mem) (a : Val) (value : BitVec 32) :
    (m.writeSize .q a (value.zeroExtend 64)).readSize .d a = value.zeroExtend 64 := by
  change (m.writeN a (value.zeroExtend 64) 8).readN a 4 = value.zeroExtend 64
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [readWordBits _ 4 a (value.zeroExtend 64)
    (fun k hk => Snappy.Crc32c.X86_64.write_inside m a (value.zeroExtend 64) 8 k (by omega) (by decide)) i]
  by_cases inside : i < 32 <;> simp [inside, BitVec.getLsbD_setWidth]
  exact fun _ => BitVec.getLsbD_of_ge value i (by omega)

theorem readDwordOtherSlot {start : Invocation} (entry : Entry start) (m : Mem)
    {l r : Nat} (fitL : l + 4 ≤ 112) (fitR : r + 8 ≤ 112) (apart : l + 4 ≤ r ∨ r + 8 ≤ l) (v : Val) :
    (m.writeSize .q (start.place.frameStart + BitVec.ofNat 64 r) v).readSize .d
      (start.place.frameStart + BitVec.ofNat 64 l) = m.readSize .d (start.place.frameStart + BitVec.ofNat 64 l) := by
  let scratch := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have hL := localOwned entry (offset := l) (width := 4) fitL (by decide)
  have hR := localOwned entry (offset := r) (width := 8) fitR (by decide)
  have localL := validSubregion (inner := localSlot start.place l 4) scratch hL
  have localR := validSubregion (inner := localSlot start.place r 8) scratch hR
  have separation := localSeparate entry (left := l) (right := r) (m := 4) (n := 8) (by omega) (by omega) apart
  apply Mem.readN_congr
  intro i lane
  have loc := laneInRegion localL (base := (localSlot start.place l 4).base) (width := 4)
    (by exact ⟨Nat.le_refl _, Nat.le_refl _⟩) lane
  exact storeOutside m localR (by exact ⟨Nat.le_refl _, Nat.le_refl _⟩) v
    (fun overlap => distinctAddresses separation loc overlap)

structure BodyResult (start : Invocation) (before final : Cpu) (bytes : ByteArray)
    (wanted : BitVec 32) : Prop where
  pc : final.rip = start.place.code +
    (if wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec then 460#64 else 533#64)
  live : final.ms = none
  cells : CellFrame start final.mem
  kept : ∀ r : GPR, cursorRegister r = true → r ≠ .rbp → final.regs.get r = before.regs.get r
  count : final.regs.rbp =
    (if wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec then
      before.regs.rbp + BitVec.ofNat 64 bytes.size else before.regs.rbp)
  memory : final.mem = (before.mem.writeSize .q start.place.frameStart (start.place.code + 422#64)).writeSize .q
    (start.place.frameStart + 8#64) ((EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.zeroExtend 64)

def bodyEvents (p : Placement) (base : Val) (bytes : ByteArray) (wanted : BitVec 32) : List (List Access) :=
  let code := crcBase p.code
  let stack := p.frameStart
  setupEvents p ++
    ((Snappy.Crc32c.X86_64.entryEvents code stack (stack + 24#64) ++
      (Snappy.Crc32c.X86_64.loopEvents code stack base 0xffffffff#32 bytes.data.toList ++
        Snappy.Crc32c.X86_64.suffixEvents code stack (stack + 8#64))).map checksumAccesses) ++
    checksumReturnEvents p (decide (wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec))

set_option maxRecDepth 27000 in
set_option maxHeartbeats 16000000 in
theorem replayBody {start : Invocation} (entry : Entry start) {s : Cpu} {base : Val} {bytes : ByteArray}
    (ready : Setup start s base bytes) {wanted : BitVec 32}
    (stored : s.mem.readSize .d (start.place.frameStart + 40#64) = wanted.zeroExtend 64) :
    ∃ final, Path start.place.code (bodyEvents start.place base bytes wanted) s final ∧
      (bodyEvents start.place base bytes wanted).length = 16 + 10 * bytes.size +
        (if wanted = (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec then 5 else 3) ∧
      BodyResult start s final bytes wanted := by
  let crc := (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec
  obtain ⟨a, setup, admit, written, payloadBase, setupRegs⟩ := replaySetup entry ready
  obtain ⟨b, events, ran, called, bPC, bCells⟩ := runChecksum entry admit
  have bMem : b.mem = a.mem.writeSize .q (start.place.frameStart + 8#64) (crc.zeroExtend 64) := by
    rw [ran.mem, admit.output]
  have bStack : b.regs.rsp = start.place.frameStart + 8#64 := by rw [ran.stack, admit.stack]
  have outcome : b.mem.readSize .d (start.place.frameStart + 8#64) = crc.zeroExtend 64 := by
    rw [bMem, readDwordAfterStore]
  have compares : b.mem.readSize .d (start.place.frameStart + 40#64) = wanted.zeroExtend 64 := by
    have atEight := readDwordOtherSlot entry a.mem (l := 40) (r := 8) (by decide) (by decide) (by decide)
      (crc.zeroExtend 64)
    have atZero := readDwordOtherSlot entry s.mem (l := 40) (r := 0) (by decide) (by decide) (by decide)
      (start.place.code + 422#64)
    simp only [BitVec.add_zero] at atZero
    rw [bMem]
    exact atEight.trans (by rw [written]; exact atZero.trans stored)
  have aLength : (a.mem.readSize .q (start.place.frameStart + 32#64)).toNat = bytes.size := by
    rw [written, readOtherWord _ (localWordApartFromCall entry (l := 32) (by decide) (by decide))]
    exact ready.size
  have length : b.mem.readSize .q (start.place.frameStart + 32#64) = BitVec.ofNat 64 bytes.size := by
    rw [bMem, readOtherWord _ (localWordsApart entry (l := 32) (r := 8) (by decide) (by decide) (by decide))]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← aLength, Nat.mod_eq_of_lt (a.mem.readSize .q (start.place.frameStart + 32#64)).isLt]
  obtain ⟨final, compared, finished⟩ :=
    replayChecksumReturn entry bPC ran.live bCells bStack outcome compares length
  have fixed (r : GPR) (isFixed : cursorRegister r = true) : b.regs.get r = s.regs.get r := by
    have observes := congrArg (fun st : Cpu => st.regs.get r) ran.frame
    by_cases stack : r = .rsp
    · subst r
      exact bStack.trans ready.stack.symm
    have notIn : r ≠ .rdi := fun eq => by subst r; contradiction
    have notOut : r ≠ .rsi := fun eq => by subst r; contradiction
    apply Eq.trans _ (setupRegs r notIn notOut stack)
    cases r <;> first | contradiction | exact observes
  have observable : setupEvents start.place ++ events.map checksumAccesses ++
      checksumReturnEvents start.place (decide (wanted = crc)) = bodyEvents start.place base bytes wanted := by
    rw [ran.schedule, Snappy.Crc32c.X86_64.schedule, admit.pc, admit.stack, admit.descriptor, admit.output, payloadBase]
    rfl
  have trace := (setup.append called).append compared
  rw [observable] at trace
  refine ⟨final, trace, ?_, ⟨finished.pc, finished.live, finished.memory.symm ▸ bCells, ?_, ?_, ?_⟩⟩
  · rw [← observable, List.length_append, List.length_append, List.length_map, ran.length]
    by_cases valid : wanted = crc <;> simp [checksumReturnEvents, setupEvents, valid, crc] <;> omega
  · intro r isFixed notCount
    exact (finished.kept r (by intro h; subst r; contradiction) notCount).trans (fixed r isFixed)
  · have rbp := fixed .rbp rfl
    change b.regs.rbp = s.regs.rbp at rbp
    rw [finished.advanced, rbp]
  · rw [finished.memory, bMem, written]

end Snappy.FrameUncompress.X86_64.Checksum
