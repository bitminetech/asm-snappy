import SnappyProofs.FrameUncompress.RISCV64RawPhase

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar

set_option maxRecDepth 6000 in
theorem replayDataPrelude {start : Invocation} (entry : Entry start)
    {origin front : Cursor start} {used size : Nat} {out : ByteArray} {tag : UInt8}
    (loop : LoopReady start origin used out)
    (dispatch : FrontReady start origin front used out.size tag size)
    (needs : out.size < start.place.length) (fits : used + 4 + size ≤ start.place.bytes.size)
    (present : ¬(used = 0 ∧ tag.toNat ≠ 255)) (allowed : ¬unsupportedTag tag)
    (isData : tag.toNat ≤ 1) (check : 4 ≤ size) :
    ∃ after : Cursor start,
      Path start.place.code (dataTrace start.place (used + 4)) front.machine after.machine ∧
      DataPrelude start origin after used size out (if tag.toNat = 0 then 256 else 214) := by
  have body := dispatch.body needs fits present allowed
  have pc : front.cpu.pc = start.place.code + 164#64 := by
    rw [dispatch.pc]
    have full : ¬start.place.bytes.size < used + 4 + size := by omega
    have header : ¬start.place.bytes.size < used + 4 := by omega
    have usedNonzero : used ≠ 0 := fun h => present ⟨h, by omega⟩
    simp [frontPC, dispatchPC, Nat.ne_of_lt needs, full, header, usedNonzero, allowed,
      show tag.toNat ≠ 255 by omega, show ¬1 < tag.toNat by omega, show ¬size < 4 by omega]
  have frontRegs := LoopRegs.ofFront dispatch.registers
  obtain ⟨after, run, native⟩ := dataReadyReplay entry front pc body.1
    (frontRegs.sp.trans loop.regs.stack) body.2.1 check (by omega)
  have dataRegs : LoopRegs front.cpu after.cpu :=
    ⟨native.kept 2 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 9 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 18 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 20 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 21 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 22 (by decide) (by decide) (by decide) (by decide) (by decide),
     native.kept 23 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have allRegs := frontRegs.trans dataRegs
  have frontLen := (congrArg BitVec.toNat frontRegs.length).trans loop.regs.wanted
  have frontMade := (congrArg BitVec.toNat frontRegs.produced).trans loop.regs.producedValue
  refine ⟨after, run, ⟨allRegs, loop, allRegs.sp.trans loop.regs.stack, ?_, fits, ?_, ?_,
    native.length, ?_, ?_, ?_, check⟩⟩
  · rw [native.kept 24 (by decide) (by decide) (by decide) (by decide) (by decide), body.2.1]
  · rw [native.pc, body.2.2]
    have lane : laneWord tag = 0#64 ↔ tag.toNat = 0 := by
      rw [← laneWordNat]
      exact ⟨congrArg BitVec.toNat, fun h => BitVec.eq_of_toNat_eq (show (laneWord tag).toNat = (0#64).toNat from h)⟩
    simp only [lane]
  · exact native.source
  · rw [native.quota, BitVec.toNat_sub_of_le (by change (front.cpu.reg 23).toNat ≤ (front.cpu.reg 19).toNat; rw [frontLen, frontMade]; exact loop.regs.outputBound),
      frontLen, frontMade, phaseQuota]
  · rw [native.memory, dispatch.memory]
  · apply loop.kept.update
    intro r abi _ unsaved
    have notWritten : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 24 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 :=
      (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r → r ∉ preservedWords →
        r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 24 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31) r abi unsaved
    obtain ⟨a,b,c,d,e,f,g,h⟩ := notWritten
    exact (native.kept r a c f g h).trans (dispatch.registers r a b c d e)

end Snappy.FrameUncompress.RISCV64
