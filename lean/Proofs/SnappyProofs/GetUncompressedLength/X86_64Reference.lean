import SnappyProofs.GetUncompressedLength.Reference
import SnappyProofs.GetUncompressedLength.X86_64

namespace Snappy.GetUncompressedLength.X86_64

open X86

/-- The two callee outcome facts that the wrapper uses after return. This
premise must be supplied by an independent proof of the called implementation. -/
def ReadLengthResult (input : ByteArray) (returned : Cpu) : Prop :=
  match SnappyReference.readLength input.toList with
  | none => returned.regs.rax = 2#64
  | some (length, _) =>
    returned.regs.rax = 0#64 ∧
      returned.mem.readSize .q (returned.regs.rsp + 16#64) = BitVec.ofNat 64 length

/-- Once the callee has produced its local result, the wrapper's actual
decoded continuation propagates the ETHLIB outcome to the caller. Memory
effects are expressed relative to the state at the callee return. -/
theorem continuation_reference (input : ByteArray) (returned : Cpu)
    (callee : ReadLengthResult input returned) (live : returned.ms = none)
    (branchTarget : canonical (returned.rip + 13#64) = true)
    (returnTarget : canonical (returned.mem.readSize .q (returned.regs.rsp + 40#64)) = true)
    (savedSlot : WordDisjoint (returned.regs.rsp + 32#64) returned.regs.rbx)
    (returnSlot : WordDisjoint (returned.regs.rsp + 40#64) returned.regs.rbx) :
    let final := afterReadLength returned
    match (SnappyReference.getUncompressedLength input).toOption with
    | none => final.regs.rax = 2#64 ∧ final.mem = returned.mem
    | some length => final.regs.rax = 0#64 ∧
        final.mem = returned.mem.writeSize .q returned.regs.rbx (BitVec.ofNat 64 length) := by
  have execution := continuation returned live branchTarget returnTarget savedSlot returnSlot
  obtain ⟨_, _, status, _, _, _, _, _, _, _, memory⟩ := execution
  rw [reference_length]
  unfold ReadLengthResult at callee
  cases result : SnappyReference.readLength input.toList with
  | none =>
    rw [result] at callee
    simp only [Option.map_none]
    refine ⟨status.trans callee, ?_⟩
    rw [memory, callee] <;> rfl
  | some pair =>
    obtain ⟨length, consumed⟩ := pair
    rw [result] at callee
    simp only [Option.map_some]
    refine ⟨status.trans callee.1, ?_⟩
    rw [memory, callee.1, ite_eq_left rfl, callee.2]

end Snappy.GetUncompressedLength.X86_64
