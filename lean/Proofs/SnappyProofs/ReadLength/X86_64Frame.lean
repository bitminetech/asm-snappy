import SnappyModels.ReadLengthX86Trace
import SnappyProofs.ReadLength.X86_64Decode

namespace Snappy.ReadLength.X86_64
open X86

private theorem fetch_member {base : Val} {s : Cpu} {site : Site}
    (fetched : fetch base s = some site) : site ∈ sites := by
  unfold fetch at fetched
  cases loc : siteAt (s.rip - base).toNat with
  | none =>
    rw [loc] at fetched
    contradiction
  | some found =>
    rw [loc] at fetched
    change (guard ((Site.bytesAt s.mem s.rip found.bytes.length == found.bytes) = true) :
      Option Unit).bind (fun _ => some found) = some site at fetched
    by_cases same : (Site.bytesAt s.mem s.rip found.bytes.length == found.bytes) = true
    · have g : (guard ((Site.bytesAt s.mem s.rip found.bytes.length == found.bytes) = true) :
          Option Unit) = some () := by simp [guard, same]
      rw [g] at fetched
      change some found = some site at fetched
      cases fetched
      exact List.mem_of_find?_eq_some loc
    · have g : (guard ((Site.bytesAt s.mem s.rip found.bytes.length == found.bytes) = true) :
          Option Unit) = none := by rw [guard, ite_eq_right same]; rfl
      rw [g] at fetched
      contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem instruction_frame {s : Cpu} {ins : Instr}
    (chosen : ins ∈ expected) (live : s.ms = none) :
    frameView (step ins s) = frameView s := by
  simp only [expected, List.mem_cons, List.not_mem_nil, or_false] at chosen
  rcases chosen with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst ins <;>
    simp [loadPointer, loadCount, cmpReg, cmpExpected, zeroReg, loadByte, increment,
      copyPayload, maskPayload, shiftPayload, mergePayload, advanceShift, step,
      Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.writeMem, Cpu.getReg,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Regs.set, Regs.get, Flags.logic,
      Flags.sub, Flags.add, Flags.addResult, Flags.subResult, Flags.inc, Flags.fromResult, mem] <;>
    (try split) <;> (try split) <;> simp [frameView] <;> rfl

theorem Path.preserveFrame {base : Val} {events : List (List Access)} {s t : Cpu}
    (run : Path base events s t) : frameView t = frameView s := by
  induction run with
  | refl => rfl
  | step retirement _ ih =>
    obtain ⟨site, fetched, evaluation, _, live, _⟩ := retirement.executed
    have member : site.instruction ∈ expected := by
      rw [← decode_leaf]
      exact List.mem_map.mpr ⟨site, fetch_member fetched, rfl⟩
    exact ih.trans (evaluation ▸ instruction_frame member live)

end Snappy.ReadLength.X86_64
