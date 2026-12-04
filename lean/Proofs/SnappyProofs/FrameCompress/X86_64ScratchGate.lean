import SnappyProofs.FrameCompress.X86_64Headers

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def scratchBytes : Nat := 109272

def rejectedAt (base : Val) : Val := base + 458#64

theorem compare_borrow (s : Cpu) (left right : Val) :
    (Flags.sub .q left right s.flags).cf = decide (left.toNat < right.toNat) := by
  simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem jump_if (s : Cpu) (condition : Cc) (delta : Val) (length : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jcc condition delta, length⟩ s =
      s.setRip (if condition.eval s.flags then s.rip + BitVec.ofNat 64 length + delta
        else s.rip + BitVec.ofNat 64 length) := by
  cases flag : condition.eval s.flags <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, flag, Cpu.setRipChecked, Cpu.setRip, target]

def scratchTrace (base scratch : Val) : List (List Access) :=
  [[⟨.fetch, base + 32#64, 8⟩, ⟨.read, scratch, 8⟩], [⟨.fetch, base + 40#64, 6⟩]]

private def checked (s : Cpu) : Cpu :=
  { s with
    rip := s.rip + 8#64,
    flags := Flags.sub .q (s.mem.readSize .q s.regs.r13) (BitVec.ofNat 64 scratchBytes) s.flags }

set_option linter.unusedSimpArgs false in
private theorem scratch_compare (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .r13}) (.imm 109272#64), 8⟩ s = checked s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Value.trunc_q, Regs.get, checked, scratchBytes]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_scratch_gate {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 32#64)
    (canonicalRefusal : canonical (rejectedAt base) = true) :
    ∃ finish, LocalPath base s finish (scratchTrace base s.regs.r13) ∧
      finish.ms = none ∧ finish.mem = s.mem ∧ finish.regs = s.regs ∧
      finish.rip = (if (s.mem.readSize .q s.regs.r13).toNat < scratchBytes
        then rejectedAt base else base + 46#64) := by
  let a := checked s
  have pcA : a.rip = base + 40#64 := by
    change s.rip + 8#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have follow : a.rip + 6#64 = base + 46#64 := by rw [pcA, BitVec.add_assoc]; rfl
  have jumpTarget : a.rip + 6#64 + 412#64 = rejectedAt base := by
    rw [follow, rejectedAt, BitVec.add_assoc]; rfl
  have test : Cc.b.eval a.flags = decide ((s.mem.readSize .q s.regs.r13).toNat < scratchBytes) := by
    simpa only [a, checked, Cc.eval, show (BitVec.ofNat 64 scratchBytes).toNat = scratchBytes by decide] using
      (compare_borrow s (s.mem.readSize .q s.regs.r13) (BitVec.ofNat 64 scratchBytes))
  let finish := a.setRip (if (s.mem.readSize .q s.regs.r13).toNat < scratchBytes
        then rejectedAt base else base + 46#64)
  have branch : step ⟨.jcc .b 412#64, 6⟩ a = finish := by
    rw [jump_if a .b 412#64 6 live (by change canonical (a.rip + 6#64 + 412#64) = true; rw [jumpTarget]; exact canonicalRefusal)]
    change a.setRip (if Cc.b.eval a.flags then a.rip + 6#64 + 412#64 else a.rip + 6#64) = finish
    rw [test, jumpTarget, follow]
    simp [finish]
  have encA : siteAt 32 = some ⟨32, [0x49, 0x81, 0x7d, 0, 0xd8, 0xaa, 1, 0],
      ⟨.bin .cmp .q (.mem {base := some .r13}) (.imm 109272), 8⟩⟩ := by decide +kernel
  have encB : siteAt 40 = some ⟨40, [0x0f, 0x82, 0x9c, 1, 0, 0], ⟨.jcc .b 412, 6⟩⟩ := by decide +kernel
  have first := LocalPath.atInstruction (before := s) (after := a) encA image pc live (scratch_compare s live) live
  have second := LocalPath.atInstruction (before := a) (after := finish) encB image pcA live branch live
  refine ⟨finish, ?_, live, rfl, rfl, rfl⟩
  simpa [scratchTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, pcA, Ea.addr, Ea.offset, Regs.get]
    using first.append second

end Snappy.FrameCompress.X86_64
