import SnappyProofs.Compress.X86_64Reciprocal
import SnappyProofs.Compress.X86_64Path

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

set_option linter.unusedSimpArgs false in
theorem replay_sizing {base : Val} {a : Cpu} (image : ImageLoaded base a.mem)
    (pc : a.rip = base + 60#64) (live : a.ms = none) (fits : a.regs.r12.toNat < 2 ^ 32) :
    ∃ b trace, Path base a b 3 trace ∧ b.rip = base + 73#64 ∧ b.ms = none ∧
      b.mem = a.mem ∧ b.regs = a.regs.set .rax (a.regs.r12 / 6) ∧
      trace = [.fetch (base + 60#64) 5, .retire (base + 65#64),
        .fetch (base + 65#64) 4, .retire (base + 69#64),
        .fetch (base + 69#64) 4, .retire (base + 73#64)] := by
  let first : Instr := ⟨.mov .d (.reg .rax) (.imm 0xffffffffaaaaaaab#64), 5⟩
  let second : Instr := ⟨.imulr .q .rax (.reg .r12) none, 4⟩
  let third : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 34), 4⟩
  let x := step first a
  let y := step second x
  let z := step third y
  obtain ⟨xr, xm, xl, xp⟩ := move_reciprocal a live
  change x.regs = _ at xr
  change x.mem = _ at xm
  change x.ms = _ at xl
  change x.rip = _ at xp
  have xpc : x.rip = base + 65#64 := by rw [xp, pc, BitVec.add_assoc]; rfl
  have xcount : x.regs.r12 = a.regs.r12 := by simp [xr, Regs.set]
  have xrax : x.regs.rax = 2863311531#64 := by simp [xr, Regs.set]
  have xfit : x.regs.r12.toNat < 2 ^ 32 := xcount.symm ▸ fits
  obtain ⟨yr, ym, yl, yp⟩ := multiply_reciprocal x xl xrax xfit
  change y.regs = _ at yr
  change y.mem = _ at ym
  change y.ms = _ at yl
  change y.rip = _ at yp
  have ypc : y.rip = base + 69#64 := by rw [yp, xpc, BitVec.add_assoc]; rfl
  obtain ⟨zr, zm, zl, zp⟩ := shift_reciprocal y yl
  change z.regs = _ at zr
  change z.mem = _ at zm
  change z.ms = _ at zl
  change z.rip = _ at zp
  have zpc : z.rip = base + 73#64 := by rw [zp, ypc, BitVec.add_assoc]; rfl
  have encodedA : siteAt 60 = some ⟨60, [0xb8, 0xab, 0xaa, 0xaa, 0xaa], first⟩ := by decide +kernel
  have encodedB : siteAt 65 = some ⟨65, [0x49, 0x0f, 0xaf, 0xc4], second⟩ := by decide +kernel
  have encodedC : siteAt 69 = some ⟨69, [0x48, 0xc1, 0xe8, 0x22], third⟩ := by decide +kernel
  have p := Path.atInstruction encodedA image pc live (rfl : step first a = x) xl
  have q := Path.atInstruction encodedB (xm.symm ▸ image) xpc xl (rfl : step second x = y) yl
  have r := Path.atInstruction encodedC ((ym.trans xm).symm ▸ image) ypc yl (rfl : step third y = z) zl
  refine ⟨z, _, p.append (q.append r), zpc, zl, zm.trans (ym.trans xm), ?_, ?_⟩
  · have yrax : y.regs.rax = 2863311531#64 * a.regs.r12 := by simp [yr, xcount, Regs.set]
    rw [zr, yrax, reciprocal _ fits, yr, xr]
    cases a.regs <;> rfl
  · change wrapperObservation ⟨60, [0xb8, 0xab, 0xaa, 0xaa, 0xaa], first⟩ a x ++
      (wrapperObservation ⟨65, [0x49, 0x0f, 0xaf, 0xc4], second⟩ x y ++
       wrapperObservation ⟨69, [0x48, 0xc1, 0xe8, 0x22], third⟩ y z) = _
    simp [wrapperObservation, Site.observation, Site.dataAccesses,
      Snappy.CompressBlock.X86_64.readOperandAccess, first, second, third, pc, xpc, ypc, zpc]

end Snappy.Compress.X86_64
