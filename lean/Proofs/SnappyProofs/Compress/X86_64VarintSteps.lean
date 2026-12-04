import SnappyProofs.Compress.X86_64VarintBytes
import SnappyProofs.Compress.X86_64Guards
import SnappyProofs.CompressBlock.X86_64TailOps
import SnappyProofs.CompressBlock.X86_64TagArithmetic

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64
  (ContainsByte sizeCompareImm compareImm_eval compareBorrow incrementRegister incRegister_eval)
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)

def varintTarget (base : Val) (remaining : Nat) : Val :=
  if remaining < 128 then base + 138#64 else base + 117#64

def varintCheck (base : Val) (remaining : Nat) : List Access :=
  [.fetch (base + 109) 6, .retire (base + 115), .fetch (base + 115) 2,
   .retire (varintTarget base remaining)]

def varintLast (base dest : Val) : List Access :=
  [.fetch (base + 138) 2, .write dest 1, .retire (base + 140),
   .fetch (base + 140) 3, .retire (base + 143)]

def varintMore (base dest : Val) : List Access :=
  [.fetch (base + 117) 3, .retire (base + 120),
   .fetch (base + 120) 7, .retire (base + 127),
   .fetch (base + 127) 2, .write dest 1, .retire (base + 129),
   .fetch (base + 129) 3, .retire (base + 132),
   .fetch (base + 132) 4, .retire (base + 136),
   .fetch (base + 136) 2, .retire (base + 109)]

private theorem direct_jump (s : Cpu) (delta : Val) (length : Nat) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jmp (.rel delta), length⟩ s = s.setRip (s.rip + BitVec.ofNat 64 length + delta) := by
  simp [step, Cpu.stopped, live, target, Cpu.setRipChecked, Cpu.setRip]

set_option linter.unusedSimpArgs false in
theorem store_b (s : Cpu) (dest src : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some dest}) (.reg src), length⟩ s =
      {s with mem := s.mem.write (s.regs.get dest) ((s.regs.get src).setWidth 8)
              rip := s.rip + BitVec.ofNat 64 length} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setRip,
    Cpu.readOperand, Cpu.writeOperand, Value.trunc, Cpu.writeMem, Mem.writeSize, Mem.writeN, Size.bytes,
    Size.b, Size.mask, Ea.addr, Ea.offset]
  congr
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, small]
  intro _
  have lanes : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rw [← BitVec.getLsbD_eq_getElem]
  rcases lanes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem replay_varint_check {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 109#64) (live : s.ms = none) (target : canonical (base + 138#64) = true) :
    ∃ finish, Path base s finish 2 (varintCheck base s.regs.rax.toNat) ∧
      finish.rip = (if s.regs.rax.toNat < 128 then base + 138#64 else base + 117#64) ∧
      finish.ms = none ∧ finish.regs = s.regs ∧ finish.mem = s.mem := by
  let a := sizeCompareImm s .rax 128#64 6
  have pcA : a.rip = base + 115#64 := by change s.rip + 6#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have taken : a.rip + 2#64 + 21#64 = base + 138#64 := by rw [pcA, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have fall : a.rip + 2#64 = base + 117#64 := by rw [pcA, BitVec.add_assoc]; rfl
  have choice : Cc.b.eval a.flags = decide (s.regs.rax.toNat < 128) := by
    simpa only [Cc.eval, Regs.get, show (128#64).toNat = 128 by decide] using compareBorrow s .rax 128#64 6
  let finish := a.setRip (if s.regs.rax.toNat < 128 then base + 138#64 else base + 117#64)
  have branch : step ⟨.jcc .b 21#64, 2⟩ a = finish := by
    rw [jump_if a .b 21#64 2 live (by change canonical (a.rip + 2#64 + 21#64) = true; rw [taken]; exact target)]
    change a.setRip (if Cc.b.eval a.flags then a.rip + 2#64 + 21#64 else a.rip + 2#64) = finish
    rw [taken, fall, choice]
    simp [finish]
  have e0 : siteAt 109 = some ⟨109, [0x48, 0x3d, 0x80, 0, 0, 0], ⟨.bin .cmp .q (.reg .rax) (.imm 128#64), 6⟩⟩ := by decide +kernel
  have e1 : siteAt 115 = some ⟨115, [0x72, 0x15], ⟨.jcc .b 21#64, 2⟩⟩ := by decide +kernel
  have first := Path.atInstruction (before := s) (after := a) e0 image pc live (compareImm_eval s .rax 128#64 6 live) live
  have second := Path.atInstruction (before := a) (after := finish) e1 image pcA live branch live
  refine ⟨finish, ?_, rfl, live, rfl, rfl⟩
  simpa [varintCheck, varintTarget, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, finish, Cpu.setRip] using first.append second

theorem replay_varint_last {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 138#64) (live : s.ms = none)
    (away : ∀ i < 263, base + BitVec.ofNat 64 i ≠ s.regs.rdi) :
    ∃ finish, Path base s finish 2 (varintLast base s.regs.rdi) ∧
      finish.rip = base + 143#64 ∧ finish.ms = none ∧
      finish.mem = s.mem.write s.regs.rdi (s.regs.rax.setWidth 8) ∧
      finish.regs = s.regs.set .rdi (s.regs.rdi + 1#64) ∧ ImageLoaded base finish.mem := by
  let a : Cpu := {s with mem := s.mem.write s.regs.rdi (s.regs.rax.setWidth 8), rip := s.rip + 2#64}
  let finish := incrementRegister a .rdi
  have pcA : a.rip = base + 140#64 := by change s.rip + 2#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcF : finish.rip = base + 143#64 := by change a.rip + 3#64 = _; rw [pcA, BitVec.add_assoc]; rfl
  have aImage : ImageLoaded base a.mem := by
    have changed : a.mem = s.mem.writeSize .b s.regs.rdi s.regs.rax := by rfl
    rw [changed]
    apply ImageLoaded.after_store image
    intro i hi
    rintro ⟨j, hj, eq⟩
    change j < 1 at hj
    have zero : j = 0 := by omega
    exact away i hi (by simpa [zero] using eq)
  have e0 : siteAt 138 = some ⟨138, [0x88, 0x07], ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩⟩ := by decide +kernel
  have e1 : siteAt 140 = some ⟨140, [0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩⟩ := by decide +kernel
  have first := Path.atInstruction (before := s) (after := a) e0 image pc live (store_b s .rdi .rax 2 live) live
  have second := Path.atInstruction (before := a) (after := finish) e1 aImage pcA live (incRegister_eval a .rdi live) live
  refine ⟨finish, ?_, pcF, live, rfl, rfl, aImage⟩
  simpa [varintLast, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, pcF, Ea.addr, Ea.offset, Regs.get] using
    first.append second

structure VarintGroup (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = base + 109#64
  live : after.ms = none
  memory : after.mem = before.mem.write before.regs.rdi ((before.regs.rax ||| 128#64).setWidth 8)
  cursor : after.regs.rdi = before.regs.rdi + 1#64
  shifted : after.regs.rax = before.regs.rax >>> 7
  loaded : ImageLoaded base after.mem
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → after.regs.get r = before.regs.get r

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem replay_varint_more {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 117#64) (live : s.ms = none)
    (jumpTarget : canonical (base + 109#64) = true)
    (away : ∀ i < 263, base + BitVec.ofNat 64 i ≠ s.regs.rdi) :
    ∃ finish, Path base s finish 6 (varintMore base s.regs.rdi) ∧ VarintGroup base s finish := by
  let a := moveWord s .rdx s.regs.rax 3
  generalize readOr : step ⟨.bin .or .q (.reg .rdx) (.imm 128#64), 7⟩ a = b
  let c : Cpu := { b with
    mem := b.mem.write b.regs.rdi (b.regs.rdx.setWidth 8)
    rip := b.rip + 2#64 }
  let d := incrementRegister c .rdi
  generalize readShift : step (Snappy.CompressBlock.X86_64.wordShift .shr .rax 7#8) d = e
  let finish := e.setRip (base + 109#64)
  have decodedOr := Snappy.CompressBlock.X86_64.orImm_tag a .rdx 128#64 7 live
  dsimp only at decodedOr
  rw [readOr] at decodedOr
  obtain ⟨regsB, memB, liveB, nextB⟩ := decodedOr
  have decodedShift := Snappy.CompressBlock.X86_64.shiftRight_tag d .rax 7#8 (by decide)
    (show d.ms = none from liveB)
  dsimp only at decodedShift
  rw [readShift] at decodedShift
  obtain ⟨regsE, memE, liveE, nextE⟩ := decodedShift
  have pcA : a.rip = base + 120#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 127#64 := by rw [nextB, pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 129#64 := by change b.rip + 2#64 = _; rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 132#64 := by change c.rip + 3#64 = _; rw [pcC, BitVec.add_assoc]; rfl
  have pcE : e.rip = base + 136#64 := by rw [nextE, pcD, BitVec.add_assoc]; rfl
  have current : b.regs.rdi = s.regs.rdi := by rw [regsB]; rfl
  have group : b.regs.rdx = s.regs.rax ||| 128#64 := by rw [regsB]; rfl
  have aImage : ImageLoaded base a.mem := image
  have bImage : ImageLoaded base b.mem := memB.symm ▸ aImage
  have cImage : ImageLoaded base c.mem := by
    change ImageLoaded base (b.mem.write b.regs.rdi (b.regs.rdx.setWidth 8))
    have write : b.mem.write b.regs.rdi (b.regs.rdx.setWidth 8) = b.mem.writeSize .b b.regs.rdi b.regs.rdx := rfl
    rw [write]
    apply ImageLoaded.after_store bImage
    intro i hi
    rintro ⟨j, hj, eq⟩
    change j < 1 at hj
    have zero : j = 0 := by omega
    exact away i hi (by simpa [zero, current] using eq)
  have eImage : ImageLoaded base e.mem := memE.symm ▸ cImage
  have aSite : siteAt 117 = some ⟨117, [0x48, 0x89, 0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩⟩ := by decide +kernel
  have bSite : siteAt 120 = some ⟨120, [0x48, 0x81, 0xca, 0x80, 0, 0, 0], ⟨.bin .or .q (.reg .rdx) (.imm 128#64), 7⟩⟩ := by decide +kernel
  have cSite : siteAt 127 = some ⟨127, [0x88, 0x17], ⟨.mov .b (.mem {base := some .rdi}) (.reg .rdx), 2⟩⟩ := by decide +kernel
  have dSite : siteAt 129 = some ⟨129, [0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩⟩ := by decide +kernel
  have eSite : siteAt 132 = some ⟨132, [0x48, 0xc1, 0xe8, 0x07], Snappy.CompressBlock.X86_64.wordShift .shr .rax 7#8⟩ := by decide +kernel
  have fSite : siteAt 136 = some ⟨136, [0xeb, 0xe3], ⟨.jmp (.rel (-29#64)), 2⟩⟩ := by decide +kernel
  have target : e.rip + 2#64 - 29#64 = base + 109#64 := by rw [pcE]; bv_omega
  have first := Path.atInstruction (before := s) (after := a) aSite image pc live (move_register s .rdx .rax 3 live) live
  have second := Path.atInstruction (before := a) (after := b) bSite aImage pcA live readOr liveB
  have third := Path.atInstruction (before := b) (after := c) cSite bImage pcB liveB (store_b b .rdi .rdx 2 liveB) liveB
  have fourth := Path.atInstruction (before := c) (after := d) dSite cImage pcC liveB (incRegister_eval c .rdi liveB) liveB
  have fifth := Path.atInstruction (before := d) (after := e) eSite cImage pcD liveB readShift liveE
  have sixth := Path.atInstruction (before := e) (after := finish) fSite eImage pcE liveE (by
    have jumps := direct_jump e (-29#64) 2 liveE (by rw [← BitVec.sub_eq_add_neg, target]; exact jumpTarget)
    rw [← BitVec.sub_eq_add_neg, target] at jumps
    exact jumps) liveE
  refine ⟨finish, ?_, ⟨rfl, liveE, ?_, ?_, ?_, eImage, ?_⟩⟩
  · simpa [varintMore, Snappy.CompressBlock.X86_64.wordShift, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, pcB, pcC, pcD, pcE,
      finish, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, current] using
      first.append (second.append (third.append (fourth.append (fifth.append sixth))))
  · change e.mem = _
    rw [memE]
    change b.mem.write b.regs.rdi (b.regs.rdx.setWidth 8) = _
    rw [memB, current, group]
    rfl
  · change e.regs.rdi = _
    rw [regsE]
    change b.regs.rdi + 1#64 = _
    rw [current]
  · change e.regs.rax = _
    rw [regsE]
    change b.regs.rax >>> 7 = _
    rw [regsB]
    rfl
  · intro reg x y z
    change e.regs.get reg = _
    rw [regsE]
    cases reg <;> simp [d, incrementRegister, c, Regs.get, Regs.set, regsB, a, moveWord, assign] at x y z ⊢


end Snappy.Compress.X86_64
