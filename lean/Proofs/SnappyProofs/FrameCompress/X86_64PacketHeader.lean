import SnappyProofs.FrameCompress.X86_64CopyGates
import SnappyProofs.FrameCompress.X86_64Stream
import SnappyProofs.CompressBlock.X86_64LoadInput

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte loadWord load_eval)
open Snappy.ReadLength.X86_64 (Access)

def headerShift : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩

set_option linter.unusedSimpArgs false in
theorem header_shift (s : Cpu) (live : s.ms = none) :
    let t := step headerShift s
    t.regs = s.regs.set .rcx (Value.trunc .d (s.regs.rcx <<< 8)) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  have trunc (value : Val) : Value.trunc .d (Value.trunc .d value <<< 8) =
      Value.trunc .d (value <<< 8) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.trunc, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases room : i < 32
    · simp [room, show i - 8 < 32 by omega]
    · simp [room]
  simp [headerShift, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, Regs.get, trunc]

def headerTag : Instr := ⟨.bin .or .d (.reg .rcx) (.imm 1), 3⟩

set_option linter.unusedSimpArgs false in
theorem header_tag (s : Cpu) (live : s.ms = none) :
    let t := step headerTag s
    t.regs = s.regs.set .rcx (Value.trunc .d (s.regs.rcx ||| 1#64)) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  have mask (v : Val) : Value.trunc .d (Value.trunc .d v ||| Value.trunc .d 1) =
      Value.trunc .d (v ||| 1#64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Value.trunc, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases Size.d.mask.getLsbD i <;> simp
  simp [headerTag, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Value.writeView, Value.trunc, Regs.get, BitVec.and_assoc]
  exact congrArg (s.regs.set .rcx) (mask s.regs.rcx)

theorem store_d (s : Cpu) (dest src : GPR) (disp : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.mem {base := some dest, disp}) (.reg src), length⟩ s =
      storeWord s .d (s.regs.get dest + disp) (Value.trunc .d (s.regs.get src)) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, storeWord]

def payloadCount (s : Cpu) : CopyKind → Val
  | .compressed => s.regs.rax
  | .uncompressed => s.mem.readSize .q (s.regs.rsp + 8#64)

def payloadSource (s : Cpu) : CopyKind → Val
  | .compressed => s.regs.rsi
  | .uncompressed => s.regs.rbx + s.regs.r15

def headerWord (s : Cpu) (kind : CopyKind) : Val :=
  let length := Value.trunc .d ((payloadCount s kind + 4#64) <<< 8)
  match kind with
  | .compressed => length
  | .uncompressed => Value.trunc .d (length ||| 1#64)

def headerMem (s : Cpu) (kind : CopyKind) : Mem :=
  (s.mem.writeSize .d s.regs.rbp (Value.trunc .d (headerWord s kind))).writeSize
    .d (s.regs.rbp + 4#64) (Value.trunc .d s.regs.rdx)

structure HeaderResult (base : Val) (kind : CopyKind) (before after : Cpu) : Prop where
  pc : after.rip = atOffset base kind.wordTop
  live : after.ms = none
  image : ImageLoaded base after.mem
  memory : after.mem = headerMem before kind
  source : after.regs.rsi = payloadSource before kind
  target : after.regs.rbp = before.regs.rbp + 8#64
  len : after.regs.rax = payloadCount before kind
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rbp → r ≠ .rcx → r ≠ .rsi →
    after.regs.get r = before.regs.get r

def compressed_header_trace (base _frame dest : Val) : List (List Access) :=
  [[⟨.fetch, base + 276#64, 4⟩],
    [⟨.fetch, base + 280#64, 3⟩],
    [⟨.fetch, base + 283#64, 3⟩, ⟨.write, dest, 4⟩],
    [⟨.fetch, base + 286#64, 3⟩, ⟨.write, dest + 4#64, 4⟩],
    [⟨.fetch, base + 289#64, 4⟩]]
attribute [local simp] BitVec.add_zero

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_compressed_header {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 276#64) (live : s.ms = none)
    (head : ∀ off < 478, ¬ContainsByte s.regs.rbp 4 (base + BitVec.ofNat 64 off))
    (checksum : ∀ off < 478, ¬ContainsByte (s.regs.rbp + 4#64) 4 (base + BitVec.ofNat 64 off)) :
    ∃ finish, LocalPath base s finish (compressed_header_trace base s.regs.rsp s.regs.rbp) ∧
      HeaderResult base .compressed s finish := by
  let a := moveWord s .rcx (payloadCount s .compressed + 4#64) 4
  let b := step headerShift a
  let d := storeWord b .d s.regs.rbp (Value.trunc .d (headerWord s .compressed)) 3
  let e := storeWord d .d (s.regs.rbp + 4#64) (Value.trunc .d s.regs.rdx) 3
  let f := binaryResult e .rbp (e.regs.rbp + 8#64) (Flags.add .q e.regs.rbp 8 e.flags) 4
  obtain ⟨bRegs, bMem, lb, bPC⟩ := header_shift a live
  have pcA : a.rip = base + 280#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have la : a.ms = none := live
  have pcB : b.rip = base + 283#64 := by
    rw [show b.rip = a.rip + 3#64 from bPC, pcA, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 286#64 := by
    change b.rip + 3#64 = _
    rw [pcB, BitVec.add_assoc]
    rfl
  have ld : d.ms = none := lb
  have pcE : e.rip = base + 289#64 := by
    change d.rip + 3#64 = _
    rw [pcD, BitVec.add_assoc]
    rfl
  have le : e.ms = none := ld
  have pcF : f.rip = base + 293#64 := by
    change e.rip + 4#64 = _
    rw [pcE, BitVec.add_assoc]
    rfl
  have lf : f.ms = none := le
  have regEq : b.regs = (s.regs.set .rcx (headerWord s .compressed)) := by

    rw [show b.regs = a.regs.set .rcx _ from bRegs]
    rfl
  have startMem : b.mem = s.mem := bMem
  have stepImage : ImageLoaded base b.mem := startMem.symm ▸ image
  have dImage : ImageLoaded base d.mem := ImageLoaded.after_store (size := .d) stepImage head
  have eImage : ImageLoaded base e.mem := ImageLoaded.after_store (size := .d) dImage checksum
  have opA : siteAt 276 = some ⟨276, [0x48,0x8d,0x48,0x04], ⟨.lea .q .rcx {base := some .rax, disp := 4#64}, 4⟩⟩ := by decide +kernel
  have pathA := LocalPath.atInstruction (before := s) (after := a) opA
    (image) pc live (by have h := lea_word s .rcx {base := some .rax, disp := 4#64} 4 live rfl; simpa [a, payloadCount, Ea.offset, Regs.get] using h) la
  have opB : siteAt 280 = some ⟨280, [0xc1,0xe1,0x08], headerShift⟩ := by decide +kernel
  have pathB := LocalPath.atInstruction (before := a) (after := b) opB
    (image) pcA la (rfl) lb
  have opD : siteAt 283 = some ⟨283, [0x89,0x4d,0x00], ⟨.mov .d (.mem {base := some .rbp}) (.reg .rcx), 3⟩⟩ := by decide +kernel
  have pathD := LocalPath.atInstruction (before := b) (after := d) opD
    (stepImage) pcB lb (by have h := store_d b .rbp .rcx 0 3 lb; rw [regEq] at h; simpa [d, Regs.get, Regs.set] using h) ld
  have opE : siteAt 286 = some ⟨286, [0x89,0x55,0x04], ⟨.mov .d (.mem {base := some .rbp, disp := 4#64}) (.reg .rdx), 3⟩⟩ := by decide +kernel
  have pathE := LocalPath.atInstruction (before := d) (after := e) opE
    (dImage) pcD ld (by have h := store_d d .rbp .rdx 4 3 ld; have eq : d.regs = b.regs := rfl; rw [eq, regEq] at h; simpa [e, Regs.get, Regs.set] using h) le
  have opF : siteAt 289 = some ⟨289, [0x48,0x83,0xc5,0x08], ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩⟩ := by decide +kernel
  have pathF := LocalPath.atInstruction (before := e) (after := f) opF
    (eImage) pcE le (add_immediate e .rbp 8 4 le) lf
  refine ⟨f, ?_, ⟨pcF, lf, eImage, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have dest : b.regs.rbp = s.regs.rbp := by
      have result := congrArg Regs.rbp regEq
      simpa only [Regs.set, loadWord] using result
    have dDest : d.regs.rbp = s.regs.rbp := dest
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset, Regs.get, headerShift, headerTag, dest, dDest,
      pc, pcA, pcB, pcD, pcE, compressed_header_trace] using pathA.append (pathB.append (pathD.append (pathE.append (pathF))))
  · change ((b.mem.writeSize .d _ _).writeSize .d _ _) = _
    rw [startMem]
    rfl
  · change b.regs.rsi = _; rw [regEq]; rfl
  · change b.regs.rbp + 8#64 = _
    rw [regEq]
    rfl
  · change b.regs.rax = _
    rw [regEq]
    rfl
  · intro r ha hb hc hs
    have kept := congrArg (fun rs : Regs => rs.get r) regEq
    cases r <;> first | contradiction | exact kept


def uncompressed_header_trace (base frame dest : Val) : List (List Access) :=
  [[⟨.fetch, base + 344#64, 5⟩, ⟨.read, frame + 8#64, 8⟩],
    [⟨.fetch, base + 349#64, 4⟩],
    [⟨.fetch, base + 353#64, 3⟩],
    [⟨.fetch, base + 356#64, 3⟩],
    [⟨.fetch, base + 359#64, 3⟩, ⟨.write, dest, 4⟩],
    [⟨.fetch, base + 362#64, 3⟩, ⟨.write, dest + 4#64, 4⟩],
    [⟨.fetch, base + 365#64, 4⟩],
    [⟨.fetch, base + 369#64, 4⟩]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem replay_uncompressed_header {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 344#64) (live : s.ms = none)
    (head : ∀ off < 478, ¬ContainsByte s.regs.rbp 4 (base + BitVec.ofNat 64 off))
    (checksum : ∀ off < 478, ¬ContainsByte (s.regs.rbp + 4#64) 4 (base + BitVec.ofNat 64 off)) :
    ∃ finish, LocalPath base s finish (uncompressed_header_trace base s.regs.rsp s.regs.rbp) ∧
      HeaderResult base .uncompressed s finish := by
  let l := loadWord s .rax .rsp 8 5
  let a := moveWord l .rcx (payloadCount s .uncompressed + 4#64) 4
  let b := step headerShift a
  let c := step headerTag b
  let d := storeWord c .d s.regs.rbp (Value.trunc .d (headerWord s .uncompressed)) 3
  let e := storeWord d .d (s.regs.rbp + 4#64) (Value.trunc .d s.regs.rdx) 3
  let f := binaryResult e .rbp (e.regs.rbp + 8#64) (Flags.add .q e.regs.rbp 8 e.flags) 4
  let g := moveWord f .rsi (s.regs.rbx + s.regs.r15) 4
  obtain ⟨bRegs, bMem, lb, bPC⟩ := header_shift a live
  obtain ⟨cRegs, cMem, lc, cPC⟩ := header_tag b lb
  have pcL : l.rip = base + 349#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ll : l.ms = none := live
  have pcA : a.rip = base + 353#64 := by
    change l.rip + 4#64 = _
    rw [pcL, BitVec.add_assoc]
    rfl
  have la : a.ms = none := ll
  have pcB : b.rip = base + 356#64 := by
    rw [show b.rip = a.rip + 3#64 from bPC, pcA, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + 359#64 := by
    rw [show c.rip = b.rip + 3#64 from cPC, pcB, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + 362#64 := by
    change c.rip + 3#64 = _
    rw [pcC, BitVec.add_assoc]
    rfl
  have ld : d.ms = none := lc
  have pcE : e.rip = base + 365#64 := by
    change d.rip + 3#64 = _
    rw [pcD, BitVec.add_assoc]
    rfl
  have le : e.ms = none := ld
  have pcF : f.rip = base + 369#64 := by
    change e.rip + 4#64 = _
    rw [pcE, BitVec.add_assoc]
    rfl
  have lf : f.ms = none := le
  have pcG : g.rip = base + 373#64 := by
    change f.rip + 4#64 = _
    rw [pcF, BitVec.add_assoc]
    rfl
  have lg : g.ms = none := lf
  have regEq : c.regs = (l.regs.set .rcx (headerWord s .uncompressed)) := by
    rw [show c.regs = b.regs.set .rcx _ from cRegs]
    rw [show b.regs = a.regs.set .rcx _ from bRegs]
    rfl
  have startMem : c.mem = s.mem := cMem.trans bMem
  have stepImage : ImageLoaded base c.mem := startMem.symm ▸ image
  have dImage : ImageLoaded base d.mem := ImageLoaded.after_store (size := .d) stepImage head
  have eImage : ImageLoaded base e.mem := ImageLoaded.after_store (size := .d) dImage checksum
  have opL : siteAt 344 = some ⟨344, [0x48,0x8b,0x44,0x24,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8#64}), 5⟩⟩ := by decide +kernel
  have pathL := LocalPath.atInstruction (before := s) (after := l) opL
    (image) pc live (load_eval s .rax .rsp 8 5 live) ll
  have opA : siteAt 349 = some ⟨349, [0x48,0x8d,0x48,0x04], ⟨.lea .q .rcx {base := some .rax, disp := 4#64}, 4⟩⟩ := by decide +kernel
  have pathA := LocalPath.atInstruction (before := l) (after := a) opA
    (image) pcL ll (by have h := lea_word l .rcx {base := some .rax, disp := 4#64} 4 ll rfl; simpa [a, l, loadWord, payloadCount, Ea.offset, Regs.get, Regs.set] using h) la
  have opB : siteAt 353 = some ⟨353, [0xc1,0xe1,0x08], headerShift⟩ := by decide +kernel
  have pathB := LocalPath.atInstruction (before := a) (after := b) opB
    (image) pcA la (rfl) lb
  have opC : siteAt 356 = some ⟨356, [0x83,0xc9,0x01], headerTag⟩ := by decide +kernel
  have pathC := LocalPath.atInstruction (before := b) (after := c) opC
    (bMem.symm ▸ image) pcB lb (rfl) lc
  have opD : siteAt 359 = some ⟨359, [0x89,0x4d,0x00], ⟨.mov .d (.mem {base := some .rbp}) (.reg .rcx), 3⟩⟩ := by decide +kernel
  have pathD := LocalPath.atInstruction (before := c) (after := d) opD
    (stepImage) pcC lc (by have h := store_d c .rbp .rcx 0 3 lc; rw [regEq] at h; simpa [d, l, loadWord, Regs.get, Regs.set] using h) ld
  have opE : siteAt 362 = some ⟨362, [0x89,0x55,0x04], ⟨.mov .d (.mem {base := some .rbp, disp := 4#64}) (.reg .rdx), 3⟩⟩ := by decide +kernel
  have pathE := LocalPath.atInstruction (before := d) (after := e) opE
    (dImage) pcD ld (by have h := store_d d .rbp .rdx 4 3 ld; have eq : d.regs = c.regs := rfl; rw [eq, regEq] at h; simpa [e, l, loadWord, Regs.get, Regs.set] using h) le
  have opF : siteAt 365 = some ⟨365, [0x48,0x83,0xc5,0x08], ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩⟩ := by decide +kernel
  have pathF := LocalPath.atInstruction (before := e) (after := f) opF
    (eImage) pcE le (add_immediate e .rbp 8 4 le) lf
  have opG : siteAt 369 = some ⟨369, [0x4a,0x8d,0x34,0x3b], ⟨.lea .q .rsi {base := some .rbx, index := some .r15}, 4⟩⟩ := by decide +kernel
  have pathG := LocalPath.atInstruction (before := f) (after := g) opG
    eImage pcF lf (by
      have h := lea_word f .rsi {base := some .rbx, index := some .r15} 4 lf rfl
      have coincides : f.regs.rbx + f.regs.r15 = s.regs.rbx + s.regs.r15 := by
        change c.regs.rbx + c.regs.r15 = _
        rw [regEq]
        rfl
      simpa [g, Ea.offset, Regs.get, Scale.toVal, coincides] using h) lg

  refine ⟨g, ?_, ⟨pcG, lg, eImage, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have dest : c.regs.rbp = s.regs.rbp := by
      have result := congrArg Regs.rbp regEq
      simpa only [Regs.set, l, loadWord] using result
    have dDest : d.regs.rbp = s.regs.rbp := dest
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset, Regs.get, headerShift, headerTag, dest, dDest,
      pc, pcL, pcA, pcB, pcC, pcD, pcE, pcF, uncompressed_header_trace] using pathL.append (pathA.append (pathB.append (pathC.append (pathD.append (pathE.append (pathF.append (pathG)))))))
  · change ((c.mem.writeSize .d _ _).writeSize .d _ _) = _
    rw [startMem]
    rfl
  · rfl
  · change c.regs.rbp + 8#64 = _
    rw [regEq]
    rfl
  · change c.regs.rax = _
    rw [regEq]
    rfl
  · intro r ha hb hc hs
    have kept := congrArg (fun rs : Regs => rs.get r) regEq
    cases r <;> first | contradiction | exact kept

end Snappy.FrameCompress.X86_64
