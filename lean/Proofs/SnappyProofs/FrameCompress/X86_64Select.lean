import SnappyProofs.FrameCompress.X86_64CopyGates
import SnappyProofs.FrameCompress.X86_64PreambleEntry
import SnappyProofs.CompressBlock.X86_64TagArithmetic

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (loadWord load_eval wordShift shiftRight_tag)
open Snappy.ReadLength.X86_64 (Access)

def payloadBase (s : Cpu) : Val := s.regs.r13 + 32776#64
def encodedCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsp + 24#64) - payloadBase s
def chunkCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsp + 8#64)
def compressionThreshold (s : Cpu) : Val := chunkCount s - (chunkCount s >>> 3)
def takeRaw (s : Cpu) : Prop := (compressionThreshold s).toNat ≤ (encodedCount s).toNat

instance (s : Cpu) : Decidable (takeRaw s) := by unfold takeRaw; infer_instance

def selectTrace (base frame : Val) : List (List Access) :=
  [[⟨.fetch, base + 237#64, 7⟩],
    [⟨.fetch, base + 244#64, 5⟩, ⟨.read, frame + 24#64, 8⟩],
    [⟨.fetch, base + 249#64, 3⟩],
    [⟨.fetch, base + 252#64, 5⟩, ⟨.read, frame + 8#64, 8⟩],
    [⟨.fetch, base + 257#64, 3⟩], [⟨.fetch, base + 260#64, 4⟩],
    [⟨.fetch, base + 264#64, 3⟩],
    [⟨.fetch, base + 267#64, 4⟩, ⟨.read, frame + 16#64, 4⟩],
    [⟨.fetch, base + 271#64, 3⟩], [⟨.fetch, base + 274#64, 2⟩]]

set_option linter.unusedSimpArgs false in
theorem load_d (s : Cpu) (dest src : GPR) (disp : Val) (width : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg dest) (.mem {base := some src, disp}), width⟩ s =
      moveWord s dest (Value.trunc .d (s.mem.readSize .d (s.regs.get src + disp))) width := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.readMem,
    moveWord, assign, Value.trunc, Value.writeView, BitVec.and_assoc]

structure Selected (base : Val) (before after : Cpu) : Prop where
  pc : after.rip = (if takeRaw before then base + 344#64 else base + 276#64)
  live : after.ms = none
  memory : after.mem = before.mem
  length : after.regs.rax = encodedCount before
  scratch : after.regs.rsi = payloadBase before
  checksum : after.regs.rdx = Value.trunc .d (before.mem.readSize .d (before.regs.rsp + 16#64))
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi →
    after.regs.get r = before.regs.get r

set_option maxRecDepth 140000 in
set_option maxHeartbeats 15000000 in
theorem replay_select {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 237#64) (live : s.ms = none)
    (target : canonical (base + 344#64) = true) :
    ∃ finish, LocalPath base s finish (selectTrace base s.regs.rsp) ∧ Selected base s finish := by
  generalize loadedPayload : payloadBase s = payloadStart
  let a := moveWord s .rsi payloadStart 7
  let b := loadWord a .rax .rsp 24 5
  let c := subRegister b .rax .rsi 3
  let d := loadWord c .rcx .rsp 8 5
  let e := moveWord d .rdx d.regs.rcx 3
  let f := step (wordShift .shr .rdx 3) e
  let g := subRegister f .rcx .rdx 3
  let h := moveWord g .rdx (Value.trunc .d (g.mem.readSize .d (g.regs.rsp + 16#64))) 4
  let i := cmpWord h h.regs.rax h.regs.rcx 3
  let j := i.setRip (if takeRaw s then base + 344#64 else base + 276#64)
  obtain ⟨fRegs, fMem, fLive, fPC⟩ := shiftRight_tag e .rdx 3 (by decide) live
  have pcA : a.rip = base + 244#64 := by
    change s.rip + 7#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have la : a.ms = none := live
  have pcB : b.rip = base + 249#64 := by
    change a.rip + 5#64 = _
    rw [pcA, BitVec.add_assoc]
    rfl
  have lb : b.ms = none := la
  have pcC : c.rip = base + 252#64 := by
    change b.rip + 3#64 = _
    rw [pcB, BitVec.add_assoc]
    rfl
  have lc : c.ms = none := lb
  have pcD : d.rip = base + 257#64 := by
    change c.rip + 5#64 = _
    rw [pcC, BitVec.add_assoc]
    rfl
  have ld : d.ms = none := lc
  have pcE : e.rip = base + 260#64 := by
    change d.rip + 3#64 = _
    rw [pcD, BitVec.add_assoc]
    rfl
  have le : e.ms = none := ld
  have pcF : f.rip = base + 264#64 := by rw [show f.rip = e.rip + 4#64 from fPC, pcE, BitVec.add_assoc]; rfl
  have lf : f.ms = none := fLive
  have pcG : g.rip = base + 267#64 := by
    change f.rip + 3#64 = _
    rw [pcF, BitVec.add_assoc]
    rfl
  have lg : g.ms = none := lf
  have pcH : h.rip = base + 271#64 := by
    change g.rip + 4#64 = _
    rw [pcG, BitVec.add_assoc]
    rfl
  have lh : h.ms = none := lg
  have pcI : i.rip = base + 274#64 := by
    change h.rip + 3#64 = _
    rw [pcH, BitVec.add_assoc]
    rfl
  have li : i.ms = none := lh
  have ep : e.regs.rdx = chunkCount s := by
    simp only [e, d, c, b, a, moveWord, assign, subRegister, binaryResult, loadWord, Regs.set, Regs.get]
    rfl
  have fp : f.regs.rdx = chunkCount s >>> 3 := by
    have eq := congrArg Regs.rdx fRegs
    simp only [Regs.set, Regs.get, ep] at eq
    exact eq
  have hCompressed : h.regs.rax = encodedCount s := by
    change f.regs.rax = _
    rw [show f.regs = e.regs.set .rdx (e.regs.rdx >>> 3) from fRegs]
    change s.mem.readSize .q (s.regs.rsp + 24#64) - payloadStart = encodedCount s
    unfold encodedCount
    rw [loadedPayload]
  have hRaw : h.regs.rcx = compressionThreshold s := by
    change f.regs.rcx - f.regs.rdx = _
    rw [fp, show f.regs = e.regs.set .rdx (e.regs.rdx >>> 3) from fRegs]
    rfl
  have chosen : Cc.ae.eval i.flags = decide (takeRaw s) := by
    change (!((Flags.sub .q h.regs.rax h.regs.rcx h.flags).cf)) = _
    rw [compare_borrow, hCompressed, hRaw]
    rw [Bool.eq_iff_iff]
    simp [takeRaw, Nat.not_lt]
  have go : i.rip + 2#64 + 68#64 = base + 344#64 := by rw [pcI]; bv_omega
  have stay : i.rip + 2#64 = base + 276#64 := by rw [pcI]; bv_omega
  have branch : step ⟨.jcc .ae 68#64, 2⟩ i = j := by
    rw [jump_if _ _ _ _ li (by change canonical (i.rip + 2#64 + 68#64) = true; rwa [go])]
    change i.setRip (if Cc.ae.eval i.flags then i.rip + 2#64 + 68#64 else i.rip + 2#64) = j
    rw [chosen, go, stay]
    simp [j]
  have readyRSP : f.regs.rsp = s.regs.rsp := by
    rw [show f.regs = e.regs.set .rdx (e.regs.rdx >>> 3) from fRegs]
    rfl
  have equalMem : f.mem = s.mem := fMem
  have fImage : ImageLoaded base f.mem := equalMem.symm ▸ image
  have siteA : siteAt 237 = some ⟨237, [0x49,0x8d,0xb5,0x08,0x80,0x00,0x00], ⟨.lea .q .rsi {base := some .r13, disp := 32776#64}, 7⟩⟩ := by decide +kernel
  have pathA := LocalPath.atInstruction (before := s) (after := a) siteA
    image pc live (by
      let address : Ea := {base := some .r13, disp := 32776#64}
      have decoded := lea_word s .rsi address 7 live rfl
      have value : address.offset s (s.rip + 7#64) = payloadBase s := by
        simp [address, Ea.offset, Regs.get, payloadBase]
      exact decoded.trans (congrArg (fun value => moveWord s .rsi value 7) (value.trans loadedPayload))) la
  have siteB : siteAt 244 = some ⟨244, [0x48,0x8b,0x44,0x24,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24#64}), 5⟩⟩ := by decide +kernel
  have pathB := LocalPath.atInstruction (before := a) (after := b) siteB
    image pcA la (load_eval a .rax .rsp 24 5 la) lb
  have siteC : siteAt 249 = some ⟨249, [0x48,0x29,0xf0], ⟨.bin .sub .q (.reg .rax) (.reg .rsi), 3⟩⟩ := by decide +kernel
  have pathC := LocalPath.atInstruction (before := b) (after := c) siteC
    image pcB lb (subtract_register b .rax .rsi 3 lb) lc
  have siteD : siteAt 252 = some ⟨252, [0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8#64}), 5⟩⟩ := by decide +kernel
  have pathD := LocalPath.atInstruction (before := c) (after := d) siteD
    image pcC lc (load_eval c .rcx .rsp 8 5 lc) ld
  have siteE : siteAt 257 = some ⟨257, [0x48,0x89,0xca], ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩⟩ := by decide +kernel
  have pathE := LocalPath.atInstruction (before := d) (after := e) siteE
    image pcD ld (move_register d .rdx .rcx 3 ld) le
  have siteF : siteAt 260 = some ⟨260, [0x48,0xc1,0xea,0x03], wordShift .shr .rdx 3⟩ := by decide +kernel
  have pathF := LocalPath.atInstruction (before := e) (after := f) siteF
    image pcE le (rfl) lf
  have siteG : siteAt 264 = some ⟨264, [0x48,0x29,0xd1], ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩⟩ := by decide +kernel
  have pathG := LocalPath.atInstruction (before := f) (after := g) siteG
    fImage pcF lf (subtract_register f .rcx .rdx 3 lf) lg
  have siteH : siteAt 267 = some ⟨267, [0x8b,0x54,0x24,0x10], ⟨.mov .d (.reg .rdx) (.mem {base := some .rsp, disp := 16#64}), 4⟩⟩ := by decide +kernel
  have pathH := LocalPath.atInstruction (before := g) (after := h) siteH
    fImage pcG lg (load_d g .rdx .rsp 16 4 lg) lh
  have siteI : siteAt 271 = some ⟨271, [0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩⟩ := by decide +kernel
  have pathI := LocalPath.atInstruction (before := h) (after := i) siteI
    fImage pcH lh (compare_regs h .rax .rcx 3 lh) li
  have siteJ : siteAt 274 = some ⟨274, [0x73,0x44], ⟨.jcc .ae 68#64, 2⟩⟩ := by decide +kernel
  have pathJ := LocalPath.atInstruction (before := i) (after := j) siteJ
    fImage pcI li (branch) li
  refine ⟨j, ?_, ⟨rfl, li, equalMem, hCompressed, ?_, ?_, ?_⟩⟩
  · have aSP : a.regs.rsp = s.regs.rsp := rfl
    have cSP : c.regs.rsp = s.regs.rsp := rfl
    have gSP : g.regs.rsp = s.regs.rsp := readyRSP
    simpa [selectTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset, Regs.get,
      pc, pcA, pcB, pcC, pcD, pcE, pcF, pcG, pcH, pcI, wordShift, aSP, cSP, gSP] using pathA.append (pathB.append (pathC.append (pathD.append (pathE.append (pathF.append (pathG.append (pathH.append (pathI.append (pathJ)))))))))
  · change f.regs.rsi = _
    rw [show f.regs = e.regs.set .rdx (e.regs.rdx >>> 3) from fRegs]
    change payloadStart = payloadBase s
    exact loadedPayload.symm
  · change Value.trunc .d (f.mem.readSize .d (f.regs.rsp + 16#64)) = _
    rw [equalMem, readyRSP]
  · intro r wa wc wd ws
    change h.regs.get r = s.regs.get r
    rw [show h.regs = ((f.regs.set .rcx _).set .rdx _) from rfl,
      show f.regs = e.regs.set .rdx (e.regs.rdx >>> 3) from fRegs]
    cases r <;> first | contradiction | rfl

end Snappy.FrameCompress.X86_64
