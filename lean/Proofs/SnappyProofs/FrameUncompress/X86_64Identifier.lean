import SnappyProofs.FrameUncompress.X86_64Dispatch
import SnappyProofs.CompressBlock.X86_64ProbeWords

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64 (trunc_nat trunc_small compare_zero)

def compareAt (size : Size) (reg : GPR) (disp constant : Val) (length : Nat) : Instr :=
  ⟨.bin .cmp size (.mem (direct reg disp)) (.imm constant), length⟩

def comparedAt (s : Cpu) (size : Size) (reg : GPR) (disp constant : Val) (length : Nat) : Cpu :=
  (s.setFlags (Flags.sub size (s.mem.readSize size (s.regs.get reg + disp)) (Value.trunc size constant) s.flags)).setRip
    (s.rip + BitVec.ofNat 64 length)

set_option linter.unusedSimpArgs false in
theorem compareAtStep (s : Cpu) (size : Size) (reg : GPR) (disp constant : Val) (length : Nat) (live : s.ms = none) :
    step (compareAt size reg disp constant length) s = comparedAt s size reg disp constant length := by
  have unlocked : (direct reg disp).lock = false := rfl
  simp [compareAt, comparedAt, step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, directAddress]

theorem sizedCompareZero (size : Size) (left right : Val) (flags : Flags)
    (aFit : left.toNat < 2 ^ size.bits) (bFit : right.toNat < 2 ^ size.bits) :
    (Flags.sub size left right flags).zf = decide (left = right) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro zero
    have mod := congrArg BitVec.toNat zero
    simp only [trunc_nat, Nat.mod_mod, BitVec.toNat_sub] at mod
    have divides : 2 ^ size.bits ∣ 2 ^ 64 := by cases size <;> decide +kernel
    rw [Nat.mod_mod_of_dvd _ divides] at mod
    change (2 ^ 64 - right.toNat + left.toNat) % 2 ^ size.bits = 0 at mod
    apply BitVec.eq_of_toNat_eq
    cases size <;> simp only [Size.bits] at * <;> omega
  · rintro rfl
    rw [BitVec.sub_self]
    cases size <;> decide +kernel

theorem memoryComparison {s : Cpu} {size : Size} {reg : GPR} {disp constant : Val} {length : Nat}
    (constantSmall : constant.toNat < 2 ^ size.bits) :
    Cc.ne.eval (comparedAt s size reg disp constant length).flags =
      decide (s.mem.readSize size (s.regs.get reg + disp) ≠ constant) := by
  have fit : (s.mem.readSize size (s.regs.get reg + disp)).toNat < 2 ^ size.bits := by
    have range := Snappy.CompressBlock.X86_64.readN_fits s.mem (s.regs.get reg + disp) size.bytes
    cases size <;> exact range
  change Bool.not (Flags.sub size (s.mem.readSize size (s.regs.get reg + disp))
    (Value.trunc size constant) s.flags).zf = _
  rw [trunc_small size constant constantSmall, sizedCompareZero size _ _ _ fit constantSmall]
  simp

private def signatureWord : Instr := compareAt .d .rsi 0 0x50614e73 6
private def signatureTail : Instr := compareAt .w .rsi 4 0x5970 6

set_option maxRecDepth 25000 in
private theorem identifierRows :
    CheckedRow 438 ⟨.bin .cmp .q (.reg .rax) (.imm 6), 4⟩ ∧
    CheckedRow 442 ⟨.jcc .ne 68, 2⟩ ∧ CheckedRow 444 signatureWord ∧
    CheckedRow 450 ⟨.jcc .ne 60, 2⟩ ∧ CheckedRow 452 signatureTail ∧ CheckedRow 458 ⟨.jcc .ne 52, 2⟩ := by
  decide +kernel

def identifierEvents (p : Placement) (s : Cpu) : List (List Access) :=
  [fetchEvent p.code 438 4, fetchEvent p.code 442 2] ++
    if s.regs.rax = 6#64 then
      [fetchEvent p.code 444 6 ++ [⟨.read, s.regs.rsi, 4⟩], fetchEvent p.code 450 2] ++
      if s.mem.readSize .d s.regs.rsi = 0x50614e73#64 then
        [fetchEvent p.code 452 6 ++ [⟨.read, s.regs.rsi + 4#64, 2⟩], fetchEvent p.code 458 2] else []
    else []

def validIdentifier (s : Cpu) : Prop :=
  s.regs.rax = 6#64 ∧ s.mem.readSize .d s.regs.rsi = 0x50614e73#64 ∧ s.mem.readSize .w (s.regs.rsi + 4#64) = 0x5970#64

instance (s : Cpu) : Decidable (validIdentifier s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem wordObservation (s : Cpu) : instructionAccesses signatureWord signatureWord.len s =
    [⟨.fetch, s.rip, 6⟩, ⟨.read, s.regs.rsi, 4⟩] := by
  simp only [signatureWord, compareAt, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
  change ([⟨.fetch, s.rip, 6⟩, ⟨.read, s.regs.rsi + 0#64, 4⟩] : List Access) = _
  rw [BitVec.add_zero]

private theorem tailObservation (s : Cpu) : instructionAccesses signatureTail signatureTail.len s =
    [⟨.fetch, s.rip, 6⟩, ⟨.read, s.regs.rsi + 4#64, 2⟩] := by
  simp only [signatureTail, compareAt, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
  rfl

set_option maxRecDepth 25000 in
set_option maxHeartbeats 9000000 in
theorem replayIdentifier {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 438#64) (live : s.ms = none) (memory : CellFrame start s.mem) :
    ∃ final, Path start.place.code (identifierEvents start.place s) s final ∧ final.mem = s.mem ∧
      final.regs = s.regs ∧ final.ms = none ∧
      final.rip = start.place.code + (if validIdentifier s then 460#64 else 512#64) := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := identifierRows
  let a := compareWords s 4 s.regs.rax 6#64
  let b := a.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 512 else 442 + 2))
  have aPC : a.rip = start.place.code + 442#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry r0 memory pc live live (compareImmediate s live .rax 6 4) rfl
  have p1 := conditionalRow entry r1 aPC live memory
    (show BitVec.ofNat 64 (442 + 2) + 68 = 512#64 by decide +kernel) (by decide : 512 < 567)
  change Path start.place.code [fetchEvent start.place.code 442 2] a b at p1
  have wrongLength : Cc.ne.eval a.flags = decide (s.regs.rax ≠ 6#64) := by
    change Bool.not (Flags.sub .q s.regs.rax 6#64 s.flags).zf = _
    rw [compare_zero]
    simp
  by_cases lengthOK : s.regs.rax = 6#64
  · have bPC : b.rip = start.place.code + 444#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 512 else 442 + 2) = _
      rw [wrongLength]
      simp [lengthOK]
    let c := comparedAt b .d .rsi 0 0x50614e73 6
    let d := c.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval c.flags then 512 else 450 + 2))
    have cPC : c.rip = start.place.code + 450#64 := by
      change b.rip + 6#64 = _
      rw [bPC, BitVec.add_assoc] <;> rfl
    have p2 := singleRow (before := b) (after := c) entry r2 memory bPC live live
      (compareAtStep b .d .rsi 0 0x50614e73 6 live)
    have p3 := conditionalRow entry r3 cPC live memory
      (show BitVec.ofNat 64 (450 + 2) + 60 = 512#64 by decide +kernel) (by decide : 512 < 567)
    change Path start.place.code [fetchEvent start.place.code 450 2] c d at p3
    have bSource : b.regs.rsi = s.regs.rsi := rfl
    rw [wordObservation, bPC, bSource] at p2
    have firstWord : Cc.ne.eval c.flags = decide (s.mem.readSize .d s.regs.rsi ≠ 0x50614e73#64) := by
      have compared := memoryComparison (s := b) (size := .d) (reg := .rsi) (disp := 0) (constant := 0x50614e73)
        (length := 6) (by decide)
      change Cc.ne.eval c.flags = decide (s.mem.readSize .d (s.regs.rsi + 0#64) ≠ 0x50614e73#64) at compared
      rwa [BitVec.add_zero] at compared
    have front := p0.append (p1.append (p2.append p3))
    by_cases wordOK : s.mem.readSize .d s.regs.rsi = 0x50614e73#64
    · have dPC : d.rip = start.place.code + 452#64 := by
        change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval c.flags then 512 else 450 + 2) = _
        rw [firstWord]
        simp [wordOK]
      let e := comparedAt d .w .rsi 4 0x5970 6
      let final := e.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval e.flags then 512 else 458 + 2))
      have ePC : e.rip = start.place.code + 458#64 := by
        change d.rip + 6#64 = _
        rw [dPC, BitVec.add_assoc] <;> rfl
      have p4 := singleRow (before := d) (after := e) entry r4 memory dPC live live
        (compareAtStep d .w .rsi 4 0x5970 6 live)
      have p5 := conditionalRow entry r5 ePC live memory
        (show BitVec.ofNat 64 (458 + 2) + 52 = 512#64 by decide +kernel) (by decide : 512 < 567)
      change Path start.place.code [fetchEvent start.place.code 458 2] e final at p5
      have dSource : d.regs.rsi = s.regs.rsi := rfl
      rw [tailObservation, dPC, dSource] at p4
      have lastWord : Cc.ne.eval e.flags = decide (s.mem.readSize .w (s.regs.rsi + 4#64) ≠ 0x5970#64) :=
        memoryComparison (s := d) (size := .w) (reg := .rsi) (disp := 4) (constant := 0x5970) (length := 6) (by decide)
      refine ⟨final, ?_, rfl, rfl, live, ?_⟩
      · simpa [identifierEvents, lengthOK, wordOK, fetchEvent] using front.append (p4.append p5)
      · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval e.flags then 512 else 458 + 2) = _
        rw [lastWord]
        by_cases tailOK : s.mem.readSize .w (s.regs.rsi + 4#64) = 0x5970#64 <;>
          simp [validIdentifier, lengthOK, wordOK, tailOK]
    · refine ⟨d, ?_, rfl, rfl, live, ?_⟩
      · simpa [identifierEvents, lengthOK, wordOK, fetchEvent] using front
      · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval c.flags then 512 else 450 + 2) = _
        rw [firstWord]
        simp [validIdentifier, wordOK]
  · refine ⟨b, ?_, rfl, rfl, live, ?_⟩
    · simpa [identifierEvents, lengthOK] using p0.append p1
    · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval a.flags then 512 else 442 + 2) = _
      rw [wrongLength]
      simp [validIdentifier, lengthOK]

end Snappy.FrameUncompress.X86_64
