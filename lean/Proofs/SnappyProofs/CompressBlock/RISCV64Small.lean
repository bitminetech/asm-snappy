import SnappyProofs.CompressBlock.RISCV64Payload
import SnappyProofs.CompressBlock.RISCV64HeaderShort
import SnappyProofs.CompressBlock.RISCV64Publish
import SnappyProofs.CompressBlock.EthLib

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private def emptyTest : Site := ⟨918, .base 0x06090563, .BTYPE (106, .Regidx 0, .Regidx 18, .BEQ)⟩
private def zeroStart : Site := ⟨922, .compressed 0x4c01, .C_LI (0, .Regidx 24)⟩
private def endOffset : Site := ⟨924, .compressed 0x8cca, .C_MV (.Regidx 25, .Regidx 18)⟩

structure SmallState (start : Call) (c : Cursor start) : Prop where
  pc : c.cpu.pc = start.code + 918#64
  source : c.cpu.reg 9 = start.source
  length : c.cpu.reg 18 = BitVec.ofNat 64 start.input.length
  output : c.cpu.reg 21 = start.target

def smallBodyKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 21 ∧ r ≠ 24 ∧ r ≠ 25

def smallEncoding (input : List UInt8) : ByteArray :=
  if input.isEmpty then ByteArray.empty else (UInt8.ofBitVec (shortTag input.length) :: input).toByteArray

theorem smallEncoding_size (input : List UInt8) :
    (smallEncoding input).size = if input.isEmpty then 0 else input.length + 1 := by
  cases input <;> simp [smallEncoding, ByteArray.size, Nat.add_comm]

private theorem short_literal (input : List UInt8) (positive : 0 < input.length) (short : input.length < 17) :
    (smallEncoding input).toList = literal input := by
  have nonempty : input.isEmpty = false := by cases input <;> simp_all
  unfold smallEncoding literal literalHeader
  simp only [nonempty, Bool.false_eq_true, ite_false, ite_eq_left (by omega : input.length - 1 < 60)]
  rw [EthLib.Base.toList_eq_data_toList]
  simp only [List.data_toByteArray, List.toList_toArray, List.singleton_append]
  change UInt8.ofBitVec (BitVec.ofNat 8 (4 * (input.length - 1))) :: input =
    UInt8.ofNat ((input.length - 1) * 4) :: input
  rw [Nat.mul_comm 4]
  rfl

theorem smallEncoding_correct (input : List UInt8) (short : input.length < 17) :
    SnappyReference.blockElementsEncoding input.toByteArray (smallEncoding input) := by
  cases input with
  | nil =>
    apply encoding_of_reads
    · simpa [smallEncoding, ByteArray.size, EthLib.Base.toList_eq_data_toList] using (Reads.nil 0 [])
    · decide +kernel
  | cons head tail =>
    have positive : 0 < (head :: tail).length := by simp
    apply encoding_of_reads
    · rw [short_literal (head :: tail) positive short, EthLib.Base.toList_eq_data_toList]
      simp only [List.data_toByteArray, List.toList_toArray]
      have bytes : (head :: tail).toByteArray.size = (head :: tail).length := by simp [ByteArray.size]
      rw [bytes]
      exact reads_literal (by simp) (by omega) (by simp)
    · rw [smallEncoding_size]
      simp [SnappyReference.blockBound, ByteArray.size]
      omega

def smallTrace (start : Call) : List Event :=
  Snappy.ReadLength.RISCV64.site start.code 918 4 ::
    if start.input.length = 0 then [] else
      Snappy.ReadLength.RISCV64.site start.code 922 2 ::
        Snappy.ReadLength.RISCV64.site start.code 924 2 ::
          (shortHeaderTrace start.code .small start.target ++ copyRangeEvents start .small start.input.length 0 1)

structure SmallEmitted (start : Call) (before after : Cursor start) (trace : List Event) : Prop where
  run : Path image start.code trace before.machine after.machine
  budget : trace.length ≤ 14 + 7 * start.input.length
  pc : after.cpu.pc = start.code + 1024#64
  output : after.cpu.reg 21 = start.target + BitVec.ofNat 64 (smallEncoding start.input).size
  keeps : ∀ r, smallBodyKeeps r → after.cpu.reg r = before.cpu.reg r
  contents : ∀ i b, (smallEncoding start.input).toList[i]? = some b →
    after.memory.read8 (start.target + BitVec.ofNat 64 i) = b.toBitVec
  outside : ∀ address, (∀ i < (smallEncoding start.input).size, address ≠ start.target + BitVec.ofNat 64 i) →
    after.memory.cells address = before.memory.cells address
  exactTrace : trace = smallTrace start
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace

theorem smallEmit {start : Call} (entry : Entry image start) (a : Cursor start) (ready : SmallState start a)
    (short : start.input.length < 17) :
    ∃ after : Cursor start, ∃ trace, SmallEmitted start a after trace := by
  have target : a.cpu.pc + (106 : BitVec 13).signExtend 64 = start.code + 1024#64 := by
    rw [ready.pc]
    change start.code + 918#64 + 106#64 = _
    bv_omega
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have branchAligned : Sail.BitVec.access (a.cpu.pc + (106 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply pcEven_offset even
    decide
  obtain ⟨b, p0, bCPU, bMem⟩ := a.branch entry (site := emptyTest) rfl ready.pc 18 0 106 .BEQ ⟨rfl, rfl⟩ branchAligned
  have bRegs (r : Reg) : b.cpu.reg r = a.cpu.reg r := by rw [bCPU]; rfl
  have e0 : observed a.cpu emptyTest = Snappy.ReadLength.RISCV64.site start.code 918 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ready.pc]
    rfl
  have entryStep : Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 918 4)
      a.machine b.machine := e0 ▸ p0
  by_cases zero : start.input.length = 0
  · have nil : start.input = [] := List.length_eq_zero_iff.mp zero
    have branch : branchTaken .BEQ (a.cpu.reg 18) (a.cpu.reg 0) = true := by
      rw [ready.length, zero, reg_zero]
      decide
    have pc : b.cpu.pc = start.code + 1024#64 := by
      rw [bCPU, branch]
      exact target
    refine ⟨b, _, ⟨.next entryStep (.done _), by simp; omega, pc, ?_, fun r _ => bRegs r, ?_, fun address _ => ?_,
      by simp [smallTrace, zero], fun past => ownsInstructions start.code [(918, 4)] _ past⟩⟩
    · simpa [nil, smallEncoding] using (bRegs 21).trans ready.output
    · intro i x read
      simp [nil, smallEncoding] at read
    · rw [bMem]
  · have nonempty : start.input.isEmpty = false := by
      cases source : start.input with
      | nil => exact (zero (source ▸ rfl)).elim
      | cons _ _ => rfl
    have nonzero : a.cpu.reg 18 ≠ 0#64 := by
      intro eq
      have projection := congrArg BitVec.toNat (ready.length.symm.trans eq)
      have bounded : start.input.length < 2 ^ 64 := by omega
      exact zero (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] using projection)
    have branch : branchTaken .BEQ (a.cpu.reg 18) (a.cpu.reg 0) = false := by
      rw [reg_zero]
      simpa [branchTaken] using nonzero
    have bPC : b.cpu.pc = start.code + 922#64 := by
      rw [bCPU, branch]
      change a.cpu.pc + 4#64 = _
      rw [ready.pc]
      bv_omega
    obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := zeroStart) rfl bPC (retire_C_LI _ _ b.registers 24 0)
    have cPC : c.cpu.pc = start.code + 924#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
    obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry (site := endOffset) rfl cPC (retireMove _ _ c.registers 25 18)
    have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 LiteralLoop.small.header := by
      simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]
      rfl
    have dLow : d.cpu.reg 24 = 0#64 := by simp [dCPU, cCPU, reg_put]
    have dHigh : d.cpu.reg 25 = BitVec.ofNat 64 start.input.length := by
      simpa [dCPU, cCPU, bRegs, reg_put] using ready.length
    have dSource : d.cpu.reg 9 = start.source := by simpa [dCPU, cCPU, bRegs, reg_put] using ready.source
    have dOutput : d.cpu.reg 21 = start.target := by simpa [dCPU, cCPU, bRegs, reg_put] using ready.output
    have writable : Writable start (d.cpu.reg 21) 1 := by
      rw [dOutput]
      apply Or.inr
      apply Or.inr
      apply Or.inl
      have granted := containsOffset (offset := 0) (width := 1) (entry.regions start.targetRegion (by simp))
        (by change 1 ≤ 3 + start.input.length + start.input.length / 6; omega) (by decide)
      change start.targetRegion.contains start.targetRegion.base 1
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using granted
    obtain ⟨tagged, first, tag⟩ := emitShortHeader entry d .small start.input.length (by omega) (by omega) dPC
      (by rw [dHigh, dLow, BitVec.sub_zero]) writable
    have taggedSource : tagged.cpu.reg 6 = start.source + BitVec.ofNat 64 0 := by
      rw [tag.source, dSource, dLow]
    have taggedDest : tagged.cpu.reg 21 = start.target + BitVec.ofNat 64 1 := by rw [tag.dest, dOutput]
    have room : 1 + start.input.length ≤ start.targetRegion.size := by
      change 1 + start.input.length ≤ 3 + start.input.length + start.input.length / 6
      omega
    obtain ⟨after, rest, data⟩ := copyRange entry .small start.input.length 0 1 tagged tag.pc tag.remaining
      taggedSource taggedDest (by omega) room
    have encoderLength : (smallEncoding start.input).size = start.input.length + 1 := by
      simp only [smallEncoding_size, nonempty, Bool.false_eq_true, ite_false]
    have writesTag : tagged.memory = a.memory.write8 start.target (shortTag start.input.length) := by
      rw [tag.memory, dOutput, dMem, cMem, bMem]
    have header := tag.retired
    rw [tag.exactTrace, dOutput] at header
    have payload := data.retired
    rw [data.exactTrace] at payload
    have e1 : observed b.cpu zeroStart = Snappy.ReadLength.RISCV64.site start.code 922 2 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [bPC]; rfl
    have e2 : observed c.cpu endOffset = Snappy.ReadLength.RISCV64.site start.code 924 2 := by
      unfold observed Snappy.ReadLength.RISCV64.site
      rw [cPC]; rfl
    have path := Path.append header payload
    refine ⟨after, _, ⟨.next entryStep (.next (e1 ▸ p1) (.next (e2 ▸ p2) path)), ?_,
      data.pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have bodyCost := data.budget
      rw [data.exactTrace] at bodyCost
      simp only [List.length_cons, List.length_append, bodyCost, show (shortHeaderTrace start.code .small start.target).length = 10 from rfl]
      omega
    · rw [data.outputEnd, encoderLength, Nat.add_comm 1]
    · intro r kept
      obtain ⟨p5, p6, p7, p21, p24, p25⟩ := kept
      rw [data.preserved r ⟨p5, p6, p7, p21⟩, tag.keeps r p5 p6 p21]
      by_cases zeroReg : r = (0 : Reg)
      · subst r; rw [reg_zero, reg_zero]
      · simp only [dCPU, cCPU, reg_advance, reg_put, ite_eq_right zeroReg, ite_eq_right p24, ite_eq_right p25, bRegs]
    · intro i byte got
      have encoded : (smallEncoding start.input).toList = UInt8.ofBitVec (shortTag start.input.length) :: start.input := by
        unfold smallEncoding
        simp only [nonempty, Bool.false_eq_true, ite_false, EthLib.Base.toList_eq_data_toList]
        simp
      rw [encoded] at got
      cases i with
      | zero =>
        have same : byte = UInt8.ofBitVec (shortTag start.input.length) := (Option.some.inj got).symm
        subst byte
        have tagNotPayload (k : Nat) (inside : k < start.input.length) :
            start.target ≠ start.target + BitVec.ofNat 64 (1 + k) := by
          intro conflict
          have equal := congrArg BitVec.toNat conflict
          have limit : 1 + k < 2 ^ 64 := by omega
          have residue : start.target.toNat = (start.target.toNat + (1 + k) % 2 ^ 64) % 2 ^ 64 := by
            simpa only [BitVec.toNat_add, BitVec.toNat_ofNat] using equal
          rw [Nat.mod_eq_of_lt limit] at residue
          omega
        rw [show BitVec.ofNat 64 0 = 0#64 by decide, BitVec.add_zero]
        unfold Arm64.Memory.read8
        rw [data.outside start.target tagNotPayload]
        change tagged.memory.read8 start.target = _
        rw [writesTag]
        simp [Arm64.Memory.read8, Arm64.Memory.write8]
      | succ i =>
        have payload : start.input[i]? = some byte := got
        have inside := (List.getElem?_eq_some_iff.mp payload).1
        have copied := data.payload i inside
        rw [Nat.zero_add] at copied
        have known := copied.trans (entry.bytes i byte payload)
        simpa only [Nat.succ_eq_add_one, Nat.add_comm, Nat.zero_add] using known
    · intro address untouched
      have headApart : address ≠ start.target := by simpa using untouched 0 (by rw [encoderLength]; omega)
      have tailApart (i : Nat) (inside : i < start.input.length) :
          address ≠ start.target + BitVec.ofNat 64 (1 + i) :=
        untouched (1 + i) (by rw [encoderLength]; omega)
      rw [data.outside address tailApart, writesTag]
      simp [Arm64.Memory.write8, headApart]

    · simp [smallTrace, zero]
    · intro past
      exact (ownsInstructions start.code [(918, 4), (922, 2), (924, 2)] _ past).append
        ((ownsShortHeader start .small start.target _).append (ownsCopyRange entry .small start.input.length 0 1 (by omega) _))

end Snappy.CompressBlock.RISCV64
