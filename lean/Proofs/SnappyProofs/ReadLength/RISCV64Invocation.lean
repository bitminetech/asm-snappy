import SnappyProofs.ReadLength.RISCV64Prologue
import SnappyProofs.ReadLength.RISCV64Publish
import SnappyProofs.ReadLength.RISCV64Loop
import SnappyProofs.ReadLength.RISCV64Alignment

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

/-- Ordinary RAM protection established by the isolated platform profile
for the two descriptor words, bounded input bytes, and two output words. -/
structure AccessGrants (s : CallState) : Prop where
  start : ReadGrant s.memory (seeded s.machine s.view 2) (s.view.reg 10#5) 8
  count :
    let ptr := s.memory.read64 (s.view.reg 10#5)
    let t := afterWrite s.machine s.view 2 12 ptr
    let v := afterWriteView s.view 2 12 ptr
    ReadGrant s.memory (seeded t v 2) (s.view.reg 10#5 + 8#64) 8
  bytes : byteGrants s.machine s.memory s.call.input.base s.call.bytes.length
  output (m : RegisterMachine) : SystemRegistersAgree s.machine m →
    WriteGrant s.memory m s.call.output.base 8
  outputCount (m : RegisterMachine) (value : Addr) : SystemRegistersAgree s.machine m →
    WriteGrant (s.memory.write64 s.call.output.base value) m (s.call.output.base + 8#64) 8

def referenceMemory (s : CallState) (value used : Nat) : Memory :=
  (s.memory.write64 s.call.output.base (BitVec.ofNat 64 value)).write64
    (s.call.output.base + 8#64) (BitVec.ofNat 64 used)

def decodedReference (s : CallState) (finish : RegisterMachine) (v : CPU) : Prop :=
  match SnappyReference.readLength s.call.bytes with
  | none => v.reg 10#5 = 2#64 ∧ finish.mem = s.machine.mem
  | some (value, used) => v.reg 10#5 = 0#64 ∧ RAMAgrees (referenceMemory s value used) finish

private theorem agreeMisa {m t : RegisterMachine} (env : SystemRegistersAgree m t)
    (h : m.regs.get? .misa = some 0x800000000014112d) : t.regs.get? .misa = some 0x800000000014112d :=
  (env .misa (by unfold IsSystemRegister; decide +kernel)).trans h

private theorem agreePrivilege {m t : RegisterMachine} (env : SystemRegistersAgree m t)
    (h : m.regs.get? .cur_privilege = some .Machine) : t.regs.get? .cur_privilege = some .Machine :=
  (env .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans h

private theorem agreeSecurity {m t : RegisterMachine} (env : SystemRegistersAgree m t)
    (h : m.regs.get? .mseccfg = some 0) : t.regs.get? .mseccfg = some 0 :=
  (env .mseccfg (by unfold IsSystemRegister; decide +kernel)).trans h

set_option maxHeartbeats 6000000 in
/-- Decoded Sail execution from entry to return implements the EthLib
length preamble for arbitrary input bytes under the mapped RAM grants. -/
theorem decodedInvocation (s : CallState) (entry : Entry s) (grants : AccessGrants s) :
    ∃ finish v slots, DecodedPath slots s.machine finish ∧ RegistersAgree finish v ∧
      SystemRegistersAgree s.machine finish ∧ v.pc = s.view.reg 1#5 ∧ decodedReference s finish v := by
  obtain ⟨a, av, prologue, ar, am, amapped, ae, ap, a12, a13, a14, a15, a16, a11, a1⟩ :=
    prologueRun s.machine s.view s.memory entry.registers entry.ram grants.start grants.count
  rw [entry.descriptor, entry.input] at a12
  have knownCount : (av.reg 13#5).toNat = s.call.bytes.length := by
    rw [a13, entry.descriptor]
    exact entry.count
  have input : loopInput av s.memory 0 s.call.bytes := by
    refine ⟨by rw [a16]; rfl, by rw [knownCount, Nat.zero_add], ?_⟩
    intro i b found
    rw [a12, Nat.zero_add]
    exact (entry.inputGrant i b found).2
  have asa : byteGrants a s.memory (av.reg 12#5) (av.reg 13#5).toNat := by
    intro t mem env i inside
    rw [a12]
    exact grants.bytes t (mem.trans am) (ae.trans env) i (by simpa only [knownCount] using inside)
  have aligned (delta : Addr) (even : delta.toNat % 2 = 0) : pcEven (s.call.codeBase + delta) :=
    pcEven_offset entry.codeAlign even
  have start : av.pc = s.call.codeBase + 10#64 := by rwa [entry.pc] at ap
  obtain ⟨b, bv, bodySlots, loop, br, bm, be, preserved, result⟩ :=
    loopRun 5 a av s.memory s.call.codeBase 0 s.call.bytes ar amapped start (agreeMisa ae entry.isa)
      (aligned 70#64 (by decide)) (aligned 36#64 (by decide)) (aligned 60#64 (by decide))
      (aligned 10#64 (by decide)) (by decide) (by decide) input
      (by rw [a15]; rfl) (by rw [a14]; decide) asa
  have head := prologue.append loop
  have env := ae.trans be
  have returnAddress : bv.reg 1#5 = s.view.reg 1#5 := preserved.2.2.2.trans a1
  have alignedReturn : (bv.reg 1#5).toNat % 2 = 0 := returnAddress.symm ▸ entry.returnAlign
  have output : bv.reg 11#5 = s.call.output.base := (preserved.2.2.1.trans a11).trans entry.output
  have raw : b.mem = s.machine.mem := bm.trans am
  have beforeWrite : RAMAgrees s.memory b := by
    intro a h
    rw [raw]
    exact entry.ram a h
  unfold loopResult at result
  rw [a14] at result
  change (match Snappy.ReadLength.scan 5 0 s.call.bytes with
    | none => bv.pc = s.call.codeBase + 70#64
    | some (n, suffix) => bv.pc = s.call.codeBase + 60#64 ∧
      (bv.reg 14#5).toNat = n ∧ (bv.reg 16#5).toNat = 0 + (s.call.bytes.length - suffix.length)) at result
  unfold decodedReference
  rw [← Snappy.ReadLength.scan_result]
  cases ref : Snappy.ReadLength.scan 5 0 s.call.bytes with
  | none =>
    obtain ⟨z, v, tail, zr, zm, ze, returned, code⟩ :=
      statusRun b bv br 2 (agreeMisa env entry.isa)
        (agreePrivilege env entry.machineProfile.privilege) (agreeSecurity env entry.mseccfg)
    rw [returnTarget_eq bv alignedReturn, returnAddress] at returned
    refine ⟨z, v, _, head.append tail, zr, env.trans ze, returned, ?_⟩
    exact ⟨code, zm.trans raw⟩
  | some pair =>
    obtain ⟨value, suffix⟩ := pair
    simp only [ref, Nat.zero_add] at result
    obtain ⟨_, readValue, readCount⟩ := result
    have valueWord : bv.reg 14#5 = BitVec.ofNat 64 value := by
      rw [← readValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have countWord : bv.reg 16#5 = BitVec.ofNat 64 (s.call.bytes.length - suffix.length) := by
      rw [← readCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have firstGrant : WriteGrant s.memory (seeded b bv 2) (bv.reg 11#5) 8 := by
      rw [output]
      exact grants.output _ (env.trans (SystemRegistersAgree.setNextPC b _))
    have secondGrant : ∀ t, RegistersAgree t (bv.advance 2) → SystemRegistersAgree b t →
        RAMAgrees (s.memory.write64 (bv.reg 11#5) (bv.reg 14#5)) t →
        WriteGrant (s.memory.write64 (bv.reg 11#5) (bv.reg 14#5))
          (seeded t (bv.advance 2) 4) (bv.reg 11#5 + 8#64) 8 := by
      intro t _ same _
      rw [output]
      exact grants.outputCount _ _ ((env.trans same).trans (SystemRegistersAgree.setNextPC t _))
    obtain ⟨out, stores, outRegs, outRam, outEnv⟩ :=
      publishRun b bv s.memory br beforeWrite firstGrant secondGrant
    have outside := env.trans outEnv
    obtain ⟨z, v, tail, zr, zm, ze, returned, code⟩ :=
      statusRun out (bv.advance 6) outRegs 0 (agreeMisa outside entry.isa)
        (agreePrivilege outside entry.machineProfile.privilege) (agreeSecurity outside entry.mseccfg)
    rw [returnTarget_eq (bv.advance 6) alignedReturn] at returned
    change v.pc = bv.reg 1#5 at returned
    rw [returnAddress] at returned
    refine ⟨z, v, _, (head.append stores).append tail, zr, outside.trans ze, returned, ?_⟩
    refine ⟨code, ?_⟩
    rw [output, valueWord, countWord] at outRam
    intro a allowed
    rw [zm]
    exact outRam a allowed

end Snappy.ReadLength.RISCV64
