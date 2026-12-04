import SnappyProofs.CompressBlock.ARM64Liveness
import SnappyProofs.CompressBlock.ARM64Observations

namespace Snappy.CompressBlock.ARM64

open Arm64

def Contains (large small : LiveMask) : Prop := small &&& large = small

theorem Contains.refl (mask : LiveMask) : Contains mask mask := by
  unfold Contains
  exact BitVec.and_self

theorem Contains.trans {small middle large : LiveMask}
    (ab : Contains middle small) (bc : Contains large middle) : Contains large small := by
  unfold Contains at ab bc ⊢
  rw [← ab, BitVec.and_assoc, bc]

private theorem contains_left (a b : LiveMask) : Contains (a ||| b) a := by
  unfold Contains
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> rfl

private theorem contains_right (a b : LiveMask) : Contains (a ||| b) b := by
  unfold Contains
  rw [BitVec.or_comm]
  exact contains_left b a

structure RegistersAgree (a b : State) (mask : LiveMask) : Prop where
  value : ∀ r, Contains mask (reg r) → a.readReg64 r = b.readReg64 r
  condition : Contains mask flags → a.pstate = b.pstate

theorem RegistersAgree.narrow {a b : State} {large small : LiveMask}
    (same : RegistersAgree a b large) (fits : Contains large small) : RegistersAgree a b small :=
  ⟨fun r need => same.value r (need.trans fits), fun need => same.condition (need.trans fits)⟩

private theorem RegistersAgree.address {a b : State} {mode : AddrMode}
    (r : RegistersAgree a b (addressReads mode)) : AddressOperandsAgree a b mode := by
  cases mode with
  | Offset b _
  | UnscaledOffset b _
  | PreIndex b _
  | PostIndex b _ => exact r.value b (Contains.refl _)
  | RegOffset b i _ _ =>
    exact ⟨r.value b (contains_left _ _), r.value i (contains_right _ _)⟩

theorem RegistersAgree.data {a b : State} {op : Instr}
    (r : RegistersAgree a b (registersRead op)) : DataOperandsAgree a b op := by
  cases op <;> try trivial
  case ldr => exact r.address
  case ldp => exact r.address
  case str => exact (r.narrow (contains_right _ _)).address
  case stp => exact (r.narrow (contains_right _ _)).address

theorem RegistersAgree.control {a b : State} {op : Instr}
    (r : RegistersAgree a b (registersRead op)) : ControlOperandsAgree a b op := by
  cases op <;> try trivial
  case bCond => exact r.condition (Contains.refl _)
  case cbz => exact r.value _ (Contains.refl _)
  case ret => exact r.value _ (Contains.refl _)

/-- The statically live values at a linked site determine that
retirement's control and address observations. -/
theorem Retirement.live_observation {base : Addr} {a b a' b' : State} {op : Instr}
    (left : Retirement base op a a') (right : Retirement base op b b')
    (pc : a.pc = b.pc) (liveAgreement : RegistersAgree a b liveRegisters[left.index.val]!) :
    observation a a' op = observation b b' op := by
  have supported := (site_liveness left.opcode).2
  have required : RegistersAgree a b (registersRead op) :=
    (liveAgreement.narrow supported).narrow (contains_left _ _)
  exact left.observation_agrees right pc required.data required.control

/-- Integer register indices that this decoded instruction may modify. -/
def writableBy (op : Instr) (i : BitVec 5) : Bool := (registersWritten op).getLsbD i.toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem writeMask_checked : ∀ i : Fin Image.arm64Words.length,
    (match decode Image.arm64Words[i] with
      | none => false
      | some op => permittedFor (writableBy op) op) = true := by
  decide +kernel

/-- The write mask is sound for every actual decoded instruction;
the remaining GPRs and stable architectural state are unchanged. -/
theorem Retirement.registers_frame {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) : PreservesRegisters (writableBy op) s t := by
  have permit := writeMask_checked retired.index
  rw [retired.opcode] at permit
  exact retired.evaluated ▸ permitted_abi base s op permit

end Snappy.CompressBlock.ARM64
