import SnappyProofs.UncompressBlock.RISCV64Policy
import SnappyProofs.UncompressBlock.RISCV64Prologue
import SnappyProofs.UncompressBlock.RISCV64TransferReference

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset)

theorem address_nat (base : Addr) (offset : Nat) (within : base.toNat + offset < 2 ^ 64) :
    (addressAt base offset).toNat = base.toNat + offset := by
  unfold addressAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt within]

theorem address_add (base : Addr) (a b : Nat) :
    addressAt base a + BitVec.ofNat 64 b = addressAt base (a + b) := by
  simp [addressAt, BitVec.ofNat_add, BitVec.add_assoc]

/-- The input cursor counts consumed bytes and the output prefix consists of
bytes initialized during the current call. Both cursors carry their own
bounds independently of the current tag. -/
structure Position (call : Invocation) (current : View) (consumed : Nat) (produced : ByteArray) : Prop where
  machine : Live call current
  inputBound : consumed ≤ call.place.source.size
  outputBound : produced.size ≤ call.place.output.size
  source : current.registers.reg 12 = addressAt call.place.source.base consumed
  inputEnd : current.registers.reg 13 = addressAt call.place.source.base call.place.source.size
  outputBase : current.registers.reg 14 = call.place.output.base
  outputEnd : current.registers.reg 15 = addressAt call.place.output.base call.place.output.size
  output : current.registers.reg 16 = addressAt call.place.output.base produced.size
  initialized : ByteView current.memory call.place.output.base produced
  abi : ∀ r, PreservedRegister r → current.registers.reg r = call.start.registers.reg r

def LoopEntry (call : Invocation) (current : View) (consumed : Nat) (produced : ByteArray) : Prop :=
  Position call current consumed produced ∧ current.registers.pc = call.place.code + 14#64

theorem PrologueResult.starts_loop {call : Invocation} {next : View} {trace : List Snappy.ReadLength.RISCV64.Event}
    (setup : PrologueResult call next trace) :
    LoopEntry call next 0 ByteArray.empty := by
  refine ⟨⟨setup.live, Nat.zero_le _, Nat.zero_le _, by simpa [addressAt] using setup.source,
    setup.inputEnd, setup.output, setup.outputEnd, by simpa [addressAt] using setup.cursor, ?_, ?_⟩, setup.loop⟩
  · intro index inside
    have empty : ByteArray.empty.size = 0 := rfl
    omega
  · intro r keep
    have forbidden (n : Reg) (scratch : ¬PreservedRegister n) : r ≠ n :=
      fun same => scratch (same ▸ keep)
    exact setup.preserved r (forbidden 12 (by decide)) (forbidden 13 (by decide))
      (forbidden 14 (by decide)) (forbidden 15 (by decide)) (forbidden 16 (by decide))

theorem Position.source_readable {call : Invocation} {current : View} {consumed : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (available : consumed < call.place.source.size) : PermittedRead call.place (current.registers.reg 12) 1 := by
  rw [p.source]
  exact .inr (.inr (.inl (containsOffset entry.sourceValid (by omega) (by decide))))

theorem Position.input_byte {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (available : consumed < call.place.source.size) :
    current.memory.read8 (current.registers.reg 12) =
      (call.place.input[consumed]'(by rw [entry.inputSize]; exact available)).toBitVec := by
  rw [p.source, p.machine.read8_eq]
  · exact entry.inputBytes _ (by rw [entry.inputSize]; exact available)
  · apply entry.readOnly (region := call.place.source) (by simp)
    exact containsOffset entry.sourceValid (by omega) (by decide)

theorem Position.source_order {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced) :
    (current.registers.reg 12).toNat < (current.registers.reg 13).toNat ↔ consumed < call.place.source.size := by
  rw [p.source, p.inputEnd, address_nat _ _ (by have := entry.sourceEnd; have := p.inputBound; omega),
    address_nat _ _ entry.sourceEnd]
  omega

theorem Position.link {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (p : Position call current consumed produced) : current.registers.reg 1 = call.start.registers.reg 1 :=
  p.abi 1 (.inl rfl)

end Snappy.UncompressBlock.RISCV64
