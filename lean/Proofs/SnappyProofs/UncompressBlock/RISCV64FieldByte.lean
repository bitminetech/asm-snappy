import SnappyProofs.UncompressBlock.RISCV64LiteralDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset)

theorem field_event {call : Invocation} {current : View} {consumed offset : Nat}
    {produced : ByteArray} (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code offset) (lane : Nat) (dest : Reg)
    (small : lane < 4)
    (encoding : AtEncoding offset 4 (.LOAD (BitVec.ofNat 12 lane, .Regidx 12, .Regidx dest, true, 1))) :
    observed current.registers (exactSite offset) = scheduled call.place.code offset
      [⟨.read, addressAt call.place.source.base (consumed + lane), 1⟩] := by
  apply scheduled_at pc
  rw [encoding.exact]
  change ([⟨.read, current.registers.reg 12 + (BitVec.ofNat 12 lane).signExtend 64, 1⟩] : Event) = _
  have immediate : (BitVec.ofNat 12 lane).signExtend 64 = BitVec.ofNat 64 lane := by
    obtain one | two | three | four : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    all_goals subst lane; rfl
  rw [immediate, p.source, address_add]

theorem replay_field_byte {call : Invocation} {current : View} {consumed offset : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code offset) (lane : Nat) (dest : Reg)
    (small : lane < 4)
    (encoding : AtEncoding offset 4 (.LOAD (BitVec.ofNat 12 lane, .Regidx 12, .Regidx dest, true, 1)))
    (destScratch : ¬(dest = 0 ∨ dest = 12 ∨ dest = 13 ∨ dest = 14 ∨ dest = 15 ∨ dest = 16 ∨ PreservedRegister dest))
    (available : consumed + lane < call.place.source.size) :
    let index : consumed + lane < call.place.input.length := by rwa [entry.inputSize]
    let word := (call.place.input[consumed + lane]'index).toBitVec.zeroExtend 64
    let after := writeView current 4 dest word
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine after.machine ∧
      Position call after consumed produced ∧ after.registers.reg dest = word ∧
      after.registers.pc = addressAt call.place.code (offset + 4) := by
  dsimp only
  have immediate : (BitVec.ofNat 12 lane).signExtend 64 = BitVec.ofNat 64 lane := by
    obtain one | two | three | four : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    all_goals subst lane; rfl
  have pointer : current.registers.reg 12 + (BitVec.ofNat 12 lane).signExtend 64 =
      addressAt call.place.source.base (consumed + lane) := by
    rw [immediate, p.source, address_add]
  have readable : call.place.source.contains (addressAt call.place.source.base (consumed + lane)) 1 :=
    containsOffset entry.sourceValid available (by decide)
  have reads : PermittedRead call.place (current.registers.reg 12 + (BitVec.ofNat 12 lane).signExtend 64) 1 := by
    rw [pointer]
    exact .inr (.inr (.inl readable))
  have after := replay_load .byte 12 dest (BitVec.ofNat 12 lane) encoding entry p.machine pc
    (.inl ⟨rfl, rfl⟩) reads (.inl rfl) rfl
  have source : Width.byte.load current.memory
      (current.registers.reg 12 + (BitVec.ofNat 12 lane).signExtend 64) =
      (call.place.input[consumed + lane]'(by rwa [entry.inputSize])).toBitVec.zeroExtend 64 := by
    rw [pointer]
    change (current.memory.read8 (addressAt call.place.source.base (consumed + lane))).zeroExtend 64 = _
    rw [p.machine.read8_eq _ (entry.readOnly (region := call.place.source) (by simp) readable)]
    exact congrArg (BitVec.zeroExtend 64) (entry.inputBytes (consumed + lane) (by rwa [entry.inputSize]))
  dsimp only at after
  rw [source] at after
  refine ⟨after.1, ?_, writeView_dest _ _ _ _ (fun same => destScratch (.inl same)), ?_⟩
  · have live : Live call (writeView current 4 dest _) := after.2
    apply p.same live rfl
    intro r keep
    apply writeView_other
    intro same
    subst r
    exact destScratch (.inr keep)
  · rw [writeView_pc, pc]
    exact address_add _ offset 4

end Snappy.UncompressBlock.RISCV64
