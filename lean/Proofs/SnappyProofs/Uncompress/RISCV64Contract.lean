import SnappyProofs.Uncompress.RISCV64Execution
import SnappyProofs.Uncompress.RISCV64Public

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event conflicts)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)

private theorem readRawWord {s : Invocation} (entry : Entry s) (after : Cursor s) {offset : Nat}
    (fits : offset + 8 ≤ s.place.outputRegion.size) :
    rawWord after.machine (s.place.output + BitVec.ofNat 64 offset) =
      after.memory.read64 (s.place.output + BitVec.ofNat 64 offset) := by
  have cells (i : Nat) (small : i < 8) :
      after.machine.mem.get? (s.place.output + BitVec.ofNat 64 offset + BitVec.ofNat 64 i).toNat =
        some (after.memory.read8 (s.place.output + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact after.ram _ (outMapped entry after (by omega))
  simp only [rawWord, Arm64.Memory.read64, cells 0 (by decide), cells 1 (by decide), cells 2 (by decide),
    cells 3 (by decide), cells 4 (by decide), cells 5 (by decide), cells 6 (by decide),
    cells 7 (by decide), Option.getD_some]

private theorem returnsRaw {s : Invocation} (entry : Entry s) {after : Cursor s} {trace : List Event}
    (done : Completed s after trace) :
    Returned s (finished s after) := by
  have proof := done.returns
  unfold Response at proof
  unfold Returned
  have fit : 0 + 8 ≤ s.place.outputRegion.size := Nat.le_max_right s.place.capacity 8
  have startRead := readRawWord entry (startCursor entry) fit
  change rawWord s.machine (s.place.output + 0#64) = s.memory.read64 (s.place.output + 0#64) at startRead
  have finishRead := readRawWord entry after fit
  refine ⟨?_, ?_⟩
  · change rawWord after.machine s.place.output = rawWord s.machine s.place.output
    rw [show s.place.output = s.place.output + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, finishRead, startRead]
    change after.memory.read64 (s.place.output + 0#64) = s.memory.read64 (s.place.output + 0#64)
    rw [BitVec.add_zero]
    exact done.capacity
  · cases outcome : reference s with
    | error error =>
      rw [outcome] at proof
      exact (after.registers.gprs 10).trans (congrArg some proof)
    | ok bytes =>
      rw [outcome] at proof
      obtain ⟨capacity, status, offset, size, payload⟩ := proof
      refine ⟨(after.registers.gprs 10).trans (congrArg some status), ?_, ?_, payload⟩
      · exact (readRawWord entry after (offset := 8) (by have := Nat.le_max_left s.place.capacity 8; change 8 + 8 ≤ max _ _; omega)).trans offset
      · exact (readRawWord entry after (offset := 16) (by have := Nat.le_max_left s.place.capacity 8; change 16 + 8 ≤ max _ _; omega)).trans size

private theorem registerClasses (r : Reg) :
    Block.PreservedRegister r → r = 2#5 ∨ r ∈ preservedWords ∨ Untouched r :=
  (by decide +kernel : ∀ r : Reg, Block.PreservedRegister r → r = 2#5 ∨ r ∈ preservedWords ∨ Untouched r) r

private theorem keepsABI {s : Invocation} {after : Cursor s} {trace : List Event}
    (done : Completed s after trace) : ABI s (finished s after) := by
  refine ⟨after.registers.pc.trans (congrArg some done.pc), ?_⟩
  intro r kept
  apply (after.registers.gprs r).trans
  apply congrArg some
  rcases registerClasses r kept with rfl | frame | other
  · exact done.sp
  · exact done.saved r frame
  · exact after.abi r other

private theorem readableByte {s : Invocation} (entry : Entry s) {a : Access}
    (owns : Readable s.place a.address a.size) {j : Nat} (inAccess : j < a.size) :
    Readable s.place (a.address + BitVec.ofNat 64 j) 1 := by
  rcases owns with header | input | stack | output
  · exact .inl (containedAt entry.headerValid header inAccess).2
  · exact .inr (.inl (containedAt entry.inputValid input inAccess).2)
  · exact .inr (.inr (.inl (containedAt entry.stackValid stack inAccess).2))
  · exact .inr (.inr (.inr (containedAt entry.outputValid output inAccess).2))

private theorem foreignSafe {s : Invocation} (entry : Entry s) {op other : Access}
    (owned : Granted s.place op) (foreign : ForeignAllowed s other) : ¬conflicts op other := by
  rintro ⟨i, iOk, j, jOk, same, write⟩
  have outside := foreign j jOk
  cases kind : op.kind
  case fetch =>
    rw [Granted, kind] at owned
    have writeOther : other.kind = .write := write.resolve_left (by simp [kind])
    have readonly := outside.2 writeOther
    rcases owned with wrapper | reader | decoder
    · exact readonly.2.1 (same ▸ (containedAt entry.geometry.wrapper wrapper iOk).2)
    · exact readonly.2.2.1 (same ▸ (containedAt entry.geometry.reader reader iOk).2)
    · exact readonly.2.2.2 (same ▸ (containedAt entry.geometry.decoder decoder iOk).2)
  case read =>
    rw [Granted, kind] at owned
    have writeOther : other.kind = .write := write.resolve_left (by simp [kind])
    exact (outside.2 writeOther).1 (same ▸ readableByte entry owned iOk)
  case write =>
    rw [Granted, kind] at owned
    rcases owned with stack | output
    · exact outside.1 (same ▸ Or.inl (containedAt entry.stackValid stack iOk).2)
    · exact outside.1 (same ▸ Or.inr (containedAt entry.outputValid output iOk).2)

private theorem checkedFootprint {s : Invocation} (entry : Entry s) {after : Cursor s} {trace : List Event}
    (within : Within s.place trace) (temporal : Snappy.UncompressBlock.RISCV64.OwnsEvents (BorrowedByte s.place) [] trace) :
    Footprint s (finished s after) trace := by
  refine ⟨within, temporal, ?_, after.raw⟩
  intro op member other foreign
  obtain ⟨event, eid, oid⟩ := List.mem_flatten.mp member
  exact foreignSafe entry (within event eid op oid) foreign

private theorem sameReference {a b : Invocation} (same : ProtectedEq a b) : reference a = reference b := by
  unfold reference
  rw [same.2, same.1.1.capacity]

private theorem sameOutput {a b : Invocation} {x : Cursor a} {y : Cursor b}
    (aEntry : Entry a) (same : ProtectedEq a b) (xResponse : Response a x)
    (left : Returned a (finished a x)) (right : Returned b (finished b y))
    (pc : x.machine.regs.get? .PC = y.machine.regs.get? .PC) :
    OutcomeEq (finished a x) (finished b y) := by
  have left := left.2
  have right := right.2
  rw [← sameReference same] at right
  cases result : reference a with
  | error error =>
    rw [result] at left right
    have failure : BitVec.ofNat 64 error.status ≠ 0#64 := by cases error <;> decide
    refine ⟨left.trans right.symm, pc, ?_⟩
    intro zero
    exact False.elim (failure (Option.some.inj (left.symm.trans zero)))
  | ok bytes =>
    rw [result] at left right
    refine ⟨left.1.trans right.1.symm, pc, ?_⟩
    intro _
    refine ⟨left.2.1.trans right.2.1.symm, left.2.2.1.trans right.2.2.1.symm, ?_⟩
    have endpoint := aEntry.outputEnd
    have cap := Nat.le_max_left a.place.capacity 8
    change a.place.output.toNat + max a.place.capacity 8 < 2 ^ 64 at endpoint
    unfold Response at xResponse
    rw [result] at xResponse
    have fit := xResponse.1
    intro i inside
    change i < (rawWord x.machine (a.place.output + 16#64)).toNat at inside
    have header := left.2.2.1
    change rawWord x.machine (a.place.output + 16#64) = BitVec.ofNat 64 bytes.size at header
    rw [header, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.size < 2 ^ 64)] at inside
    exact (left.2.2.2 i inside).trans (right.2.2.2 i inside).symm

theorem proveEqual (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (decoder : SnappyProofs.Equal Block.expected) : SnappyProofs.Equal expected := by
  constructor
  · intro s entry
    obtain ⟨after, done⟩ := execute reader decoder entry
    exact ⟨finished s after, _, publicSchedule s.place, done.ran⟩
  · intro s t steps trace entry ran
    obtain ⟨after, done⟩ := execute reader decoder entry
    obtain ⟨finish, count, schedule⟩ := completed_unique entry ran done.ran
    subst t steps trace
    exact ⟨done.bounded, returnsRaw entry done, checkedFootprint entry done.grants done.temporal,
      keepsABI done, after.system⟩
  · intro a b fa fb n m left right ea eb same ra rb
    obtain ⟨x, dx⟩ := execute reader decoder ea
    obtain ⟨y, dy⟩ := execute reader decoder eb
    obtain ⟨_, countL, eventsL⟩ := completed_unique ea ra dx.ran
    obtain ⟨_, countR, eventsR⟩ := completed_unique eb rb dy.ran
    have sameTrace := schedulesPublic same.1
    exact ⟨countL.trans ((congrArg List.length sameTrace).trans countR.symm), eventsL.trans (sameTrace.trans eventsR.symm)⟩
  · intro a b fa fb n m left right ea eb same ra rb
    obtain ⟨x, dx⟩ := execute reader decoder ea
    obtain ⟨y, dy⟩ := execute reader decoder eb
    obtain ⟨endL, countL, eventsL⟩ := completed_unique ea ra dx.ran
    obtain ⟨endR, countR, eventsR⟩ := completed_unique eb rb dy.ran
    have sameTrace := schedulesPublic same.1.1
    refine ⟨countL.trans ((congrArg List.length sameTrace).trans countR.symm), eventsL.trans (sameTrace.trans eventsR.symm), ?_⟩
    subst fa fb
    have pc := dx.ran.2.2.1.trans ((congrArg some same.1.2).trans dy.ran.2.2.1.symm)
    exact sameOutput ea same dx.returns (returnsRaw ea dx) (returnsRaw eb dy) pc

end Snappy.Uncompress.RISCV64
