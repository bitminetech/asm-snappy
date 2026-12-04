import SnappyProofs.UncompressBlock.RISCV64Ownership
import SnappyProofs.UncompressBlock.RISCV64TransferLoop

import SnappyProofs.UncompressBlock.RISCV64Policy
noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event instructionFetch)

theorem fetch_not_read {pc : Addr} {width : Nat} {op : Access}
    (member : op ∈ instructionFetch pc width) : op.kind ≠ .read := by
  unfold instructionFetch at member
  split at member
  · rcases List.mem_singleton.mp member with rfl
    change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide
  · split at member
    · rcases List.mem_singleton.mp member with rfl
      change Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact (by decide : Snappy.ReadLength.RISCV64.AccessKind.fetch ≠ .read)

theorem acquired_scheduled {borrowed : Addr → Prop} {past : List Event} {base : Addr} {offset : Nat} {data : Event}
    (permitted : Acquired borrowed past data) : Acquired borrowed past (scheduled base offset data) := by
  intro op belongs read i small
  rcases List.mem_append.mp belongs with fetch | explicit
  · exact False.elim (fetch_not_read fetch read)
  · exact permitted op explicit read i small

theorem acquire_none (borrowed : Addr → Prop) (past : List Event) (base : Addr) (offset : Nat) :
    Acquired borrowed past (scheduled base offset) :=
  acquired_scheduled (by simp [Acquired])

theorem acquire_write (borrowed : Addr → Prop) (past : List Event) (base a : Addr) (offset : Nat) :
    Acquired borrowed past (scheduled base offset [⟨.write, a, 1⟩]) := by
  apply acquired_scheduled
  intro op member
  rw [List.mem_singleton.mp member]
  exact fun read => by contradiction

private theorem zeroIndex {i : Nat} (single : i < 1) : BitVec.ofNat 64 i = 0#64 := by
  have exactI : i = 0 := by omega
  subst i
  rfl

theorem acquire_byte (borrowed : Addr → Prop) (past : List Event) (base a : Addr) (offset : Nat)
    (available : borrowed a ∨ Covers past a) :
    Acquired borrowed past (scheduled base offset [⟨.read, a, 1⟩]) := by
  apply acquired_scheduled
  intro op picked _ i small
  have one := List.mem_singleton.mp picked
  subst op
  change borrowed (a + BitVec.ofNat 64 i) ∨ Covers past (a + BitVec.ofNat 64 i)
  rw [zeroIndex small, BitVec.add_zero]
  exact available

theorem no_reads {borrowed : Addr → Prop} {past trace : List Event}
    (shape : ∀ e ∈ trace, ∃ base index, e = scheduled base index) : OwnsEvents borrowed past trace := by
  apply OwnsEvents.noWritesNeeded
  intro e member op chosen reads
  obtain ⟨base, index, rfl⟩ := shape e member
  have fetch : op ∈ instructionFetch (base + BitVec.ofNat 64 index) (exactSite index).2.1.bytes.length := by
    simpa only [scheduled, List.append_nil] using chosen
  exact False.elim (fetch_not_read fetch reads)

private theorem writes_step (past : List Event) (base source target : Addr) (move : Transfer) :
    Covers (past ++ transferStepSchedule base move source target) target := by
  apply Covers.prepend
  let store := (⟨.write, target, 1⟩ : Access)
  let event := scheduled base (move.offset + 8) [store]
  refine ⟨event, by simp [transferStepSchedule, event, store], store, ?_, rfl, 0, by change 0 < 1; decide, ?_⟩
  · exact List.mem_append_right _ (by simp)
  · change target = target + 0#64
    rw [BitVec.add_zero]

private theorem step_owns {borrowed : Addr → Prop} (past : List Event) (base source target : Addr) (mode : Transfer)
    (current : borrowed source ∨ Covers past source) :
    OwnsEvents borrowed past (transferStepSchedule base mode source target) := by
  refine ⟨acquire_none _ _ _ _, acquire_byte _ _ _ _ _ ?_, acquire_write _ _ _ _ _,
    acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, acquire_none _ _ _ _, trivial⟩
  exact current.elim Or.inl (fun older => .inr older.extend)

theorem addressAt_succ (base : Addr) (index : Nat) : addressAt base index + 1 = addressAt base (index + 1) := by
  unfold addressAt
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  rfl

def PrefixCovered (base : Addr) (past : List Event) (produced : Nat) : Prop :=
  ∀ i < produced, Covers past (addressAt base i)

theorem PrefixCovered.extend {base : Addr} {past later : List Event} {produced : Nat}
    (p : PrefixCovered base past produced) : PrefixCovered base (past ++ later) produced :=
  fun i small => (p i small).extend

theorem literal_transfer_owned (p : Placement) (past : List Event) (input output count : Nat)
    (readable : ∀ i < count, BorrowedByte p (addressAt p.source.base (input + i)))
    (initialized : PrefixCovered p.output.base past output) :
    let trace := transferSchedule p.code .literal (addressAt p.source.base input) (addressAt p.output.base output) count
    OwnsEvents (BorrowedByte p) past trace ∧ PrefixCovered p.output.base (past ++ trace) (output + count) := by
  induction count generalizing past input output with
  | zero =>
    refine ⟨⟨acquire_none _ _ _ _, trivial⟩, ?_⟩
    simpa only [Nat.add_zero, transferSchedule] using initialized.extend (later := [scheduled p.code Transfer.literal.offset])
  | succ count ih =>
    rw [transferSchedule, addressAt_succ, addressAt_succ]
    let step := transferStepSchedule p.code .literal (addressAt p.source.base input) (addressAt p.output.base output)
    have one : BorrowedByte p (addressAt p.source.base input) := by
      simpa only [Nat.add_zero, transferSchedule] using readable 0 (by omega)
    have next : PrefixCovered p.output.base (past ++ step) (output + 1) := by
      intro i funded
      by_cases small : i < output
      · exact (initialized i small).extend
      · have same : i = output := by omega
        rw [same]
        exact writes_step _ _ _ _ _
    have ⟨traceProof, larger⟩ := ih (past ++ step) (input + 1) (output + 1)
      (fun i fits => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact readable (i + 1) (by omega)) next
    refine ⟨(step_owns _ _ _ _ .literal (.inl one)).append traceProof, ?_⟩
    simpa only [List.append_assoc, Nat.add_succ, Nat.succ_add] using larger

theorem copy_transfer_owned (p : Placement) (past : List Event) (input output count : Nat)
    (backwards : input < output) (initialized : PrefixCovered p.output.base past output) :
    let trace := transferSchedule p.code .copy (addressAt p.output.base input) (addressAt p.output.base output) count
    OwnsEvents (BorrowedByte p) past trace ∧ PrefixCovered p.output.base (past ++ trace) (output + count) := by
  induction count generalizing past input output with
  | zero =>
    refine ⟨⟨acquire_none _ _ _ _, trivial⟩, ?_⟩
    simpa only [Nat.add_zero, transferSchedule] using initialized.extend (later := [scheduled p.code Transfer.copy.offset])
  | succ count ih =>
    rw [transferSchedule, addressAt_succ, addressAt_succ]
    let step := transferStepSchedule p.code .copy (addressAt p.output.base input) (addressAt p.output.base output)
    have next : PrefixCovered p.output.base (past ++ step) (output + 1) := by
      intro i funded
      by_cases small : i < output
      · exact (initialized i small).extend
      · have same : i = output := by omega
        rw [same]
        exact writes_step _ _ _ _ _
    have ⟨traceProof, larger⟩ := ih (past ++ step) (input + 1) (output + 1) (by omega) next
    refine ⟨(step_owns _ _ _ _ .copy (.inr (initialized input backwards))).append traceProof, ?_⟩
    simpa only [List.append_assoc, Nat.add_succ, Nat.succ_add] using larger

end Snappy.UncompressBlock.RISCV64
