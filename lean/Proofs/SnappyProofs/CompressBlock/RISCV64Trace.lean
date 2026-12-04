import SnappyProofs.CompressBlock.RISCV64Cursor

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event instructionFetch)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents Acquired)

theorem fetch_kind {a : Addr} (size : Nat) (op : Access)
    (listed : op ∈ instructionFetch a size) : op.kind = .fetch := by
  unfold instructionFetch at listed
  split at listed
  · obtain rfl := List.mem_singleton.mp listed
    rfl
  · split at listed
    · obtain rfl := List.mem_singleton.mp listed
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> rfl

theorem read_in_data {code : Addr} {offset width : Nat} {data : Event} {op : Access}
    (included : op ∈ Snappy.ReadLength.RISCV64.site code offset width data)
    (read : op.kind = .read) : op ∈ data := by
  rcases List.mem_append.mp included with fetched | suffix
  · have same := fetch_kind _ _ fetched
    rw [same] at read
    contradiction
  · exact suffix

/-- A segment may use any byte acquired before the segment begins;
additional stores inside that segment only enlarge the acquired set. -/
theorem owns_of_acquired {borrowed : Addr → Prop} {past trace : List Event}
    (readable : ∀ event ∈ trace, Acquired borrowed past event) :
    OwnsEvents borrowed past trace := by
  induction trace generalizing past with
  | nil => trivial
  | cons head tail ih =>
    refine ⟨readable head (by simp), ih ?_⟩
    intro event member op listed read i within
    rcases readable event (List.mem_cons_of_mem _ member) op listed read i within with initial | written
    · exact .inl initial
    · exact .inr written.extend

theorem store_event_covers {code : Addr} {offset width : Nat} {address : Addr} {bytes i : Nat}
    (inside : i < bytes) :
    Covers [Snappy.ReadLength.RISCV64.site code offset width [⟨.write, address, bytes⟩]]
      (address + BitVec.ofNat 64 i) := by
  refine ⟨_, List.mem_singleton_self _, ⟨.write, address, bytes⟩, ?_, rfl, i, inside, rfl⟩
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem ownsInstructions (code : Addr) (rows : List (Nat × Nat)) (borrowed : Addr → Prop)
    (past : List Event) :
    OwnsEvents borrowed past
      (rows.map (fun (offset, width) => Snappy.ReadLength.RISCV64.site code offset width)) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op found read lane fits
  obtain ⟨⟨offset, width⟩, _, rfl⟩ := List.mem_map.mp listed
  exact (List.not_mem_nil (read_in_data found read)).elim

end Snappy.CompressBlock.RISCV64
