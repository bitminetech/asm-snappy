import SnappyProofs.CompressBlock.ARM64AllowedTrace
import SnappyProofs.CompressBlock.ARM64OutputFootprint

namespace Snappy.CompressBlock.ARM64

open Arm64

noncomputable def callMemory (base : Addr) (s : State) : Memory :=
  maskMemory s.mem (readableCall s) (tightWritableCall s) (fun a => ¬OutsideCode base a)

theorem InExtent.whole (a : Addr) {n i : Nat} (hi : i < n) :
    InExtent a n (a + BitVec.ofNat 64 i) :=
  ⟨i, hi, rfl⟩

theorem InExtent.nested (a : Addr) {n start size i : Nat}
    (fit : start + size ≤ n) (hi : i < size) :
    InExtent a n (a + BitVec.ofNat 64 start + BitVec.ofNat 64 i) := by
  refine ⟨start + i, by omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem mask_entry {base : Addr} {s : State} (entry : TightCallEntry base s) :
    TightCallEntry base (s.setMem (callMemory base s)) := by
  have src : callSource (s.setMem (callMemory base s)) = callSource s := rfl
  have cnt : callCount (s.setMem (callMemory base s)) = callCount s := rfl
  have out : callOutput (s.setMem (callMemory base s)) = callOutput s := rfl
  refine ⟨?_, entry.running, entry.pc, ?_, ?_, ?_, ?_, entry.cursorCode, ?_, ?_,
    entry.scratchNoWrap, ?_, ?_, ?_, ?_, entry.returnOutside⟩
  · intro site
    obtain ⟨align, execute, payload⟩ := entry.image site
    refine ⟨align, mask_canExec execute ?_, payload⟩
    intro i hi forbidden
    exact forbidden site i hi rfl
  · exact mask_canRead entry.descriptor (fun i hi => Or.inl (InExtent.whole _ hi))
  · exact mask_canRead entry.length (fun i hi => Or.inr (Or.inl (InExtent.whole _ hi)))
  · exact mask_canRead entry.cursorRead (fun i hi => Or.inr (Or.inr (Or.inl (InExtent.whole _ hi))))
  · exact mask_canWrite entry.cursorWrite (fun i hi => Or.inl (InExtent.whole _ hi))
  · rw [cnt, out]
    exact entry.cursorOutput
  · rw [cnt]; exact entry.count
  · rw [src, cnt]
    refine ⟨?_, ?_, ?_, entry.work.scratchCode, entry.work.separate⟩
    · intro offset size fit
      exact mask_canRead (entry.work.source offset size fit)
        (fun i hi => Or.inr (Or.inr (Or.inr (Or.inl (InExtent.nested _ fit hi)))))
    · intro offset size fit
      exact mask_readPerm (entry.work.scratchRead offset size fit)
        (fun i hi => Or.inr (Or.inr (Or.inr (Or.inr (InExtent.nested _ fit hi)))))
    · intro offset size fit
      exact mask_canWrite (entry.work.scratchWrite offset size fit)
        (fun i hi => Or.inr (Or.inl (InExtent.nested _ fit hi)))
  · rw [out, cnt]
    exact ⟨fun offset size fit => mask_canWrite (entry.output.writable offset size fit)
      (fun i hi => Or.inr (Or.inr (InExtent.nested _ fit hi))), entry.output.outside⟩
  · rw [src, out, cnt]
    exact entry.sourceOutput
  · rw [out, cnt]
    exact entry.tableOutput

/-- All actual accesses stay inside the invocation's admitted regions.
The witness restricted mapping is replayed in the caller's real mapping. -/
theorem TightCallEntry.access_footprint {base : Addr} {s final : State} {count : Nat} {trace : List Access}
    (entry : TightCallEntry base s) (actual : Invocation base s final count trace) :
    ∀ a ∈ trace, a.within (readableCall s) (tightWritableCall s) (fun addr => ¬OutsideCode base addr) := by
  obtain ⟨other, bytes, retired, log, result⟩ := compress_call_tight (mask_entry entry)
  have bounded := result.runs.access_within
    (mask_permissions s.mem (readableCall s) (tightWritableCall s) (fun addr => ¬OutsideCode base addr))
  obtain ⟨finalMem, _, full⟩ := result.runs.replay
    (mask_refines s.mem (readableCall s) (tightWritableCall s) (fun addr => ¬OutsideCode base addr))
  have actualStart : (s.setMem (callMemory base s)).setMem s.mem = s := by cases s; rfl
  rw [actualStart] at full
  have same := (full.deterministic actual).2.2
  rw [← same]
  exact bounded

theorem CallEntry.access_footprint {base : Addr} {s final : State} {count : Nat} {trace : List Access}
    (entry : CallEntry base s) (actual : Invocation base s final count trace) :
    ∀ a ∈ trace, a.within (readableCall s) (writableCall s) (fun addr => ¬OutsideCode base addr) := by
  intro a seen
  have owns := TightCallEntry.access_footprint entry.tight actual a seen
  have extend : ∀ address, tightWritableCall s address → writableCall s address := by
    intro address bound
    rcases bound with cursor | scratch | ⟨i, size, loc⟩
    · exact .inl cursor
    · exact .inr (.inl scratch)
    · exact .inr (.inr ⟨i, by unfold outputBudget at size ⊢; omega, loc⟩)
  cases a <;> try exact owns
  exact fun j within => extend _ (owns j within)

end Snappy.CompressBlock.ARM64
