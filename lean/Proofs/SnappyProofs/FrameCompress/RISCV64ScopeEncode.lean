import SnappyProofs.FrameCompress.RISCV64ScopeCRC

noncomputable section

set_option maxRecDepth 30000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region site)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)
open EthLib.Networking.Encoding.Varint (encodeAux)

local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

theorem scopeStartRound {s : Invocation} (entry : Entry rawImage s) (past : List Event) (position : Nat) :
    Scoped s past (encodePrefixTrace s.place position) := by
  have first : Scoped s past ([site s.place.code 128 4] ++ widthTrace s.place position) := by
    apply (scopedPure entry past 128 4 (by decide)).append
    unfold widthTrace
    have take (history : List Event) : Scoped s history
        ([(site s.place.code 132 4), site s.place.code 136 2, site s.place.code 138 4]) :=
      (scopedPure entry _ 132 4 (by decide)).append
        ((scopedPure entry _ 136 2 (by decide)).append (scopedPure entry _ 138 4 (by decide)))
    refine Scoped.append (first := [_ , _, _]) ?_ ?_
    · exact take _
    · split
      · exact Scoped.empty _ _
      · exact scopedPure entry _ 142 2 (by decide)
  have slot (i : Nat) (bound : i + 8 ≤ 112) : Writable s.place (s.place.stackAt i) 8 :=
    .inl (stackWithin entry bound (by decide))
  exact first.append ((scopedPure entry _ 144 4 (by decide)).append
    ((scopedWrite entry _ 148 2 8 (s.place.stackAt 80) (by decide) (slot 80 (by decide))).append
    ((scopedWrite entry _ 150 2 8 (s.place.stackAt 88) (by decide) (slot 88 (by decide))).append
    ((scopedPure entry _ 152 2 (by decide)).append ((scopedPure entry _ 154 2 (by decide)).append
       (scopedPure entry _ 156 4 (by decide)))))))

theorem descriptorWritten (p : Placement) (position : Nat) :
    WritesSpan (encodePrefixTrace p position) (p.stackAt 80) 8 ∧
      WritesSpan (encodePrefixTrace p position) (p.stackAt 88) 8 := by
  constructor
  · intro i fits
    apply coverWrite (p := p) (offset := 148) (width := 2) _ i fits
    simp [encodePrefixTrace, crcCallTrace]
  · intro i fits
    apply coverWrite (p := p) (offset := 150) (width := 2) _ i fits
    simp [encodePrefixTrace, crcCallTrace]

theorem scopeVarint {s : Invocation} (entry : Entry rawImage s) (past : List Event) (fuel n : Nat)
    (address : Addr) (grants : ∀ i < fuel, Writable s.place (address + BitVec.ofNat 64 i) 1) :
    Scoped s past (scheduleVarint s.place fuel n address) := by
  induction fuel generalizing past n address with
  | zero => exact Scoped.empty _ _
  | succ fuel ih =>
    have first := (scopedPure entry past 164 4 (by decide)).append (scopedPure entry _ 168 4 (by decide))
    have write : Writable s.place address 1 := by simpa using grants 0 (by omega)
    unfold scheduleVarint
    apply first.append
    split
    · exact (scopedWrite entry _ 188 4 1 address (by decide) write).append (scopedPure entry _ 192 2 (by decide))
    · refine Scoped.append (first := varintMoreTrace s.place address) ?_ ?_
      · exact (scopedPure entry _ 172 4 (by decide)).append
          ((scopedWrite entry _ 176 4 1 address (by decide) write).append
            ((scopedPure entry _ 180 2 (by decide)).append ((scopedPure entry _ 182 4 (by decide)).append
               (scopedPure entry _ 186 2 (by decide)))))
      · apply ih
        intro i fits
        change Writable s.place (address + 1#64 + BitVec.ofNat 64 i) 1
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact grants (1 + i) (by omega)

theorem preambleWritten (p : Placement) (fuel n : Nat) (address : Addr) :
    WritesSpan (scheduleVarint p fuel n address) address (encodeAux n fuel).length := by
  induction fuel generalizing n address with
  | zero =>
    intro i bound
    change i < 0 at bound
    omega
  | succ fuel ih =>
    rw [scheduleVarint, encodeAux]
    by_cases small : n < 128
    · rw [ite_eq_left small, ite_eq_left (show n < EthLib.Networking.Encoding.Varint.groupSize from small)]
      apply WritesSpan.prepend
      intro i h
      have eq : i = 0 := by change i < 1 at h; omega
      subst i
      exact coverWrite (p := p) (offset := 188) (width := 4) (bytes := 1) List.mem_cons_self 0 (by decide)
    · rw [ite_eq_right small, ite_eq_right (show ¬n < EthLib.Networking.Encoding.Varint.groupSize from small),
        List.length_cons, Nat.add_comm]
      apply WritesSpan.prepend
      refine WritesSpan.join (n := 1) ?_ (ih (n / 128) (address + 1))
      intro i h
      have eq : i = 0 := by omega
      subst i
      exact coverWrite (p := p) (offset := 176) (width := 4) (bytes := 1)
        (List.mem_cons_of_mem _ List.mem_cons_self) 0 (by decide)

theorem scopeRawArgs {s : Invocation} (entry : Entry rawImage s) (past : List Event) :
    Scoped s past (rawArgsTrace s.place) :=
  (scopedWrite entry past 194 2 8 (s.place.stackAt 104) (by decide)
    (.inl (stackWithin entry (by decide : 104 + 8 ≤ 112) (by decide)))).append
    ((scopedPure entry _ 196 2 (by decide)).append
      ((scopedPure entry _ 198 4 (by decide)).append ((scopedPure entry _ 202 2 (by decide)).append
        (scopedPure entry _ 204 4 (by decide)))))

theorem rawCursorWritten (p : Placement) : WritesSpan (rawArgsTrace p) (p.stackAt 104) 8 :=
  fun i h => coverWrite (p := p) (offset := 194) (width := 2) List.mem_cons_self i h

private theorem containedLanes {r : Region} {b : Addr} (lane : r.contains b 1) : ∃ i < r.size, b = r.base + BitVec.ofNat 64 i := by
  let i := b.toNat - r.base.toNat
  have bound := lane.1
  have cap := lane.2
  have limit : i < r.size := by
    change r.base.toNat ≤ b.toNat at bound
    change b.toNat + 1 ≤ r.base.toNat + r.size at cap
    omega
  have added : r.base.toNat + i = b.toNat := by change r.base.toNat ≤ b.toNat at bound; omega
  refine ⟨i, limit, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have bits := b.isLt; omega : i < 2 ^ 64),
    added, Nat.mod_eq_of_lt b.isLt]

private theorem transferHistory {borrowed publicByte : Addr → Prop} {past earlier next : List Event}
    (borrowedFrom : ∀ a, borrowed a → publicByte a ∨ WriteCovers past a)
    (owned : OwnsEvents borrowed earlier next) : OwnsEvents publicByte (past ++ earlier) next := by
  induction next generalizing earlier with
  | nil => trivial
  | cons now events ih =>
    refine ⟨?_, ?_⟩
    · intro access member kind i small
      have before := owned.1 access member kind i small
      rcases before with available | written
      · rcases borrowedFrom _ available with safe | held
        · exact .inl safe
        · exact .inr held.extend
      · exact .inr written.prepend
    · simpa only [List.append_assoc] using ih owned.2

theorem scopeRaw {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    {cur finish : Cursor s} {position width : Nat} {bytes : ByteArray} {trace : List Event}
    (ready : RawReady s cur position width)
    (returned : EncoderReturned s rawImage (rawCall cur position width) finish bytes trace)
    (header : WritesSpan past (s.place.stackAt 80) 16) (cursor : WritesSpan past (s.place.stackAt 104) 8) :
    Scoped s past trace := by
  have geometry := rawGeometry entry ready
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ranges, owns⟩ := returned.result
  constructor
  · intro event played a member
    have span := ranges event played a member
    cases kind : a.kind
    · unfold AccessWithin Encoder.Within at *
      rw [kind] at span ⊢
      exact ⟨s.place.rawCode rawImage, by simp [Placement.executable], span⟩
    · unfold AccessWithin Encoder.Within at *
      rw [kind] at span ⊢
      exact rawRead geometry ready.space span
    · unfold AccessWithin Encoder.Within at *
      rw [kind] at span ⊢
      exact rawWrite geometry ready.space span
  · have owned (a : Addr) (gift : Encoder.Borrowed (rawCall cur position width) a 1) :
        Borrowed s.place a 1 ∨ WriteCovers past a := by
      rcases gift with descriptor | payload | word
      · obtain ⟨i, small, eq⟩ := containedLanes (r := (rawCall cur position width).spanRegion)
          descriptor
        exact .inr (eq.symm ▸ header i small)
      · exact .inl (.inr (.inl (containsSubregion geometry.payload payload)))
      · obtain ⟨i, small, eq⟩ := containedLanes (r := (rawCall cur position width).cursorRegion)
          word
        exact .inr (eq.symm ▸ cursor i small)
    simpa only [List.append_nil] using
      transferHistory (earlier := []) owned owns

end Snappy.FrameCompress.RISCV64
