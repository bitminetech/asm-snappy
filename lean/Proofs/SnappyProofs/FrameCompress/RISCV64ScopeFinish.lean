import SnappyProofs.FrameCompress.RISCV64ScopeRound

noncomputable section

set_option maxRecDepth 32000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)

theorem scopeIdentifier {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) (past : List Event) :
    Scoped s past (beginTrace s.place) := by
  have cap := space.2
  have id : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
  unfold requiredCapacity SnappyReference.frameBound at cap
  have first : Writable s.place (s.place.output.base + 24#64) 8 := by
    have grant := output_at entry space (offset := 0) (width := 8) (by omega) (by decide)
    change Writable s.place (s.place.output.base + 24#64 + 0#64) 8 at grant
    simpa using grant
  have last : Writable s.place (s.place.output.base + 32#64) 2 := by
    have grant := output_at entry space (offset := 8) (width := 2) (by omega) (by decide)
    change Writable s.place (s.place.output.base + 24#64 + 8#64) 2 at grant
    rw [BitVec.add_assoc] at grant
    exact grant
  exact (scopedPure entry past 84 4 (by decide)).append
    ((scopedPure entry _ 88 4 (by decide)).append
    ((scopedPure entry _ 92 4 (by decide)).append
    ((scopedPure entry _ 96 2 (by decide)).append
    ((scopedPure entry _ 98 4 (by decide)).append
    ((scopedWrite entry _ 102 4 8 (s.place.output.base + 24#64) (by decide) first).append
    ((scopedPure entry _ 106 2 (by decide)).append
    ((scopedPure entry _ 108 4 (by decide)).append
    ((scopedWrite entry _ 112 4 2 (s.place.output.base + 32#64) (by decide) last).append
    ((scopedPure entry _ 116 2 (by decide)).append
    ((scopedPure entry _ 118 2 (by decide)).append
    ((scopedPure entry _ 120 2 (by decide)).append
    ((scopedPure entry _ 122 4 (by decide)).append (scopedPure entry _ 126 2 (by decide))))))))))))))

theorem labelValid {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) :
    (⟨s.place.output.base + 8#64,16⟩ : Region).valid := by
  have room := space.2
  have cap := entry.outputGeometric.2
  have mapped := entry.native s.place.output (by simp)
  unfold NativeExtent at mapped
  unfold requiredCapacity at room
  change (s.place.output.base + 8#64).toNat + 16 ≤ 2 ^ 64
  rw [byteOffsetNat (entry.valid s.place.output (by simp)) (offset := 8) (by omega)]
  omega

theorem scopePublish {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) (past : List Event) :
    Scoped s past (publishTrace s.place) := by
  have first : Writable s.place (s.place.output.base + 8#64) 8 :=
    .inr (.inl ⟨space, ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩⟩)
  have last : Writable s.place (s.place.output.base + 16#64) 8 := by
    have grant := containsOffset (labelValid entry space) (offset := 8) (width := 8) (by change 16 ≤ 16; decide) (by decide)
    change (⟨s.place.output.base + 8#64,16⟩ : Region).contains (s.place.output.base + 8#64 + 8#64) 8 at grant
    rw [BitVec.add_assoc] at grant
    exact .inr (.inl ⟨space,grant⟩)
  exact (scopedPure entry past 418 4 (by decide)).append
    ((scopedPure entry _ 422 2 (by decide)).append
    ((scopedPure entry _ 424 2 (by decide)).append
    ((scopedWrite entry _ 426 4 8 (s.place.output.base + 8#64) (by decide) first).append
    ((scopedWrite entry _ 430 4 8 (s.place.output.base + 16#64) (by decide) last).append
    ((scopedPure entry _ 434 2 (by decide)).append (scopedPure entry _ 436 2 (by decide)))))))

theorem frameScope {s : Invocation} (entry : Entry rawImage s) {after : Cursor s} {trace : List Event}
    (run : FrameReplay s after trace) : Scoped s [] trace := by
  rcases run.schedule with ⟨_, refusal⟩ | ⟨success, inside, packets, complete, loop, overall⟩
  · rw [refusal]
    exact scopeRefusal entry
  · have space : ProducesOutput s.place :=
      ⟨Nat.le_of_not_gt (fun small => success (.inl small)), Nat.le_of_not_gt (fun short => success (.inr short))⟩
    have gates := scopeCapacity entry []
    have identifier := scopeIdentifier entry space ([] ++ capacityTrace s.place)
    have rounds := scopeLoop entry space (([] ++ capacityTrace s.place) ++ beginTrace s.place) loop
    have published := scopePublish entry space ((([] ++ capacityTrace s.place) ++ beginTrace s.place) ++ inside)
    have saved := (((capacityFrameWritten s.place).extend (beginTrace s.place)).extend inside).extend (publishTrace s.place)
    have restore := scopeRestore entry _ saved
    rw [overall, wholeSuccessTrace]
    have scopes := (((gates.append identifier).append (by simpa only [List.append_assoc] using rounds)).append
      (by simpa only [List.append_assoc] using published))
    have all := scopes.append (by simpa only [List.nil_append, List.append_assoc] using restore)
    simpa only [List.append_assoc] using all

end Snappy.FrameCompress.RISCV64
