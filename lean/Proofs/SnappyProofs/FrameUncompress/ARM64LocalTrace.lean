import SnappyProofs.FrameUncompress.ARM64NativeOwnership

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access AccessKind)

structure LocalAccess where
  kind : AccessKind
  offset : Nat
  bytes : Nat

def LocalAccess.atStack (localAccess : LocalAccess) (stack : Addr) : Access :=
  ⟨localAccess.kind, stack + BitVec.ofNat 64 localAccess.offset, localAccess.bytes⟩

def localTrace (code stack : Addr) (schedule : List (Nat × List LocalAccess)) : List Access :=
  schedule.flatMap fun (site, actions) =>
    ⟨.fetch, code + BitVec.ofNat 64 (4 * site), 4⟩ :: actions.map (·.atStack stack)

theorem localTraceGrants {origin : Invocation} {rows : List Row} {sp : Addr}
    {schedule : List (Nat × List LocalAccess)} (entry : Entry origin)
    (stack : sp = (frameRegion origin).base)
    (trace : NativeTrace rows = localTrace origin.code sp schedule)
    (grants : ∀ site ∈ schedule, ∀ access ∈ site.2, 0 < access.bytes ∧ access.offset + access.bytes ≤ 144) :
    NativeGrants origin rows := by
  intro event seen
  rw [trace] at seen
  obtain ⟨⟨pc, accesses⟩, scheduled, found⟩ := List.mem_flatMap.mp seen
  simp only [List.mem_cons, List.mem_map] at found
  rcases found with rfl | ⟨access, slot, rfl⟩
  · constructor <;> intro impossible <;> cases impossible
  · obtain ⟨positive, fits⟩ := grants _ scheduled access slot
    have within : (frameRegion origin).contains
        ⟨(access.atStack sp).base, (access.atStack sp).bytes⟩ := by
      rw [stack]
      exact frameWindow entry fits positive
    exact ⟨fun _ => .inr (.inl within), fun _ => ⟨frameRegion origin, by simp [mutableRegions], within⟩⟩

end Snappy.FrameUncompress.ARM64
