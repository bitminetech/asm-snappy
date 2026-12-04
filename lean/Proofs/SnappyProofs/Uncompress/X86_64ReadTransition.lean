import SnappyProofs.Uncompress.X86_64InvokeReader

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState)
open Snappy.GetUncompressedLength.X86_64 (prefixState)

theorem entry_slices {s : Invocation} (entry : Entry s) (cursor fuel : Nat) (stop : cursor + fuel = 10) :
    Path s.place.code ((List.range' cursor fuel).map (prefixEvents s.place))
      (prefixState s.cpu cursor) (prefixState s.cpu 10) := by
  induction fuel generalizing cursor with
  | zero =>
    have last : cursor = 10 := by omega
    subst cursor
    exact .done _
  | succ fuel ih =>
    have within : cursor < 10 := by omega
    rw [List.range'_succ, List.map_cons]
    exact .step (prefixRetires entry ⟨cursor, within⟩) (ih (cursor+1) (by omega))

theorem prefix_wrapper_image {s : Invocation} (entry : Entry s) (i : Fin 11) :
    ImageLoaded s.place.code (prefixState s.cpu i.val).mem := by
  rw [(prefixSnapshot entry i).2.2.2.2]
  intro site member
  have setup (word : Nat × Val) (present : word ∈ prefixWrites s i.val) : word.1 + 8 ≤ 56 :=
    setupBounds s word (List.mem_of_mem_take present)
  exact (image_after_stack entry (memory := s.cpu.mem) setup entry.layout.wrapperValid
    (entry.stackSeparate s.place.wrapperCode (by simp)) site.offset site.bytes.length
    (siteFits site member).1).trans (entry.wrapperImage site member)

def frontTrace (s : Invocation) : List (List Access) := (List.range' 0 10).map (prefixEvents s.place) ++
  [[⟨.fetch, s.place.code + 36#64, 5⟩, ⟨.write, s.place.frame, 8⟩]]

theorem replay_prefix {s : Invocation} (entry : Entry s) :
    Path s.place.code (frontTrace s) s.cpu (readerStart s).cpu := by
  let before := prefixState s.cpu 10
  obtain ⟨live, pc, _, stack, _⟩ := prefixSnapshot entry ⟨10, by decide⟩
  have linked : before.regs.rsp - 8#64 = s.place.frame := by
    change (prefixState s.cpu 10).regs.rsp = _ at stack
    simp [before, stack, Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have atCall : before.rip = s.place.code + 36#64 := pc
  have row : observes readerCall readerCall.len before =
      [⟨.fetch, s.place.code + 36#64, 5⟩, ⟨.write, s.place.frame, 8⟩] := by
    simp [observes, readerCall, Snappy.GetUncompressedLength.X86_64.observes,
      Snappy.ReadLength.X86_64.instrAccesses, atCall, linked]
  unfold frontTrace
  apply (entry_slices entry 0 10 (by decide)).append
  rw [← row]
  exact .step (retireAt checked_control.1 (prefix_wrapper_image entry ⟨10, by decide⟩)
    atCall live (setupWords entry).1 rfl) (.done _)

structure ReadTransition (s : Invocation) (finish : CallState) (count : Nat) (trace : List (List Access)) : Prop where
  live : Snappy.ReadLength.X86_64.callRuns (readerStart s) finish count trace
  bounded : count ≤ 89
  reference : Snappy.ReadLength.X86_64.callReference (readerStart s) finish
  footprint : Snappy.ReadLength.X86_64.callFootprint (readerStart s) finish trace
  abi : Snappy.ReadLength.X86_64.callABI (readerStart s) finish
  effects : Snappy.ReadLength.X86_64.callEffects (readerStart s) finish

theorem invoke_reader (verified : SnappyProofs.Equal Snappy.ReadLength.X86_64.contract)
    {s : Invocation} (entry : Entry s) :
    ∃ finish count trace, ReadTransition s finish count trace ∧
      Path s.place.code (frontTrace s ++ trace) s.cpu finish.cpu := by
  obtain ⟨finish, count, trace, actual⟩ := verified.terminates (readerStart s) (entryForReader entry)
  obtain ⟨bound, reference, footprint, abi, effects⟩ := verified.correct (entryForReader entry) actual
  exact ⟨finish, count, trace, ⟨actual, bound, reference, footprint, abi, effects⟩,
    (replay_prefix entry).append (link_reader entry.layout actual.2.2.2.2.2)⟩

end Snappy.Uncompress.X86_64
