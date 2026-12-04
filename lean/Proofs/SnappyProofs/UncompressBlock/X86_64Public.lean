import SnappyProofs.UncompressBlock.X86_64ControlPair
import SnappyProofs.UncompressBlock.X86_64PublicRead

namespace Snappy.UncompressBlock.X86_64

open X86

set_option maxHeartbeats 3000000 in
private theorem public_replay {left right : CallState}
    (entryA : CallEntry left) (entryB : CallEntry right)
    (equiv : PublicEquivalent left right)
    {a b finalA finalB : Cpu} {traceA traceB : List (List Access)} {priorA priorB : List Val}
    (leftPath : Traced left.cpu.rip traceA a finalA) (rightPath : Traced right.cpu.rip traceB b finalB)
    (returnA : finalA.rip = callerLink left.cpu) (returnB : finalB.rip = callerLink right.cpu)
    (matched : MatchedControl left.cpu.rip a b)
    (stableA : CellsUnchangedOutsideOutput left.cpu a) (stableB : CellsUnchangedOutsideOutput right.cpu b)
    (allowedA : ScopedReads left.cpu priorA traceA) (allowedB : ScopedReads right.cpu priorB traceB)
    (ownedA : ∀ address ∈ allWrites traceA, OutputByte left.cpu address)
    (ownedB : ∀ address ∈ allWrites traceB, OutputByte right.cpu address)
    (tape : metadataTrace left.cpu traceA = metadataTrace right.cpu traceB) :
    traceA = traceB := by
  have sameBase : left.cpu.rip = right.cpu.rip := by
    have equal := congrArg Cpu.rip equiv.environment
    exact equal
  induction leftPath generalizing b finalB traceB priorA priorB with
  | done current =>
    cases rightPath with
    | done => rfl
    | next retired _ =>
      exact (cannot_resume_at_link entryB ((controlView_rip matched.view).symm.trans
        (returnA.trans equiv.link)) retired).elim
  | @next eventA suffixA beforeA nextA finalA retiredA laterA ih =>
    cases rightPath with
    | done =>
      exact (cannot_resume_at_link entryA ((controlView_rip matched.view).trans
        (returnB.trans equiv.link.symm)) retiredA).elim
    | @next eventB suffixB beforeB nextB finalB retiredB laterB =>
      obtain ⟨siteA, knownA, pcA, firstAccess, machineA⟩ := retiredA.selected
      obtain ⟨siteB, knownB, pcB, secondAccess, machineB⟩ := retiredB.selected
      have liveOffset : siteA.offset = siteB.offset := by
        have now := controlView_rip matched.view
        rw [pcA, pcB, ← sameBase] at now
        have pure := congrArg BitVec.toNat ((BitVec.add_right_inj left.cpu.rip).mp now)
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := public_offset_fits knownA; omega : siteA.offset < 2 ^ 64),
          Nat.mod_eq_of_lt (by have := public_offset_fits knownB; omega : siteB.offset < 2 ^ 64)] using pure
      have sameSite : siteA = siteB := by
        have atA := public_site_lookup siteA knownA
        rw [liveOffset] at atA
        exact Option.some.inj (atA.symm.trans (public_site_lookup siteB knownB))
      subst siteB
      have sameEvent : eventA = eventB :=
        firstAccess.trans ((accesses_control siteA knownA matched.view).trans secondAccess.symm)
      have rightAccess := sameEvent.trans secondAccess
      have retiredSame : Retired right.cpu.rip eventA b nextB := sameEvent.symm ▸ retiredB
      rw [← sameEvent] at allowedB tape ownedB ⊢
      cases allowedA with
      | next scopeA continuedA =>
        cases allowedB with
        | next scopeB continuedB =>
          have eventLength : (metadataEvent left.cpu eventA).length = (metadataEvent right.cpu eventA).length := by
            have readA := packet left.cpu beforeA siteA knownA pcA
            have readB := packet right.cpu b siteA knownB pcB
            rw [← firstAccess] at readA
            rw [← rightAccess] at readB
            rw [readA, readB]
            cases dataSite siteA.offset <;> rfl
          change metadataEvent left.cpu eventA ++ metadataTrace left.cpu suffixA =
            metadataEvent right.cpu eventA ++ metadataTrace right.cpu suffixB at tape
          have sameRead := List.append_inj_left tape eventLength
          have nextTape := List.append_inj_right tape eventLength
          have stepEq := matched.step siteA knownA (public_offset_fits knownA) pcA retiredA.running
            (read_values entryA entryB equiv stableA stableB knownA pcA pcB
              firstAccess rightAccess scopeA scopeB sameRead)
          rw [← machineA, ← machineB] at stepEq
          have afterA := after_retired_preserves stableA retiredA
            (fun address belongs => ownedA address (List.mem_append_left _ belongs))
          have afterB := after_retired_preserves stableB retiredSame
            (fun address belongs => ownedB address (List.mem_append_left _ belongs))
          have rest := ih laterB returnA returnB stepEq afterA afterB continuedA continuedB
            (fun address belongs => ownedA address (List.mem_append_right _ belongs))
            (fun address belongs => ownedB address (List.mem_append_right _ belongs)) nextTape
          rw [rest]

theorem public_trace {left right : CallState} {finalA finalB : Cpu} {traceA traceB : List (List Access)}
    (entryA : CallEntry left) (entryB : CallEntry right) (equiv : PublicEquivalent left right)
    (callA : Completed left finalA traceA) (callB : Completed right finalB traceB) :
    traceA = traceB := by
  have resultA := completed_correct entryA callA
  have resultB := completed_correct entryB callB
  have metadata : metadataTrace left.cpu traceA = metadataTrace right.cpu traceB :=
    resultA.metadata.trans ((congrArg metadataTape equiv.encoding).trans resultB.metadata.symm)
  exact public_replay entryA entryB equiv callA.1 callB.1 callA.2 callB.2
    (.initial equiv.environment) (.of_memory rfl) (.of_memory rfl) resultA.reads resultB.reads
    (completed_writes_owned entryA callA) (completed_writes_owned entryB callB) metadata

end Snappy.UncompressBlock.X86_64
