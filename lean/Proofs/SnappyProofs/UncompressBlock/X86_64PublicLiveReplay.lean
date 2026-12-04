import SnappyProofs.UncompressBlock.X86_64PublicLiveStep
import SnappyProofs.UncompressBlock.X86_64PublicLiveControl

namespace Snappy.UncompressBlock.X86_64

open X86

/-- Only the live entry registers and the borrowed scalar memory are required
to agree. The complete incoming destination and unrelated CPU state may vary. -/
structure LiveCallEq (left right : CallState) : Prop where
  code : left.cpu.rip = right.cpu.rip
  source : left.cpu.regs.rdi = right.cpu.regs.rdi
  dest : left.cpu.regs.rsi = right.cpu.regs.rsi
  stack : left.cpu.regs.rsp = right.cpu.regs.rsp
  borrowed : agreeOn (PublicRead left.cpu) left.cpu.mem right.cpu.mem

private theorem fetchedSite {base : Val} {cpu : Cpu} {site : Site}
    (fetched : fetch base cpu = some site) : siteAt (cpu.rip - base).toNat = some site := by
  unfold fetch at fetched
  cases located : siteAt (cpu.rip - base).toNat with
  | none =>
    rw [located] at fetched
    cases fetched
  | some found =>
    rw [located] at fetched
    simp [guard] at fetched
    split at fetched
    · rw [Option.some.inj fetched]
    · contradiction

private theorem hasInstruction {initial : CallState} (entry : CallEntry initial)
    {before after : Cpu} {event : List Access}
    (atReturn : before.rip = callerLink initial.cpu) (step : Retired initial.cpu.rip event before after) : False := by
  obtain ⟨site, known, loc, _, _⟩ := step.selected
  have width := site_within known
  have positive : 0 < site.bytes.length := by
    have nonempty : sites.all (fun row => 0 < row.bytes.length) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp nonempty site known)
  exact entry.stackReturnOutside ⟨site.offset, by omega, atReturn.symm.trans loc⟩

private theorem readAfterSharedWrite {oldLeft oldRight nextLeft nextRight : Mem}
    {updates : List (Val × BitVec 8)} {address : Val}
    (left : nextLeft.bytes = updates ++ oldLeft.bytes) (right : nextRight.bytes = updates ++ oldRight.bytes)
    (wasKnown : oldLeft.read address = oldRight.read address ∨ address ∈ updates.map Prod.fst) :
    nextLeft.read address = nextRight.read address := by
  unfold Mem.read at *
  rw [left, right, List.find?_append, List.find?_append]
  cases found : updates.find? (fun cell => cell.1 == address)
  · rcases wasKnown with before | now
    · exact before
    · obtain ⟨cell, existsCell, same⟩ := List.mem_map.mp now
      have absent := List.find?_eq_none.mp found cell existsCell
      simp [same] at absent
  · rfl

private theorem readOutsideWrite {old next : Mem} {updates : List (Val × BitVec 8)} {address : Val}
    (current : next.bytes = updates ++ old.bytes) (outside : address ∉ updates.map Prod.fst) :
    next.read address = old.read address := by
  unfold Mem.read
  rw [current, List.find?_append]
  have absent : updates.find? (fun cell => cell.1 == address) = none := by
    apply List.find?_eq_none.mpr
    intro cell member
    have diff : cell.1 ≠ address := fun same => outside (List.mem_map.mpr ⟨cell, member, same⟩)
    simp [diff]
  rw [absent]
  rfl

private theorem returnInstruction (instruction : Instr) (isReturn : instruction.op = .ret) :
    instruction = ⟨.ret, instruction.len⟩ := by
  obtain ⟨op, len⟩ := instruction
  change op = .ret at isReturn
  subst op
  rfl

private theorem endRip {initial : CallState} (entry : CallEntry initial) {before : Cpu} {len : Nat}
    (running : before.ms = none) (stack : before.regs.rsp = initial.cpu.regs.rsp)
    (word : before.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu) :
    (step ⟨.ret, len⟩ before).rip = callerLink initial.cpu := by
  have loaded : before.readMem .q (before.regs.get .rsp) = callerLink initial.cpu := by
    simpa only [Cpu.readMem, Regs.get, stack] using word
  simp [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, loaded, entry.stackReturnCanonical, Cpu.setReg]

private theorem replayLive {initial : CallState} (entry : CallEntry initial)
    {beforeLeft finalLeft : Cpu} {leftTrace : List (List Access)}
    (left : Traced initial.cpu.rip leftTrace beforeLeft finalLeft)
    (returnedLeft : finalLeft.rip = callerLink initial.cpu)
    {beforeRight finalRight : Cpu} {rightTrace : List (List Access)}
    (right : Traced initial.cpu.rip rightTrace beforeRight finalRight)
    (returnedRight : finalRight.rip = callerLink initial.cpu)
    (related : LiveAgreement (liveFields (beforeLeft.rip - initial.cpu.rip).toNat) beforeLeft beforeRight)
    (stack : beforeLeft.regs.rsp = initial.cpu.regs.rsp)
    (returnWord : beforeLeft.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu)
    {prior : List Val} (readable : agreeOn (fun a => PublicRead initial.cpu a ∨ a ∈ prior) beforeLeft.mem beforeRight.mem)
    (readScope : ScopedReads initial.cpu prior leftTrace)
    (writes : ∀ a ∈ allWrites leftTrace, OutputByte initial.cpu a) :
    leftTrace = rightTrace := by
  induction left generalizing beforeRight finalRight rightTrace prior with
  | done =>
    cases right with
    | done => rfl
    | next first _ => exact False.elim (hasInstruction entry (related.1.symm.trans returnedLeft) first)
  | @next event tail beforeLeft afterLeft finalLeft first rest ih =>
    cases right with
    | done => exact False.elim (hasInstruction entry (related.1.trans returnedRight) first)
    | @next other more beforeRight afterRight finalRight second following =>
      obtain ⟨site, fetchedLeft, effectLeft, eventLeft⟩ := first.actual
      obtain ⟨otherSite, fetchedRight, effectRight, eventRight⟩ := second.actual
      have locatedLeft := fetchedSite fetchedLeft
      have locatedRight := fetchedSite fetchedRight
      rw [← related.1] at locatedRight
      have sameSite := Option.some.inj (locatedLeft.symm.trans locatedRight)
      subst otherSite
      unfold siteAt at locatedLeft
      have member := List.mem_of_find?_eq_some locatedLeft
      have offset : site.offset = (beforeLeft.rip - initial.cpu.rip).toNat := by
        have matched := List.find?_some locatedLeft
        change (site.offset == (beforeLeft.rip - initial.cpu.rip).toNat) = true at matched
        exact beq_iff_eq.mp matched
      have pc : beforeLeft.rip = initial.cpu.rip + BitVec.ofNat 64 site.offset := by
        rw [offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm initial.cpu.rip, BitVec.sub_add_cancel]
      cases readScope with
      | next legal nextScope =>
        let shadow := { beforeRight with mem := beforeLeft.mem }
        have bridge : ValuesAgree (liveFields site.offset) beforeLeft shadow := by
          rw [offset]
          intro f listed
          cases f <;> exact related.2.2 _ listed
        have shLive : shadow.ms = none := second.running
        have active : (step site.instruction beforeLeft).ms = none := by rw [effectLeft]; exact first.live
        obtain ⟨accessSame, execution⟩ :=
          rowTransfer (right := shadow) member related.1 rfl first.running shLive bridge active
        have actualRight : site.accesses shadow = site.accesses beforeRight := access_mem_eq _ _ _
        have equalRow : event = other := eventLeft.trans (accessSame.trans (actualRight.trans eventRight.symm))
        have sameReads : SameReadBytes site shadow beforeRight.mem := by
          intro access occurrence isRead i inside
          have included : access ∈ event := by rwa [eventLeft, accessSame]
          rcases legal access included isRead i inside with borrowed | written
          · exact readable _ (.inl borrowed.public)
          · exact readable _ (.inr written.2)
        obtain ⟨erased, updates, logShadow, logRight⟩ := step_same_reads site shadow beforeRight.mem member shLive sameReads
        have afterRightExact : afterRight = { (step site.instruction shadow) with mem := afterRight.mem } := by
          apply erase_mem_eq
          simpa only [← effectRight] using erased
        have nextAgreement : LiveAgreement (neededAfter site) afterLeft afterRight := by
          rw [afterRightExact, ← effectLeft]
          refine ⟨execution.registers.1, execution.registers.2.1, ?_⟩
          intro f listed
          cases f <;> exact execution.registers.2.2 _ listed
        have logLeft : afterLeft.mem.bytes = updates ++ beforeLeft.mem.bytes := by
          rw [← effectLeft, execution.memory, logShadow]
        have newRight : afterRight.mem.bytes = updates ++ beforeRight.mem.bytes := by
          simpa only [← effectRight] using logRight
        obtain ⟨oldUpdates, oldLog, oldWritten⟩ := first.write_history
        have sameUpdates := List.append_inj_left' (oldLog.symm.trans logLeft) rfl
        rw [sameUpdates] at oldWritten
        have nextReadable : agreeOn (fun a => PublicRead initial.cpu a ∨ a ∈ prior ++ writeAddresses event)
            afterLeft.mem afterRight.mem := by
          intro a grant
          apply readAfterSharedWrite logLeft newRight
          rcases grant with borrowed | known
          · exact .inl (readable a (.inl borrowed))
          · rcases List.mem_append.mp known with earlier | newer
            · exact .inl (readable a (.inr earlier))
            · exact .inr ((oldWritten a).mp newer)
        have nextReturn : afterLeft.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu := by
          rw [← returnWord]
          apply Mem.readN_congr
          intro i inside
          apply readOutsideWrite logLeft
          intro written
          have observed := (oldWritten _).mpr written
          have owns := writes _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, observed⟩)
          exact entry.outputSeparate _ owns (.inr (.inr (.inr (.inr ⟨i, inside, rfl⟩))))
        by_cases terminal : site.instruction.op = .ret
        · have afterReturn : afterLeft.rip = callerLink initial.cpu := by
            rw [← effectLeft]
            rw [returnInstruction site.instruction terminal]
            exact endRip entry first.running stack returnWord
          cases rest with
          | done =>
            cases following with
            | done => rw [equalRow]
            | next extra _ => exact False.elim (hasInstruction entry (nextAgreement.1.symm.trans afterReturn) extra)
          | next extra _ => exact False.elim (hasInstruction entry afterReturn extra)
        · have checked := List.all_eq_true.mp validLiveRows site member
          have supports := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).1
          obtain ⟨target, toSite, arrived⟩ := successorAddress supports pc first.running first.live effectLeft.symm terminal
          obtain ⟨within, includes⟩ := successorNeeded member toSite
          have nextMatch : LiveAgreement (liveFields (afterLeft.rip - initial.cpu.rip).toNat) afterLeft afterRight := by
            rw [liveFieldsAtAddress within arrived]
            exact ⟨nextAgreement.1, nextAgreement.2.1, ValuesAgree.restrict nextAgreement.2.2 includes⟩
          have sameStack := first.stack_unchanged (fun s fetched => by
            have identical := Option.some.inj (fetchedLeft.symm.trans fetched)
            exact identical ▸ terminal)
          have tailWrites (a : Val) (present : a ∈ allWrites tail) : OutputByte initial.cpu a := by
            apply writes
            simpa only [allWrites, List.flatMap_cons] using List.mem_append_right (writeAddresses event) present
          have next := ih returnedLeft following returnedRight nextMatch (sameStack.trans stack) nextReturn
            nextReadable nextScope tailWrites
          rw [equalRow, next]

theorem publicTraceOfLiveCalls {left right : CallState} {endLeft endRight : Cpu}
    {traceLeft traceRight : List (List Access)}
    (entryLeft : CallEntry left) (entryRight : CallEntry right) (matching : LiveCallEq left right)
    (runLeft : Completed left endLeft traceLeft) (runRight : Completed right endRight traceRight) :
    traceLeft = traceRight := by
  have resultLeft := completed_correct entryLeft runLeft
  have equalReturn : callerLink right.cpu = callerLink left.cpu := by
    unfold callerLink
    rw [← matching.stack]
    symm
    apply Mem.readN_congr
    intro i within
    exact matching.borrowed _ (.inr (.inr (.inr ⟨i, within, rfl⟩)))
  have admitted : LiveAgreement (liveFields (left.cpu.rip - left.cpu.rip).toNat) left.cpu right.cpu := by
    refine ⟨matching.code, entryLeft.running.trans entryRight.running.symm, ?_⟩
    intro field listed
    rw [BitVec.sub_self] at listed
    change field ∈ liveFields 0 at listed
    have reg := List.contains_iff_mem.mp (List.all_eq_true.mp entryLiveFields field listed)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at reg
    rcases reg with rfl | rfl | rfl
    · exact matching.source
    · exact matching.dest
    · exact matching.stack
  have publicCells : agreeOn (fun a => PublicRead left.cpu a ∨ a ∈ ([] : List Val)) left.cpu.mem right.cpu.mem := by
    intro a available
    exact matching.borrowed a (by simpa using available)
  have other : Traced left.cpu.rip traceRight right.cpu endRight := matching.code.symm ▸ runRight.1
  exact replayLive entryLeft runLeft.1 runLeft.2 other (runRight.2.trans equalReturn) admitted rfl rfl
    publicCells resultLeft.reads (completed_writes_owned entryLeft runLeft)

end Snappy.UncompressBlock.X86_64
