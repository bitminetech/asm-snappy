import SnappyProofs.ReadLength.X86_64Memory
import SnappyProofs.ReadLength.X86_64Frame
import SnappyProofs.ReadLength.PublicPreamble

namespace Snappy.ReadLength.X86_64
open X86 SnappyProofs

private theorem expectedCompletes {s : CallState} (entry : callEntry s) :
    let t : CallState := ⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩
    callRuns s t (expectedTrace s).length (expectedTrace s) ∧ callReference s t ∧ callABI s t := by
  have canonicalReturn : plausibleReturn s.cpu = true := by
    unfold plausibleReturn
    rw [entry.stackAddress]
    exact entry.returnCanonical
  have count : (s.cpu.mem.readSize .q (s.cpu.regs.rdi + 8#64)).toNat = s.call.bytes.length := by
    rw [entry.descriptorAddress]
    exact entry.count
  have bytes : ∀ j b, s.call.bytes[j]? = some b →
      s.cpu.mem.read (s.cpu.mem.readSize .q s.cpu.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec := by
    rw [entry.descriptorAddress, entry.inputAddress]
    exact entry.bytes
  have stackApart : returnWordApart s.cpu.regs.rsp s.cpu.regs.rsi := by
    rw [entry.stackAddress, entry.outputAddress]
    exact separatedStack entry
  have codeApart : outputImageApart s.call.codeBase s.cpu.regs.rsi := by
    rw [entry.outputAddress]
    exact separatedImage entry
  have loops : canonical (s.call.codeBase + 15#64) = true := canonicalOffset entry (offset := 15) (by decide)
  have group : canonical (s.call.codeBase + 38#64) = true := canonicalOffset entry (offset := 38) (by decide)
  have success : canonical (s.call.codeBase + 63#64) = true := canonicalOffset entry (offset := 63) (by decide)
  have corrupt : canonical (s.call.codeBase + 73#64) = true := canonicalOffset entry (offset := 73) (by decide)
  have path := invocation_fetched s.call.codeBase s.cpu s.call.bytes entry.image entry.running entry.pc
    loops group success corrupt canonicalReturn count bytes codeApart stackApart
  rw [entry.descriptorAddress, entry.inputAddress, entry.outputAddress, entry.stackAddress] at path
  obtain ⟨live, returned, sp, outcome⟩ := execute_result s.call.codeBase s.cpu s.call.bytes
    entry.running entry.pc loops group success corrupt canonicalReturn count bytes stackApart
  rw [entry.stackAddress] at returned
  rw [entry.outputAddress] at outcome
  exact ⟨⟨rfl, rfl, rfl, live, returned, path⟩, outcome, path.preserveFrame, sp, returned⟩

private theorem runsExpected {s t : CallState} {n : Nat} {trace : List (List Access)}
    (entry : callEntry s) (run : callRuns s t n trace) :
    t = ⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩ ∧
      trace = expectedTrace s ∧ n = (expectedTrace s).length := by
  let known : CallState := ⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩
  have expected := (expectedCompletes entry).1
  obtain ⟨placement, grants, size, _, returned, path⟩ := run
  have outside := callerOutside entry
  have actualEnd : fetch s.call.codeBase t.cpu = none :=
    fetch_outside (returned.symm ▸ outside)
  have expectedEnd : fetch s.call.codeBase known.cpu = none :=
    fetch_outside (expected.2.2.2.2.1.symm ▸ outside)
  obtain ⟨cpu, events⟩ := path.unique expected.2.2.2.2.2 actualEnd expectedEnd
  refine ⟨?_, events, size.symm.trans (congrArg List.length events)⟩
  cases t
  cases placement
  cases grants
  cases cpu
  rfl

private theorem tracesPublic {a b : CallState} (pub : publicEq a b) :
    expectedTrace a = expectedTrace b := by
  obtain ⟨code, desc, input, output, stack, _, preamble, _⟩ := pub
  have result : SnappyReference.readLength a.call.bytes = SnappyReference.readLength b.call.bytes := by
    rw [← Snappy.ReadLength.reference_take_five a.call.bytes,
      ← Snappy.ReadLength.reference_take_five b.call.bytes, preamble]
  unfold expectedTrace invocationEvents
  rw [code, desc, input, output, stack, result,
    ← loopEvents_take _ _ 5 0 a.call.bytes, ← loopEvents_take _ _ 5 0 b.call.bytes, preamble]

private theorem outcomesAgree {a b l r : CallState}
    (pub : publicEq a b) (wl : l.call = a.call) (wr : r.call = b.call)
    (left : callReference a l) (right : callReference b r) : sameOutcome l r := by
  obtain ⟨_, _, _, output, _, _, preamble, _⟩ := pub
  have reference : SnappyReference.readLength a.call.bytes = SnappyReference.readLength b.call.bytes := by
    rw [← Snappy.ReadLength.reference_take_five a.call.bytes,
      ← Snappy.ReadLength.reference_take_five b.call.bytes, preamble]
  unfold callReference at left right
  rw [reference] at left
  unfold sameOutcome
  rw [wl, wr, output]
  cases h : SnappyReference.readLength b.call.bytes with
  | none =>
    simp only [h] at left right
    refine ⟨left.1.trans right.1.symm, fun zero => ?_⟩
    have illegal : (2 : Val) ≠ 0 := by decide +kernel
    exact (illegal (left.1.symm.trans zero)).elim
  | some result =>
    obtain ⟨value, used⟩ := result
    simp only [h] at left right
    obtain ⟨statusL, writeL⟩ := left
    obtain ⟨statusR, writeR⟩ := right
    rw [output] at writeL
    refine ⟨statusL.trans statusR.symm, fun _ => ?_⟩
    rw [writeL, writeR]
    exact samePublishedWords _ _ _ _ _

theorem proveEqual : SnappyProofs.Equal contract := by
  constructor
  · intro s entry
    exact ⟨⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩,
      (expectedTrace s).length, expectedTrace s, (expectedCompletes entry).1⟩
  · intro s t n trace entry run
    obtain ⟨state, events, count⟩ := runsExpected entry run
    obtain ⟨_, result, abi⟩ := expectedCompletes entry
    rw [← state] at result abi
    obtain ⟨_, grants, _, running, _, path⟩ := run
    have frames := path.preserveFrame
    have segmentFS := congrArg (fun view => view.2.2.2.2.2.2.2.2.2.2.2.2.1) frames
    have segmentGS := congrArg (fun view => view.2.2.2.2.2.2.2.2.2.2.2.2.2) frames
    have control := congrArg (fun view => view.2.2.2.2.2.2.2.2.2.2.2.1) frames
    exact ⟨count.symm ▸ invocationEvents_length _ _ _ _ _ _, result,
      ⟨events.symm ▸ traceSafe entry, preservedMemory entry result⟩, abi,
      running, grants, segmentFS, segmentGS, control⟩
  · intro a b l r n m et ft ea eb pub left right
    obtain ⟨_, le, ls⟩ := runsExpected ea left
    obtain ⟨_, re, rs⟩ := runsExpected eb right
    have events := tracesPublic pub
    exact ⟨ls.trans ((congrArg List.length events).trans rs.symm), le.trans (events.trans re.symm)⟩
  · intro a b l r n m et ft ea eb pub left right
    obtain ⟨la, le, ls⟩ := runsExpected ea left
    obtain ⟨rb, re, rs⟩ := runsExpected eb right
    obtain ⟨_, ll, _⟩ := expectedCompletes ea
    obtain ⟨_, rr, _⟩ := expectedCompletes eb
    rw [← la] at ll
    rw [← rb] at rr
    have events := tracesPublic pub
    exact ⟨ls.trans ((congrArg List.length events).trans rs.symm), le.trans (events.trans re.symm),
      outcomesAgree pub left.1 right.1 ll rr⟩

end Snappy.ReadLength.X86_64

theorem X86_64.snappy_read_length.equal :
    SnappyProofs.Equal Snappy.ReadLength.X86_64.contract :=
  Snappy.ReadLength.X86_64.proveEqual
