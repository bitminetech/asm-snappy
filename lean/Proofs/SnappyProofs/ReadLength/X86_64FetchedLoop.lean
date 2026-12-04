import SnappyProofs.ReadLength.X86_64Fetched

namespace Snappy.ReadLength.X86_64
open X86

/-- The loop's observable fetch and byte-read schedule depends only on the
candidate preamble bytes, source placement, and declared extent. -/
def loopEvents (base source : Val) : Nat → Nat → List UInt8 → List (List Access)
  | 0, _, _ => []
  | _fuel + 1, offset, [] => groupEvents base source offset (7 * offset) none
  | fuel + 1, offset, byte :: rest =>
    groupEvents base source offset (7 * offset) (some byte) ++
    if (fuel = 0 ∧ 16 ≤ byte.toNat) then [] else
      if byte.toNat < 128 then [] else loopEvents base source fuel (offset + 1) rest

set_option maxHeartbeats 2500000 in
theorem run_fetched_loop {base : Val} (fuel : Nat) (s : Cpu) (offset : Nat)
    (remaining : List UInt8) (initial : s.ms = none) (pc : s.rip = base + 15#64)
    (loopTarget : canonical (base + 15#64) = true)
    (groupTarget : canonical (base + 38#64) = true)
    (successTarget : canonical (base + 63#64) = true)
    (corruptTarget : canonical (base + 73#64) = true)
    (positive : 0 < fuel) (budget : offset + fuel = 5)
    (input : loopInput s offset remaining) (shift : s.regs.rcx.toNat = 7 * offset)
    (limit : s.regs.r8.toNat < 2 ^ (7 * offset))
    (image : ImageLoaded base s.mem) :
    let final := loopExecution base fuel s
    Path base (loopEvents base s.regs.rdx fuel offset remaining) s final := by
  induction fuel generalizing s offset remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cursor, size, bytes⟩ := input
    have offsetSmall : offset ≤ 4 := by omega
    have cursorBV : s.regs.r9 = BitVec.ofNat 64 offset :=
      BitVec.eq_of_toNat_eq (by rw [cursor, BitVec.toNat_ofNat]; omega)
    let next := executeGroup s
    obtain ⟨frame, result⟩ := execute_group s initial (by omega)
      (by rwa [pc])
      (by rw [pc, BitVec.add_assoc]; exact groupTarget)
      (by rw [pc, BitVec.add_assoc]; exact successTarget)
      (by rw [pc, BitVec.add_assoc]; exact corruptTarget)
    change groupFrame s next at frame
    change groupResult s next at result
    have retired := group_fetched image initial pc (by omega) loopTarget groupTarget successTarget corruptTarget
    change Path base _ s next at retired
    cases remaining with
    | nil =>
      have endSpan : ¬s.regs.r9.toNat < s.regs.r10.toNat := by simp [cursor, size]
      simp only [groupResult, ite_eq_right endSpan] at result
      rw [pc, BitVec.add_assoc] at result
      have stopped : next.rip ≠ base + 15#64 := fun eq =>
        diffOffset base 73#64 15#64 (by decide) (result.symm.trans eq)
      simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped]
      rw [ite_eq_right endSpan] at retired
      simpa only [loopEvents, cursor, shift] using retired
    | cons b rest =>
      have inSpan : s.regs.r9.toNat < s.regs.r10.toNat := by simp [cursor, size]
      have readByte : s.mem.read (s.regs.rdx + s.regs.r9) = b.toBitVec := by
        simpa only [cursorBV, Nat.add_zero] using bytes 0 b rfl
      have byteNat : (b.toBitVec.setWidth 64).toNat = b.toNat := by simp
      have fifth : s.regs.rcx = 28#64 ↔ fuel = 0 := by
        constructor
        · intro eq; rw [eq] at shift; change 28 = _ at shift; omega
        · intro zero; apply BitVec.eq_of_toNat_eq; change s.regs.rcx.toNat = 28; omega
      have decodeByte : UInt8.ofBitVec b.toBitVec = b := by cases b; rfl
      rw [ite_eq_left inSpan] at retired
      simp only [cursor, shift, readByte, decodeByte] at retired
      simp only [groupResult, ite_eq_left inSpan, readByte, byteNat, fifth, shift] at result
      obtain ⟨advanced, result⟩ := result
      have nextOffset : next.regs.r9.toNat = offset + 1 := by
        rw [advanced, BitVec.toNat_add, cursor]
        change (offset + 1) % 2 ^ 64 = offset + 1
        omega
      by_cases overflow : fuel = 0 ∧ 16 ≤ b.toNat
      · simp only [ite_eq_left overflow] at result
        rw [pc, BitVec.add_assoc] at result
        have stopped : next.rip ≠ base + 15#64 := fun eq =>
          diffOffset base 73#64 15#64 (by decide) (result.symm.trans eq)
        simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped,
          loopEvents, ite_eq_left overflow, List.append_nil]
        exact retired
      · simp only [ite_eq_right overflow] at result
        obtain ⟨value, result⟩ := result
        have combined : next.regs.r8.toNat =
            s.regs.r8.toNat + (b.toNat % 128) * 2 ^ (7 * offset) := by
          rw [value]
          exact (Snappy.ReadLength.combine_value _ _ offset offsetSmall limit).trans (by rw [byteNat])
        by_cases last : b.toNat < 128
        · simp only [ite_eq_left last] at result
          rw [pc, BitVec.add_assoc] at result
          have stopped : next.rip ≠ base + 15#64 := fun eq =>
            diffOffset base 63#64 15#64 (by decide) (result.symm.trans eq)
          simp only [loopExecution, show executeGroup s = next from rfl, ite_eq_right stopped,
            loopEvents, ite_eq_right overflow, ite_eq_left last, List.append_nil]
          exact retired
        · have remain : 0 < fuel := by omega
          simp only [ite_eq_right last] at result
          obtain ⟨back, advancedShift⟩ := result
          rw [pc] at back
          have smallerShift : next.regs.rcx.toNat = 7 * (offset + 1) := by
            rw [advancedShift, BitVec.toNat_add, shift]
            change (7 * offset + 7) % 2 ^ 64 = _
            omega
          have digit : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          have smallerBound : next.regs.r8.toNat < 2 ^ (7 * (offset + 1)) := by
            rw [combined]
            rcases (show offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨ offset = 4 by omega)
              with rfl | rfl | rfl | rfl | rfl <;> simp at limit ⊢ <;> omega
          obtain ⟨mem, live, source, count, output, stack⟩ := frame
          have smallerInput : loopInput next (offset + 1) rest := by
            refine ⟨nextOffset, by rw [count, size]; simp; omega, ?_⟩
            intro j b picked
            have read := bytes (j + 1) b picked
            rw [source, mem]
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using read
          have tail := ih next (offset + 1) rest live back
            remain (by omega) smallerInput smallerShift smallerBound (mem ▸ image)
          rw [source] at tail
          simp only [loopExecution, show executeGroup s = next from rfl, back, ite_true,
            loopEvents, ite_eq_right overflow, ite_eq_right last]
          exact joinPath retired tail

def invocationEvents (base descriptor data output stack : Val) (input : List UInt8) :
    List (List Access) :=
  entryEvents base descriptor ++ loopEvents base data 5 0 input ++
    epilogueEvents base output stack ((SnappyReference.readLength input).isSome)

set_option maxHeartbeats 3000000 in
/-- The actual byte-fetched leaf retires a schedule indexed by the
reference preamble and reaches the previously checked callable outcome. -/
theorem invocation_fetched (base : Val) (s : Cpu) (input : List UInt8)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base)
    (canonicalLoop : canonical (base + 15#64) = true)
    (canonicalGroup : canonical (base + 38#64) = true)
    (canonicalSuccess : canonical (base + 63#64) = true)
    (canonicalCorrupt : canonical (base + 73#64) = true)
    (canonicalReturn : plausibleReturn s = true)
    (count : (s.mem.readSize .q (s.regs.rdi + 8#64)).toNat = input.length)
    (bytes : ∀ j b, input[j]? = some b →
      s.mem.read (s.mem.readSize .q s.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec)
    (codeApart : outputImageApart base s.regs.rsi)
    (stackApart : returnWordApart s.regs.rsp s.regs.rsi) :
    Path base (invocationEvents base s.regs.rdi (s.mem.readSize .q s.regs.rdi)
      s.regs.rsi s.regs.rsp input) s (execute base s) := by
  let start := entered s
  let latest := loopExecution base 5 start
  obtain ⟨source, extent, zeroV, zeroS, zeroC, output, stack, loopPC, oldMem, running⟩ :=
    enter_effect s live
  have span : loopInput start 0 input := by
    refine ⟨by rw [zeroC]; rfl, by rw [extent, count, Nat.zero_add], ?_⟩
    intro j b h
    rw [oldMem, source, Nat.zero_add]
    exact bytes j b h
  have slot : start.rip = base + 15#64 := by rwa [pc] at loopPC
  have headPath := enter_fetched image pc live
  have loops := run_fetched_loop 5 start 0 input running slot canonicalLoop canonicalGroup
    canonicalSuccess canonicalCorrupt (by decide) (by decide) span
    (by rw [zeroS]; rfl) (by rw [zeroV]; decide) (oldMem ▸ image)
  rw [source] at loops
  obtain ⟨loopFrame, loopResult⟩ :=
    run_loop 5 start 0 input running slot canonicalLoop canonicalGroup
      canonicalSuccess canonicalCorrupt (by decide) (by decide) span
      (by rw [zeroS]; rfl) (by rw [zeroV]; decide)
  obtain ⟨preserved, latestLive, _, _, output', stack'⟩ := loopFrame
  have memBefore : latest.mem = s.mem := preserved.trans oldMem
  have spBefore : latest.regs.rsp = s.regs.rsp := stack'.trans stack
  have outBefore : latest.regs.rsi = s.regs.rsi := output'.trans output
  have imageBefore : ImageLoaded base latest.mem := memBefore ▸ image
  have validReturn : plausibleReturn latest = true := by
    simpa only [plausibleReturn, spBefore, memBefore] using canonicalReturn
  have first := joinPath headPath loops
  change Path base _ s (finish base latest)
  unfold invocationEvents
  rw [← Snappy.ReadLength.scan_result]
  rw [zeroV] at loopResult
  change (match Snappy.ReadLength.scan 5 0 input with
    | none => latest.rip = base + 73#64
    | some (value, suffix) => latest.rip = base + 63#64 ∧
      latest.regs.r8.toNat = value ∧ latest.regs.r9.toNat = 0 + (input.length - suffix.length)) at loopResult
  cases reference : Snappy.ReadLength.scan 5 0 input with
  | none =>
    simp only [reference] at loopResult
    have suffix := corrupt_fetched imageBefore loopResult latestLive validReturn
    rw [spBefore, outBefore] at suffix
    exact joinPath first suffix
  | some pair =>
    obtain ⟨n, remaining⟩ := pair
    simp only [reference] at loopResult
    have suffix := success_fetched imageBefore loopResult.1 latestLive validReturn
      (outBefore ▸ codeApart) (spBefore ▸ outBefore ▸ stackApart)
    rw [spBefore, outBefore] at suffix
    exact joinPath first suffix

end Snappy.ReadLength.X86_64
