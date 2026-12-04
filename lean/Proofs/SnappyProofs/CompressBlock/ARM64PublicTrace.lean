import SnappyProofs.CompressBlock.ARM64LiveTransfer
import SnappyProofs.CompressBlock.ARM64MemoryIsolation
import SnappyProofs.CompressBlock.ARM64WrittenBytes

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem entryGpr (i : BitVec 5) :
    Contains liveRegisters[0]! (reg (.gpr i)) → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 30 := by
  have complete : ∀ j : Fin 32, (BitVec.ofNat 5 j.val) = 0 ∨
      (BitVec.ofNat 5 j.val) = 1 ∨ (BitVec.ofNat 5 j.val) = 2 ∨
      (BitVec.ofNat 5 j.val) = 30 ∨
      ¬Contains liveRegisters[0]! (reg (.gpr (BitVec.ofNat 5 j.val))) := by
    unfold Contains
    rw [entry_liveness]
    decide +kernel
  have any := complete ⟨i.toNat, i.isLt⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at any
  intro occurs
  rcases any with rfl | rfl | rfl | rfl | no
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · exact (no occurs).elim

private theorem entryRegs {s t : State}
    (descriptor : s.readReg64 .x0 = t.readReg64 .x0)
    (scratch : s.readReg64 .x1 = t.readReg64 .x1)
    (cursor : s.readReg64 .x2 = t.readReg64 .x2)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    RegistersAgree s t liveRegisters[0]! where
  value r used := by
    cases r with
    | xzr => rfl
    | sp =>
      have no : ¬Contains liveRegisters[0]! (reg .sp) := by
        unfold Contains
        rw [entry_liveness]
        decide +kernel
      exact (no used).elim
    | gpr i =>
      rcases entryGpr i used with rfl | rfl | rfl | rfl
      · exact descriptor
      · exact scratch
      · exact cursor
      · exact link
  condition used := by
    have no : ¬Contains liveRegisters[0]! flags := by
      unfold Contains
      rw [entry_liveness]
      decide +kernel
    exact (no used).elim

private theorem other_quarantined_entry {base : Addr} {s t : State}
    (left : TightCallEntry base s) (right : TightCallEntry base t) (separate : ScratchIsolation base s 3)
    (same : PublicMemoryAgree s t) :
    TightCallEntry base (t.setMem (safeMemory base s)) := by
  let a := s.setMem (safeMemory base s)
  let b := t.setMem (safeMemory base s)
  have old : TightCallEntry base a := quarantine_entry left separate
  have x0 : b.readReg64 .x0 = a.readReg64 .x0 := same.descriptor.symm
  have x1 : b.readReg64 .x1 = a.readReg64 .x1 := same.scratch.symm
  have x2 : b.readReg64 .x2 = a.readReg64 .x2 := same.cursor.symm
  have src : callSource b = callSource a := by
    unfold callSource
    rw [x0]
    rfl
  have n : callCount b = callCount a := by
    unfold callCount
    rw [x0]
    rfl
  have out : callOutput b = callOutput a := by
    unfold callOutput
    rw [x2]
    rfl
  change TightCallEntry base b
  refine ⟨old.image, right.running, right.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    right.returnOutside⟩
  · rw [x0]; exact old.descriptor
  · rw [x0]; exact old.length
  · rw [x2]; exact old.cursorRead
  · rw [x2]; exact old.cursorWrite
  · rw [x2]; exact old.cursorCode
  · rw [x2, out, n]; exact old.cursorOutput
  · rw [n]; exact old.count
  · rw [x1]; exact old.scratchNoWrap
  · rw [src, x1, n]; exact old.work
  · rw [out, n]; exact old.output
  · rw [src, out, n]; exact old.sourceOutput
  · rw [x1, out, n]; exact old.tableOutput

private theorem checkedSize {base : Addr} {s t : State} {bytes : ByteArray}
    {stepCount : Nat} {trace : List Access} (entry : TightCallEntry base s)
    (result : CallResult base s t bytes stepCount trace) :
    bytes.size ≤ SnappyReference.blockBound (callCount s) ∧ bytes.size < 2 ^ 64 := by
  have fit := result.reference.1
  rw [callInput_size] at fit
  have inputFit := entry.count
  refine ⟨fit, ?_⟩
  unfold SnappyReference.blockBound at fit
  omega

private theorem returnedBytes {base : Addr} {s t : State} {bytes : ByteArray}
    {stepCount : Nat} {trace : List Access} {full : Memory} (entry : TightCallEntry base s)
    (result : CallResult base s t bytes stepCount trace) (rel : MemRefines t.mem full) :
    spanBytes full (callOutput s) bytes.size = bytes.toList := by
  rw [← result.output]
  unfold spanBytes
  congr 1
  funext i
  congr 1
  let atByte := callOutput s + BitVec.ofNat 64 i.val
  have write := entry.output.writable i.val 1 (by have fit := result.tight; unfold outputBudget; omega)
  rw [Memory.canWrite, allPerm_bytes] at write
  have before : ((s.mem.perm atByte).w && !(s.mem.perm atByte).x) = true := by
    simpa [atByte] using write 0 (by decide)
  have after : ((t.mem.perm atByte).w && !(t.mem.perm atByte).x) = true := by
    rw [result.runs.permissions]
    exact before
  have occurred := result.tight_output_written entry i.isLt
  have now := result.runs.was_written atByte (.inl occurred)
  exact (rel.written atByte after now).symm

private theorem published_cursor {base : Addr} {s t : State} {n : Nat} {trace : List Access}
    (entry : TightCallEntry base s) (run : Invocation base s t n trace) :
    t.mem.read64 (s.readReg64 .x2) = t.readReg64 .x5 := by
  obtain ⟨_, _, _, _, result⟩ := compress_call_tight entry
  have exactRun := (result.runs.deterministic run).1
  rw [← exactRun, result.cursor, result.outputRegister]

/-- The exact linked scalar ARM64 compressor's execution trace
is determined by the public call geometry and source bytes. -/
theorem tight_public_outcome {base : Addr} {s t s' t' : State} {nc nd : Nat} {tc td : List Access}
    (left : TightCallEntry base s) (right : TightCallEntry base t)
    (separate : ScratchIsolation base s 3) (same : PublicCallAgree s t)
    (runLeft : Invocation base s s' nc tc) (runRight : Invocation base t t' nd td) :
    nc = nd ∧ tc = td ∧ s'.readReg64 .x0 = t'.readReg64 .x0 ∧
      ∃ length, length ≤ SnappyReference.blockBound (callCount s) ∧
        s'.mem.read64 (s.readReg64 .x2) = callOutput s + BitVec.ofNat 64 length ∧
        t'.mem.read64 (t.readReg64 .x2) = callOutput t + BitVec.ofNat 64 length ∧
        spanBytes s'.mem (callOutput s) length = spanBytes t'.mem (callOutput t) length := by
  have leftEntry := quarantine_entry left separate
  have rightEntry := other_quarantined_entry left right separate same.memory
  obtain ⟨a', bytesA, n, events, verifiedA⟩ := compress_call_tight leftEntry
  obtain ⟨b', bytesB, m, events', verifiedB⟩ := compress_call_tight rightEntry
  have low : RegistersAgree (s.setMem (safeMemory base s)) (t.setMem (safeMemory base s)) liveRegisters[0]! :=
    entryRegs same.memory.descriptor same.memory.scratch same.memory.cursor same.link
  have atEntry (i : Fin Image.arm64Words.length)
      (atSite : (s.setMem (safeMemory base s)).pc = base + BitVec.ofNat 64 (4 * i.val)) :
      RegistersAgree (s.setMem (safeMemory base s)) (t.setMem (safeMemory base s)) liveRegisters[i.val]! := by
    let zero : Fin Image.arm64Words.length := ⟨0, by rw [Image.arm64_size]; decide⟩
    have siteZero : (s.setMem (safeMemory base s)).pc = base + BitVec.ofNat 64 (4 * zero.val) := by
      change s.pc = _
      simpa [zero] using left.pc
    rw [linked_site_unique base i zero (atSite.symm.trans siteZero)]
    exact low
  have replayAgree := verifiedA.runs.live_trace verifiedB.runs (left.pc.trans right.pc.symm) rfl atEntry
  have embeds := safeRefines left left (PublicMemoryAgree.refl s)
  obtain ⟨fullA, transportA, replayA⟩ := verifiedA.runs.replay embeds
  obtain ⟨fullB, transportB, replayB⟩ := verifiedB.runs.replay (safeRefines left right same.memory)
  have originalA : (s.setMem (safeMemory base s)).setMem s.mem = s := by cases s; rfl
  have originalB : (t.setMem (safeMemory base s)).setMem t.mem = t := by cases t; rfl
  rw [originalA] at replayA
  rw [originalB] at replayB
  obtain ⟨finalA, nEq, traceEq⟩ := replayA.deterministic runLeft
  obtain ⟨finalB, mEq, traceEq'⟩ := replayB.deterministic runRight
  have outA : callOutput (s.setMem (safeMemory base s)) = callOutput s := rfl
  have outB : callOutput (t.setMem (safeMemory base s)) = callOutput t := by
    unfold callOutput
    change (safeMemory base s).read64 (t.readReg64 .x2) = t.mem.read64 (t.readReg64 .x2)
    rw [← same.memory.cursor]
    exact same.memory.dest.trans (congrArg t.mem.read64 same.memory.cursor.symm)
  have endA := verifiedA.cursor
  have endB := verifiedB.cursor
  change a'.mem.read64 (s.readReg64 .x2) = _ at endA
  change b'.mem.read64 (t.readReg64 .x2) = _ at endB
  have canonMem := replayAgree.2.2
  rw [same.memory.cursor, canonMem, endB, outA, outB, same.memory.dest] at endA
  have sizeA := checkedSize leftEntry verifiedA
  have sizeB := checkedSize rightEntry verifiedB
  have sameSize : bytesA.size = bytesB.size := by
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput t)).mp endA)
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeA.2, Nat.mod_eq_of_lt sizeB.2] using h.symm
  have bytesEq : bytesA.toList = bytesB.toList := by
    rw [← verifiedA.output, ← verifiedB.output, canonMem, outA, outB, sameSize, same.memory.dest]
  have seenA := returnedBytes leftEntry verifiedA transportA
  have seenB := returnedBytes rightEntry verifiedB transportB
  have outputA := verifiedA.outputRegister
  have outputB := verifiedB.outputRegister
  rw [outA] at outputA seenA
  rw [outB, ← sameSize] at outputB seenB
  subst s'
  subst t'
  refine ⟨nEq.symm.trans (replayAgree.1.trans mEq), traceEq.symm.trans (replayAgree.2.1.trans traceEq'),
    verifiedA.success.trans verifiedB.success.symm, bytesA.size, sizeA.1, ?_, ?_, ?_⟩
  · exact (published_cursor left runLeft).trans outputA
  · exact (published_cursor right runRight).trans outputB
  · exact seenA.trans (bytesEq.trans seenB.symm)

/-- The public inputs determine the fetched trace and retirement count. -/
theorem tight_public_trace {base : Addr} {s t s' t' : State} {nc nd : Nat} {tc td : List Access}
    (left : TightCallEntry base s) (right : TightCallEntry base t)
    (separate : ScratchIsolation base s 3) (same : PublicCallAgree s t)
    (runLeft : Invocation base s s' nc tc) (runRight : Invocation base t t' nd td) :
    nc = nd ∧ tc = td :=
  let outcome := tight_public_outcome left right separate same runLeft runRight
  ⟨outcome.1, outcome.2.1⟩

theorem public_outcome {base : Addr} {s t s' t' : State} {nc nd : Nat} {tc td : List Access}
    (left : CallEntry base s) (right : CallEntry base t)
    (separate : ScratchIsolation base s) (same : PublicCallAgree s t)
    (runLeft : Invocation base s s' nc tc) (runRight : Invocation base t t' nd td) :
    nc = nd ∧ tc = td ∧ s'.readReg64 .x0 = t'.readReg64 .x0 ∧
      ∃ length, length ≤ SnappyReference.blockBound (callCount s) ∧
        s'.mem.read64 (s.readReg64 .x2) = callOutput s + BitVec.ofNat 64 length ∧
        t'.mem.read64 (t.readReg64 .x2) = callOutput t + BitVec.ofNat 64 length ∧
        spanBytes s'.mem (callOutput s) length = spanBytes t'.mem (callOutput t) length :=
  tight_public_outcome left.tight right.tight separate.tight same runLeft runRight

theorem public_trace {base : Addr} {s t s' t' : State} {nc nd : Nat} {tc td : List Access}
    (left : CallEntry base s) (right : CallEntry base t)
    (separate : ScratchIsolation base s) (same : PublicCallAgree s t)
    (runLeft : Invocation base s s' nc tc) (runRight : Invocation base t t' nd td) :
    nc = nd ∧ tc = td :=
  tight_public_trace left.tight right.tight separate.tight same runLeft runRight

end Snappy.CompressBlock.ARM64
