import SnappyProofs.CompressBlock.ARM64CallFootprint
import SnappyProofs.CompressBlock.ARM64Quarantine

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem classify_read {s : State} {a : Addr} (read : readableCall s a) :
    publicRead s a ∨ scratchByte s a := by
  rcases read with first | length | cursor | src | scratch
  · exact .inl (.inl first)
  · exact .inl (.inr (.inl length))
  · exact .inl (.inr (.inr (.inl cursor)))
  · exact .inl (.inr (.inr (.inr src)))
  · exact .inr scratch

def hiddenByte (s : State) (a : Addr) : Prop :=
  scratchByte s a ∨ InExtent (callOutput s) (tightOutput (callCount s)) a

theorem ScratchIsolation.public_visible {base : Addr} {s : State}
    (separate : ScratchIsolation base s 3) {a : Addr} (shared : publicRead s a) : ¬hiddenByte s a :=
  fun h => h.elim (separate.read a shared) (separate.output a shared)

noncomputable def safeMemory (base : Addr) (s : State) : Memory :=
  quarantine (callMemory base s) (hiddenByte s)

theorem quarantine_entry {base : Addr} {s : State}
    (entry : TightCallEntry base s) (separate : ScratchIsolation base s 3) :
    TightCallEntry base (s.setMem (safeMemory base s)) := by
  have old := mask_entry entry
  have src : callSource (s.setMem (safeMemory base s)) = callSource s := rfl
  have cnt : callCount (s.setMem (safeMemory base s)) = callCount s := rfl
  have out : callOutput (s.setMem (safeMemory base s)) = callOutput s := rfl
  refine ⟨?_, entry.running, entry.pc, ?_, ?_, ?_, ?_, entry.cursorCode, ?_, ?_,
    entry.scratchNoWrap, ?_, ?_, ?_, ?_, entry.returnOutside⟩
  · intro site
    obtain ⟨alignment, grant, word⟩ := old.image site
    unfold safeMemory
    refine ⟨alignment, ?_, word⟩
    rw [Memory.canExec, allPerm_bytes] at grant ⊢
    intro i hi
    change ((quarantine _ _).perm _).x = true
    rw [quarantine_perm]
    exact grant i hi
  · exact quarantine_canRead old.descriptor (fun i hi => separate.public_visible (.inl (InExtent.whole _ hi)))
  · exact quarantine_canRead old.length (fun i hi => separate.public_visible (.inr (.inl (InExtent.whole _ hi))))
  · exact quarantine_canRead old.cursorRead (fun i hi => separate.public_visible (.inr (.inr (.inl (InExtent.whole _ hi)))))
  · have oldWrite := old.cursorWrite
    rw [Memory.canWrite, allPerm_bytes] at oldWrite ⊢
    intro i hi
    change (((quarantine _ _).perm _).w && !((quarantine _ _).perm _).x) = true
    rw [quarantine_perm]
    exact oldWrite i hi
  · rw [out, cnt]
    exact entry.cursorOutput
  · rw [cnt]
    exact entry.count
  · rw [src, cnt]
    refine ⟨?_, ?_, ?_, entry.work.scratchCode, entry.work.separate⟩
    · intro offset size fit
      exact quarantine_canRead (old.work.source offset size fit)
        (fun i hi => separate.public_visible (.inr (.inr (.inr (InExtent.nested _ fit hi)))))
    · intro offset size fit
      have raw := old.work.scratchRead offset size fit
      rw [allPerm_bytes] at raw ⊢
      intro i hi
      change ((quarantine _ _).perm _).r = true
      rw [quarantine_perm]
      exact raw i hi
    · intro offset size fit
      have raw := old.work.scratchWrite offset size fit
      rw [Memory.canWrite, allPerm_bytes] at raw ⊢
      intro i hi
      change (((quarantine _ _).perm _).w && !((quarantine _ _).perm _).x) = true
      rw [quarantine_perm]
      exact raw i hi
  · rw [out, cnt]
    refine ⟨?_, entry.output.outside⟩
    intro offset size fit
    have raw := old.output.writable offset size fit
    rw [Memory.canWrite, allPerm_bytes] at raw ⊢
    intro i hi
    change (((quarantine _ _).perm _).w && !((quarantine _ _).perm _).x) = true
    rw [quarantine_perm]
    exact raw i hi
  · rw [src, out, cnt]
    exact entry.sourceOutput
  · rw [out, cnt]
    exact entry.tableOutput

private theorem range_read {m : Memory} {base : Addr} {n : Nat}
    (rwGrant : m.canRead base n = true) {a : Addr} (inside : InExtent base n a) :
    (m.perm a).r = true ∧ m.isLazyFree a = false := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at rwGrant
  obtain ⟨i, hi, rfl⟩ := inside
  exact ⟨rwGrant.1 i hi, rwGrant.2 i hi⟩

private theorem range_write {m : Memory} {base : Addr} {n : Nat}
    (rwGrant : m.canWrite base n = true) {a : Addr} (inside : InExtent base n a) :
    ((m.perm a).w && !(m.perm a).x) = true := by
  rw [Memory.canWrite, allPerm_bytes] at rwGrant
  obtain ⟨i, hi, rfl⟩ := inside
  exact rwGrant i hi

private theorem public_grant {base : Addr} {s : State} (entry : TightCallEntry base s)
    {a : Addr} (shared : publicRead s a) :
    (s.mem.perm a).r = true ∧ s.mem.isLazyFree a = false := by
  rcases shared with descriptor | length | cursor | source
  · exact range_read entry.descriptor descriptor
  · exact range_read entry.length length
  · exact range_read entry.cursorRead cursor
  · apply range_read _ source
    simpa using entry.work.source 0 (callCount s) (by simp)

private theorem scratch_grant {base : Addr} {s : State} (entry : TightCallEntry base s)
    {a : Addr} (scratch : scratchByte s a) : (s.mem.perm a).r = true := by
  have grant : s.mem.allPerm (·.r) (s.readReg64 .x1) 32768 = true := by
    simpa using entry.work.scratchRead 0 32768 (by decide)
  rw [allPerm_bytes] at grant
  obtain ⟨i, hi, rfl⟩ := scratch
  exact grant i hi

private theorem write_grant {base : Addr} {s : State} (entry : TightCallEntry base s)
    {a : Addr} (writable : tightWritableCall s a) :
    ((s.mem.perm a).w && !(s.mem.perm a).x) = true := by
  rcases writable with cursor | scratch | output
  · exact range_write entry.cursorWrite cursor
  · apply range_write _ scratch
    simpa using entry.work.scratchWrite 0 32768 (by decide)
  · apply range_write _ output
    simpa using entry.output.writable 0 (tightOutput (callCount s)) (by simp)

private theorem linked_read32_extract (m : Memory) (a : Addr) (i : Nat) (inWord : i < 4) :
    (m.read32 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  obtain h | h | h | h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals subst i
  all_goals unfold Memory.read32
  all_goals bv_normalize

private theorem image_exec_and_read {base a : Addr} {s t : State}
    (left : HasImage base s.mem) (right : HasImage base t.mem) (h : ¬OutsideCode base a) :
    (t.mem.perm a).x = true ∧ s.mem.read8 a = t.mem.read8 a := by
  classical
  obtain ⟨site, i, finite, equal⟩ :
      ∃ (site : Fin Image.arm64Words.length) (i : Nat), i < 4 ∧
        a = base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 i := by
    apply Classical.byContradiction
    intro missing
    apply h
    intro site i hi loc
    exact missing ⟨site, i, hi, loc.symm⟩
  subst a
  have allowed := (right site).2.1
  rw [Memory.canExec, allPerm_bytes] at allowed
  refine ⟨allowed i finite, ?_⟩
  rw [← linked_read32_extract _ _ _ finite, ← linked_read32_extract _ _ _ finite,
    (left site).2.2, (right site).2.2]

private theorem PublicMemoryAgree.read {s t : State} (same : PublicMemoryAgree s t) {a : Addr} :
    publicRead s a → publicRead t a := by
  simp only [publicRead, same.descriptor, same.cursor, same.source, same.size, imp_self]

private theorem PublicMemoryAgree.write {s t : State} (same : PublicMemoryAgree s t) {a : Addr} :
    tightWritableCall s a → tightWritableCall t a := by
  simp only [writableCallWithin, same.cursor, same.scratch, same.dest, same.size, imp_self]

private theorem PublicMemoryAgree.table {s t : State} (same : PublicMemoryAgree s t) {a : Addr} :
    scratchByte s a → scratchByte t a := by
  simp only [scratchByte, same.scratch, imp_self]

theorem safeRefines {base : Addr} {s t : State}
    (left : TightCallEntry base s) (right : TightCallEntry base t)
    (same : PublicMemoryAgree s t) : MemRefines (safeMemory base s) t.mem := by
  let maps := mask_permissions s.mem (readableCall s) (tightWritableCall s) (fun a => ¬OutsideCode base a)
  have access := maps.ofPerm (quarantine_perm (callMemory base s) (hiddenByte s))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h
    rcases classify_read (access.read a h) with shared | table
    · exact (public_grant right (same.read shared)).1
    · exact scratch_grant right (same.table table)
  · intro a h
    exact write_grant right (same.write (access.write a h))
  · intro a h
    exact (image_exec_and_read left.image right.image (access.exec a h)).1
  · intro a h live
    rcases classify_read (access.read a h) with shared | table
    · exact (public_grant right (same.read shared)).2
    · have marked := quarantine_marked (callMemory base s) (hiddenByte s) a
          (by simpa only [safeMemory, quarantine_perm] using h) (.inl table)
      unfold safeMemory at live
      rw [marked] at live
      cases live
  · intro a visible
    change s.mem.read8 a = t.mem.read8 a
    rcases visible with ⟨h, live⟩ | exec'
    · rcases classify_read (access.read a h) with shared | table
      · exact same.input a shared
      · have marked := quarantine_marked (callMemory base s) (hiddenByte s) a
            (by simpa only [safeMemory, quarantine_perm] using h) (.inl table)
        unfold safeMemory at live
        rw [marked] at live
        cases live
    · exact (image_exec_and_read left.image right.image (access.exec a exec')).2
  · intro a writable visible
    rcases access.write a writable with cursor | table | output
    · exact same.input a (.inr (.inr (.inl cursor)))
    · have bit : ((safeMemory base s).perm a).w = true := by
        rw [Bool.and_eq_true] at writable
        exact writable.1
      have marked := quarantine_marked_write (callMemory base s) (hiddenByte s) a
        (by simpa only [safeMemory, quarantine_perm] using bit) (.inl table)
      unfold safeMemory at visible
      rw [marked] at visible
      cases visible
    · have bit : ((safeMemory base s).perm a).w = true := by
        rw [Bool.and_eq_true] at writable
        exact writable.1
      have marked := quarantine_marked_write (callMemory base s) (hiddenByte s) a
        (by simpa only [safeMemory, quarantine_perm] using bit) (.inr output)
      unfold safeMemory at visible
      rw [marked] at visible
      cases visible

theorem PublicMemoryAgree.refl (s : State) : PublicMemoryAgree s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- If only memory varies at entry, two legal callers with the same shared
input have the same retirement trace despite arbitrary prior scratch,
prior output, and protected memory bytes. -/
theorem public_memory_trace {base : Addr} {s t s' t' : State} {nc nd : Nat} {tc td : List Access}
    (left : TightCallEntry base s) (right : TightCallEntry base t)
    (separate : ScratchIsolation base s 3) (same : PublicMemoryAgree s t)
    (nonmemory : s.setMem t.mem = t)
    (runLeft : Invocation base s s' nc tc) (runRight : Invocation base t t' nd td) :
    nc = nd ∧ tc = td := by
  obtain ⟨_, _, n, events, verified⟩ := compress_call_tight (quarantine_entry left separate)
  have embeds := safeRefines left left (PublicMemoryAgree.refl s)
  obtain ⟨_, _, replayLeft⟩ := verified.runs.replay embeds
  obtain ⟨_, _, replayRight⟩ := verified.runs.replay (safeRefines left right same)
  have original : (s.setMem (safeMemory base s)).setMem s.mem = s := by cases s; rfl
  have other : (s.setMem (safeMemory base s)).setMem t.mem = t := nonmemory
  rw [original] at replayLeft
  rw [other] at replayRight
  have l := (replayLeft.deterministic runLeft).2
  have r := (replayRight.deterministic runRight).2
  exact ⟨l.1.symm.trans r.1, l.2.symm.trans r.2⟩

end Snappy.CompressBlock.ARM64
