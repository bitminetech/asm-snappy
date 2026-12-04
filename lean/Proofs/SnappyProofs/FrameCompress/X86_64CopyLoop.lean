import SnappyProofs.FrameCompress.X86_64CopyGroups
import SnappyProofs.CompressBlock.X86_64CopyMemory

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte DisjointSpans CopyEffect)
open Snappy.ReadLength.X86_64 (Access)

def CopyKind.copyDone (kind : CopyKind) : Nat := kind.tailTop + 22

def copyTailTrace (base src dst : Val) (kind : CopyKind) (count : Nat) : List (List Access) :=
  gateAccess base kind.tailTop 3 ++
    match count with
    | 0 => []
    | n + 1 => copy_byte_trace base src dst kind ++ copyTailTrace base (src + 1#64) (dst + 1#64) kind n

def copyTrace (base src dst : Val) (kind : CopyKind) (count : Nat) : List (List Access) :=
  gateAccess base kind.wordTop 4 ++
    if count < 8 then copyTailTrace base src dst kind count
    else copy_word_trace base src dst kind ++ copyTrace base (src + 8#64) (dst + 8#64) kind (count - 8)
termination_by count
decreasing_by omega

structure CopySafe (base : Val) (kind : CopyKind) (s : Cpu) (count : Nat) : Prop where
  live : s.ms = none
  loaded : ImageLoaded base s.mem
  countEq : s.regs.rax.toNat = count
  disjoint : DisjointSpans s.regs.rsi s.regs.rbp count
  safe : ∀ i < count, ∀ off < 478, base + BitVec.ofNat 64 off ≠ s.regs.rbp + BitVec.ofNat 64 i
  wordTarget : canonical (atOffset base kind.wordTop) = true
  tailTarget : canonical (atOffset base kind.tailTop) = true
  doneTarget : canonical (atOffset base kind.copyDone) = true

structure CopyDone (base : Val) (kind : CopyKind) (s t : Cpu) (count : Nat) : Prop where
  pc : t.rip = atOffset base kind.copyDone
  live : t.ms = none
  loaded : ImageLoaded base t.mem
  src : t.regs.rsi = s.regs.rsi + BitVec.ofNat 64 count
  dst : t.regs.rbp = s.regs.rbp + BitVec.ofNat 64 count
  done : t.regs.rax = 0
  effect : CopyEffect s.mem t.mem s.regs.rsi s.regs.rbp count
  saved : ∀ r : GPR, r ≠ .rsi → r ≠ .rbp → r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

private theorem gate_preserves {base : Val} {kind : CopyKind} {s t : Cpu} {n next : Nat}
    (safe : CopySafe base kind s n) (gate : CopyGate base s t next) : CopySafe base kind t n :=
  ⟨gate.live, gate.memory.symm ▸ safe.loaded, gate.regs.symm ▸ safe.countEq,
    gate.regs.symm ▸ safe.disjoint, gate.regs.symm ▸ safe.safe,
    safe.wordTarget, safe.tailTarget, safe.doneTarget⟩

private theorem gate_done {base : Val} {kind : CopyKind} {s m t : Cpu} {n next : Nat}
    (gate : CopyGate base s m next) (done : CopyDone base kind m t n) : CopyDone base kind s t n := by
  refine ⟨done.pc, done.live, done.loaded, ?_, ?_, done.done, ?_, ?_⟩
  · rw [done.src, gate.regs]
  · rw [done.dst, gate.regs]
  · simpa only [gate.regs, gate.memory] using done.effect
  · intro r a b c d
    rw [done.saved r a b c d, gate.regs]

private theorem destination_code_apart {base : Val} {kind : CopyKind} {s : Cpu} {n width : Nat}
    (safe : CopySafe base kind s n) (fits : width ≤ n) :
    ∀ i < 478, ¬ContainsByte s.regs.rbp width (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, overlap⟩
  exact safe.safe j (by omega) i hi overlap

private theorem after_copy {base : Val} {kind : CopyKind} {s t : Cpu} {n : Nat} {width : Size} {next : Nat}
    (safe : CopySafe base kind s n) (copied : CopiedGroup base s t next width) (fits : width.bytes ≤ n) :
    CopySafe base kind t (n - width.bytes) := by
  refine ⟨copied.live, copied.image, ?_, ?_, ?_, safe.wordTarget, safe.tailTarget, safe.doneTarget⟩
  · have room : width.bytes < 2 ^ 64 := by have := s.regs.rax.isLt; have := safe.countEq; omega
    have less : BitVec.ofNat 64 width.bytes ≤ s.regs.rax := by
      change (BitVec.ofNat 64 width.bytes).toNat ≤ s.regs.rax.toNat
      rw [safe.countEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt room]
      exact fits
    rw [copied.remaining, BitVec.toNat_sub_of_le less,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt room, safe.countEq]
  · intro i hi j hj
    rw [copied.source, copied.target]
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact safe.disjoint _ (by omega) _ (by omega)
  · intro i hi off hoff
    rw [copied.target, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact safe.safe _ (by omega) off hoff

private theorem finish_copy {base : Val} {kind : CopyKind} {s m t : Cpu} {n : Nat} {width : Size} {next : Nat}
    (safe : CopySafe base kind s n) (copied : CopiedGroup base s m next width) (fits : width.bytes ≤ n)
    (effect : CopyEffect s.mem m.mem s.regs.rsi s.regs.rbp width.bytes)
    (done : CopyDone base kind m t (n - width.bytes)) :
    CopyDone base kind s t n := by
  have total : width.bytes + (n - width.bytes) = n := by omega
  have limit : n ≤ 2 ^ 64 := by have := s.regs.rax.isLt; have := safe.countEq; omega
  refine ⟨done.pc, done.live, done.loaded, ?_, ?_, done.done, ?_, ?_⟩
  · rw [done.src, copied.source, BitVec.add_assoc, BitVec.ofNat_add_ofNat, total]
  · rw [done.dst, copied.target, BitVec.add_assoc, BitVec.ofNat_add_ofNat, total]
  · have tail := done.effect
    rw [copied.source, copied.target] at tail
    have complete := effect.append tail (by rw [total]; exact safe.disjoint) (by omega)
    simpa only [total] using complete
  · intro r a b c d
    rw [done.saved r a b c d, copied.other r a b c d]

theorem X86_64CopyTail {base : Val} {kind : CopyKind} {s : Cpu} {n : Nat}
    (safe : CopySafe base kind s n) (pc : s.rip = atOffset base kind.tailTop) :
    ∃ finish, LocalPath base s finish (copyTailTrace base s.regs.rsi s.regs.rbp kind n) ∧
      CopyDone base kind s finish n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨finish, path, gate⟩ := replay_copy_tail_gate kind safe.loaded pc safe.live safe.doneTarget
    have empty : s.regs.rax = 0 := BitVec.eq_of_toNat_eq safe.countEq
    exact ⟨finish, by simpa [copyTailTrace] using path, ⟨by simpa [empty, CopyKind.copyDone] using gate.pc,
      gate.live, gate.memory.symm ▸ safe.loaded,
      by simp [gate.regs], by simp [gate.regs], by rw [gate.regs, empty],
      ⟨by intro i hi; omega, fun _ _ => congrArg (fun mem => Mem.read mem _) gate.memory⟩,
      fun r _ _ _ _ => congrArg (fun regs => Regs.get regs r) gate.regs⟩⟩
  | succ n ih =>
    obtain ⟨middle, check, gate⟩ := replay_copy_tail_gate kind safe.loaded pc safe.live safe.doneTarget
    have positive : s.regs.rax ≠ 0 := by
      intro z
      have h := safe.countEq
      rw [z] at h
      change 0 = n + 1 at h
      omega
    have start : middle.rip = atOffset base (kind.tailTop + 5) := by
      have take := gate.pc
      rw [ite_eq_right positive] at take
      exact take
    have nextSafe := gate_preserves safe gate
    obtain ⟨loaded, head, copied⟩ := replay_copy_byte kind nextSafe.loaded start gate.live safe.tailTarget
      (destination_code_apart nextSafe (by omega : 1 ≤ n + 1))
    have restSafe := after_copy nextSafe copied (by change 1 ≤ n + 1; omega)
    have ready : CopySafe base kind loaded n := restSafe
    obtain ⟨finish, tail, done⟩ := ih ready copied.pc
    have effect : CopyEffect middle.mem loaded.mem middle.regs.rsi middle.regs.rbp 1 := by
      rw [copied.memory]
      constructor
      · intro i hi
        exact Snappy.UncompressBlock.X86_64.read_copyN hi (by decide)
      · intro loc outside
        exact Snappy.CompressBlock.X86_64.preserve_read_outside_writeN _ _ _ _ _ outside
    have final := gate_done gate (finish_copy nextSafe copied (by change 1 ≤ n + 1; omega) effect done)
    rw [gate.regs] at head
    rw [copied.source, copied.target, gate.regs] at tail
    refine ⟨finish, ?_, final⟩
    simpa only [copyTailTrace, List.append_assoc, show BitVec.ofNat 64 Size.b.bytes = 1#64 by decide] using check.append (head.append tail)

theorem X86_64CopyPayload {base : Val} {kind : CopyKind} {s : Cpu} {n : Nat}
    (safe : CopySafe base kind s n) (pc : s.rip = atOffset base kind.wordTop) :
    ∃ finish, LocalPath base s finish (copyTrace base s.regs.rsi s.regs.rbp kind n) ∧
      CopyDone base kind s finish n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨tested, check, gate⟩ := replay_copy_word_gate kind safe.loaded pc safe.live safe.tailTarget
    have input := gate_preserves safe gate
    by_cases short : n < 8
    · have atTail : tested.rip = atOffset base kind.tailTop := by simpa [safe.countEq, short] using gate.pc
      obtain ⟨finish, tail, done⟩ := X86_64CopyTail input atTail
      rw [gate.regs] at tail
      refine ⟨finish, ?_, gate_done gate done⟩
      rw [copyTrace, ite_eq_left short]
      exact check.append tail
    · have atWord : tested.rip = atOffset base (kind.wordTop + 6) := by simpa [safe.countEq, short] using gate.pc
      have enough : 8 ≤ n := by omega
      obtain ⟨mid, group, copied⟩ := replay_copy_word kind input.loaded atWord input.live safe.wordTarget
        (destination_code_apart input enough)
      have rest := after_copy input copied enough
      obtain ⟨finish, tail, done⟩ := ih (n - 8) (by omega) rest copied.pc
      have effect : CopyEffect tested.mem mid.mem tested.regs.rsi tested.regs.rbp 8 := by
        rw [copied.memory]
        exact CopyEffect.word _ _ _
      have final := gate_done gate (finish_copy input copied enough effect done)
      rw [gate.regs] at group
      rw [copied.source, copied.target, gate.regs] at tail
      refine ⟨finish, ?_, final⟩
      rw [copyTrace, ite_eq_right short]
      exact check.append (group.append tail)

end Snappy.FrameCompress.X86_64
