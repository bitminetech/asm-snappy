import SnappyProofs.CompressBlock.X86_64Machine

namespace Snappy.CompressBlock.X86_64

open X86

inductive Prefix (base : Val) : Cpu → Cpu → Nat → List Access → Prop where
  | done (s : Cpu) : Prefix base s s 0 []
  | next {s m t : Cpu} {site : Site} {count : Nat} {trace : List Access}
      (retired : Retirement base site s m) (nonret : site.instruction.op ≠ .ret)
      (rest : Prefix base m t count trace) :
      Prefix base s t (count + 1) (site.observation s m ++ trace)

theorem Prefix.append {base : Val} {s m t : Cpu} {n k : Nat} {xs ys : List Access}
    (a : Prefix base s m n xs) (b : Prefix base m t k ys) :
    Prefix base s t (n + k) (xs ++ ys) := by
  induction a with
  | done => simpa using b
  | @next _ _ _ _ count _ first next _ ih =>
    rw [show count + 1 + k = count + k + 1 by omega, List.append_assoc]
    exact .next first next (ih b)

theorem Prefix.finish {base : Val} {s m t : Cpu} {n k : Nat} {xs ys : List Access}
    (p : Prefix base s m n xs) (invocation : Invocation base m t k ys) :
    Invocation base s t (n + k) (xs ++ ys) := by
  induction p with
  | done => simpa using invocation
  | @next _ _ _ _ count _ first next _ ih =>
    rw [show count + 1 + k = count + k + 1 by omega, List.append_assoc]
    exact .executed first next (ih invocation)

theorem linked_step {base : Val} {s : Cpu} {site : Site}
    (hasSite : siteAt site.offset = some site) (loaded : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (small : site.offset < 2 ^ 64)
    (live : s.ms = none) (nextLive : (step site.instruction s).ms = none) :
    Retirement base site s (step site.instruction s) :=
  ⟨fetched_at hasSite loaded pc small, rfl, live, nextLive⟩

theorem Prefix.one {base : Val} {s t : Cpu} {site : Site}
    (r : Retirement base site s t) (nonret : site.instruction.op ≠ .ret) :
    Prefix base s t 1 (site.observation s t) := by
  simpa only [Nat.zero_add, List.append_nil] using Prefix.next r nonret (.done t)

/-- A slot of ordinary code or caller memory, expressed as byte addresses. -/
def ContainsByte (base : Val) (bytes : Nat) (a : Val) : Prop :=
  ∃ i < bytes, a = base + BitVec.ofNat 64 i

theorem preserve_read_outside_writeN (m : Mem) (destination address : Val) (value : Val) (count : Nat)
    (outside : ¬ ContainsByte destination count address) :
    (m.writeN destination value count).read address = m.read address := by
  induction count generalizing m destination value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN]
    have different : address ≠ destination := by
      intro eq
      exact outside ⟨0, by omega, by simpa using eq⟩
    have outsideTail : ¬ ContainsByte (destination + 1) count address := by
      rintro ⟨index, inside, eq⟩
      apply outside
      refine ⟨index + 1, by omega, ?_⟩
      rw [eq, BitVec.ofNat_add]
      ac_rfl
    rw [ih _ _ _ outsideTail, Mem.read_write_ne _ _ _ _ different]

/-- The runtime loader keeps every linked instruction mapped and
the word stores preserve every byte of the mapped image. -/
theorem image_after_word {m : Mem} {base addr value : Val} (loaded : ImageLoaded base m)
    (disjoint : ∀ site ∈ sites, ∀ i < site.bytes.length,
      ¬ ContainsByte addr 8 (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i)) :
    ImageLoaded base (m.writeSize .q addr value) := by
  intro site known
  refine Eq.trans ?_ (loaded site known)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (preserve_read_outside_writeN _ _ _ _ _ (disjoint site known i h))

theorem allSiteBounds : sites.all (fun site => decide (site.offset + site.bytes.length ≤ 864)) = true := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

theorem siteBound {site : Site} (h : site ∈ sites) : site.offset + site.bytes.length ≤ 864 :=
  of_decide_eq_true (List.all_eq_true.mp allSiteBounds site h)

theorem image_after_word_of_extent {m : Mem} {base addr value : Val} (loaded : ImageLoaded base m)
    (disjoint : ∀ offset < 864, ¬ ContainsByte addr 8 (base + BitVec.ofNat 64 offset)) :
    ImageLoaded base (m.writeSize .q addr value) := by
  apply image_after_word loaded
  intro site linked i hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have fit := siteBound linked
  exact disjoint (site.offset + i) (by omega)

end Snappy.CompressBlock.X86_64
