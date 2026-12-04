import SnappyProofs.FrameCompress.X86_64Expected

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Extent)

private theorem site_offset {α : Type} (offset : α → Nat) (sites : List α)
    {n : Nat} {site : α} (atSite : sites.find? (fun s => offset s == n) = some site) :
    offset site = n := by
  have h : (offset site == n) = true := List.find?_some (p := fun s => offset s == n) atSite
  exact beq_iff_eq.mp h

private theorem unwrap_fetch {α : Type} (map : Nat → Option α) (read : α → Bool)
    (delta : Nat) {site : α}
    (fetched : (do let row ← map delta; guard (read row); pure row) = some site) :
    map delta = some site := by
  cases f : map delta with
  | none => simp [f, Bind.bind] at fetched
  | some row =>
    cases h : read row
    · simp [f, h, Bind.bind, guard, failure, Alternative.failure] at fetched
    · simpa [f, h, Bind.bind, guard] using fetched

private theorem contains_offset {base address : Val} {limit : Nat}
    (inside : (address - base).toNat < limit) : (⟨base, limit⟩ : Extent).contains address := by
  refine ⟨(address - base).toNat, inside, ?_⟩
  rw [BitVec.ofNat_toNat]
  bv_omega

private theorem wrapper_range {base : Val} {s : Cpu} {site}
    (fetched : fetch base s = some site) : (⟨base, 478⟩ : Extent).contains s.rip := by
  have located := unwrap_fetch siteAt _ _ fetched
  change List.find? (fun x : Snappy.CompressBlock.X86_64.Site => x.offset == (s.rip - (base)).toNat) sites = some site at located
  have offset := site_offset (fun x : Snappy.CompressBlock.X86_64.Site => x.offset) sites located
  have limits := site_fits site (List.mem_of_find?_eq_some located)
  apply contains_offset
  omega

set_option maxRecDepth 32768 in
private theorem checksum_sites :
    ∀ site ∈ Snappy.Crc32c.X86_64.sites, site.offset < 68 := by decide +kernel

theorem checksum_fetched {base : Val} {s t : Cpu} {site}
    (fetched : Snappy.Crc32c.X86_64.fetchedStep (crcBase base) s = some (site, t)) :
    Snappy.Crc32c.X86_64.fetch (crcBase base) s = some site ∧ step site.instruction s = t := by
  unfold Snappy.Crc32c.X86_64.fetchedStep at fetched
  cases h : Snappy.Crc32c.X86_64.fetch (crcBase base) s with
  | none => simp [h, Bind.bind] at fetched
  | some row =>
    simp only [h, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at fetched
    obtain ⟨rfl, evaluated⟩ := fetched
    exact ⟨rfl, evaluated⟩

private theorem checksum_range {base : Val} {s t : Cpu} {site}
    (fetched : Snappy.Crc32c.X86_64.fetchedStep (crcBase base) s = some (site, t)) :
    (⟨crcBase base, 68⟩ : Extent).contains s.rip := by
  have located := unwrap_fetch Snappy.Crc32c.X86_64.siteAt _ _ (checksum_fetched fetched).1
  change List.find? (fun x : Snappy.Crc32c.X86_64.Site => x.offset == (s.rip - (crcBase base)).toNat) Snappy.Crc32c.X86_64.sites = some site at located
  have offset := site_offset (fun x : Snappy.Crc32c.X86_64.Site => x.offset) Snappy.Crc32c.X86_64.sites located
  have limits := checksum_sites site (List.mem_of_find?_eq_some located)
  apply contains_offset
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem encoder_sites :
    ∀ site ∈ Snappy.CompressBlock.X86_64.sites, site.offset < 864 := by decide +kernel

set_option maxRecDepth 65536 in
private theorem encoder_range {base : Val} {s : Cpu} {site}
    (fetched : Snappy.CompressBlock.X86_64.fetch (blockBase base) s = some site) :
    (⟨blockBase base, 864⟩ : Extent).contains s.rip := by
  have located := unwrap_fetch Snappy.CompressBlock.X86_64.siteAt _ _ fetched
  change List.find? (fun x : Snappy.CompressBlock.X86_64.Site => x.offset == (s.rip - (blockBase base)).toNat) Snappy.CompressBlock.X86_64.sites = some site at located
  have offset := site_offset (fun x : Snappy.CompressBlock.X86_64.Site => x.offset) Snappy.CompressBlock.X86_64.sites located
  have limits := encoder_sites site (List.mem_of_find?_eq_some located)
  apply contains_offset
  omega

private theorem wrapper_checksum {base a : Val} :
    (⟨base, 478⟩ : Extent).contains a → ¬(⟨crcBase base, 68⟩ : Extent).contains a := by
  rintro ⟨i, hi, left⟩ ⟨j, hj, right⟩
  simp only [crcBase] at right
  have eq := left.symm.trans right
  bv_omega

private theorem wrapper_encoder {base a : Val} :
    (⟨base, 478⟩ : Extent).contains a → ¬(⟨blockBase base, 864⟩ : Extent).contains a := by
  rintro ⟨i, hi, left⟩ ⟨j, hj, right⟩
  simp only [blockBase] at right
  have eq := left.symm.trans right
  bv_omega

private theorem checksum_encoder {base a : Val} :
    (⟨crcBase base, 68⟩ : Extent).contains a → ¬(⟨blockBase base, 864⟩ : Extent).contains a := by
  rintro ⟨i, hi, left⟩ ⟨j, hj, right⟩
  simp only [crcBase] at left
  simp only [blockBase] at right
  have eq := left.symm.trans right
  bv_omega

theorem Retired.pc_region {p : Placement} {ram : Snappy.CompressBlock.X86_64.UserRAM} {before after : Cpu} {seen : Observation}
    (retired : Retired p.code before after seen) : fetches ⟨p, ram, before⟩ before.rip := by
  cases retired with
  | wrapper actual =>
    obtain ⟨_, f, _⟩ := actual.actual
    exact ⟨p.wrapper, by simp [Placement.codeRegions], wrapper_range f⟩
  | checksum f _ _ =>
    exact ⟨p.checksum, by simp [Placement.codeRegions], checksum_range f⟩
  | encoder actual =>
    exact ⟨p.encoder, by simp [Placement.codeRegions], encoder_range actual.fetched⟩

theorem Retired.deterministic {base : Val} {s a b : Cpu} {left right : Observation}
    (one : Retired base s a left) (two : Retired base s b right) : a = b ∧ left = right := by
  cases one with
  | wrapper one =>
    obtain ⟨_, f, eval, _, _, rfl⟩ := one.actual
    cases two with
    | wrapper two =>
      obtain ⟨_, g, effect, _, _, rfl⟩ := two.actual
      cases Option.some.inj (f.symm.trans g)
      cases eval.symm.trans effect
      exact ⟨rfl, rfl⟩
    | checksum g _ _ => exact (wrapper_checksum (wrapper_range f) (checksum_range g)).elim
    | encoder two => exact (wrapper_encoder (wrapper_range f) (encoder_range two.fetched)).elim
  | checksum f _ _ =>
    cases two with
    | wrapper two =>
      obtain ⟨_, g, _⟩ := two.actual
      exact (wrapper_checksum (wrapper_range g) (checksum_range f)).elim
    | checksum g _ _ =>
      cases Option.some.inj (f.symm.trans g)
      exact ⟨rfl, rfl⟩
    | encoder two => exact (checksum_encoder (checksum_range f) (encoder_range two.fetched)).elim
  | encoder one =>
    cases two with
    | wrapper two =>
      obtain ⟨_, g, _⟩ := two.actual
      exact (wrapper_encoder (wrapper_range g) (encoder_range one.fetched)).elim
    | checksum g _ _ => exact (checksum_encoder (checksum_range g) (encoder_range one.fetched)).elim
    | encoder two =>
      obtain ⟨rfl, rfl⟩ := one.deterministic two
      exact ⟨rfl, rfl⟩

theorem CompleteTrace.deterministic {base stop : Val} {s a b : Cpu} {n m : Nat}
    {left right : List Observation} (one : CompleteTrace base stop s a n left)
    (two : CompleteTrace base stop s b m right) : a = b ∧ n = m ∧ left = right := by
  induction one generalizing b m right with
  | returned pc first =>
    cases two with
    | returned _ second =>
      obtain ⟨rfl, rfl⟩ := first.deterministic second
      exact ⟨rfl, rfl, rfl⟩
    | more outside second _ =>
      obtain ⟨rfl, _⟩ := first.deterministic second
      exact (outside pc).elim
  | more outside first _ ih =>
    cases two with
    | returned pc second =>
      obtain ⟨rfl, _⟩ := first.deterministic second
      exact (outside pc).elim
    | more _ second rest =>
      obtain ⟨rfl, rfl⟩ := first.deterministic second
      obtain ⟨rfl, rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl, rfl⟩

end Snappy.FrameCompress.X86_64
