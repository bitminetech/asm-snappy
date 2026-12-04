import SnappyProofs.CompressBlock.X86_64Prefix
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
theorem Retirement.pc_at_site {base : Val} {s t : Cpu} {site : Site}
    (retired : Retirement base site s t) : s.rip = base + BitVec.ofNat 64 site.offset := by
  have fetched := retired.fetched
  let offset := (s.rip - base).toNat
  have address : siteAt offset = some site := by
    change ((siteAt offset).bind fun candidate =>
      (guard (Site.bytesAt s.mem s.rip candidate.bytes.length == candidate.bytes) : Option Unit).bind
        fun _ => some candidate) = some site at fetched
    cases located : siteAt offset with
    | none => rw [located] at fetched; cases fetched
    | some candidate =>
      rw [located] at fetched
      simp [guard] at fetched
      split at fetched
      · exact fetched
      · cases fetched
  have same : (site.offset == offset) = true :=
    List.find?_some (p := fun candidate : Site => candidate.offset == offset) (l := sites) (a := site) address
  have found : site.offset = offset := beq_iff_eq.mp same
  rw [found]
  change s.rip = base + BitVec.ofNat 64 (s.rip - base).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base, BitVec.sub_add_cancel]

theorem Retirement.fetch_extent {base : Val} {s t : Cpu} {site : Site} {address : Val} {count : Nat}
    (retired : Retirement base site s t) (event : .fetch address count ∈ site.observation s t) :
    ∀ i < count, ContainsByte base 864 (address + BitVec.ofNat 64 i) := by
  obtain ⟨whereAt, width⟩ := Site.observation_fetch event
  intro i hi
  have cap := siteBound retired.linked
  refine ⟨site.offset + i, by omega, ?_⟩
  rw [whereAt, retired.pc_at_site, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem Invocation.fetch_extent {base : Val} {s t : Cpu} {steps count : Nat} {trace : List Access} {address : Val}
    (run : Invocation base s t steps trace) (event : .fetch address count ∈ trace) :
    ∀ i < count, ContainsByte base 864 (address + BitVec.ofNat 64 i) := by
  induction run with
  | returned retired _ => exact retired.fetch_extent event
  | executed retired _ _ ih =>
    exact (List.mem_append.mp event).elim retired.fetch_extent ih

end Snappy.CompressBlock.X86_64
