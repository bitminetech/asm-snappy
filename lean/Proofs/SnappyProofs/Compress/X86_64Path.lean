import SnappyProofs.Compress.X86_64Image
import SnappyProofs.CompressBlock.X86_64FetchGrant

namespace Snappy.Compress.X86_64

open X86

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open Snappy.CompressBlock.X86_64 (Access Site ContainsByte preserve_read_outside_writeN)

namespace Block
abbrev fetch := Snappy.CompressBlock.X86_64.fetch
abbrev Retirement := Snappy.CompressBlock.X86_64.Retirement
abbrev Invocation := Snappy.CompressBlock.X86_64.Invocation
end Block

def wrapperObservation (site : Site) (before after : Cpu) : List Access :=
  match site.instruction.op with
  | .call _ => [.fetch before.rip site.bytes.length, .write (before.regs.rsp - 8) 8, .retire after.rip]
  | _ => site.observation before after

def linkedStep (base : Val) (before : Cpu) : Option (Cpu × List Access) :=
  match fetch base before with
  | some site =>
    let after := step site.instruction before
    some (after, wrapperObservation site before after)
  | none => (Block.fetch (blockBase base) before).map fun site =>
    let after := step site.instruction before
    (after, site.observation before after)

structure Retired (base : Val) (before after : Cpu) (events : List Access) : Prop where
  actual : linkedStep base before = some (after, events)
  running : before.ms = none
  live : after.ms = none

inductive Path (base : Val) : Cpu → Cpu → Nat → List Access → Prop where
  | done (s : Cpu) : Path base s s 0 []
  | more : Retired base s m seen → Path base m t n events → Path base s t (n + 1) (seen ++ events)

theorem Path.append {base : Val} {s m t : Cpu} {n k : Nat} {left right : List Access}
    (a : Path base s m n left) (b : Path base m t k right) :
    Path base s t (n + k) (left ++ right) := by
  induction a with
  | done => simpa using b
  | @more s m _ seen n events first _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 k, List.append_assoc] using Path.more first (ih b)

theorem Retired.wrapper {base : Val} {s t : Cpu} {site : Site}
    (f : fetch base s = some site) (evaluated : step site.instruction s = t)
    (running : s.ms = none) (live : t.ms = none) :
    Retired base s t (wrapperObservation site s t) := by
  exact ⟨by simp [linkedStep, f, evaluated], running, live⟩

theorem Retired.encoder {base : Val} {s t : Cpu} {site : Site}
    (outside : fetch base s = none) (run : Block.Retirement (blockBase base) site s t) :
    Retired base s t (site.observation s t) := by
  exact ⟨by simp [linkedStep, outside, run.fetched, run.evaluated], run.running, run.succeeded⟩

theorem Path.atInstruction {offset : Nat} {bytes : List UInt8} {instr : Instr} {base : Val}
    {before after : Cpu} (encoded : siteAt offset = some ⟨offset, bytes, instr⟩)
    (loaded : ImageLoaded base before.mem)
    (pc : before.rip = base + BitVec.ofNat 64 offset) (live : before.ms = none)
    (effect : step instr before = after) (nextLive : after.ms = none) :
    Path base before after 1 (wrapperObservation ⟨offset, bytes, instr⟩ before after) := by
  have inside := (site_fits _ (List.mem_of_find?_eq_some encoded)).1
  simpa using Path.more
    (Retired.wrapper (fetched_at encoded loaded pc (by omega)) effect live nextLive) (.done after)

theorem ImageLoaded.after_store {base address value : Val} {memory : Mem} {size : Size}
    (loaded : ImageLoaded base memory)
    (outside : ∀ i < 263, ¬ContainsByte address size.bytes (base + BitVec.ofNat 64 i)) :
    ImageLoaded base (memory.writeSize size address value) := by
  intro site member
  refine Eq.trans ?_ (loaded site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have inside := List.mem_range.mp hi
  have fits := (site_fits site member).1
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (preserve_read_outside_writeN _ _ _ _ _ (outside (site.offset + i) (by omega)))

theorem Path.unique {base : Val} {s t u : Cpu} {n m : Nat} {a b : List Access}
    (left : Path base s t n a) (right : Path base s u m b)
    (stopLeft : linkedStep base t = none) (stopRight : linkedStep base u = none) :
    t = u ∧ n = m ∧ a = b := by
  induction left generalizing u m b with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl, rfl⟩
    | more next _ =>
      have impossible := stopLeft.symm.trans next.actual
      cases impossible
  | more first _ ih =>
    cases right with
    | done =>
      have impossible := stopRight.symm.trans first.actual
      cases impossible
    | more next remaining =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (first.actual.symm.trans next.actual))
      obtain ⟨rfl, rfl, rfl⟩ := ih remaining stopLeft stopRight
      exact ⟨rfl, rfl, rfl⟩

private theorem located {cpu : Cpu} {site : Site} {map : Nat → Option Site} (delta : Nat)
    (seen : (do
      let row ← map delta
      guard (Site.bytesAt cpu.mem cpu.rip row.bytes.length == row.bytes)
      pure row) = some site) : map delta = some site := by
  cases available : map delta with
  | none => simp [available, Bind.bind] at seen
  | some row =>
    by_cases equal : Site.bytesAt cpu.mem cpu.rip row.bytes.length = row.bytes
    · simpa [available, equal, Bind.bind, guard] using seen
    · simp [available, equal, Bind.bind, guard, failure, Alternative.failure] at seen

private theorem pc_at {base : Val} {s : Cpu} {site : Site} {rows : List Site}
    (atSite : rows.find? (fun row => row.offset == (s.rip - base).toNat) = some site) :
    s.rip = base + BitVec.ofNat 64 site.offset := by
  have equation : (site.offset == (s.rip - base).toNat) = true := List.find?_some (p := fun row : Site => row.offset == (s.rip - base).toNat) atSite
  rw [beq_iff_eq.mp equation, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem fetched_pc {base : Val} {s : Cpu} {site : Site} (f : fetch base s = some site) :
    ∃ offset : Nat, offset < 263 ∧ s.rip = base + BitVec.ofNat 64 offset := by
  have row := located (cpu := s) (map := siteAt) (s.rip - base).toNat f
  exact ⟨site.offset, by have fit := site_fits _ (List.mem_of_find?_eq_some row); omega, pc_at row⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
private theorem block_site_bounds :
    ∀ site ∈ Snappy.CompressBlock.X86_64.sites, site.offset < 864 := by
  decide +kernel

theorem block_fetched_pc {base : Val} {s : Cpu} {site : Site}
    (f : Block.fetch (blockBase base) s = some site) :
    ∃ offset : Nat, offset < 864 ∧ s.rip = blockBase base + BitVec.ofNat 64 offset := by
  have row := located (cpu := s) (map := Snappy.CompressBlock.X86_64.siteAt)
    (s.rip - blockBase base).toNat f
  exact ⟨site.offset, block_site_bounds _ (List.mem_of_find?_eq_some row), pc_at row⟩

theorem fetch_encoder_exclusive {base : Val} {s : Cpu} {site : Site}
    (f : Block.fetch (blockBase base) s = some site) : fetch base s = none := by
  cases fetched : fetch base s with
  | none => rfl
  | some row =>
    obtain ⟨i, hi, left⟩ := fetched_pc fetched
    obtain ⟨j, hj, right⟩ := block_fetched_pc f
    simp only [blockBase] at right
    have contradiction := left.symm.trans right
    bv_omega

theorem encoder_path {base : Val} {s t : Cpu} {n : Nat} {events : List Access}
    (r : Block.Invocation (blockBase base) s t n events) : Path base s t n events := by
  induction r with
  | returned step _ =>
    simpa using Path.more (Retired.encoder (fetch_encoder_exclusive step.fetched) step) (.done _)
  | executed step _ _ ih =>
    exact .more (Retired.encoder (fetch_encoder_exclusive step.fetched) step) ih

theorem linked_stop {base : Val} {s : Cpu}
    (wrapper : ∀ i < 263, s.rip ≠ base + BitVec.ofNat 64 i)
    (encoder : ∀ i < 864, s.rip ≠ blockBase base + BitVec.ofNat 64 i) :
    linkedStep base s = none := by
  unfold linkedStep
  cases outside : fetch base s with
  | some site =>
    obtain ⟨i, bounded, atPC⟩ := fetched_pc outside
    exact (wrapper i bounded atPC).elim
  | none =>
    cases outsideRaw : Block.fetch (blockBase base) s with
    | none => rfl
    | some site =>
      obtain ⟨i, bounded, atPC⟩ := block_fetched_pc outsideRaw
      exact (encoder i bounded atPC).elim

theorem Retired.fetch_extent {base : Val} {s t : Cpu} {events : List Access}
    (r : Retired base s t events) {a : Val} {width : Nat} (seen : .fetch a width ∈ events) :
    ∀ i < width, ContainsByte base 263 (a + BitVec.ofNat 64 i) ∨
      ContainsByte (blockBase base) 864 (a + BitVec.ofNat 64 i) := by
  have actual := r.actual
  unfold linkedStep at actual
  cases outside : fetch base s with
  | some site =>
    rw [outside] at actual
    have result := Prod.mk.inj (Option.some.inj actual)
    rw [← result.2] at seen
    have observed : a = s.rip ∧ width = site.bytes.length := by
      unfold wrapperObservation at seen
      split at seen
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with eq | eq | eq
        · cases eq
          exact ⟨rfl, rfl⟩
        · cases eq
        · cases eq
      · exact Site.observation_fetch seen
    have row := located (cpu := s) (map := siteAt) (s.rip - base).toNat outside
    have range := (site_fits site (List.mem_of_find?_eq_some row)).1
    intro i hi
    apply Or.inl
    refine ⟨site.offset + i, by omega, ?_⟩
    rw [observed.1, pc_at row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  | none =>
    rw [outside] at actual
    cases raw : Block.fetch (blockBase base) s with
    | none => rw [raw] at actual; cases actual
    | some site =>
      rw [raw] at actual
      have result := Prod.mk.inj (Option.some.inj actual)
      rw [← result.2] at seen
      have retired : Block.Retirement (blockBase base) site s t := ⟨raw, result.1, r.running, r.live⟩
      rw [result.1] at seen
      exact fun i inside => Or.inr (retired.fetch_extent seen i inside)

theorem Path.fetch_extent {base : Val} {s t : Cpu} {steps : Nat} {events : List Access}
    (path : Path base s t steps events) {a : Val} {width : Nat} (seen : .fetch a width ∈ events) :
    ∀ i < width, ContainsByte base 263 (a + BitVec.ofNat 64 i) ∨
      ContainsByte (blockBase base) 864 (a + BitVec.ofNat 64 i) := by
  induction path with
  | done => cases seen
  | more first _ ih => exact (List.mem_append.mp seen).elim first.fetch_extent ih

end Snappy.Compress.X86_64
