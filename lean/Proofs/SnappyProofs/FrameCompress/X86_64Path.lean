import SnappyProofs.FrameCompress.X86_64Image
import SnappyProofs.CompressBlock.X86_64Prefix

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Site ContainsByte preserve_read_outside_writeN)
open Snappy.ReadLength.X86_64 (Access)

structure Retirement (base : Val) (before after : Cpu) (events : List Access) : Prop where
  actual : ∃ site, fetch base before = some site ∧ X86.step site.instruction before = after ∧
    before.ms = none ∧ after.ms = none ∧ events = observes site before

inductive LocalPath (base : Val) : Cpu → Cpu → List (List Access) → Prop where
  | done (cpu : Cpu) : LocalPath base cpu cpu []
  | more (head : Retirement base before mid event) (tail : LocalPath base mid finish rest) :
      LocalPath base before finish (event :: rest)

theorem LocalPath.one {site : Site} {base : Val} {before after : Cpu}
    (encoded : siteAt site.offset = some site) (loaded : ImageLoaded base before.mem)
    (pc : before.rip = base + BitVec.ofNat 64 site.offset) (live : before.ms = none)
    (effect : X86.step site.instruction before = after) (nextLive : after.ms = none) :
    LocalPath base before after [observes site before] := by
  have inside := (site_fits site (List.mem_of_find?_eq_some encoded)).1
  exact .more ⟨site, fetched_at encoded loaded pc (by omega), effect, live, nextLive, rfl⟩ (.done after)

theorem LocalPath.atInstruction {offset : Nat} {bytes : List UInt8} {instr : Instr} {base : Val}
    {before after : Cpu} (encoded : siteAt offset = some ⟨offset, bytes, instr⟩)
    (loaded : ImageLoaded base before.mem)
    (pc : before.rip = base + BitVec.ofNat 64 offset) (live : before.ms = none)
    (effect : X86.step instr before = after) (nextLive : after.ms = none) :
    LocalPath base before after [observes ⟨offset, bytes, instr⟩ before] :=
  one (site := ⟨offset, bytes, instr⟩) encoded loaded pc live effect nextLive

theorem LocalPath.append {base : Val} {s m t : Cpu} {left right : List (List Access)}
    (a : LocalPath base s m left) (b : LocalPath base m t right) :
    LocalPath base s t (left ++ right) := by
  induction a with
  | done => exact b
  | more first _ ih => exact .more first (ih b)

theorem ImageLoaded.after_store {base address value : Val} {memory : Mem} {size : Size}
    (loaded : ImageLoaded base memory)
    (outside : ∀ i < 478, ¬ContainsByte address size.bytes (base + BitVec.ofNat 64 i)) :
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

theorem crc_target (base : Val) :
    base + 164#64 + 5#64 + 0xfffffffffffff947#64 = crcBase base := by
  unfold crcBase
  bv_omega

theorem block_target (base : Val) :
    base + 232#64 + 5#64 + 0xfffffffffffff953#64 = blockBase base := by
  unfold blockBase
  bv_omega

theorem call_effect (s : Cpu) (delta : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + delta) = true) :
    step ⟨.call (.rel delta), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + delta) := by
  simp [step, Cpu.stopped, live, target, Cpu.setRip]

end Snappy.FrameCompress.X86_64
