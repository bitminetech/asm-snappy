import SnappyProofs.FrameUncompress.ARM64ScalarDecode
import SnappyProofs.FrameUncompress.ARM64LiveMemory

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 24000
set_option maxHeartbeats 6700000

def CodeIntact (origin : Invocation) (s : State) : Prop :=
  ∀ a, FetchByte origin a → s.mem.cells a = origin.cpu.mem.cells a

inductive LinkedOpcode (origin : Invocation) (pc : Addr) (op : Instr) : Prop where
  | wrapper (site : Site) (location : pc = address origin.code site) (selected : decoded site = some op)
  | reader (site : Fin Snappy.ReadLength.Image.arm64Words.length)
      (location : pc = readerBase origin.code + BitVec.ofNat 64 (4 * site.val))
      (selected : decode Snappy.ReadLength.Image.arm64Words[site] = some op)
  | block (site : Fin 95)
      (location : pc = blockBase origin.code + BitVec.ofNat 64 (4 * site.val))
      (selected : Snappy.UncompressBlock.ARM64.decoded site.val = some op)
  | checksum (site : Fin Snappy.Crc32c.ARM64.words.length)
      (location : pc = crcBase origin.code + BitVec.ofNat 64 (4 * site.val))
      (selected : decode Snappy.Crc32c.ARM64.words[site.val] = some op)

theorem LinkedOpcode.scalar {origin : Invocation} {pc : Addr} {op : Instr}
    (known : LinkedOpcode origin pc op) : scalar op = true := by
  cases known with
  | wrapper i _ decoded => simpa only [decoded, Option.any_some] using scalarWrapper i
  | reader i _ decoded => simpa only [decoded, Option.any_some] using scalarReader i
  | block i _ decoded => simpa only [decoded, Option.any_some] using scalarBlock i
  | checksum i _ decoded => simpa only [decoded, Option.any_some] using scalarChecksum i

private theorem fetchedWord {origin : Invocation} {s : State} {op : Instr}
    (fetched : (program origin.code).fetchMem s.mem s.pc = some op) :
    s.pc.toNat % 4 = 0 ∧ decode (s.mem.read32 s.pc) = some op := by
  unfold Program.fetchMem at fetched
  simp only [show (program origin.code).externAt? s.pc = none from rfl,
    Option.isSome_none, Bool.false_eq_true, ite_false] at fetched
  split at fetched
  · contradiction
  · rename_i aligned
    split at fetched
    · contradiction
    · exact ⟨Classical.not_not.mp aligned, fetched⟩

private theorem indexOfPC {region : Region} {n : Nat} {pc : Addr} (valid : region.valid)
    (size : region.size = 4 * n) (baseAligned : region.base.toNat % 4 = 0)
    (pcAligned : pc.toNat % 4 = 0) (contains : region.contains ⟨pc, 1⟩) :
    ∃ i : Fin n, pc = region.base + BitVec.ofNat 64 (4 * i.val) := by
  have area : region.base.toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ region.base.toNat + region.size := contains
  have span : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  let i := (pc.toNat - region.base.toNat) / 4
  have aligned : region.base.toNat + 4 * i = pc.toNat := by unfold i; omega
  have fits : i < n := by omega
  refine ⟨⟨i, fits⟩, BitVec.eq_of_toNat_eq ?_⟩
  have endAt := pc.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + 4 * i < 2 ^ 64), aligned]

private theorem intactWord {origin : Invocation} {s : State} (entry : Entry origin) (image : CodeIntact origin s)
    {region : Region} (regionCode : region ∈ codeRegions origin) {offset : Nat} (inside : offset + 4 ≤ region.size) :
    s.mem.read32 (region.base + BitVec.ofNat 64 offset) = origin.cpu.mem.read32 (region.base + BitVec.ofNat 64 offset) := by
  apply read32_eq_of_cells
  intro i within
  have valid := entry.valid region (by simp [regionCode])
  have word := containsOffset valid (i := offset) (width := 4) inside (by decide)
  exact image _ ⟨region, regionCode, regionLane valid word within⟩

theorem extractLinkedOpcode {origin : Invocation} {s : State} {op : Instr}
    (entry : Entry origin) (image : CodeIntact origin s) (pc : CodePC origin s.pc)
    (fetched : (program origin.code).fetchMem s.mem s.pc = some op) : LinkedOpcode origin s.pc op := by
  obtain ⟨aligned, current⟩ := fetchedWord fetched
  obtain ⟨region, classified, fits⟩ := pc
  simp only [codeRegions, List.mem_cons, List.not_mem_nil, or_false] at classified
  rcases classified with rfl | rfl | rfl | rfl
  · have baseAligned : origin.code.toNat % 4 = 0 := by
      have zero := (entry.loaded.wrapper ⟨0, by decide⟩).1
      change (origin.code + 0#64).toNat % 4 = 0 at zero
      rwa [BitVec.add_zero] at zero
    obtain ⟨i, location⟩ := indexOfPC (entry.valid (wrapperRegion origin) (by simp [codeRegions]))
      (by rfl : (wrapperRegion origin).size = 4 * Image.arm64Words.length) baseAligned aligned fits
    have word := intactWord entry image (region := wrapperRegion origin) (by simp [codeRegions])
      (offset := 4 * i.val) (by have := i.isLt; change i.val < 144 at this; change 4 * i.val + 4 ≤ 576; omega)
    change s.pc = address origin.code i at location
    change s.mem.read32 (address origin.code i) = origin.cpu.mem.read32 (address origin.code i) at word
    rw [location, word, (entry.loaded.wrapper i).2.2] at current
    exact .wrapper i location current
  · have baseAligned : (readerBase origin.code).toNat % 4 = 0 := by
      have zero := (entry.loaded.reader ⟨0, by decide⟩).1
      change (readerBase origin.code + 0#64).toNat % 4 = 0 at zero
      rwa [BitVec.add_zero] at zero
    obtain ⟨i, location⟩ := indexOfPC (entry.valid (readerRegion origin) (by simp [codeRegions]))
      (by rfl : (readerRegion origin).size = 4 * Snappy.ReadLength.Image.arm64Words.length) baseAligned aligned fits
    have word := intactWord entry image (region := readerRegion origin) (by simp [codeRegions])
      (offset := 4 * i.val) (by have := i.isLt; change i.val < 24 at this; change 4 * i.val + 4 ≤ 96; omega)
    change s.pc = readerBase origin.code + BitVec.ofNat 64 (4 * i.val) at location
    change s.mem.read32 (readerBase origin.code + BitVec.ofNat 64 (4 * i.val)) =
      origin.cpu.mem.read32 (readerBase origin.code + BitVec.ofNat 64 (4 * i.val)) at word
    rw [location, word, (entry.loaded.reader i).2.2] at current
    exact .reader i location current
  · have baseAligned : (blockBase origin.code).toNat % 4 = 0 := by
      have zero := (entry.loaded.block 0 (by decide)).1
      change (blockBase origin.code + 0#64).toNat % 4 = 0 at zero
      rwa [BitVec.add_zero] at zero
    obtain ⟨i, location⟩ := indexOfPC (entry.valid (blockRegion origin) (by simp [codeRegions]))
      (by rfl : (blockRegion origin).size = 4 * 95) baseAligned aligned fits
    have word := intactWord entry image (region := blockRegion origin) (by simp [codeRegions])
      (offset := 4 * i.val) (by have := i.isLt; change 4 * i.val + 4 ≤ 380; omega)
    change s.pc = blockBase origin.code + BitVec.ofNat 64 (4 * i.val) at location
    change s.mem.read32 (blockBase origin.code + BitVec.ofNat 64 (4 * i.val)) =
      origin.cpu.mem.read32 (blockBase origin.code + BitVec.ofNat 64 (4 * i.val)) at word
    rw [location, word, (entry.loaded.block i.val i.isLt).2.2] at current
    exact .block i location current
  · have baseAligned : (crcBase origin.code).toNat % 4 = 0 := by
      have zero := (entry.loaded.checksum.code ⟨0, by decide⟩).1
      change (crcBase origin.code + 0#64).toNat % 4 = 0 at zero
      rwa [BitVec.add_zero] at zero
    obtain ⟨i, location⟩ := indexOfPC (entry.valid (checksumRegion origin) (by simp [codeRegions]))
      (by rfl : (checksumRegion origin).size = 4 * Snappy.Crc32c.ARM64.words.length) baseAligned aligned fits
    have word := intactWord entry image (region := checksumRegion origin) (by simp [codeRegions])
      (offset := 4 * i.val) (by have := i.isLt; change i.val < 20 at this; change 4 * i.val + 4 ≤ 80; omega)
    change s.pc = crcBase origin.code + BitVec.ofNat 64 (4 * i.val) at location
    change s.mem.read32 (crcBase origin.code + BitVec.ofNat 64 (4 * i.val)) =
      origin.cpu.mem.read32 (crcBase origin.code + BitVec.ofNat 64 (4 * i.val)) at word
    rw [location, word, (entry.loaded.checksum.code i).2.2] at current
    exact .checksum i location current

end Snappy.FrameUncompress.ARM64
