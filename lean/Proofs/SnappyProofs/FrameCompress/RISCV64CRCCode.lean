import SnappyProofs.FrameCompress.RISCV64Identifier
import SnappyProofs.Crc32c.RISCV64Call

noncomputable section

set_option maxRecDepth 65000
set_option maxHeartbeats 7000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (CallCode LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Region containsOffset pcEven_offset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)

theorem crcPC_bounds {site : Site} (known : site ∈ Snappy.Crc32c.RISCV64.sites) :
    site.offset + site.encoding.bytes.length ≤ 98 ∧ site.offset % 2 = 0 := by
  let list := Snappy.Crc32c.RISCV64.sites
  have checked : ∀ i : Fin list.length,
      list[i.val].offset + list[i.val].encoding.bytes.length ≤ 98 ∧ list[i.val].offset % 2 = 0 := by
    decide +kernel
  obtain ⟨i, inside, exactSite⟩ := List.getElem_of_mem known
  exact exactSite ▸ checked ⟨i, inside⟩

theorem crc_base_nat {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (crcBase start.place.code).toNat = start.place.code.toNat - 1728 := by
  have above := entry.native start.place.crcCode (by simp [Placement.executable])
  change (crcBase start.place.code).toNat + 100 ≤ 2 ^ 56 at above
  unfold crcBase at *
  by_cases below : start.place.code.toNat < 1728
  · rw [BitVec.toNat_sub] at above
    change (2 ^ 64 - 1728 + start.place.code.toNat) % 2 ^ 64 + 100 ≤ 2 ^ 56 at above
    omega
  · exact BitVec.toNat_sub_of_le (by change 1728 ≤ start.place.code.toNat; omega)

theorem crc_base_aligned {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (crcBase start.place.code).toNat % 4 = 0 := by
  have nat := crc_base_nat entry
  have aligned := entry.alignment.1
  omega

theorem crcImageKept {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) {site : Site} (known : site ∈ Snappy.Crc32c.RISCV64.sites) :
    LoadedSite cur.memory (crcBase start.place.code + BitVec.ofNat 64 site.offset) site := by
  have image := entry.crcLoaded site known
  have code : start.place.crcCode ∈ start.place.executable raw := by simp [Placement.executable]
  have valid := entry.valid start.place.crcCode (List.mem_append_left _ code)
  have fits := (crcPC_bounds known).1
  have part (n : Nat) (bound : site.offset + n ≤ 98) (i : Nat) (hi : i < n) :
      cur.memory.cells (crcBase start.place.code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) =
        start.memory.cells (crcBase start.place.code + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact cursorExecutable entry cur code
      (containsOffset valid (by change site.offset + i + 1 ≤ 100; omega) (by decide))
  unfold LoadedSite at image ⊢
  cases encoding : site.encoding with
  | compressed word =>
    rw [encoding] at fits image
    change site.offset + 2 ≤ 98 at fits
    exact (show cur.memory.read16 _ = start.memory.read16 _ by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, part 2 fits 0 (by decide), part 2 fits 1 (by decide)]).trans image
  | base word =>
    rw [encoding] at fits image
    change site.offset + 4 ≤ 98 at fits
    exact (show cur.memory.read32 _ = start.memory.read32 _ by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, part 4 fits 0 (by decide), part 4 fits 1 (by decide),
        part 4 fits 2 (by decide), part 4 fits 3 (by decide)]).trans image

theorem crcCallCode {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) : CallCode cur.machine cur.memory (crcBase start.place.code) := by
  have listed : start.place.crcCode ∈ start.place.executable raw := by simp [Placement.executable]
  have valid := entry.valid start.place.crcCode (List.mem_append_left _ listed)
  have crcEven : (crcBase start.place.code).toNat % 2 = 0 := by
    have aligned := crc_base_aligned entry
    omega
  have pcEven (row : Site) (known : row ∈ Snappy.Crc32c.RISCV64.sites) :
      (start.place.crcCode.base + BitVec.ofNat 64 row.offset).toNat % 2 = 0 := by
    have facts := crcPC_bounds known
    rw [byteOffsetNat valid (by change row.offset < 100; omega), Nat.add_mod]
    change (((crcBase start.place.code).toNat % 2 + row.offset % 2)) % 2 = 0
    rw [crcEven, facts.2]
  refine ⟨fun row known => crcImageKept entry cur known, ?_, ?_⟩
  · intro row known
    exact pcEven_offset crcEven (by
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      exact (crcPC_bounds known).2)
  · intro state held row known
    have facts := crcPC_bounds known
    have within := containsOffset valid (offset := row.offset) (width := 2)
      (by change row.offset + 2 ≤ 100; omega) (by decide)
    exact entry.grants.fetch state cur.memory start.place.crcCode (cur.system.trans held) listed _
      within (pcEven row known)

end Snappy.FrameCompress.RISCV64
