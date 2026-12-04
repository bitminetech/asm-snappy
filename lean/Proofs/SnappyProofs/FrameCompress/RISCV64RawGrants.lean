import SnappyProofs.FrameCompress.RISCV64RawGeometry

noncomputable section

namespace Snappy.FrameCompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containsSubregion)

theorem rawListed {start : Invocation} {raw : Encoder.Image} :
    start.place.rawCode raw ∈ start.place.executable raw := by
  simp [Placement.executable]

theorem composePermissions {m n o : Memory} (first : PermissionsAgree m n)
    (second : PermissionsAgree n o) : PermissionsAgree m o :=
  ⟨fun a n h => second.1 a n (first.1 a n h), fun a n => (second.2.1 a n).trans (first.2.1 a n),
    fun a n => (second.2.2 a n).trans (first.2.2 a n)⟩


theorem rawRead {start : Invocation} {call : Encoder.Call} (shape : RawGeometry start.place call)
    (space : ProducesOutput start.place) {a : Addr} {width : Nat}
    (inside : Encoder.Readable call a width) : Readable start.place a width := by
  rcases inside with borrowed | scratch | stack
  · rcases borrowed with header | input | cursor
    · exact .inr (.inl (containsSubregion shape.descriptor header))
    · exact .inl (.inr (.inl (containsSubregion shape.payload input)))
    · exact .inr (.inl (containsSubregion shape.cursor cursor))
  · exact .inr (.inr ⟨space, containsSubregion shape.table scratch⟩)
  · exact .inr (.inl (containsSubregion shape.stack stack))

theorem rawWrite {start : Invocation} {call : Encoder.Call} (shape : RawGeometry start.place call)
    (space : ProducesOutput start.place) {a : Addr} {width : Nat}
    (inside : Encoder.Writable call a width) : Writable start.place a width := by
  rcases inside with cursor | scratch | target | stack
  · exact .inl (containsSubregion shape.cursor cursor)
  · exact .inr (.inr (.inr ⟨space, containsSubregion shape.table scratch⟩))
  · exact .inr (.inr (.inr ⟨space, containsSubregion shape.target target⟩))
  · exact .inl (containsSubregion shape.stack stack)

theorem rawGrants {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cur : Cursor start)
    {position width : Nat} (ready : RawReady start cur position width) :
    Encoder.Grants image (rawCall cur position width) := by
  let geometry := rawGeometry entry ready
  refine ⟨?_, ?_, ?_⟩
  · intro m memory a lanes system permissions readable supported
    exact entry.grants.read m memory a lanes (cur.system.trans system)
      (composePermissions cur.permissions permissions) (rawRead geometry ready.space readable) supported
  · intro m memory a lanes system permissions writable supported
    exact entry.grants.write m memory a lanes (cur.system.trans system)
      (composePermissions cur.permissions permissions) (rawWrite geometry ready.space writable) supported
  · intro m memory a system _ _ inside alignment
    exact entry.grants.fetch m memory (start.place.rawCode image) (cur.system.trans system) rawListed a inside alignment

theorem codeInside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (start.place.rawCode raw).valid := entry.valid _ (List.mem_append_left _ rawListed)

theorem leafLoaded {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (fit : ∀ row ∈ raw.sites, row.1 + row.2.1.bytes.length ≤ raw.extent)
    (row : Snappy.Crc32c.RISCV64.Site) (known : row ∈ raw.sites) :
    Snappy.Crc32c.RISCV64.LoadedSite cur.memory (blockBase start.place.code + BitVec.ofNat 64 row.1) row := by
  have initial := entry.encoderLoaded row known
  have size := fit row known
  have byte (i : Nat) (bound : row.1 + i + 1 ≤ raw.extent) :
      cur.memory.cells (blockBase start.place.code + BitVec.ofNat 64 row.1 + BitVec.ofNat 64 i) =
        start.memory.cells (blockBase start.place.code + BitVec.ofNat 64 row.1 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cursorExecutable entry cur rawListed
      (Snappy.ReadLength.RISCV64.containsOffset (codeInside entry) bound (by decide))
  change (match row.2.1 with
    | .compressed word => cur.memory.read16 _ = word
    | .base word => cur.memory.read32 _ = word)
  change (match row.2.1 with
    | .compressed word => start.memory.read16 _ = word
    | .base word => start.memory.read32 _ = word) at initial
  cases form : row.2.1 with
  | compressed word =>
    rw [form] at size initial
    change row.1 + 2 ≤ raw.extent at size
    exact (show cur.memory.read16 _ = start.memory.read16 _ by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, byte 0 (by omega), byte 1 (by omega)]).trans initial
  | base word =>
    rw [form] at size initial
    change row.1 + 4 ≤ raw.extent at size
    exact (show cur.memory.read32 _ = start.memory.read32 _ by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, byte 0 (by omega), byte 1 (by omega),
        byte 2 (by omega), byte 3 (by omega)]).trans initial

end Snappy.FrameCompress.RISCV64
