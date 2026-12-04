import SnappyProofs.Compress.RISCV64EncoderArgs

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (PermissionsAgree containsSubregion)

def encoderCall (start : Invocation) (cur : Cursor start) (processed written : Nat) : Encoder.Call where
  code := encoderBase start.place.code
  descriptor := start.place.stackAt 88
  cursor := start.place.stackAt 80
  source := chunkPointer start.place processed
  target := start.place.outputPayload.base + BitVec.ofNat 64 written
  scratch := start.place.scratchTable.base
  input := (start.place.bytes.drop processed).take (chunkSize start.place processed)
  machine := cur.machine
  view := cur.cpu
  memory := cur.memory

structure Transfer (start : Invocation) (call : Encoder.Call) : Prop where
  code : call.code = encoderBase start.place.code
  input : start.place.payload.contains call.inputRegion.base call.inputRegion.size
  descriptor : start.place.fullStack.contains call.spanRegion.base call.spanRegion.size
  cursor : start.place.fullStack.contains call.cursorRegion.base call.cursorRegion.size
  stack : start.place.fullStack.contains call.stackRegion.base call.stackRegion.size
  target : start.place.outputPayload.contains call.targetRegion.base call.targetRegion.size
  scratch : call.scratchRegion = start.place.scratchTable
  scratchReady : 32776 ≤ start.place.scratchCapacity
  outputReady : ProducesOutput start.place

theorem rawListed {start : Invocation} {raw : Encoder.Image} :
    start.place.rawCode raw ∈ start.place.executable raw := by
  simp [Placement.executable]

theorem composePermissions {m n o : Memory} (first : PermissionsAgree m n)
    (second : PermissionsAgree n o) : PermissionsAgree m o :=
  ⟨fun a n h => second.1 a n (first.1 a n h), fun a n => (second.2.1 a n).trans (first.2.1 a n),
    fun a n => (second.2.2 a n).trans (first.2.2 a n)⟩

theorem transferRead {start : Invocation} {call : Encoder.Call} (shape : Transfer start call)
    {a : Addr} {width : Nat} (inside : Encoder.Readable call a width) : Readable start.place a width := by
  rcases inside with borrowed | scratch | stack
  · rcases borrowed with header | input | cursor
    · exact .inr (.inl (containsSubregion shape.descriptor header))
    · exact .inl (.inr (.inl (containsSubregion shape.input input)))
    · exact .inr (.inl (containsSubregion shape.cursor cursor))
  · exact .inr (.inr ⟨shape.scratchReady, shape.scratch ▸ scratch⟩)
  · exact .inr (.inl (containsSubregion shape.stack stack))

theorem transferWrite {start : Invocation} {call : Encoder.Call} (shape : Transfer start call)
    {a : Addr} {width : Nat} (inside : Encoder.Writable call a width) : Writable start.place a width := by
  rcases inside with cursor | scratch | target | stack
  · exact .inl (containsSubregion shape.cursor cursor)
  · exact .inr (.inr (.inr ⟨shape.scratchReady, shape.scratch ▸ scratch⟩))
  · exact .inr (.inr (.inl ⟨shape.outputReady, containsSubregion shape.target target⟩))
  · exact .inl (containsSubregion shape.stack stack)

theorem calleeGrants {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (processed written : Nat) (shape : Transfer start (encoderCall start cur processed written)) :
    Encoder.Grants raw (encoderCall start cur processed written) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m memory a width system permissions readable supported
    exact entry.grants.read m memory a width (cur.system.trans system)
      (composePermissions cur.permissions permissions) (transferRead shape readable) supported
  · intro m memory a width system permissions writable supported
    exact entry.grants.write m memory a width (cur.system.trans system)
      (composePermissions cur.permissions permissions) (transferWrite shape writable) supported
  · intro m memory a system _ _ inside alignment
    exact entry.grants.fetch m memory (start.place.rawCode raw) (cur.system.trans system) rawListed a inside alignment

theorem codeInside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (start.place.rawCode raw).valid := entry.valid _ (List.mem_append_left _ rawListed)

theorem leafLoaded {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (fit : ∀ row ∈ raw.sites, row.1 + row.2.1.bytes.length ≤ raw.extent)
    (row : Snappy.Crc32c.RISCV64.Site) (known : row ∈ raw.sites) :
    Snappy.Crc32c.RISCV64.LoadedSite cur.memory (encoderBase start.place.code + BitVec.ofNat 64 row.1) row := by
  have initial := entry.encoderLoaded row known
  have size := fit row known
  have byte (i : Nat) (bound : row.1 + i + 1 ≤ raw.extent) :
      cur.memory.cells (encoderBase start.place.code + BitVec.ofNat 64 row.1 + BitVec.ofNat 64 i) =
        start.memory.cells (encoderBase start.place.code + BitVec.ofNat 64 row.1 + BitVec.ofNat 64 i) := by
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

end Snappy.Compress.RISCV64
