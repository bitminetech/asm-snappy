import SnappyProofs.Compress.RISCV64ChunkBytes
import SnappyProofs.Compress.ARM64Reference

noncomputable section

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def outputBytes (p : Placement) (encoded : List UInt8) : List UInt8 := prefixBytes p ++ encoded

def placedBytes (p : Placement) (m : Memory) (bytes : List UInt8) : Prop :=
  ∀ i b, bytes[i]? = some b → m.read8 (p.outputPayload.base + BitVec.ofNat 64 i) = b.toBitVec

structure LoopState (start : Invocation) (cur : Cursor start) (processed : Nat) (encoded : List UInt8) : Prop where
  pc : cur.cpu.pc = start.place.code + 128#64
  registers : SuccessRegisters start.place cur.cpu
  position : cur.cpu.reg 21 = BitVec.ofNat 64 processed
  within : processed ≤ start.place.bytes.length
  frame : FrameSaved start cur.memory
  cursor : cur.memory.read64 (start.place.stackAt 80) =
    start.place.outputPayload.base + BitVec.ofNat 64 (outputBytes start.place encoded).length
  bytes : placedBytes start.place cur.memory (outputBytes start.place encoded)
  reference : Chunks (start.place.bytes.take processed).toByteArray encoded
  budget : if processed < start.place.bytes.length then
    (outputBytes start.place encoded).length ≤ intermediateBudget processed
    else (outputBytes start.place encoded).length ≤ SnappyReference.blockBound start.place.bytes.length

structure LoopDone (start : Invocation) (finish : Cursor start) (serialized : List UInt8) : Prop where
  pc : finish.cpu.pc = start.place.code + 168#64
  registers : SuccessRegisters start.place finish.cpu
  frame : FrameSaved start finish.memory
  cursor : finish.memory.read64 (start.place.stackAt 80) =
    start.place.outputPayload.base + BitVec.ofNat 64 (outputBytes start.place serialized).length
  bytes : placedBytes start.place finish.memory (outputBytes start.place serialized)
  reference : Chunks start.place.bytes.toByteArray serialized
  budget : (outputBytes start.place serialized).length ≤ SnappyReference.blockBound start.place.bytes.length

theorem inputPrefix_extend (p : Placement) (processed count : Nat) :
    (p.bytes.take processed).toByteArray ++ ((p.bytes.drop processed).take count).toByteArray =
      (p.bytes.take (processed + count)).toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.data_append, List.take_add]

inductive LoopRun (start : Invocation) (raw : Encoder.Image) :
    Cursor start → Nat → List UInt8 → List Event → Cursor start → List UInt8 → Prop where
  | done {cur finish : Cursor start} {serialized : List UInt8} :
      LoopState start cur start.place.bytes.length serialized →
      Encoder.Retirement wrapperImage start.place.code
        (Snappy.ReadLength.RISCV64.site start.place.code 128 4) cur.machine finish.machine →
      LoopDone start finish serialized → Untouched cur.cpu finish.cpu →
      LoopRun start raw cur start.place.bytes.length serialized
        [Snappy.ReadLength.RISCV64.site start.place.code 128 4] finish serialized
  | next {cur caller after final : Cursor start} {processed : Nat} {encoded serialized : List UInt8}
      {emitted : ByteArray} {inner tail : List Event} :
      LoopState start cur processed encoded →
      processed < start.place.bytes.length →
      ChunkStep start raw cur caller after processed (outputBytes start.place encoded).length emitted inner →
      LoopRun start raw after (processed + chunkSize start.place processed) (encoded ++ emitted.toList) tail final serialized →
      LoopRun start raw cur processed encoded
        ((chunkPrologue start.place processed ++ inner ++ chunkEpilogue start.place) ++ tail) final serialized

theorem LoopRun.path {start : Invocation} {raw : Encoder.Image} {cur after : Cursor start}
    {processed : Nat} {encoded serialized : List UInt8} {trace : List Event}
    (run : LoopRun start raw cur processed encoded trace after serialized) :
    Path raw start.place trace cur.machine after.machine := by
  induction run with
  | done _ gate _ _ => exact .next (.wrapper gate) (.done _)
  | next _ _ handoff _ rest => exact handoff.path.append rest

theorem LoopRun.doneResult {start : Invocation} {raw : Encoder.Image} {cur after : Cursor start}
    {processed : Nat} {encoded serialized : List UInt8} {trace : List Event}
    (run : LoopRun start raw cur processed encoded trace after serialized) : LoopDone start after serialized := by
  induction run with
  | done _ _ result _ => exact result
  | next _ _ _ _ final => exact final

theorem LoopRun.untouched {start : Invocation} {raw : Encoder.Image} {cur finish : Cursor start}
    {processed : Nat} {initial serialized : List UInt8} {trace : List Event}
    (run : LoopRun start raw cur processed initial trace finish serialized) :
    Untouched cur.cpu finish.cpu := by
  induction run with
  | done _ _ _ keep => exact keep
  | next _ _ step _ tail => exact step.untouched.trans tail

end Snappy.Compress.RISCV64
