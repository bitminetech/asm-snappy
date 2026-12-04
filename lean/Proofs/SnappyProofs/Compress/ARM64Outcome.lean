import SnappyProofs.Compress.ARM64BlockReturn

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64 (spanBytes)

def SameOutcome (first second : Invocation) (afterFirst afterSecond : State) : Prop :=
  afterFirst.readReg64 .x0 = afterSecond.readReg64 .x0 ∧
  (afterFirst.readReg64 .x0 = 0#64 →
    afterFirst.mem.read64 (first.place.target.base + 8#64) = afterSecond.mem.read64 (second.place.target.base + 8#64) ∧
    ∃ bytes : List UInt8,
      afterFirst.mem.read64 (first.place.target.base + 16#64) = BitVec.ofNat 64 bytes.length ∧
      afterSecond.mem.read64 (second.place.target.base + 16#64) = BitVec.ofNat 64 bytes.length ∧
      spanBytes afterFirst.mem (outputBody first) bytes.length = bytes ∧
      spanBytes afterSecond.mem (outputBody second) bytes.length = bytes)

end Snappy.Compress.ARM64
