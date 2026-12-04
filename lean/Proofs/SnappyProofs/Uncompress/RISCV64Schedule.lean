import SnappyProofs.Uncompress.RISCV64Footprint

noncomputable section

namespace Snappy.Uncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)

def readerSchedule (p : Placement) : List Event :=
  Snappy.ReadLength.RISCV64.expectedTrace (readerBase p.code)
    (p.stackAt 80) p.input.base (p.stackAt 96) p.bytes

def sharedSchedule (p : Placement) : List Event :=
  (beforeReaderTrace p ++ readerSchedule p) ++ guardTrace p (SnappyReference.readLength p.bytes).isSome

def decoderSchedule (p : Placement) (n used : Nat) : List Event :=
  Snappy.UncompressBlock.RISCV64.publicSchedule (decoderLayout p n used)

def resultSchedule (p : Placement) : List Event :=
  match SnappyReference.readLength p.bytes with
  | none => []
  | some (n, used) =>
    if p.capacity < 24 + n then [Snappy.ReadLength.RISCV64.site p.code 116 2]
    else
      (((packSourceTrace p ++ packOutputTrace p) ++ decoderSchedule p n used) ++
        [Snappy.ReadLength.RISCV64.site p.code 98 2]) ++
      if (SnappyReference.uncompressBlock (p.bytes.drop used) n).toOption.isSome then publishTrace p else []

def publicSchedule (p : Placement) : List Event :=
  (sharedSchedule p ++ resultSchedule p) ++ returnTrace p

end Snappy.Uncompress.RISCV64
