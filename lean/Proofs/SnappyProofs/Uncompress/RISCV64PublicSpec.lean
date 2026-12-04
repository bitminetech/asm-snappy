import SnappyProofs.Uncompress.RISCV64DecoderEntry
import SnappyProofs.UncompressBlock.RISCV64Expected

noncomputable section

namespace Snappy.Uncompress.RISCV64

open Snappy.UncompressBlock (HeaderObservation encodingMetadata)

def decoderControl (p : Placement) : List Snappy.UncompressBlock.RISCV64.ControlHeader :=
  match SnappyReference.readLength p.bytes with
  | none => []
  | some (n, used) => if p.capacity < 24 + n then []
    else Snappy.UncompressBlock.RISCV64.publicEncoding (decoderLayout p n used)

def metadata (p : Placement) : List HeaderObservation :=
  match SnappyReference.readLength p.bytes with
  | none => []
  | some (n, used) => if p.capacity < 24 + n then [] else
      let body := p.bytes.drop used
      encodingMetadata n body 0 body.length

/-- The trace depends on buffer geometry and Snappy encoding control. The
literal bytes after the preamble and previous output data may vary. -/
structure PublicPlacement (a b : Placement) : Prop where
  code : a.code = b.code
  header : a.header = b.header
  input : a.input = b.input
  output : a.output = b.output
  capacity : a.capacity = b.capacity
  stack : a.stack = b.stack
  length : a.bytes.length = b.bytes.length
  preamble : a.bytes.take 5 = b.bytes.take 5
  control : decoderControl a = decoderControl b
  semantic : metadata a = metadata b

def PublicEq (a b : Invocation) : Prop :=
  PublicPlacement a.place b.place ∧ a.view.reg 1 = b.view.reg 1

def ProtectedEq (a b : Invocation) : Prop :=
  PublicEq a b ∧ a.place.bytes = b.place.bytes

end Snappy.Uncompress.RISCV64
