import SnappyProofs.UncompressBlock.X86_64Isolation
import SnappyProofs.UncompressBlock.X86_64DecodeBody

namespace Snappy.UncompressBlock.X86_64

open X86

def HeaderRead (initial : Cpu) (address : Val) : Prop :=
  SourceHeaderByte initial address ∨ OutputHeaderByte initial address ∨ StackByte initial address

def publicEncoding (initial : Cpu) : List HeaderObservation :=
  encodingMetadata (outputSize initial) (sourceBytes initial) 0 (sourceSize initial)

/-- The source-level projection admits arbitrary literal payload values.
The old destination bytes are also arbitrary. The stack word and borrowed
Span descriptors follow the ordinary x86-64 core ABI. -/
structure PublicEquivalent (left right : CallState) : Prop where
  environment : eraseMemory left.cpu = eraseMemory right.cpu
  header : agreeOn (HeaderRead left.cpu) left.cpu.mem right.cpu.mem
  encoding : publicEncoding left.cpu = publicEncoding right.cpu

end Snappy.UncompressBlock.X86_64
