import SnappyProofs.Uncompress.ARM64Expected

namespace Snappy.Uncompress.ARM64

open Arm64

def preambleSites : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def restoreSites : List Nat := [38,39,40,41,42,43,44]
def decoderSites : List Nat := [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]

def refusalSites (capacity : Nat) : List Nat :=
  if capacity < 24 then [15,16,17,18,19,37] else [15,16,17,18,19,20,21,37]

def decoderExitSites (ok : Bool) : List Nat :=
  if ok then [31,32,33,34,35,36] else [31]

def wrapperObservations (s : Invocation) (sites : List Nat) : List Access :=
  nominalTrace s.cpu.pc (callerAddresses s) sites

def startingTrace (s : Invocation) (reader : List ReaderEvent) : List Access :=
  wrapperObservations s preambleSites ++ reader.flatMap readerAccess

/-- The complete execution decomposes at actual local branch links, with the
fixed wrapper sites and the certified callee traces in their retired order. -/
inductive TraceDescription (s : Invocation) : Nat → List Access → Prop where
  | badPreamble {readerState readerSteps wrapper reader}
      (run : ReadTransition s readerState readerSteps wrapper reader)
      (answer : readerAnswer s = none) :
      TraceDescription s (15 + readerSteps + (1 + 7))
        (startingTrace s reader ++ wrapperObservations s (15 :: restoreSites))
  | smallOutput {readerState readerSteps wrapper reader declared used}
      (run : ReadTransition s readerState readerSteps wrapper reader)
      (answer : readerAnswer s = some (declared, used)) (short : shortOutput s declared) :
      TraceDescription s (15 + readerSteps + (refusalSites s.capacity ++ restoreSites).length)
        (startingTrace s reader ++ wrapperObservations s (refusalSites s.capacity ++ restoreSites))
  | decoder {readerState readerSteps wrapper reader declared used final decoderSteps decoderTrace ok}
      (run : ReadTransition s readerState readerSteps wrapper reader)
      (answer : readerAnswer s = some (declared, used))
      (ready : DecodeReady s (lengthCheck s.cpu.pc readerState.cpu) declared used)
      (decoded : Snappy.UncompressBlock.ARM64.CompletedRun
        (calledBlock s.cpu.pc (lengthCheck s.cpu.pc readerState.cpu)) final decoderSteps decoderTrace)
      (status : ok = (SnappyReference.uncompressBlock (s.bytes.toList.drop used) declared).toOption.isSome) :
      TraceDescription s (15 + readerSteps + decoderSites.length + decoderSteps + (decoderExitSites ok ++ restoreSites).length)
        (startingTrace s reader ++ wrapperObservations s decoderSites ++ decoderTrace ++
          wrapperObservations s (decoderExitSites ok ++ restoreSites))

end Snappy.Uncompress.ARM64
