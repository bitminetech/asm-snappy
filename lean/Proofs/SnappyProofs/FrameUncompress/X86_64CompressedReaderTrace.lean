import SnappyProofs.FrameUncompress.X86_64ReaderReturn
import SnappyProofs.FrameUncompress.X86_64ReaderSetup

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

namespace PreambleTrace

open Snappy.ReadLength.X86_64

theorem exactRun {s t : CallState} {count : Nat} {events : List (List Access)}
    (admission : callEntry s) (ran : callRuns s t count events) : events = expectedTrace s := by
  have backed : plausibleReturn s.cpu = true := by
    unfold plausibleReturn
    rw [admission.stackAddress]
    exact admission.returnCanonical
  have countWord : (s.cpu.mem.readSize .q (s.cpu.regs.rdi + 8#64)).toNat = s.call.bytes.length := by
    rw [admission.descriptorAddress]
    exact admission.count
  have bytes : ∀ j b, s.call.bytes[j]? = some b →
      s.cpu.mem.read (s.cpu.mem.readSize .q s.cpu.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec := by
    rw [admission.descriptorAddress, admission.inputAddress]
    exact admission.bytes
  have loop : canonical (s.call.codeBase + 15#64) = true := canonicalOffset admission (offset := 15) (by decide)
  have group : canonical (s.call.codeBase + 38#64) = true := canonicalOffset admission (offset := 38) (by decide)
  have good : canonical (s.call.codeBase + 63#64) = true := canonicalOffset admission (offset := 63) (by decide)
  have fail : canonical (s.call.codeBase + 73#64) = true := canonicalOffset admission (offset := 73) (by decide)
  have codeApart : outputImageApart s.call.codeBase s.cpu.regs.rsi := by
    rw [admission.outputAddress]
    exact separatedImage admission
  have stackApart : returnWordApart s.cpu.regs.rsp s.cpu.regs.rsi := by
    rw [admission.stackAddress, admission.outputAddress]
    exact separatedStack admission
  have known := invocation_fetched s.call.codeBase s.cpu s.call.bytes admission.image admission.running admission.pc
    loop group good fail backed countWord bytes codeApart stackApart
  rw [admission.descriptorAddress, admission.inputAddress, admission.outputAddress, admission.stackAddress] at known
  have returned := (execute_result s.call.codeBase s.cpu s.call.bytes admission.running admission.pc loop group good
    fail backed countWord bytes stackApart).2.1
  rw [admission.stackAddress] at returned
  have outside := callerOutside admission
  exact (ran.2.2.2.2.2.unique known (fetch_outside (ran.2.2.2.2.1.symm ▸ outside))
    (fetch_outside (returned.symm ▸ outside))).2

end PreambleTrace

def compressedReaderLeafEvents (p : Placement) (used : Nat) (encoded : List UInt8) : List (List Access) :=
  Snappy.ReadLength.X86_64.invocationEvents (readerBase p.code) (p.frameStart + 8#64)
    (p.data + BitVec.ofNat 64 used) (p.frameStart + 24#64) p.frameStart encoded

theorem readerExactRun {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat}
    {encoded : List UInt8} (ready : ReaderReady start s used encoded)
    {ret : Snappy.ReadLength.X86_64.CallState} {count : Nat} {trace : List (List Access)}
    (ran : Snappy.ReadLength.X86_64.callRuns (readerState start s used encoded) ret count trace) :
    trace = compressedReaderLeafEvents start.place used encoded :=
  PreambleTrace.exactRun (readerEntry entry ready) ran

def compressedReaderEvents (p : Placement) (used : Nat) (encoded : List UInt8) : List (List Access) :=
  readerSetupEvents p ++ (compressedReaderLeafEvents p used encoded ++
    readerReturnEvents p ((SnappyReference.readLength encoded).isNone))

end Snappy.FrameUncompress.X86_64
