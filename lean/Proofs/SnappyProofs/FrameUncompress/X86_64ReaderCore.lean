import SnappyProofs.ReadLength.X86_64Memory
import SnappyProofs.ReadLength.X86_64Frame

namespace Snappy.FrameUncompress.X86_64.ReaderCore

open X86 Snappy.ReadLength.X86_64

/-- Replay the linked preamble reader from its admitted native entry. -/
theorem replayCore {s : CallState} (entry : callEntry s) :
    let t : CallState := ⟨s.call, s.grants, execute s.call.codeBase s.cpu⟩
    callRuns s t (expectedTrace s).length (expectedTrace s) ∧ callReference s t ∧ callABI s t := by
  have canonicalReturn : plausibleReturn s.cpu = true := by
    unfold plausibleReturn
    rw [entry.stackAddress]
    exact entry.returnCanonical
  have count : (s.cpu.mem.readSize .q (s.cpu.regs.rdi + 8#64)).toNat = s.call.bytes.length := by
    rw [entry.descriptorAddress]
    exact entry.count
  have bytes : ∀ j b, s.call.bytes[j]? = some b →
      s.cpu.mem.read (s.cpu.mem.readSize .q s.cpu.regs.rdi + BitVec.ofNat 64 j) = b.toBitVec := by
    rw [entry.descriptorAddress, entry.inputAddress]
    exact entry.bytes
  have stackApart : returnWordApart s.cpu.regs.rsp s.cpu.regs.rsi := by
    rw [entry.stackAddress, entry.outputAddress]
    exact separatedStack entry
  have codeApart : outputImageApart s.call.codeBase s.cpu.regs.rsi := by
    rw [entry.outputAddress]
    exact separatedImage entry
  have loops : canonical (s.call.codeBase + 15#64) = true := canonicalOffset entry (offset := 15) (by decide)
  have group : canonical (s.call.codeBase + 38#64) = true := canonicalOffset entry (offset := 38) (by decide)
  have success : canonical (s.call.codeBase + 63#64) = true := canonicalOffset entry (offset := 63) (by decide)
  have corrupt : canonical (s.call.codeBase + 73#64) = true := canonicalOffset entry (offset := 73) (by decide)
  have path := invocation_fetched s.call.codeBase s.cpu s.call.bytes entry.image entry.running entry.pc
    loops group success corrupt canonicalReturn count bytes codeApart stackApart
  rw [entry.descriptorAddress, entry.inputAddress, entry.outputAddress, entry.stackAddress] at path
  obtain ⟨live, returned, sp, outcome⟩ := execute_result s.call.codeBase s.cpu s.call.bytes
    entry.running entry.pc loops group success corrupt canonicalReturn count bytes stackApart
  rw [entry.stackAddress] at returned
  rw [entry.outputAddress] at outcome
  exact ⟨⟨rfl, rfl, rfl, live, returned, path⟩, outcome, path.preserveFrame, sp, returned⟩

end Snappy.FrameUncompress.X86_64.ReaderCore
