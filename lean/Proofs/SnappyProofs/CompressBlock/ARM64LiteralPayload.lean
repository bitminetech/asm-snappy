import SnappyProofs.CompressBlock.ARM64LiteralTail
import SnappyProofs.CompressBlock.ARM64LiteralWords

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Literal payload writes as they retire, eight bytes at a time followed
by the remaining individual bytes. -/
def literalPayloadMemory (mem : Memory) (src dst : Addr) (count : Nat) : Memory :=
  let words := count / 8
  let skipped := BitVec.ofNat 64 (8 * words)
  literalTailMemory (literalWordsMemory mem src dst words)
    (src + skipped) (dst + skipped) (count % 8)

def LiteralPayloadAccess (base : Addr) (mem : Memory) (src dst : Addr) (count : Nat) : Prop :=
  let words := count / 8
  let skipped := BitVec.ofNat 64 (8 * words)
  WordAccess base mem src dst words ∧
    TailAccess base (literalWordsMemory mem src dst words)
      (src + skipped) (dst + skipped) (count % 8)

theorem literal_payload_steps {base : Addr} {site : LiteralSite} {s : State}
    (running : s.status = .Running) (pc : s.pc = site.pc base 18)
    (grant : LiteralPayloadAccess base s.mem (s.readReg64 .x17) (s.readReg64 .x5)
      (s.readReg64 .x16).toNat) :
    ∃ st, EmitWithin base s st (6 * (s.readReg64 .x16).toNat + 3) ∧ st.pc = site.pc base 29 ∧
      st.mem = literalPayloadMemory s.mem (s.readReg64 .x17) (s.readReg64 .x5)
        (s.readReg64 .x16).toNat ∧
      st.readReg64 .x17 = s.readReg64 .x17 + s.readReg64 .x16 ∧
      st.readReg64 .x5 = s.readReg64 .x5 + s.readReg64 .x16 ∧
      st.readReg64 .x16 = 0 ∧ st.status = .Running ∧ ReturnContext s st := by
  let count := (s.readReg64 .x16).toNat
  let words := count / 8
  let tail := count % 8
  have decomposition : count = 8 * words + tail := (Nat.div_add_mod count 8).symm
  obtain ⟨wordEnd, wordSteps, tailPC, wordMem, wordSrc, wordDst, tailCount, tailRun, wordKept⟩ :=
    literal_words_steps running pc decomposition (Nat.mod_lt count (by decide)) grant.1
  have tailGrant : TailAccess base wordEnd.mem (wordEnd.readReg64 .x17) (wordEnd.readReg64 .x5) tail := by
    rw [wordMem, wordSrc, wordDst]
    exact grant.2
  obtain ⟨final, byteSteps, endPC, endMem, endSrc, endDst, endCount, endRun, byteKept⟩ :=
    tail_steps tailRun tailPC tailCount tailGrant
  have addr : BitVec.ofNat 64 (8 * words) + BitVec.ofNat 64 tail = s.readReg64 .x16 := by
    rw [BitVec.ofNat_add_ofNat, ← decomposition]
    exact BitVec.ofNat_toNat 64 _
  refine ⟨final, (wordSteps.append byteSteps).within.weaken (by omega), endPC, ?_, ?_, ?_, endCount, endRun, wordKept.trans byteKept⟩
  · rw [endMem, wordMem, wordSrc, wordDst]
    rfl
  · rw [endSrc, wordSrc, BitVec.add_assoc, addr]
  · rw [endDst, wordDst, BitVec.add_assoc, addr]

end Snappy.CompressBlock.ARM64
