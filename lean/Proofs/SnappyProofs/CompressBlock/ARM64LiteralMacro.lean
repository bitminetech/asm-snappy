import SnappyProofs.CompressBlock.ARM64Header
import SnappyProofs.CompressBlock.ARM64LiteralPayload

namespace Snappy.CompressBlock.ARM64
open Arm64

theorem header_preserves_image {base dst length : Addr} {m : Memory} (loaded : HasImage base m)
    (grant : LiteralHeaderAccess base m dst length) (outsideHigh : OutsideCode base (dst + 2#64)) :
    HasImage base (literalHeaderMemory m dst length) := by
  unfold literalHeaderMemory
  split
  · exact write_byte_preserves_image loaded grant.codeTag
  · unfold longLiteralMem
    split
    · exact write_byte_preserves_image (write_byte_preserves_image loaded grant.codeTag) grant.codeNext
    · unfold Memory.write16
      apply write_byte_preserves_image
      · apply write_byte_preserves_image
        · exact write_byte_preserves_image loaded grant.codeTag
        · rw [BitVec.add_zero]
          exact grant.codeNext
      · change OutsideCode base (dst + 1#64 + 1#64)
        rwa [BitVec.add_assoc]

/-- At each of the three macro sites, emit the exact literal header and
payload and continue at the next linked instruction. -/
theorem literal_macro_steps (site : LiteralSite) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base 0)
    (header : LiteralHeaderAccess base s.mem (s.readReg64 .x5) (s.readReg64 .x10 - s.readReg64 .x9 - 1))
    (outsideHigh : OutsideCode base (s.readReg64 .x5 + 2#64))
    (copy : LiteralPayloadAccess base
      (literalHeaderMemory s.mem (s.readReg64 .x5) (s.readReg64 .x10 - s.readReg64 .x9 - 1))
      (s.readReg64 .x3 + s.readReg64 .x9)
      (s.readReg64 .x5 + literalHeaderSize (s.readReg64 .x10 - s.readReg64 .x9 - 1))
      (s.readReg64 .x10 - s.readReg64 .x9).toNat) :
    ∃ st, EmitWithin base s st (15 + 6 * (s.readReg64 .x10 - s.readReg64 .x9).toNat) ∧ st.pc = site.pc base 29 ∧ st.status = .Running ∧
      st.mem = literalPayloadMemory
        (literalHeaderMemory s.mem (s.readReg64 .x5) (s.readReg64 .x10 - s.readReg64 .x9 - 1))
        (s.readReg64 .x3 + s.readReg64 .x9)
        (s.readReg64 .x5 + literalHeaderSize (s.readReg64 .x10 - s.readReg64 .x9 - 1))
        (s.readReg64 .x10 - s.readReg64 .x9).toNat ∧
      st.readReg64 .x5 = s.readReg64 .x5 + literalHeaderSize (s.readReg64 .x10 - s.readReg64 .x9 - 1) +
        (s.readReg64 .x10 - s.readReg64 .x9) := by
  obtain ⟨tagged, head, tagPC, tagRun, tagMem, tagCursor, taggedSize, tagSrc, tagStart⟩ :=
    literal_header_steps site loaded running pc header
  have tagImage : HasImage base tagged.mem := by
    rw [tagMem]
    exact header_preserves_image loaded header outsideHigh
  obtain ⟨ready, setup, readyPC, readyMem, readySrc, readySize, readyCursor, readyRun, _⟩ :=
    literal_payload_setup (site := site) tagImage tagRun tagPC
  have restore (n : Addr) : n - 1 + 1#64 = n := by
    change n - 1#64 + 1#64 = n
    exact BitVec.sub_add_cancel _ _
  rw [tagMem] at readyMem
  rw [tagSrc, tagStart] at readySrc
  rw [taggedSize, restore] at readySize
  rw [tagCursor] at readyCursor
  have access : LiteralPayloadAccess base ready.mem (ready.readReg64 .x17)
      (ready.readReg64 .x5) (ready.readReg64 .x16).toNat := by
    rw [readyMem, readySrc, readyCursor, readySize]
    exact copy
  obtain ⟨st, payload, finalPC, finalMem, _, finalCursor, _, finalRun, _⟩ :=
    literal_payload_steps readyRun readyPC access
  rw [readyMem, readySrc, readyCursor, readySize] at finalMem
  rw [readyCursor, readySize] at finalCursor
  have all := head.append (setup.within.append payload)
  refine ⟨st, all.weaken ?_, finalPC, finalRun, finalMem, finalCursor⟩
  rw [readySize]
  omega

end Snappy.CompressBlock.ARM64
