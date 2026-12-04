import SnappyProofs.CompressBlock.ARM64EmitFrame
import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64

open Arm64

private def emitCopyTag : Instr := .str .B8 .x0 (.PostIndex .x5 1)
private def emitOffsetHalf : Instr := .str .H16 .x16 (.PostIndex .x5 2)
private def emitOffsetByte : Instr := .str .B8 .x16 (.PostIndex .x5 1)

def copyTagMemory (s : State) : Memory :=
  s.mem.write8 (s.readReg64 .x5) ((s.readReg64 .x0).truncate 8)

def copyTwoMemory (s : State) : Memory :=
  (copyTagMemory s).write16 (s.readReg64 .x5 + 1) ((s.readReg64 .x16).truncate 16)

def copyOneMemory (s : State) : Memory :=
  (copyTagMemory s).write8 (s.readReg64 .x5 + 1) ((s.readReg64 .x16).truncate 8)

private theorem advanceTag {base : Addr} {s : State} {tagSite : Fin Image.arm64Words.length}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * tagSite.val))
    (decodeTag : decode Image.arm64Words[tagSite] = some emitCopyTag)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true) :
    EmitStep base s (((s.setMem (copyTagMemory s)).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC) := by
  have store := emitAt (index := tagSite) loaded running pc decodeTag
  have update : (program base).evalInst emitCopyTag s =
      ((s.setMem (copyTagMemory s)).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC := by
    simp [Program.evalInst, emitCopyTag, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x5, tagWrite, Memory.writeSized, copyTagMemory]
  rw [update] at store
  exact store

private theorem pairedStore {base : Addr} {s : State}
    {tagSite offsetSite : Fin Image.arm64Words.length} (size : MemWidth) (bytes : Addr)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * tagSite.val))
    (nextPC : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * offsetSite.val))
    (decodeTag : decode Image.arm64Words[tagSite] = some emitCopyTag)
    (decodeOffset : decode Image.arm64Words[offsetSite] = some (.str size .x16 (.PostIndex .x5 bytes)))
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : (copyTagMemory s).canWrite (s.readReg64 .x5 + 1) size.bytes = true)
    (keepCode : HasImage base (copyTagMemory s)) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧ st.status = .Running ∧
      st.mem = (copyTagMemory s).writeSized size (s.readReg64 .x5 + 1) (s.readReg64 .x16) ∧
      st.readReg64 .x5 = s.readReg64 .x5 + 1 + bytes ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x17 = s.readReg64 .x17 := by
  let tagged := ((s.setMem (copyTagMemory s)).writeReg64 .x5 (s.readReg64 .x5 + 1)).advancePC
  have tag : EmitStep base s tagged := advanceTag loaded running pc decodeTag tagWrite
  let newMem := (copyTagMemory s).writeSized size (s.readReg64 .x5 + 1) (s.readReg64 .x16)
  let finish := ((tagged.setMem newMem).writeReg64 .x5 (s.readReg64 .x5 + 1 + bytes)).advancePC
  have emit := emitAt (s := tagged) (index := offsetSite) keepCode running nextPC decodeOffset (by rfl)
  have eval : (program base).evalInst (.str size .x16 (.PostIndex .x5 bytes)) tagged = finish := by
    have cursor : tagged.readReg64 .x5 = s.readReg64 .x5 + 1 := rfl
    have offset : tagged.readReg64 .x16 = s.readReg64 .x16 := rfl
    have memory : tagged.mem = copyTagMemory s := rfl
    change (if !tagged.mem.canWrite (tagged.readReg64 .x5) size.bytes then
      tagged.setStatus (.Exception "permission fault") else
      ((tagged.setMem (tagged.mem.writeSized size (tagged.readReg64 .x5) (tagged.readReg64 .x16))).writeReg64
        .x5 (tagged.readReg64 .x5 + bytes)).advancePC) = _
    rw [cursor, offset, memory, offsetWrite]
    rfl
  rw [eval] at emit
  have finishPC : finish.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨finish, .step tag (.step emit (.refl _)), finishPC, running, rfl, rfl, rfl, rfl⟩

/-- Copy-two emits one tag byte and its little-endian 16-bit offset at
the linked sites common to the copy emission loop. -/
theorem copy_two_stores {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running)
    (location : s.pc = base + 356#64 ∨ s.pc = base + 384#64 ∨ s.pc = base + 456#64)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : s.mem.canWrite (s.readReg64 .x5 + 1) 2 = true)
    (outside : OutsideCode base (s.readReg64 .x5)) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧ st.status = .Running ∧
      st.mem = copyTwoMemory s ∧ st.readReg64 .x5 = s.readReg64 .x5 + 1 + 2 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x17 = s.readReg64 .x17 := by
  have keep : HasImage base (copyTagMemory s) := write_byte_preserves_image loaded outside
  have offsetGrant : (copyTagMemory s).canWrite (s.readReg64 .x5 + 1) 2 = true := by
    exact (SnappyProofs.ARM64Memory.allPerm_eq
      (fun a => SnappyProofs.ARM64Memory.write8_perm s.mem (s.readReg64 .x5) a _) _ _ _).trans offsetWrite
  rcases location with first | second | last
  · exact pairedStore (tagSite := ⟨89, by rw [Image.arm64_size]; decide⟩)
      (offsetSite := ⟨90, by rw [Image.arm64_size]; decide⟩) .H16 2 loaded running first
      (by rw [first, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) tagWrite offsetGrant keep
  · exact pairedStore (tagSite := ⟨96, by rw [Image.arm64_size]; decide⟩)
      (offsetSite := ⟨97, by rw [Image.arm64_size]; decide⟩) .H16 2 loaded running second
      (by rw [second, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) tagWrite offsetGrant keep
  · exact pairedStore (tagSite := ⟨114, by rw [Image.arm64_size]; decide⟩)
      (offsetSite := ⟨115, by rw [Image.arm64_size]; decide⟩) .H16 2 loaded running last
      (by rw [last, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) tagWrite offsetGrant keep

/-- Copy-one emits the compact tag and the lower eight bits of its offset. -/
theorem copy_one_stores {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 432#64)
    (tagWrite : s.mem.canWrite (s.readReg64 .x5) 1 = true)
    (offsetWrite : s.mem.canWrite (s.readReg64 .x5 + 1) 1 = true)
    (outside : OutsideCode base (s.readReg64 .x5)) :
    ∃ st, CountedEmitSteps base s st 2 ∧ st.pc = s.pc + 8#64 ∧ st.status = .Running ∧
      st.mem = copyOneMemory s ∧ st.readReg64 .x5 = s.readReg64 .x5 + 1 + 1 ∧
      st.readReg64 .x16 = s.readReg64 .x16 ∧ st.readReg64 .x17 = s.readReg64 .x17 := by
  have keep : HasImage base (copyTagMemory s) := write_byte_preserves_image loaded outside
  have offsetGrant : (copyTagMemory s).canWrite (s.readReg64 .x5 + 1) 1 = true :=
    (write_byte_writable s.mem (s.readReg64 .x5 + 1) (s.readReg64 .x5) _).trans offsetWrite
  exact pairedStore (tagSite := ⟨108, by rw [Image.arm64_size]; decide⟩)
    (offsetSite := ⟨109, by rw [Image.arm64_size]; decide⟩) .B8 1 loaded running pc
    (by rw [pc, BitVec.add_assoc]; rfl) (by decide +kernel) (by decide +kernel) tagWrite offsetGrant keep

end Snappy.CompressBlock.ARM64
