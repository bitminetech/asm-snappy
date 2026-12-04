import SnappyModels.Uncompress
import SnappyModels.UncompressBlockX86
import SnappyProofs.GetUncompressedLength.X86_64Image

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site)

private def mem (base : GPR) (offset : Val) : Operand := .mem {base := some base, disp := offset}

private def decode (bytes : List UInt8) : Option Instr :=
  let make (op : Op) := some ⟨op, bytes.length⟩
  match bytes with
  | [0x53] => make (.push .q (.reg .rbx))
  | [0x5b] => make (.pop .q (.reg .rbx))
  | [0xe8, a, b, c, d] =>
    make (.call (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)))
  | [0x48, 0xc7, 0x43, offset, a, b, c, d] =>
    make (.mov .q (mem .rbx (offset.toBitVec.signExtend 64))
      (.imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)))
  | [0x48, 0x89, 0x04, 0x24] => make (.mov .q (mem .rsp 0) (.reg .rax))
  | [0x48, 0x89, 0x44, 0x24, offset] =>
    make (.mov .q (mem .rsp (offset.toBitVec.signExtend 64)) (.reg .rax))
  | [0x48, 0x89, 0x54, 0x24, offset] =>
    make (.mov .q (mem .rsp (offset.toBitVec.signExtend 64)) (.reg .rdx))
  | [0x48, 0x8b, 0x44, 0x24, offset] =>
    make (.mov .q (.reg .rax) (mem .rsp (offset.toBitVec.signExtend 64)))
  | [0x48, 0x8b, 0x4c, 0x24, offset] =>
    make (.mov .q (.reg .rcx) (mem .rsp (offset.toBitVec.signExtend 64)))
  | [0x48, 0x8d, 0x74, 0x24, offset] =>
    make (.lea .q .rsi {base := some .rsp, disp := offset.toBitVec.signExtend 64})
  | [0x48, 0x01, 0x0c, 0x24] =>
    make (.bin .add .q (mem .rsp 0) (.reg .rcx))
  | [0x48, 0x29, 0x4c, 0x24, offset] =>
    make (.bin .sub .q (mem .rsp (offset.toBitVec.signExtend 64)) (.reg .rcx))
  | _ => Snappy.UncompressBlock.X86_64.decode bytes

def readerBase (wrapper : Val) : Val := wrapper - 1840
def decoderBase (wrapper : Val) : Val := wrapper - 1760

def sites : List Site :=
  (Image.x86_64Instructions.foldl (fun (offset, previous) bytes =>
    (offset + bytes.length, match decode bytes with
    | some instruction => ⟨offset, bytes, instruction⟩ :: previous
    | none => previous)) (0, [])).2.reverse

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sites_image : sites.map Site.bytes = Image.x86_64Instructions := by decide +kernel

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length = site.bytes

def fetch (base : Val) (cpu : Cpu) : Option Site := do
  let site ← siteAt (cpu.rip - base).toNat
  guard (Site.bytesAt cpu.mem cpu.rip site.bytes.length == site.bytes)
  pure site

theorem fetched_at {site : Site} {base : Val} {cpu : Cpu}
    (located : siteAt site.offset = some site) (image : ImageLoaded base cpu.mem)
    (pc : cpu.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64) :
    fetch base cpu = some site := by
  have member := List.mem_of_find?_eq_some located
  have bytes : Site.bytesAt cpu.mem cpu.rip site.bytes.length = site.bytes := pc.symm ▸ image site member
  have relative : (cpu.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, bytes, guard]

def observes (instruction : Instr) (width : Nat) (cpu : Cpu) : List Access :=
  Snappy.GetUncompressedLength.X86_64.observes instruction width cpu ++ match instruction.op with
  | .bin _ size (.mem address) _ =>
    let location := address.addr cpu (cpu.rip + BitVec.ofNat 64 instruction.len)
    [⟨.read, location, size.bytes⟩, ⟨.write, location, size.bytes⟩]
  | _ => []

def wrapperAccesses (site : Site) (cpu : Cpu) : List Access :=
  observes site.instruction site.bytes.length cpu

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem siteFits : ∀ site ∈ sites, site.offset + site.bytes.length ≤ 143 ∧ 0 < site.bytes.length := by
  decide +kernel

end Snappy.Uncompress.X86_64
