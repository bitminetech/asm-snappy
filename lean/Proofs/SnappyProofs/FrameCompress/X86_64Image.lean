import SnappyModels.FrameCompressX86
import SnappyProofs.CompressBlock.X86_64Image
import SnappyModels.ReadLengthX86Trace

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Site)
open Snappy.ReadLength.X86_64 (Access)

def crcBase (base : Val) : Val := base - 1552#64
def blockBase (base : Val) : Val := base - 1472#64

private def word32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode (bytes : List UInt8) : Option Instr :=
  let inst (op : Op) : Option Instr := some ⟨op, bytes.length⟩
  match bytes with
  | [0xe8, a, b, c, d] => inst (.call (.rel (word32 a b c d)))
  | [0x48, 0xb8, a, b, c, d, e, f, g, h] =>
    inst (.mov .q (.reg .rax) (.imm
      (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++
       d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec)))
  | [0x48, 0x0f, 0x47, 0xc1] => inst (.cmov .a .q .rax (.reg .rcx))
  | [0x48, 0x81, 0xca, a, b, c, d] => inst (.bin .or .q (.reg .rdx) (.imm (word32 a b c d)))
  | [0x4c, 0x03, 0x7c, 0x24, 0x08] => inst (.bin .add .q (.reg .r15) (.mem {base := some .rsp, disp := 8}))
  | _ => Snappy.CompressBlock.X86_64.decode bytes

def sites : List Site :=
  (Image.x86_64Instructions.foldl (fun (offset, previous) bytes =>
    (offset + bytes.length, match decode bytes with
      | some instruction => ⟨offset, bytes, instruction⟩ :: previous
      | none => previous)) (0, [])).2.reverse

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem complete_decode : sites.map Site.bytes = Image.x86_64Instructions := by
  decide +kernel

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length = site.bytes

def fetch (base : Val) (cpu : Cpu) : Option Site := do
  let site ← siteAt (cpu.rip - base).toNat
  guard (Site.bytesAt cpu.mem cpu.rip site.bytes.length == site.bytes)
  return site

theorem fetched_at {site : Site} {base : Val} {cpu : Cpu}
    (located : siteAt site.offset = some site) (image : ImageLoaded base cpu.mem)
    (pc : cpu.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64) :
    fetch base cpu = some site := by
  have member := List.mem_of_find?_eq_some located
  have bytes := image site member
  rw [← pc] at bytes
  have relative : (cpu.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, bytes, guard]

def observes (site : Site) (cpu : Cpu) : List Access :=
  let instr := site.instruction
  let next := cpu.rip + BitVec.ofNat 64 instr.len
  Snappy.ReadLength.X86_64.instrAccesses instr site.bytes.length cpu ++
    match instr.op with
    | .push .. | .call .. => [⟨.write, cpu.regs.rsp - 8#64, 8⟩]
    | .pop .. => [⟨.read, cpu.regs.rsp, 8⟩]
    | .bin .cmp size (.mem address) _ => [⟨.read, address.addr cpu next, size.bytes⟩]
    | .bin _ size (.reg _) (.mem address) => [⟨.read, address.addr cpu next, size.bytes⟩]
    | _ => []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem site_fits : ∀ site ∈ sites, site.offset + site.bytes.length ≤ 478 ∧ 0 < site.bytes.length := by
  decide +kernel

end Snappy.FrameCompress.X86_64
