import SnappyModels.FrameUncompressX86
import SnappyModels.ReadLengthX86Trace
import SnappyModels.UncompressBlockX86

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Site)

def readerBase (base : Val) : Val := base - 2512
def blockBase (base : Val) : Val := base - 2432
def crcBase (base : Val) : Val := base - 2032

private def byteDisp (a : UInt8) : Val := a.toBitVec.signExtend 64
private def wordDisp (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64
private def stackAddress (disp : Val := 0) : Ea := {base := some .rsp, disp}
private def stackMem (disp : Val := 0) : Operand := .mem (stackAddress disp)
private def indexed (base index : GPR) (disp : Val := 0) : Ea := {base := some base, index := some index, disp}

private def decode (bytes : List UInt8) : Option Instr :=
  let make (op : Op) : Option Instr := some ⟨op, bytes.length⟩
  match bytes with
  | [0x53] => make (.push .q (.reg .rbx))
  | [0x55] => make (.push .q (.reg .rbp))
  | [0x41, 0x54] => make (.push .q (.reg .r12))
  | [0x41, 0x55] => make (.push .q (.reg .r13))
  | [0x41, 0x56] => make (.push .q (.reg .r14))
  | [0x41, 0x57] => make (.push .q (.reg .r15))
  | [0x5b] => make (.pop .q (.reg .rbx))
  | [0x5d] => make (.pop .q (.reg .rbp))
  | [0x41, 0x5c] => make (.pop .q (.reg .r12))
  | [0x41, 0x5d] => make (.pop .q (.reg .r13))
  | [0x41, 0x5e] => make (.pop .q (.reg .r14))
  | [0x41, 0x5f] => make (.pop .q (.reg .r15))
  | [0xe8, a, b, c, d] => make (.call (.rel (wordDisp a b c d)))
  | [0x48, 0x8d, 0x1c, 0x07] => make (.lea .q .rbx (indexed .rdi .rax))
  | [0x42, 0x8b, 0x04, 0x3b] => make (.mov .d (.reg .rax) (.mem (indexed .rbx .r15)))
  | [0x4a, 0x8d, 0x74, 0x3b, d] => make (.lea .q .rsi (indexed .rbx .r15 (byteDisp d)))
  | [0x49, 0x8d, 0x54, 0x2e, d] => make (.lea .q .rdx (indexed .r14 .rbp (byteDisp d)))
  | [0x48, 0x89, 0x4c, 0x24, d] => make (.mov .q (stackMem (byteDisp d)) (.reg .rcx))
  | [0x48, 0x89, 0x44, 0x24, d] => make (.mov .q (stackMem (byteDisp d)) (.reg .rax))
  | [0x48, 0x89, 0x54, 0x24, d] => make (.mov .q (stackMem (byteDisp d)) (.reg .rdx))
  | [0x48, 0x89, 0x7c, 0x24, d] => make (.mov .q (stackMem (byteDisp d)) (.reg .rdi))
  | [0x48, 0x89, 0x34, 0x24] => make (.mov .q (stackMem 0) (.reg .rsi))
  | [0x48, 0x8b, 0x44, 0x24, d] => make (.mov .q (.reg .rax) (stackMem (byteDisp d)))
  | [0x48, 0x8b, 0x4c, 0x24, d] => make (.mov .q (.reg .rcx) (stackMem (byteDisp d)))
  | [0x8b, 0x04, 0x24] => make (.mov .d (.reg .rax) (stackMem 0))
  | [0x48, 0x8d, 0x74, 0x24, d] => make (.lea .q .rsi (stackAddress (byteDisp d)))
  | [0x48, 0x8d, 0x7c, 0x24, d] => make (.lea .q .rdi (stackAddress (byteDisp d)))
  | [0x48, 0x01, 0x0c, 0x24] => make (.bin .add .q (stackMem 0) (.reg .rcx))
  | [0x48, 0x29, 0x4c, 0x24, d] => make (.bin .sub .q (stackMem (byteDisp d)) (.reg .rcx))
  | [0x48, 0x03, 0x6c, 0x24, d] => make (.bin .add .q (.reg .rbp) (stackMem (byteDisp d)))
  | [0x4c, 0x03, 0x7c, 0x24, d] => make (.bin .add .q (.reg .r15) (stackMem (byteDisp d)))
  | [0x3b, 0x44, 0x24, d] => make (.bin .cmp .d (.reg .rax) (stackMem (byteDisp d)))
  | [0x0f, 0xb6, 0xc8] => make (.movx .zero .d .b .rcx (.reg .rax))
  | [0x81, 0xf9, a, b, c, d] => make (.bin .cmp .d (.reg .rcx) (.imm (wordDisp a b c d)))
  | [0x48, 0x81, 0xff, a, b, c, d] => make (.bin .cmp .q (.reg .rdi) (.imm (wordDisp a b c d)))
  | [0x48, 0x3d, a, b, c, d] => make (.bin .cmp .q (.reg .rax) (.imm (wordDisp a b c d)))
  | [0x81, 0x3e, a, b, c, d] =>
    make (.bin .cmp .d (.mem {base := some .rsi}) (.imm (wordDisp a b c d)))
  | [0x66, 0x81, 0x7e, disp, low, high] =>
    make (.bin .cmp .w (.mem {base := some .rsi, disp := byteDisp disp})
      (.imm ((high.toBitVec ++ low.toBitVec).signExtend 64)))
  | [0x49, 0xc7, 0x46, disp, a, b, c, d] =>
    make (.mov .q (.mem {base := some .r14, disp := byteDisp disp}) (.imm (wordDisp a b c d)))
  | [0x0f, 0x86, a, b, c, d] => make (.jcc .be (wordDisp a b c d))
  | _ => Snappy.UncompressBlock.X86_64.decode bytes

def sites : List Site :=
  (X86Image.x86_64Instructions.foldl (fun (offset, previous) bytes =>
    (offset + bytes.length, match decode bytes with
      | some instruction => ⟨offset, bytes, instruction⟩ :: previous
      | none => previous)) (0, [])).2.reverse

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem sites_image : sites.map Site.bytes = X86Image.x86_64Instructions := by decide +kernel

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length = site.bytes

def fetch (base : Val) (cpu : Cpu) : Option Site := do
  let site ← siteAt (cpu.rip - base).toNat
  guard (Site.bytesAt cpu.mem cpu.rip site.bytes.length == site.bytes)
  pure site

theorem fetched_at {site : Site} {base : Val} {cpu : Cpu} (located : siteAt site.offset = some site)
    (loaded : ImageLoaded base cpu.mem) (pc : cpu.rip = base + BitVec.ofNat 64 site.offset)
    (within : site.offset < 2 ^ 64) : fetch base cpu = some site := by
  have bytes := loaded site (List.mem_of_find?_eq_some located)
  rw [← pc] at bytes
  have relative : (cpu.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, bytes, guard]

def instructionAccesses (instruction : Instr) (width : Nat) (cpu : Cpu) : List Access :=
  let next := cpu.rip + BitVec.ofNat 64 instruction.len
  Snappy.ReadLength.X86_64.instrAccesses instruction width cpu ++ match instruction.op with
    | .push .. | .call .. => [⟨.write, cpu.regs.rsp - 8#64, 8⟩]
    | .pop .. => [⟨.read, cpu.regs.rsp, 8⟩]
    | .bin .cmp size (.mem address) _ => [⟨.read, address.addr cpu next, size.bytes⟩]
    | .bin _ size (.mem address) _ =>
      [⟨.read, address.addr cpu next, size.bytes⟩, ⟨.write, address.addr cpu next, size.bytes⟩]
    | .bin _ size _ (.mem address) => [⟨.read, address.addr cpu next, size.bytes⟩]
    | _ => []

def wrapperAccesses (site : Site) (cpu : Cpu) : List Access :=
  instructionAccesses site.instruction site.bytes.length cpu

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem siteFits : ∀ site ∈ sites, 0 < site.bytes.length ∧ site.offset + site.bytes.length ≤ 567 := by
  decide +kernel

end Snappy.FrameUncompress.X86_64
