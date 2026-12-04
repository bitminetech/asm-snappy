import X86.Semantics
import SnappyModels.ReadLength

namespace Snappy.ReadLength.X86_64
open X86

structure Site where
  offset : Nat
  bytes : List UInt8
  instruction : Instr
  deriving DecidableEq

private abbrev Reader := StateT Nat Option

private def byte (bytes : Array UInt8) : Reader Nat := do
  let offset ← get
  let some b := bytes[offset]? | failure
  set (offset + 1)
  return b.toNat

private def immediate (bytes : Array UInt8) (count : Nat) : Reader Val := do
  let mut value := 0
  for i in [:count] do
    value := value + (← byte bytes) * 256 ^ i
  return (BitVec.ofNat (8 * count) value).signExtend 64

private def register (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

private structure ModRM where
  extension : Nat
  reg : GPR
  rm : Operand

private def modRM (bytes : Array UInt8) (rex : Nat) : Reader ModRM := do
  let b ← byte bytes
  let mode := b / 64
  let extension := b / 8 % 8
  let reg := register (extension + rex / 4 % 2 * 8)
  let rm := b % 8
  let base := register (rm + rex % 2 * 8)
  if mode = 3 then return ⟨extension, reg, .reg base⟩
  guard (mode < 2)
  let address : Ea ←
    if rm = 4 then do
      let sib ← byte bytes
      guard (sib / 64 = 0 ∧ sib % 8 ≠ 5 ∧ sib / 8 % 8 ≠ 4)
      let baseReg := register (sib % 8 + rex % 2 * 8)
      let index := register (sib / 8 % 8 + rex / 2 % 2 * 8)
      pure ({ base := some baseReg, index := some index } : Ea)
    else do
      guard (rm ≠ 5)
      pure ({ base := some base } : Ea)
  let disp ← if mode = 1 then immediate bytes 1 else pure 0
  return ⟨extension, reg, .mem { address with disp }⟩

private def parse (bytes : Array UInt8) : Reader Op := do
  let first ← byte bytes
  let hasRex := 0x40 ≤ first && first < 0x50
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  let size := if rex ≥ 8 then Size.q else .d
  match opcode with
  | 0x73 => return .jcc .ae (← immediate bytes 1)
  | 0x75 => return .jcc .ne (← immediate bytes 1)
  | 0x72 => return .jcc .b (← immediate bytes 1)
  | 0xeb => return .jmp (.rel (← immediate bytes 1))
  | 0x3d => return .bin .cmp size (.reg .rax) (.imm (← immediate bytes 4))
  | 0xb8 =>
    guard (size = .d)
    return .mov .d (.reg (register (rex % 2 * 8))) (.imm (← immediate bytes 4))
  | 0xc3 => return .ret
  | 0x0f =>
    guard ((← byte bytes) = 0xb6)
    let arg ← modRM bytes rex
    guard arg.rm.isMem
    return .movx .zero size .b arg.reg arg.rm
  | _ =>
    let arg ← modRM bytes rex
    let reg := Operand.reg arg.reg
    match opcode with
    | 0x09 => return .bin .or size arg.rm reg
    | 0x31 => return .bin .xor size arg.rm reg
    | 0x39 => return .bin .cmp size arg.rm reg
    | 0x89 => return .mov size arg.rm reg
    | 0x8b => return .mov size reg arg.rm
    | 0x83 =>
      let kind ← match arg.extension with
        | 0 => pure BinKind.add
        | 4 => pure BinKind.and
        | 7 => pure BinKind.cmp
        | _ => failure
      return .bin kind size arg.rm (.imm (← immediate bytes 1))
    | 0xd3 =>
      guard (arg.extension = 4)
      return .shift .shl size arg.rm .cl
    | 0xff =>
      guard (arg.extension = 0)
      return .un .inc size arg.rm
    | _ => failure

/-- Decode the exact scalar instruction subset present in this leaf. -/
def decode (bytes : List UInt8) : Option Instr := do
  let (op, size) ← (parse bytes.toArray).run 0
  guard (size = bytes.length)
  return ⟨op, size⟩

def sites : List Site :=
  (Image.x86_64Instructions.foldl (fun (offset, former) bytes =>
    (offset + bytes.length,
     match decode bytes with
     | some instruction => ⟨offset, bytes, instruction⟩ :: former
     | none => former)) (0, [])).2.reverse


def Site.bytesAt (memory : Mem) (pc : Val) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (memory.read (pc + BitVec.ofNat 64 i))

/-- The loader maps the complete reviewed executable image, with each site's
byte range accessible for instruction fetch. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset)
    site.bytes.length = site.bytes

def siteAt (offset : Nat) : Option Site := sites.find? (fun site => site.offset == offset)

def fetch (base : Val) (s : Cpu) : Option Site := do
  let site ← siteAt (s.rip - base).toNat
  guard (Site.bytesAt s.mem s.rip site.bytes.length == site.bytes)
  return site

theorem fetched_at {site : Site} {base : Val} {s : Cpu}
    (located : siteAt site.offset = some site) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64) :
    fetch base s = some site := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  have actual : Site.bytesAt s.mem s.rip site.bytes.length = site.bytes :=
    pc.symm ▸ image site member
  have relative : (s.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, actual, guard]

def sitesAreExact : Prop := sites.map Site.bytes = Image.x86_64Instructions

theorem image_decodes : sitesAreExact := by
  unfold sitesAreExact
  decide +kernel

end Snappy.ReadLength.X86_64
