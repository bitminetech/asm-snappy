import X86.Semantics
import SnappyModels.CompressBlockX86


namespace Snappy.CompressBlock.X86_64
open X86

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

structure Site where
  offset : Nat
  bytes : List UInt8
  instruction : Instr
  deriving DecidableEq, Inhabited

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
  highByteRM : Bool

private def scale : Nat → Scale
  | 0 => .s1
  | 1 => .s2
  | 2 => .s4
  | _ => .s8

private def modRM (bytes : Array UInt8) (rex : Nat) : Reader ModRM := do
  let b ← byte bytes
  let mode := b / 64
  let extension := b / 8 % 8
  let reg := register (extension + rex / 4 % 2 * 8)
  let rmCode := b % 8
  let base := register (rmCode + rex % 2 * 8)
  if mode = 3 then return ⟨extension, reg, .reg base, rmCode ≥ 4⟩
  let address : Ea ← if rmCode = 4 then do
    let sib ← byte bytes
    let rawBase := sib % 8
    let rawIndex := sib / 8 % 8
    let highIndex := rex / 2 % 2
    let baseReg := if mode = 0 && rawBase = 5 then none else some (register (rawBase + rex % 2 * 8))
    let indexReg := if rawIndex = 4 && highIndex = 0 then none else some (register (rawIndex + 8 * highIndex))
    pure ({ base := baseReg, index := indexReg, scale := scale (sib / 64) } : Ea)
  else do
    guard (mode ≠ 0 ∨ rmCode ≠ 5)
    pure {base := some base}
  let disp ← match mode with
    | 0 => if address.base.isNone then immediate bytes 4 else pure 0
    | 1 => immediate bytes 1
    | 2 => immediate bytes 4
    | _ => failure
  return ⟨extension, reg, .mem { address with disp }, false⟩

private def condition : Nat → Option Cc
  | 2 => some .b
  | 3 => some .ae
  | 4 => some .e
  | 5 => some .ne
  | 6 => some .be
  | 7 => some .a
  | _ => none

private def parse (bytes : Array UInt8) : Reader Op := do
  let first ← byte bytes
  let word := first = 0x66
  let firstOpcode ← if word then byte bytes else pure first
  let hasRex := 0x40 ≤ firstOpcode && firstOpcode < 0x50
  let rex := if hasRex then firstOpcode - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure firstOpcode
  let size := if rex ≥ 8 then Size.q else if word then .w else .d
  if 0x50 ≤ opcode && opcode < 0x58 then
    guard (!word)
    return .push .q (.reg (register (opcode - 0x50 + rex % 2 * 8)))
  if 0x58 ≤ opcode && opcode < 0x60 then
    guard (!word)
    return .pop .q (.reg (register (opcode - 0x58 + rex % 2 * 8)))
  if 0xb8 ≤ opcode && opcode < 0xc0 then
    guard (size = .d)
    return .mov .d (.reg (register (opcode - 0xb8 + rex % 2 * 8))) (.imm (← immediate bytes 4))
  if 0x70 ≤ opcode && opcode < 0x80 then
    let code ← StateT.lift (condition (opcode - 0x70))
    return .jcc code (← immediate bytes 1)
  match opcode with
  | 0xeb => return .jmp (.rel (← immediate bytes 1))
  | 0xe9 => return .jmp (.rel (← immediate bytes 4))
  | 0xa8 => return .bin .test .b (.reg .rax) (.imm (← immediate bytes 1))
  | 0x3d => return .bin .cmp size (.reg .rax) (.imm (← immediate bytes (if size = .w then 2 else 4)))
  | 0xc3 => return .ret
  | 0x0f =>
    let extended ← byte bytes
    if 0x80 ≤ extended && extended < 0x90 then
      let code ← StateT.lift (condition (extended - 0x80))
      return .jcc code (← immediate bytes 4)
    let sourceSize ← match extended with
      | 0xb6 => pure Size.b
      | 0xb7 => pure Size.w
      | _ => failure
    let arg ← modRM bytes rex
    guard arg.rm.isMem
    return .movx .zero size sourceSize arg.reg arg.rm
  | _ =>
    let arg ← modRM bytes rex
    let reg := Operand.reg arg.reg
    let byteRegs := hasRex || (arg.extension < 4 && !arg.highByteRM)
    match opcode with
    | 0x01 => return .bin .add size arg.rm reg
    | 0x09 => return .bin .or size arg.rm reg
    | 0x29 => return .bin .sub size arg.rm reg
    | 0x31 => return .bin .xor size arg.rm reg
    | 0x39 => return .bin .cmp size arg.rm reg
    | 0x3a =>
      guard byteRegs
      return .bin .cmp .b reg arg.rm
    | 0x3b => return .bin .cmp size reg arg.rm
    | 0x69 => return .imulr size arg.reg arg.rm (some (← immediate bytes (if size = .w then 2 else 4)))
    | 0x81 =>
      guard (arg.extension = 7)
      return .bin .cmp size arg.rm (.imm (← immediate bytes (if size = .w then 2 else 4)))
    | 0x85 => return .bin .test size arg.rm reg
    | 0x88 =>
      guard byteRegs
      return .mov .b arg.rm reg
    | 0x89 => return .mov size arg.rm reg
    | 0x8b => return .mov size reg arg.rm
    | 0x8d =>
      let .mem address := arg.rm | failure
      return .lea size arg.reg address
    | 0x83 =>
      let kind ← match arg.extension with
        | 0 => pure BinKind.add
        | 1 => pure BinKind.or
        | 4 => pure BinKind.and
        | 5 => pure BinKind.sub
        | 7 => pure BinKind.cmp
        | _ => failure
      return .bin kind size arg.rm (.imm (← immediate bytes 1))
    | 0xc1 =>
      let kind ← match arg.extension with
        | 4 => pure ShiftKind.shl
        | 5 => pure ShiftKind.shr
        | _ => failure
      return .shift kind size arg.rm (.imm8 (BitVec.ofNat 8 (← byte bytes)))
    | 0xc6 =>
      guard (arg.extension = 0 && (hasRex || !arg.highByteRM))
      return .mov .b arg.rm (.imm (← immediate bytes 1))
    | 0xc7 =>
      guard (arg.extension = 0)
      return .mov size arg.rm (.imm (← immediate bytes (if size = .w then 2 else 4)))
    | 0xd1 =>
      guard (arg.extension = 4)
      return .shift .shl size arg.rm (.imm8 1)
    | 0xd3 =>
      guard (arg.extension = 5)
      return .shift .shr size arg.rm .cl
    | 0xff =>
      let kind ← match arg.extension with
        | 0 => pure UnKind.inc
        | 1 => pure UnKind.dec
        | _ => failure
      return .un kind size arg.rm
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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem complete_decode : sites.map Site.bytes = Image.x86_64Instructions := by decide +kernel

end Snappy.CompressBlock.X86_64
