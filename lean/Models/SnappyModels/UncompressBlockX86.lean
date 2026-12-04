import X86.Semantics


namespace Snappy.UncompressBlock.X86_64
open X86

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

private def modRM (bytes : Array UInt8) (rex : Nat) : Reader ModRM := do
  let b ← byte bytes
  let mode := b / 64
  let extension := b / 8 % 8
  let reg := register (extension + rex / 4 % 2 * 8)
  let rmCode := b % 8
  let base := register (rmCode + rex % 2 * 8)
  if mode = 3 then return ⟨extension, reg, .reg base⟩
  guard (rmCode ≠ 4 ∧ rmCode ≠ 5 ∧ mode < 2)
  let disp ← if mode = 1 then immediate bytes 1 else pure 0
  return ⟨extension, reg, .mem {base := some base, disp}⟩

private def condition : Nat → Option Cc
  | 2 => some .b
  | 3 => some .ae
  | 4 => some .e
  | 5 => some .ne
  | 7 => some .a
  | _ => none

private def parse (bytes : Array UInt8) : Reader Op := do
  let first ← byte bytes
  let hasRex := 0x40 ≤ first && first < 0x50
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  let size := if rex ≥ 8 then Size.q else .d
  if 0x70 ≤ opcode && opcode < 0x80 then
    let code ← StateT.lift (condition (opcode - 0x70))
    return .jcc code (← immediate bytes 1)
  match opcode with
  | 0xeb => return .jmp (.rel (← immediate bytes 1))
  | 0xe9 => return .jmp (.rel (← immediate bytes 4))
  | 0xa8 => return .bin .test .b (.reg .rax) (.imm (← immediate bytes 1))
  | 0xb8 =>
    guard (size = .d)
    return .mov .d (.reg (register (rex % 2 * 8))) (.imm (← immediate bytes 4))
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
    match opcode with
    | 0x01 => return .bin .add size arg.rm reg
    | 0x09 => return .bin .or size arg.rm reg
    | 0x29 => return .bin .sub size arg.rm reg
    | 0x31 => return .bin .xor size arg.rm reg
    | 0x39 => return .bin .cmp size arg.rm reg
    | 0x85 => return .bin .test size arg.rm reg
    | 0x88 => return .mov .b arg.rm reg
    | 0x89 => return .mov size arg.rm reg
    | 0x8b => return .mov size reg arg.rm
    | 0x8d =>
      let .mem address := arg.rm | failure
      return .lea size arg.reg address
    | 0x83 =>
      let kind ← match arg.extension with
        | 0 => pure BinKind.add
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
    | 0xd3 =>
      guard (arg.extension = 4)
      return .shift .shl size arg.rm .cl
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

/-- The contiguous local decoder image, split at the checked instruction
boundaries. The linked byte identity is the same on ELF, Mach-O and COFF. -/
def x86_64Instructions : List (List UInt8) := [
  [0x48, 0x8b, 0x17], [0x4c, 0x8b, 0x47, 0x08], [0x49, 0x01, 0xd0],
  [0x4c, 0x8b, 0x0e], [0x4c, 0x8b, 0x56, 0x08], [0x4d, 0x01, 0xca],
  [0x4d, 0x89, 0xcb], [0x4c, 0x39, 0xc2], [0x0f, 0x83, 0x53, 0x01, 0x00, 0x00],
  [0x0f, 0xb6, 0x02], [0x48, 0xff, 0xc2], [0xa8, 0x03],
  [0x0f, 0x85, 0x8f, 0x00, 0x00, 0x00], [0xc1, 0xe8, 0x02], [0x83, 0xf8, 0x3c],
  [0x73, 0x06], [0x48, 0x8d, 0x78, 0x01], [0xeb, 0x2e],
  [0x48, 0x8d, 0x70, 0xc5], [0x4c, 0x89, 0xc0], [0x48, 0x29, 0xd0],
  [0x48, 0x39, 0xf0], [0x0f, 0x82, 0x2c, 0x01, 0x00, 0x00], [0x31, 0xff],
  [0x31, 0xc9], [0x0f, 0xb6, 0x02], [0x48, 0xff, 0xc2],
  [0x48, 0xd3, 0xe0], [0x48, 0x09, 0xc7], [0x83, 0xc1, 0x08],
  [0x48, 0xff, 0xce], [0x75, 0xec], [0x48, 0xff, 0xc7],
  [0x4c, 0x89, 0xc0], [0x48, 0x29, 0xd0], [0x48, 0x39, 0xc7],
  [0x0f, 0x87, 0x02, 0x01, 0x00, 0x00], [0x4c, 0x89, 0xd0], [0x4c, 0x29, 0xd8],
  [0x48, 0x39, 0xc7], [0x0f, 0x87, 0xf3, 0x00, 0x00, 0x00], [0x48, 0x83, 0xff, 0x08],
  [0x72, 0x14], [0x48, 0x8b, 0x02], [0x49, 0x89, 0x03],
  [0x48, 0x83, 0xc2, 0x08], [0x49, 0x83, 0xc3, 0x08], [0x48, 0x83, 0xef, 0x08],
  [0xeb, 0xe6], [0x48, 0x85, 0xff], [0x74, 0x11],
  [0x0f, 0xb6, 0x02], [0x41, 0x88, 0x03], [0x48, 0xff, 0xc2],
  [0x49, 0xff, 0xc3], [0x48, 0xff, 0xcf], [0xeb, 0xea],
  [0xe9, 0x5a, 0xff, 0xff, 0xff], [0x89, 0xc1], [0x83, 0xe1, 0x03],
  [0x83, 0xf9, 0x01], [0x75, 0x24], [0x4c, 0x39, 0xc2],
  [0x0f, 0x83, 0xab, 0x00, 0x00, 0x00], [0x89, 0xc7], [0xc1, 0xef, 0x02],
  [0x83, 0xe7, 0x07], [0x83, 0xc7, 0x04], [0xc1, 0xe8, 0x05],
  [0xc1, 0xe0, 0x08], [0x0f, 0xb6, 0x32], [0x09, 0xc6],
  [0x48, 0xff, 0xc2], [0xeb, 0x2d], [0x89, 0xc7],
  [0xc1, 0xef, 0x02], [0xff, 0xc7], [0x4c, 0x89, 0xc6],
  [0x48, 0x29, 0xd6], [0x83, 0xf9, 0x02], [0x75, 0x0f],
  [0x48, 0x83, 0xfe, 0x02], [0x72, 0x78], [0x0f, 0xb7, 0x32],
  [0x48, 0x83, 0xc2, 0x02], [0xeb, 0x0c], [0x48, 0x83, 0xfe, 0x04],
  [0x72, 0x69], [0x8b, 0x32], [0x48, 0x83, 0xc2, 0x04],
  [0x48, 0x85, 0xf6], [0x74, 0x5e], [0x4c, 0x89, 0xd8],
  [0x4c, 0x29, 0xc8], [0x48, 0x39, 0xc6], [0x77, 0x53],
  [0x4c, 0x89, 0xd0], [0x4c, 0x29, 0xd8], [0x48, 0x39, 0xc7],
  [0x77, 0x48], [0x4c, 0x89, 0xd9], [0x48, 0x29, 0xf1],
  [0x48, 0x83, 0xfe, 0x08], [0x72, 0x1a], [0x48, 0x83, 0xff, 0x08],
  [0x72, 0x14], [0x48, 0x8b, 0x01], [0x49, 0x89, 0x03],
  [0x48, 0x83, 0xc1, 0x08], [0x49, 0x83, 0xc3, 0x08], [0x48, 0x83, 0xef, 0x08],
  [0xeb, 0xe6], [0x48, 0x85, 0xff], [0x0f, 0x84, 0xb5, 0xfe, 0xff, 0xff],
  [0x0f, 0xb6, 0x01], [0x41, 0x88, 0x03], [0x48, 0xff, 0xc1],
  [0x49, 0xff, 0xc3], [0x48, 0xff, 0xcf], [0xeb, 0xe6],
  [0x4d, 0x39, 0xd3], [0x75, 0x03], [0x31, 0xc0],
  [0xc3], [0xb8, 0x02, 0x00, 0x00, 0x00], [0xc3]
]

def imageInstructions : List (List UInt8) := x86_64Instructions

def sites : List Site :=
  (imageInstructions.foldl (fun (offset, former) bytes =>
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

def sitesAreExact : Prop := sites.map Site.bytes = imageInstructions

theorem image_decodes : sitesAreExact := by
  unfold sitesAreExact
  decide +kernel

theorem image_byte_count : (imageInstructions.flatMap id).length = 385 := by
  decide +kernel

theorem instruction_count : sites.length = 126 := by
  decide +kernel

end Snappy.UncompressBlock.X86_64
