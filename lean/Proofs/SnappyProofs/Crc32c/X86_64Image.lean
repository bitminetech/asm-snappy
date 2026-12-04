import X86.Semantics
import SnappyModels.Crc32c
import SnappyModels.Crc32cTable


namespace Snappy.Crc32c.X86_64

open X86

def tableOffset : Nat := 0xa28

def memArg (base : GPR) (disp : Val := 0) : Operand :=
  .mem {base := some base, disp}

structure Site where
  offset : Nat
  bytes : List UInt8
  instruction : Instr
  deriving DecidableEq, Inhabited

def sites : List Site :=
  [⟨0, [0x48, 0x8b, 0x17], ⟨.mov .q (.reg .rdx) (memArg .rdi), 3⟩⟩,
   ⟨3, [0x4c, 0x8b, 0x47, 0x08], ⟨.mov .q (.reg .r8) (memArg .rdi 8), 4⟩⟩,
   ⟨7, [0x49, 0x01, 0xd0], ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩⟩,
   ⟨10, [0x4c, 0x8d, 0x0d, 0x17, 0x0a, 0x00, 0x00],
     ⟨.lea .q .r9 {ripRel := true, disp := BitVec.ofNat 64 (tableOffset - 17)}, 7⟩⟩,
   ⟨17, [0xb8, 0xff, 0xff, 0xff, 0xff], ⟨.mov .d (.reg .rax) (.imm 0xffffffff), 5⟩⟩,
   ⟨22, [0x4c, 0x39, 0xc2], ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩⟩,
   ⟨25, [0x73, 0x19], ⟨.jcc .ae 25, 2⟩⟩,
   ⟨27, [0x0f, 0xb6, 0x0a], ⟨.movx .zero .d .b .rcx (memArg .rdx), 3⟩⟩,
   ⟨30, [0x48, 0xff, 0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩⟩,
   ⟨33, [0x31, 0xc1], ⟨.bin .xor .d (.reg .rcx) (.reg .rax), 2⟩⟩,
   ⟨35, [0x81, 0xe1, 0xff, 0x00, 0x00, 0x00], ⟨.bin .and .d (.reg .rcx) (.imm 255), 6⟩⟩,
   ⟨41, [0x41, 0x8b, 0x0c, 0x89],
     ⟨.mov .d (.reg .rcx) (.mem {base := some .r9, index := some .rcx, scale := .s4}), 4⟩⟩,
   ⟨45, [0xc1, 0xe8, 0x08], ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩⟩,
   ⟨48, [0x31, 0xc8], ⟨.bin .xor .d (.reg .rax) (.reg .rcx), 2⟩⟩,
   ⟨50, [0xeb, 0xe2], ⟨.jmp (.rel (-30)), 2⟩⟩,
   ⟨52, [0xf7, 0xd0], ⟨.un .not .d (.reg .rax), 2⟩⟩,
   ⟨54, [0xc1, 0xc8, 0x0f], ⟨.rot .ror .d (.reg .rax) (.imm8 15), 3⟩⟩,
   ⟨57, [0x05, 0xd8, 0xea, 0x82, 0xa2], ⟨.bin .add .d (.reg .rax) (.imm 0xa282ead8), 5⟩⟩,
   ⟨62, [0x48, 0x89, 0x06], ⟨.mov .q (memArg .rsi) (.reg .rax), 3⟩⟩,
   ⟨65, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩⟩,
   ⟨67, [0xc3], ⟨.ret, 1⟩⟩]

theorem sites_image : sites.map Site.bytes = Image.x86_64Instructions := rfl

def Site.bytesAt (memory : Mem) (pc : Val) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (memory.read (pc + BitVec.ofNat 64 i))

structure ImageLoaded (base : Val) (memory : Mem) : Prop where
  code : ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset)
    site.bytes.length = site.bytes
  table : ∀ index : Fin 256,
    memory.readSize .d (base + BitVec.ofNat 64 (tableOffset + 4 * index.val)) =
      (SnappyModels.Crc32c.tableWords[index.val]!).toBitVec.setWidth 64

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

def fetch (base : Val) (state : Cpu) : Option Site := do
  let site ← siteAt (state.rip - base).toNat
  guard (Site.bytesAt state.mem state.rip site.bytes.length == site.bytes)
  pure site

theorem fetched_at {site : Site} {base : Val} {state : Cpu}
    (located : siteAt site.offset = some site) (image : ImageLoaded base state.mem)
    (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (within : site.offset < 2 ^ 64) : fetch base state = some site := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  have actual : Site.bytesAt state.mem state.rip site.bytes.length = site.bytes :=
    pc.symm ▸ image.code site member
  have relative : (state.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, actual, guard]

end Snappy.Crc32c.X86_64
