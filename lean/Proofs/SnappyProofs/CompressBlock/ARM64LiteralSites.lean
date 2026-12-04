import SnappyProofs.CompressBlock.ARM64EmitFrame
import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- The three linked expansions of the same literal encoder macro. -/
inductive LiteralSite where
  | beforeMatch
  | afterScan
  | shortPath

def LiteralSite.first : LiteralSite → Nat
  | .beforeMatch => 43
  | .afterScan => 141
  | .shortPath => 174

def LiteralSite.index (site : LiteralSite) (i : Fin 29) : Fin Image.arm64Words.length :=
  ⟨site.first + i.val, by
    have fit := i.isLt
    have cap : site.first ≤ 174 := by cases site <;> decide +kernel
    rw [Image.arm64_size]
    omega⟩

/-- Every word of the literal macro body is identical across its three
linked sites, including the relative branches within the body. -/
theorem literal_sites_same (site : LiteralSite) (i : Fin 29) :
    Image.arm64Words[site.index i] = Image.arm64Words[LiteralSite.shortPath.index i] := by
  cases site
  · exact (show ∀ i : Fin 29, Image.arm64Words[LiteralSite.beforeMatch.index i] =
      Image.arm64Words[LiteralSite.shortPath.index i] by decide +kernel) i
  · exact (show ∀ i : Fin 29, Image.arm64Words[LiteralSite.afterScan.index i] =
      Image.arm64Words[LiteralSite.shortPath.index i] by decide +kernel) i
  · rfl

def LiteralSite.pc (base : Addr) (site : LiteralSite) (i : Nat) : Addr :=
  base + BitVec.ofNat 64 (4 * (site.first + i))

theorem LiteralSite.move_pc (site : LiteralSite) (base : Addr) {startIndex endIndex : Nat} {changePC : Addr}
    (relative : BitVec.ofNat 64 (4 * startIndex) + changePC = BitVec.ofNat 64 (4 * endIndex)) :
    site.pc base startIndex + changePC = site.pc base endIndex := by
  simp only [LiteralSite.pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc, relative]

/-- The short expansion's relative positions are its original linked offsets. -/
theorem LiteralSite.shortPath_pc (base : Addr) (i : Nat) :
    LiteralSite.shortPath.pc base i = base + BitVec.ofNat 64 (696 + 4 * i) := by
  simp only [LiteralSite.pc, LiteralSite.first, Nat.mul_add]

/-- Any decoded instruction in a literal expansion may use the proof
of its opcode from the short-path expansion. The fetch itself still
uses the loaded image at the selected site. -/
theorem literal_site_step {base : Addr} {s : State} {site : LiteralSite} {i : Fin 29} {inst : Instr}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site.pc base i.val)
    (decoded : decode Image.arm64Words[LiteralSite.shortPath.index i] = some inst) :
    EmitStep base s ((program base).evalInst inst s) := by
  have opcode : decode Image.arm64Words[site.index i] = some inst :=
    (congrArg decode (literal_sites_same site i)).trans decoded
  have allowed : ∀ j : Fin 29,
      (decode Image.arm64Words[LiteralSite.shortPath.index j]).any (permittedFor emitClobber) = true := by
    decide +kernel
  have permits := allowed i
  rw [decoded] at permits
  exact emitAt (index := site.index i) loaded running pc opcode permits

end Snappy.CompressBlock.ARM64
