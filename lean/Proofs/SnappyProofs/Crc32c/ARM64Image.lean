import Arm64.Trusted.ISA.Semantics
import SnappyModels.Crc32c
import SnappyModels.Crc32cTable

namespace Snappy.Crc32c.ARM64

open Arm64

def tableOffset : Nat := 0xa90

abbrev words : List (BitVec 32) := Image.arm64Words.map UInt32.toBitVec

def instructions : List Instr :=
  [.ldp .W64 false (.gpr 2) (.gpr 3) (.Offset (.gpr 0) 0),
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 2) (.gpr 3) .LSL 0,
   .adr false (.gpr 4) (BitVec.ofNat 64 (tableOffset - 8)),
   .moveWide .W32 .MOVN (.gpr 5) 0 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0,
   .bCond .CS 28,
   .ldr .W32 .B8 false (.gpr 6) (.PostIndex (.gpr 2) 1),
   .logicalShift .W32 .EOR (.gpr 6) (.gpr 6) (.gpr 5) .LSL 0,
   .logicalImm .W32 .AND (.gpr 6) (.gpr 6) 0x000000ff000000ff,
   .ldr .W32 .W32 false (.gpr 6) (.RegOffset (.gpr 4) (.gpr 6) .UXTX 2),
   .logicalShift .W32 .EOR (.gpr 5) (.gpr 6) (.gpr 5) .LSR 8,
   .b (-28),
   .logicalShift .W32 .ORN (.gpr 5) .xzr (.gpr 5) .LSL 0,
   .extr .W32 (.gpr 5) (.gpr 5) (.gpr 5) 15,
   .moveWide .W32 .MOVZ (.gpr 6) 0xead8 0,
   .moveWide .W32 .MOVK (.gpr 6) 0xa282 16,
   .addSubShift .W32 .ADD (.gpr 5) (.gpr 5) (.gpr 6) .LSL 0,
   .str .X64 (.gpr 5) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel


/-- The executable bytes and all readable words addressed by the CRC lookup. -/
structure ImageLoaded (base : BitVec 64) (mem : Memory) : Prop where
  code : ∀ index : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * index.val)
    addr.toNat % 4 = 0 ∧ mem.canExec addr 4 = true ∧ mem.read32 addr = words[index.val]
  table : ∀ index : Fin 256,
    let addr := base + BitVec.ofNat 64 (tableOffset + 4 * index.val)
    addr.toNat % 4 = 0 ∧ mem.canRead addr 4 = true ∧
      mem.read32 addr = (SnappyModels.Crc32c.tableWords[index.val]!).toBitVec

def program (base : BitVec 64) : Program := {base, code := []}

theorem decodedAt (index : Fin words.length) :
    decode words[index.val] = some instructions[index.val]! := by
  have decoded := congrArg (fun rows : List (Option Instr) => rows[index.val]?) decode_image
  have length : index.val < instructions.length := by
    have bound := index.isLt
    change index.val < 20 at bound ⊢
    exact bound
  have left : index.val < (words.map decode).length := by
    simpa only [List.length_map] using index.isLt
  have right : index.val < (instructions.map some).length := by
    simpa only [List.length_map] using length
  rw [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
    List.getElem_map, List.getElem_map] at decoded
  simpa only [words, List.getElem_map, getElem!_pos instructions index.val length] using Option.some.inj decoded

theorem stepAt {base : BitVec 64} {s : State} {index : Fin words.length}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val)) :
    Step (program base) s ((program base).evalInst instructions[index.val]! s) := by
  apply Step.exec running
  obtain ⟨aligned, executable, bytes⟩ := loaded.code index
  rw [pc]
  change (if (base + BitVec.ofNat 64 (4 * index.val)).toNat % 4 ≠ 0 then none
    else if !(s.mem.canExec (base + BitVec.ofNat 64 (4 * index.val)) 4) then none
    else decode (s.mem.read32 (base + BitVec.ofNat 64 (4 * index.val)))) = _
  rw [ite_eq_right (not_not_intro aligned)]
  simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using decodedAt index


end Snappy.Crc32c.ARM64
