import SnappyModels.ReadLengthARM64Trace
import SnappyProofs.ReadLength.ARM64Decode

namespace Snappy.ReadLength.ARM64
open Arm64

def decodedReads (s : State) (instruction : Instr) : List Access :=
  match instruction with
  | .ldr _ width _ _ mode => [⟨(evalAddrMode s mode).1, width.bytes⟩]
  | .ldp width signed _ _ mode =>
    let address := (evalAddrMode s mode).1
    let bytes := if signed then 4 else match width with | .W32 => 4 | .W64 => 8
    [⟨address, bytes⟩, ⟨address + BitVec.ofNat 64 bytes, bytes⟩]
  | _ => []

def decodedWrites (s : State) (instruction : Instr) : List Access :=
  match instruction with
  | .stp width _ _ mode =>
    let address := (evalAddrMode s mode).1
    let bytes := match width with | .W32 => 4 | .W64 => 8
    [⟨address, bytes⟩, ⟨address + BitVec.ofNat 64 bytes, bytes⟩]
  | _ => []

private theorem decoded_footprint {index : Nat} {instruction : Instr}
    (bound : index < Image.arm64Words.length)
    (decoded : decode Image.arm64Words[index] = some instruction)
    (s : State) (base : Addr) :
    (observedSite base index s).reads = decodedReads s instruction ∧
    (observedSite base index s).writes = decodedWrites s instruction := by
  have small : index < 24 := bound
  have atIndex := congrArg (fun xs : List (Option Instr) => xs[index]?) decodes_as_expected
  simp only [List.getElem?_map] at atIndex
  rw [List.getElem?_eq_getElem bound, Option.map_some] at atIndex
  rw [decoded] at atIndex
  have instructionAt : instructions[index]? = some instruction := by
    cases expected : instructions[index]? with
    | none => simp [expected] at atIndex
    | some found =>
      simp only [expected, Option.map_some] at atIndex
      rw [Option.some.inj (Option.some.inj atIndex)]
  have options : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨
      index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨
      index = 18 ∨ index = 19 ∨ index = 20 ∨ index = 21 ∨ index = 22 ∨ index = 23 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [instructions] at instructionAt
    cases instructionAt
    simp [observedSite, site, pairAccess, decodedReads, decodedWrites, evalAddrMode, extendVal]

/-- The event recorded for a retirement matches the decoded operand widths
and effective addresses of the pinned ISA model. -/
theorem Retirement.traceMatches {base : Addr} {event : Event} {s t : State}
    (retired : Retirement base event s t) :
    ∃ inst, (program base).fetchMem s.mem s.pc = some inst ∧
      event.pc = s.pc ∧ event.stack = s.sp ∧
      event.reads = decodedReads s inst ∧ event.writes = decodedWrites s inst := by
  obtain ⟨i, inst, pc, fetch, decoded, _, rfl⟩ := retired.instruction
  obtain ⟨reads, writes⟩ := decoded_footprint i.isLt decoded s base
  exact ⟨inst, fetch, pc.symm, rfl, reads, writes⟩

end Snappy.ReadLength.ARM64
