import SnappyProofs.FrameCompress.X86_64Grants
import SnappyProofs.FrameCompress.X86_64RawTrace

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access AccessKind)
open Snappy.CompressBlock.X86_64 (Site InitialKnown inputExtent descriptorExtent cursorExtent returnExtent
  tableExtent outputExtent stackExtent CallReadByte CallWriteByte)

set_option maxHeartbeats 3000000

private theorem noReadInLocalOperand (size : Size) (cpu : Cpu) (pc : Val) (source : Operand)
    (localValue : Snappy.CompressBlock.X86_64.admitted (.mov size (.mem default) source) = true) :
    Snappy.CompressBlock.X86_64.readOperandAccess size cpu pc source = [] := by
  cases source <;> first | rfl | contradiction

private theorem raw_row_unmixed {base : Val} {cpu next : Cpu} {site : Site}
    (step : Snappy.CompressBlock.X86_64.Retirement base site cpu next)
    {read : Access} (seen : read ∈ encoderAccesses (site.observation cpu next))
    (rd : read.kind = .read) :
    ∀ write ∈ encoderAccesses (site.observation cpu next), write.kind ≠ .write := by
  intro write written wr
  have allow := List.all_eq_true.mp Snappy.CompressBlock.X86_64.linked_admitted site step.linked
  let a := cpu.rip + BitVec.ofNat 64 site.instruction.len
  have dataEq : encoderAccesses (site.observation cpu next) =
      ⟨.fetch, cpu.rip, site.bytes.length⟩ :: encoderAccesses (site.dataAccesses cpu) := by
    simp [Snappy.CompressBlock.X86_64.Site.observation, encoderAccesses, List.filterMap_append]
  rw [dataEq, List.mem_cons] at seen written
  rcases seen with rfl | rdMem
  · contradiction
  rcases written with rfl | wrMem
  · contradiction
  unfold Snappy.CompressBlock.X86_64.Site.dataAccesses at rdMem wrMem
  change read ∈ encoderAccesses (match site.instruction.op with
    | .mov size (.mem addr) src => Snappy.CompressBlock.X86_64.readOperandAccess size cpu a src ++ [.write (addr.addr cpu a) size.bytes]
    | .mov size _ src => Snappy.CompressBlock.X86_64.readOperandAccess size cpu a src
    | .movx _ _ size _ src => Snappy.CompressBlock.X86_64.readOperandAccess size cpu a src
    | .bin .cmp size left right => Snappy.CompressBlock.X86_64.readOperandAccess size cpu a left ++ Snappy.CompressBlock.X86_64.readOperandAccess size cpu a right
    | .push size _ => [.write (cpu.regs.rsp - BitVec.ofNat 64 size.bytes) size.bytes]
    | .pop size _ => [.read cpu.regs.rsp size.bytes]
    | .ret => [.read cpu.regs.rsp 8]
    | _ => []) at rdMem
  have noWrite (size : Size) (src : Operand) :
      write ∉ encoderAccesses (Snappy.CompressBlock.X86_64.readOperandAccess size cpu a src) := by
    intro member
    cases src <;> simp [Snappy.CompressBlock.X86_64.readOperandAccess, encoderAccesses] at member
    subst write
    contradiction
  split at rdMem <;> rename_i inst
  · rw [inst] at allow
    rw [noReadInLocalOperand _ _ _ _ allow] at rdMem
    simp [encoderAccesses] at rdMem
    subst read
    contradiction
  · rw [inst] at wrMem
    rename_i _ dst src notMem
    cases dst <;> first | (exact noWrite _ _ wrMem) | (exact notMem _ rfl)
  · rw [inst] at wrMem
    exact noWrite _ _ wrMem
  · rw [inst] at wrMem
    simp only [encoderAccesses, List.filterMap_append, List.mem_append] at wrMem
    exact wrMem.elim (noWrite _ _) (noWrite _ _)
  · simp [encoderAccesses] at rdMem
    subst read
    contradiction
  · rw [inst] at wrMem
    simp [encoderAccesses] at wrMem
    subst write
    contradiction
  · rw [inst] at wrMem
    simp [encoderAccesses] at wrMem
    subst write
    contradiction
  · simp [encoderAccesses] at rdMem

theorem raw_trace_unmixed {base : Val} {first last : Cpu} {count : Nat}
    {raw : List Snappy.CompressBlock.X86_64.Access}
    (actual : Snappy.CompressBlock.X86_64.Invocation (blockBase base) first last count raw)
    {row : Observation} (seen : row ∈ rawGroups raw [])
    {read : Access} (listed : read ∈ row.accesses) (kind : read.kind = .read) :
    ∀ write ∈ row.accesses, write.kind ≠ .write := by
  induction actual with
  | @returned start finish site step _ =>
    rw [← List.append_nil (site.observation start finish), rawGroups_one] at seen
    simp only [rawGroups, List.mem_singleton] at seen
    subst row
    exact raw_row_unmixed step listed kind
  | executed step _ _ ih =>
    rw [rawGroups_one, List.mem_cons] at seen
    rcases seen with rfl | seen
    · exact raw_row_unmixed step listed kind
    · exact ih seen

end Snappy.FrameCompress.X86_64
