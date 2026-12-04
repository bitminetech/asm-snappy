import SnappyProofs.UncompressBlock.X86_64AccessPolicy

namespace Snappy.UncompressBlock.X86_64

open X86

/-- The actual decoded tag and field loads, sampled from the entry source.
A wide copy offset contributes one little-endian value, while a long
literal contributes one value per byte before the payload. -/
def metadataEvent (initial : Cpu) (event : List Access) : List Nat :=
  match event with
  | fetch :: read :: _ =>
    if fetch.kind = .fetch ∧ read.kind = .read then
      match dataSite (fetch.address - initial.rip).toNat with
      | .metadata width => [(initial.mem.readN read.address width).toNat]
      | _ => []
    else []
  | _ => []

def metadataTrace (initial : Cpu) (trace : List (List Access)) : List Nat :=
  trace.flatMap (metadataEvent initial)

theorem metadataTrace_append (initial : Cpu) (first rest : List (List Access)) :
    metadataTrace initial (first ++ rest) = metadataTrace initial first ++ metadataTrace initial rest := by
  simp [metadataTrace, List.flatMap_append]

theorem ReadFree.metadata_none {trace : List (List Access)} (free : ReadFree trace) (initial : Cpu) :
    metadataTrace initial trace = [] := by
  unfold metadataTrace
  apply List.flatMap_eq_nil_iff.mpr
  intro event belongs
  cases event with
  | nil => rfl
  | cons fetch rest =>
    cases rest with
    | nil => rfl
    | cons read tail =>
      have notRead := free _ belongs read (by simp)
      simp [metadataEvent, notRead]

theorem readN_one_nat (memory : Mem) (address : Val) :
    (memory.readN address 1).toNat = (memory.read address).toNat := by
  simp [Mem.readN]
  have := (memory.read address).isLt
  omega

theorem site_metadata {initial current : Cpu} {offset : Nat} {width : Nat} (instructionBytes : Nat)
    (classification : dataSite offset = .metadata width)
    (pc : current.rip = initial.rip + BitVec.ofNat 64 offset) (inside : offset < 385) :
    metadataTrace initial [[(⟨.fetch, current.rip, instructionBytes⟩ : Access),
      ⟨.read, current.regs.rdx, width⟩]] =
      [(initial.mem.readN current.regs.rdx width).toNat] := by
  simp [metadataTrace, metadataEvent, exact_trace_offset inside pc, classification]


end Snappy.UncompressBlock.X86_64
