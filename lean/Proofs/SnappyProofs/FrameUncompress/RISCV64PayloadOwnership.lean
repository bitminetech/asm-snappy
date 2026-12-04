import SnappyProofs.FrameUncompress.RISCV64FrontOwnership
import SnappyProofs.UncompressBlock.RISCV64OwnershipTransfer
import SnappyProofs.FrameUncompress.RISCV64RawPayload
import SnappyProofs.FrameUncompress.RISCV64DataReady

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (Covers PrefixCovered)

theorem stackWriteOwned {start : Invocation} (entry : Entry start) (history : List Event)
    {offset width : Nat} (extent : offset + 4 ≤ 500) (slot : Fin 16) :
    Owned start.place history [site start.place.code offset width [⟨.write, stackSlot start.place slot, 8⟩]] := by
  have bound := slot.isLt
  exact wrapperWrite entry history extent _ 8
    ⟨start.place.frame, by simp [Placement.mutable], stackContained entry (offset := 8 * slot.val) (length := 8) (by omega)⟩

theorem rawSetupOwned {start : Invocation} (entry : Entry start) (history : List Event) :
    Owned start.place history (rawSetupTrace start.place) :=
  Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (stackWriteOwned entry _ (by decide) 12)
      (stackWriteOwned entry _ (by decide) 13)))

theorem checksumWordOwned {start : Invocation} (entry : Entry start) (prefixIndex : Nat)
    (fits : prefixIndex + 4 ≤ start.place.bytes.size) (history : List Event) :
    Owned start.place history (checksumWordEvents start.place prefixIndex) := by
  have lane (i : Nat) (bounded : i < 4) (seen : List Event) :
      Owned start.place seen (checksumLaneEvents start.place prefixIndex i) := by
    have step : checksumLaneOffset i + 6 + 4 ≤ 500 := by unfold checksumLaneOffset; omega
    unfold checksumLaneEvents
    exact Owned.cons (wrapperReadByte entry _ (by omega) (prefixIndex + i) (by omega))
      (Owned.cons (wrapperFetch entry _ (by omega)) (wrapperFetch entry _ (by omega)))
  unfold checksumWordEvents
  refine ((wrapperReadByte entry history (offset := 164) (width := 4) (by decide) prefixIndex (by omega)).append
    (lane 1 (by decide) _)).append ?_
  exact (lane 2 (by decide) _).append (lane 3 (by decide) _)

theorem dataReadyOwned {start : Invocation} (entry : Entry start) (prefixIndex : Nat)
    (fits : prefixIndex + 4 ≤ start.place.bytes.size) (history : List Event) :
    Owned start.place history (dataTrace start.place prefixIndex) := by
  unfold dataTrace dataGateTrace
  refine (checksumWordOwned entry prefixIndex fits history).append ?_
  refine Owned.cons (stackWriteOwned entry _ (by decide) 14) ?_
  exact Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide))
    (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))))

theorem rawCopyOwned {start : Invocation} (entry : Entry start) (src dst bytes : Nat)
    (source : src + bytes ≤ start.place.bytes.size) (destination : dst + bytes ≤ start.place.outputBytes.size)
    (history : List Event) : Owned start.place history (rawCopyTrace start.place src dst bytes) := by
  have iterations (indices : List Nat)
      (fit : ∀ i ∈ indices, i < bytes) (seen : List Event) :
      Owned start.place seen (indices.flatMap fun i =>
        copyByteEvents start.place (copyAddress start.place.data (src + i)) (copyAddress start.place.output (dst + i))) := by
    induction indices generalizing seen with
    | nil => exact emptyOwned _ _
    | cons i rest ih =>
      have small := fit i (by simp)
      rw [List.flatMap_cons]
      have write := outputContained entry (offset := dst + i) (length := 1) (by omega)
      have chunk : Owned start.place seen
          (copyByteEvents start.place (copyAddress start.place.data (src + i)) (copyAddress start.place.output (dst + i))) := by
        unfold copyByteEvents copyAddress
        refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
        refine Owned.cons (wrapperReadByte entry _ (by decide) (src + i) (by omega)) ?_
        refine Owned.cons (wrapperWrite entry _ (by decide) _ 1 ⟨_, by simp [Placement.mutable], write⟩) ?_
        exact Owned.cons (wrapperFetch entry _ (by decide)) (Owned.cons (wrapperFetch entry _ (by decide))
          (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))))
      exact chunk.append (ih (fun j fits => fit j (List.mem_cons_of_mem _ fits)) _)
  unfold rawCopyTrace
  exact (iterations (List.range bytes) (fun _ h => List.mem_range.mp h) history).append (wrapperFetch entry _ (by decide))

theorem rawCopyCovered (p : Placement) (source dest length : Nat) :
    PrefixCovered (p.output + BitVec.ofNat 64 dest) (rawCopyTrace p source dest length) length := by
  intro i inside
  have row : site p.code 242 4 [⟨.write, copyAddress p.output (dest + i), 1⟩] ∈ rawCopyTrace p source dest length := by
    unfold rawCopyTrace
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr inside, by simp [copyByteEvents]⟩
  have grant := coverSiteStore row (i := 0) (by decide)
  simpa only [copyAddress, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    Snappy.UncompressBlock.RISCV64.addressAt, BitVec.ofNat_add, BitVec.add_assoc] using grant

theorem rawPayloadOwned {start : Invocation} (entry : Entry start) (src dst len : Nat)
    (source : src + len ≤ start.place.bytes.size) (destination : dst + len ≤ start.place.outputBytes.size)
    (history : List Event) :
    Owned start.place history (rawPayloadTrace start.place src dst len) ∧
    PrefixCovered (start.place.output + BitVec.ofNat 64 dst) (rawPayloadTrace start.place src dst len) len := by
  unfold rawPayloadTrace
  refine ⟨((rawSetupOwned entry history).append (rawCopyOwned entry src dst len source destination _)).append
    (wrapperFetch entry _ (by decide)), ?_⟩
  intro i small
  exact ((rawCopyCovered start.place src dst len i small).prepend (earlier := rawSetupTrace start.place)).extend

theorem dataDigestWritten (p : Placement) (offset : Nat) :
    StackWritten p (dataTrace p offset) 14 := by
  intro i inside
  refine coverSiteStore (code := p.code) (size := 8) (pc := 198) (width := 2) (addr := stackSlot p 14) ?_ inside
  unfold dataTrace dataGateTrace
  exact List.mem_append_right _ (by simp)

theorem rawDescriptorWritten (p : Placement) (offset n length : Nat) :
    StackWritten p (rawPayloadTrace p offset n length) 12 ∧
    StackWritten p (rawPayloadTrace p offset n length) 13 := by
  constructor
  · intro i inside
    refine coverSiteStore (code := p.code) (size := 8) (pc := 230) (width := 2) (addr := stackSlot p 12) ?_ inside
    apply List.mem_append_left
    apply List.mem_append_left
    simp [rawSetupTrace]
  · intro i inside
    refine coverSiteStore (code := p.code) (size := 8) (pc := 232) (width := 2) (addr := stackSlot p 13) ?_ inside
    apply List.mem_append_left
    apply List.mem_append_left
    simp [rawSetupTrace]

end Snappy.FrameUncompress.RISCV64
