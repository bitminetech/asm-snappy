import SnappyProofs.FrameUncompress.RISCV64Schedule

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open Snappy.Crc32c.RISCV64 (maskedOutput)

def periodCost (p : Placement) : Nat := 7 * p.bytes.size + 7 * p.length + 850

theorem rawCopyCost (p : Placement) (source dest length : Nat) :
    (rawCopyTrace p source dest length).length = 7 * length + 1 := by
  unfold rawCopyTrace
  have fixed (indices : List Nat) :
      (indices.flatMap fun i => copyByteEvents p (copyAddress p.data (source + i))
        (copyAddress p.output (dest + i))).length = 7 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i tail prior =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, prior]
      change 7 + 7 * tail.length = 7 * (tail.length + 1)
      omega
  rw [List.length_append, fixed, List.length_range]
  rfl

theorem rawPhaseCost (p : Placement) (used : Nat) (out : ByteArray) (len : Nat) :
    (rawPhaseTrace p used out len).length ≤ 18 + 7 * len := by
  have gate : (rawGateTrace p len).length ≤ 3 := by
    unfold rawGateTrace
    rw [List.length_append]
    split <;> (first | change 2 + 0 ≤ 3 | change 2 + 1 ≤ 3) <;> decide
  have copy : (rawPayloadTrace p (used + 8) (24 + out.size) len).length = 7 * len + 6 := by
    unfold rawPayloadTrace
    rw [List.length_append, List.length_append, rawCopyCost]
    change 4 + (7 * len + 1) + 1 = _
    omega
  unfold rawPhaseTrace
  rw [List.length_append]
  split
  · simp only [List.length_nil]
    omega
  · rw [copy]
    omega

theorem verifyCost (p : Placement) (used produced : Nat) (bytes : ByteArray) :
    (checksumPhaseTrace p used produced bytes).length ≤ 11 * bytes.size + 35 := by
  unfold checksumPhaseTrace verifyPayloadTrace crcCompareTrace
  simp only [List.length_append, crcScheduleLength, crcSetupTrace, List.length_cons, List.length_nil]
  split <;> split <;> simp only [advanceEvents, List.length_cons, List.length_nil] <;> omega

theorem readerCost (p : Placement) (used size : Nat) :
    (compressedReaderTrace p used size).length ≤ 96 := by
  let cursor : Snappy.ReadLength.RISCV64.CallState :=
    ⟨readerPlacement p (used + 8) (size - 4), default, ⟨0, fun _ => 0⟩, default⟩
  have reader := Snappy.ReadLength.RISCV64.invocationTrace_bound cursor
  change (Snappy.ReadLength.RISCV64.expectedTrace (readerBase p.code) (stackSlot p 10)
    (p.data + BitVec.ofNat 64 (used + 8)) (stackSlot p 12) (compressedBytes p used size)).length ≤ 84 at reader
  unfold compressedReaderTrace readerGuardTrace
  simp only [List.length_append, readerSetupTrace, List.length_cons, List.length_nil]
  split
  · simp only [List.length_nil]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

end Snappy.FrameUncompress.RISCV64
