import SnappyProofs.CompressBlock.RISCV64EmitLiteral
import SnappyProofs.CompressBlock.RISCV64Copies
import SnappyProofs.CompressBlock.Certificate

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (containsOffset separatedPoint)
open EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem byteArrayListLength (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

@[simp] theorem inputArraySize (start : Call) : start.input.toByteArray.size = start.input.length := by
  simp [ByteArray.size]

theorem toList_emittedLiteral {start : Call} (before : ByteArray) {lo hi : Nat}
    (nonempty : lo < hi) (bounded : hi ≤ start.input.length) :
    (emitLiteral before start.input.toByteArray lo hi).toList =
      before.toList ++ literal (literalSlice start lo hi) := by
  simp only [EthLib.Base.toList_eq_data_toList]
  rw [toList_emitLiteral before (lo := lo) (src := start.input.toByteArray) (by simpa using bounded)]
  simp [literalSlice, literal, nonempty]

theorem emitLiteralSize {start : Call} (before : ByteArray) {lo hi : Nat}
    (nonempty : lo < hi) (bounded : hi ≤ start.input.length) :
    (emitLiteral before start.input.toByteArray lo hi).size =
      before.size + (literal (literalSlice start lo hi)).length := by
  have shape := congrArg List.length (toList_emittedLiteral (start := start) before nonempty bounded)
  simpa only [List.length_append, byteArrayListLength] using shape

theorem toList_emittedCopies (before : ByteArray) (length distance : Nat) :
    (emitCopies distance before length).toList = before.toList ++ copiesBytes distance length := by
  simp only [EthLib.Base.toList_eq_data_toList]
  exact toList_emitCopies _ _ _

theorem emitCopiesSize (before : ByteArray) (length distance : Nat) :
    (emitCopies distance before length).size = before.size + (copiesBytes distance length).length := by
  have shape := congrArg List.length (toList_emittedCopies before length distance)
  simpa only [List.length_append, byteArrayListLength] using shape

def PrefixReadback (start : Call) (memory : Memory) (emitted : ByteArray) : Prop :=
  ∀ i b, emitted.toList[i]? = some b → memory.read8 (start.target + BitVec.ofNat 64 i) = b.toBitVec

theorem PrefixReadback.empty (start : Call) (memory : Memory) :
    PrefixReadback start memory ByteArray.empty := by
  intro i b read
  simp [EthLib.Base.toList_eq_data_toList] at read

theorem PrefixReadback.asWrites {start : Call} {memory : Memory} {emitted : ByteArray}
    (written : PrefixReadback start memory emitted) :
    OutputWrites memory memory start.target emitted.toList :=
  ⟨written, fun _ _ => rfl⟩

theorem PrefixReadback.keepScratch {start : Call} {before after : Memory} {emitted : ByteArray}
    (entry : Entry image start) (ready : PrefixReadback start before emitted)
    (fits : emitted.size ≤ start.targetRegion.size)
    (frame : ∀ a, ¬start.scratchRegion.contains a 1 → after.cells a = before.cells a) :
    PrefixReadback start after emitted := by
  intro i b picked
  have index := (List.getElem?_eq_some_iff.mp picked).1
  rw [byteArrayListLength] at index
  have written : start.targetRegion.contains (start.target + BitVec.ofNat 64 i) 1 :=
    containsOffset (entry.regions start.targetRegion (by simp)) (by omega) (by decide)
  have unchanged := frame _ (fun conflict => separatedPoint entry.scratchTarget conflict written)
  unfold Arm64.Memory.read8
  rw [unchanged]
  exact ready i b picked

theorem outputRoom {start : Call} {emitted : ByteArray} {position : Nat}
    (certificate : CertifiedPrefix start.input.toByteArray emitted position) :
    emitted.size ≤ start.targetRegion.size := by
  have bound := certificate.budget
  have extent := certificate.inRange
  rw [inputArraySize] at extent
  change emitted.size ≤ 3 + start.input.length + start.input.length / 6
  omega

theorem finalLiteralRoom {start : Call} {emitted : ByteArray} {position limit : Nat}
    (certificate : CertifiedPrefix start.input.toByteArray emitted position)
    (range : limit ≤ start.input.length) :
    (emitLiteral emitted start.input.toByteArray position limit).size ≤ start.targetRegion.size := by
  have budget := certificate.budget
  have overhead := literal_overhead emitted start.input.toByteArray (lo := position) (hi := limit) (by simpa using range)
  change _ ≤ 3 + start.input.length + start.input.length / 6
  by_cases ordered : position ≤ limit
  · omega
  · have priorOutput := outputRoom certificate
    change emitted.size ≤ 3 + start.input.length + start.input.length / 6 at priorOutput
    rwa [emitLiteral, ite_eq_right (by omega)]

end Snappy.CompressBlock.RISCV64
