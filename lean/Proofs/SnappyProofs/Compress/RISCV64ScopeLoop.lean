import SnappyProofs.Compress.RISCV64ScopePrelude
import SnappyProofs.Compress.RISCV64LoopState

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open Snappy.UncompressBlock.RISCV64 (Covers)

theorem scopedChunkPrologue {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (processed : Nat) : Scoped raw start past (chunkPrologue start.place processed) := by
  have a := scopedPure entry past 128 4 (by decide)
  have b₀ := (scopedPure entry (past ++ [Snappy.ReadLength.RISCV64.site start.place.code 128 4]) 132 4 (by decide)).append
    ((scopedPure entry _ 136 2 (by decide)).append (scopedPure entry _ 138 4 (by decide)))
  have b : Scoped raw start (past ++ [Snappy.ReadLength.RISCV64.site start.place.code 128 4])
      (chooseChunkTrace start.place processed) := by
    unfold chooseChunkTrace
    apply b₀.append
    split
    · exact Scoped.empty _ _ _
    · exact scopedPure entry _ 142 2 (by decide)
  have span : Writable start.place (start.place.stackAt 88) 8 :=
    .inl (stackWithin entry (by decide : 88 + 8 ≤ 112) (by decide))
  have count : Writable start.place (start.place.stackAt 96) 8 :=
    .inl (stackWithin entry (by decide : 96 + 8 ≤ 112) (by decide))
  have c : Scoped raw start
      ((past ++ [Snappy.ReadLength.RISCV64.site start.place.code 128 4]) ++ chooseChunkTrace start.place processed)
      (chunkPackTrace start.place) :=
    (scopedPure entry _ 144 4 (by decide)).append
      ((scopedWrite entry _ 148 2 8 (start.place.stackAt 88) (by decide) span).append
        ((scopedWrite entry _ 150 2 8 (start.place.stackAt 96) (by decide) count).append
          (scopedPure entry _ 152 2 (by decide))))
  have d : Scoped raw start
      (((past ++ [Snappy.ReadLength.RISCV64.site start.place.code 128 4]) ++ chooseChunkTrace start.place processed) ++
        chunkPackTrace start.place) (encoderSetupTrace start.place) :=
    (scopedPure entry _ 154 2 (by decide)).append
      ((scopedPure entry _ 156 4 (by decide)).append
        ((scopedPure entry _ 160 2 (by decide)).append (scopedPure entry _ 162 4 (by decide))))
  have abc := (a.append b).append (by simpa only [List.append_assoc] using c)
  have result := abc.append (by simpa only [List.append_assoc] using d)
  unfold chunkPrologue
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using result

theorem stackCoverAddress {start : Invocation}
    (offset : Nat) (wordBytes : Nat)
    {a : Addr} (owned : (⟨start.place.stackAt offset, wordBytes⟩ : Region).contains a 1) :
    ∃ i < wordBytes, a = start.place.stackAt offset + BitVec.ofNat 64 i := by
  let i := a.toNat - (start.place.stackAt offset).toNat
  have bound₁ := owned.1
  have bound₂ := owned.2
  have limit : i < wordBytes := by
    change (start.place.stackAt offset).toNat ≤ a.toNat at bound₁
    change a.toNat + 1 ≤ (start.place.stackAt offset).toNat + wordBytes at bound₂
    omega
  have sum : (start.place.stackAt offset).toNat + i = a.toNat := by
    change (start.place.stackAt offset).toNat ≤ a.toNat at bound₁
    omega
  refine ⟨i, limit, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have byte := a.isLt; omega : i < 2 ^ 64), sum,
    Nat.mod_eq_of_lt a.isLt]

theorem chunkDescriptorWritten {start : Invocation}
    (past : List Event) (processed : Nat) {a : Addr}
    (inside : (⟨start.place.stackAt 88, 16⟩ : Region).contains a 1) :
    Covers (past ++ chunkPrologue start.place processed) a := by
  obtain ⟨i, small, rfl⟩ := stackCoverAddress 88 16 inside
  by_cases first : i < 8
  · apply coverWrite (p := start.place) (address := start.place.stackAt 88) (offset := 148) (width := 2) (bytes := 8) (i := i) _ first
    unfold chunkPrologue chunkPackTrace
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · have insideLast : i - 8 < 8 := by omega
    have address : start.place.stackAt 88 + BitVec.ofNat 64 i =
        start.place.stackAt 96 + BitVec.ofNat 64 (i - 8) := by
      rw [stackAt_add, stackAt_add]
      congr 1
      omega
    rw [address]
    apply coverWrite (p := start.place) (address := start.place.stackAt 96) (offset := 150) (width := 2) (bytes := 8) (i := i - 8) _ insideLast
    unfold chunkPrologue chunkPackTrace
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem scopedRawChunk {start : Invocation} {raw : Encoder.Image}
    (past : List Event) (initialized : CursorWritten start.place past)
    {cur caller after : Cursor start} {processed written : Nat} {bytes : ByteArray} {trace : List Event}
    (part : ChunkStep start raw cur caller after processed written bytes trace) :
    Scoped raw start (past ++ chunkPrologue start.place processed) trace := by
  obtain ⟨returned, actual, _, _⟩ := part.callResult
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ranges, owns⟩ := actual.result
  refine ⟨transferRanges part.callShape ranges, ?_⟩
  have permission : ∀ addr, Encoder.Borrowed (encoderCall start caller processed written) addr 1 →
      Borrowed start.place addr 1 ∨ Covers (past ++ chunkPrologue start.place processed) addr := by
    intro addr available
    rcases available with descriptor | input | cursor
    · exact .inr (chunkDescriptorWritten past processed descriptor)
    · exact .inl (.inr (.inl (containsSubregion part.callShape.input input)))
    · obtain ⟨i, small, rfl⟩ := stackCoverAddress 80 8 cursor
      exact .inr (initialized.extend _ i small)
  simpa only [List.append_nil] using OwnsEvents.pastTransfers (earlier := []) permission owns

theorem scopedChunk {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (initialized : CursorWritten start.place past)
    {cur caller after : Cursor start} {processed written : Nat} {bytes : ByteArray} {trace : List Event}
    (part : ChunkStep start raw cur caller after processed written bytes trace) :
    Scoped raw start past (chunkPrologue start.place processed ++ trace ++ chunkEpilogue start.place) :=
  ((scopedChunkPrologue entry past processed).append (scopedRawChunk past initialized part)).append
    (scopedPure entry _ 166 2 (by decide))

theorem scopedLoop {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {initial final : Cursor start} {processed : Nat} {prior complete : List UInt8} {trace : List Event}
    (ran : LoopRun start raw initial processed prior trace final complete)
    (past : List Event) (initialized : CursorWritten start.place past) :
    Scoped raw start past trace := by
  induction ran generalizing past with
  | done _ _ _ _ => exact scopedPure entry past 128 4 (by decide)
  | next pre more part _ ih =>
    exact (scopedChunk entry past initialized part).append (ih _ (initialized.extend _))

end Snappy.Compress.RISCV64
