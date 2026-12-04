import SnappyProofs.FrameCompress.RISCV64ScopeEncode

noncomputable section

set_option maxRecDepth 24000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event site)
local notation "WriteCovers" => Snappy.UncompressBlock.RISCV64.Covers

private theorem scopeWord {s : Invocation} (entry : Entry rawImage s) (past : List Event) (target : Addr)
    (word : PacketWord) (grants : ∀ i < 4, Writable s.place (target + BitVec.ofNat 64 i) 1) :
    Scoped s past (packetWordTrace s.place.code target word) := by
  let k := word.offset
  have size : k ≤ 358 := by cases word <;> change _ ≤ 358 <;> decide
  have head : Writable s.place target 1 := by simpa using grants 0 (by decide)
  unfold packetWordTrace
  refine (scopedWrite entry past k 4 1 target (by omega) head).append ?_
  refine (scopedPure entry _ (k + 4) 4 (by omega)).append ?_
  refine (scopedWrite entry _ (k + 8) 4 1 (target + 1#64) (by omega) (grants 1 (by decide))).append ?_
  refine (scopedPure entry _ (k + 12) 4 (by omega)).append ?_
  refine (scopedWrite entry _ (k + 16) 4 1 (target + 2#64) (by omega) (grants 2 (by decide))).append ?_
  refine (scopedPure entry _ (k + 20) 4 (by omega)).append ?_
  refine (scopedWrite entry _ (k + 24) 4 1 (target + 3#64) (by omega) (grants 3 (by decide))).append ?_
  exact scopedPure entry _ (k + 28) 2 (by omega)

private theorem scopeHeader {s : Invocation} (entry : Entry rawImage s) (past : List Event) (target : Addr)
    (kind : CopyKind) (grants : ∀ i < 8, Writable s.place (target + BitVec.ofNat 64 i) 1) :
    Scoped s past (packetHeaderTrace s.place kind target) := by
  have prep : Scoped s past (linearTrace s.place.code kind.prepareAt kind.prepareHeader) := by
    cases kind
    · exact (scopedPure entry _ 228 4 (by decide)).append (scopedPure entry _ 232 2 (by decide))
    · exact (scopedPure entry _ 318 4 (by decide)).append
        ((scopedPure entry _ 322 2 (by decide)).append (scopedPure entry _ 324 4 (by decide)))
  have source (earlier : List Event) :
      Scoped s earlier (linearTrace s.place.code (kind.checksumWord.offset + 30) kind.prepareCopy) := by
    cases kind
    · exact scopedPure entry _ 294 2 (by decide)
    · exact (scopedPure entry _ 388 4 (by decide)).append (scopedPure entry _ 392 2 (by decide))
  have last (i : Nat) (small : i < 4) : Writable s.place (target + 4#64 + BitVec.ofNat 64 i) 1 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact grants (4 + i) (by omega)
  simpa only [packetHeaderTrace, List.append_assoc] using
    prep.append ((scopeWord entry _ target kind.headerWord (fun i h => grants i (by omega))).append
      ((scopeWord entry _ (target + 4#64) kind.checksumWord last).append (source _)))

private theorem scopeCopy {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    (kind : CopyKind) (source target : Addr) (n : Nat)
    (reads : ∀ i < n, Readable s.place (source + BitVec.ofNat 64 i) 1)
    (writes : ∀ i < n, Writable s.place (target + BitVec.ofNat 64 i) 1)
    (history : ∀ i < n, Borrowed s.place (source + BitVec.ofNat 64 i) 1 ∨ WriteCovers past (source + BitVec.ofNat 64 i)) :
    Scoped s past (copyTrace s.place kind source target n) := by
  let k := kind.top
  have room : k ≤ 394 := by cases kind <;> change _ ≤ 394 <;> decide
  induction n generalizing past source target with
  | zero => exact scopedPure entry past k 4 (by omega)
  | succ n ih =>
    have read : Readable s.place source 1 := by simpa using reads 0 (by omega)
    have write : Writable s.place target 1 := by simpa using writes 0 (by omega)
    rw [copyTrace]
    refine Scoped.append (first := [_ , _, _] ++ linearTrace s.place.code (kind.top + 12) copyAdvanceOps ++ [_]) ?_ ?_
    · exact (scopedPure entry _ k 4 (by omega)).append
        ((scopedRead entry _ (k + 4) 4 1 source (by omega) read (fun i h => (history i (by omega)).imp id (fun covered => covered.extend))).append
        ((scopedWrite entry _ (k + 8) 4 1 target (by omega) write).append
        ((scopedPure entry _ (k + 12) 2 (by omega)).append ((scopedPure entry _ (k + 14) 2 (by omega)).append
        ((scopedPure entry _ (k + 16) 2 (by omega)).append (scopedPure entry _ (k + 18) 2 (by omega)))))))
    · apply ih
      · intro i lane
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact reads (1 + i) (by omega)
      · intro i lane
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact writes (1 + i) (by omega)
      · intro i lane
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact (history (1 + i) (by omega)).imp id (fun h => h.extend)

private theorem scopeAdvance {s : Invocation} (entry : Entry rawImage s) (past : List Event) (kind : CopyKind) :
    Scoped s past (packetAdvanceTrace s.place kind) := by
  cases kind
  · exact (scopedPure entry past 316 2 (by decide)).append
      ((scopedPure entry _ 414 2 (by decide)).append (scopedPure entry _ 416 2 (by decide)))
  · exact (scopedPure entry past 414 2 (by decide)).append (scopedPure entry _ 416 2 (by decide))

theorem scopePacket {s : Invocation} (entry : Entry rawImage s) (past : List Event)
    {cur : Cursor s} {kind : CopyKind} {position cursor width : Nat} {source sum : Addr} {bytes : List UInt8}
    (ready : PacketInput s cur kind position cursor width source sum bytes)
    (history : ∀ i < bytes.length, Borrowed s.place (source + BitVec.ofNat 64 i) 1 ∨
      WriteCovers past (source + BitVec.ofNat 64 i)) :
    Scoped s past (packetTrace s.place kind source (s.place.output.base + BitVec.ofNat 64 cursor) bytes.length) := by
  let target := s.place.output.base + BitVec.ofNat 64 cursor
  have header := scopeHeader entry past target kind (fun i h => ready.write i (by omega))
  have body : Scoped s (past ++ packetHeaderTrace s.place kind target)
      (copyTrace s.place kind source (target + 8#64) bytes.length) := by
    apply scopeCopy entry _ _ _ _ _ ready.read
    · intro i h
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact ready.write (8 + i) (by omega)
    · exact fun i h => (history i h).imp id (fun covered => covered.extend)
  exact (header.append body).append (scopeAdvance entry _ kind)

end Snappy.FrameCompress.RISCV64
