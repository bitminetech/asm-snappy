import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64Round
import SnappyProofs.CompressBlock.ARM64RoundNext

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy

/-- The fixed source, scratch and output spans used by one block. -/
structure SearchGeometry where
  base : Addr
  src : Addr
  scratch : Addr
  output : Addr
  input : ByteArray
  count : input.size ≤ 65536
  level : Nat
  levelFit : level ≤ 6
  sourceOutput : ∀ i < input.size, ∀ j < SnappyReference.blockBound input.size,
    src + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j
  tableOutput : ∀ i < tableCapacity level, ∀ k < 2, ∀ j < SnappyReference.blockBound input.size,
    slotAddress scratch i + BitVec.ofNat 64 k ≠ output + BitVec.ofNat 64 j

abbrev SearchGeometry.capacity (g : SearchGeometry) := SnappyReference.blockBound g.input.size

/-- The encoder only changes its written output and scratch cells. -/
def EncodingFrame (g : SearchGeometry) (before after : Memory) (written : Nat) : Prop :=
  ∀ loc, Away g.output written loc → Away g.scratch 32768 loc →
    after.cells loc = before.cells loc

theorem EncodingFrame.trans {g : SearchGeometry} {a b c : Memory} {i j : Nat}
    (first : EncodingFrame g a b i) (next : EncodingFrame g b c j) (ordered : i ≤ j) :
    EncodingFrame g a c j :=
  fun loc out tab => (next loc out tab).trans (first loc (fun k hk => out k (by omega)) tab)

/-- The linked state has a certified output prefix and enough of the
separated physical output extent to continue from the next search edge. -/
structure SearchState (g : SearchGeometry) (s : State) (emitted : ByteArray) : Prop where
  loaded : HasImage g.base s.mem
  running : s.status = .Running
  edge : SearchEdge g.base s (tableCapacity g.level)
  src : s.readReg64 .x3 = g.src
  size : (s.readReg64 .x4).toNat = g.input.size
  scratch : s.readReg64 .x1 = g.scratch
  cursor : s.readReg64 .x5 = g.output + BitVec.ofNat 64 emitted.size
  contents : spanBytes s.mem g.src g.input.size = g.input.toList
  produced : OutputPrefix s.mem g.output g.input emitted (s.readReg64 .x9).toNat
  sourceRead : ∀ offset width, offset + width ≤ g.input.size →
    s.mem.canRead (g.src + BitVec.ofNat 64 offset) width = true
  output : OutputExtent g.base s.mem (s.readReg64 .x5) (g.capacity - emitted.size)
  layout : ProbeLayout g.base s.mem g.src g.scratch g.input.size (tableCapacity g.level)
  shift : (s.readReg32 .x6).toNat = tableShift g.level
  multiplier : s.readReg32 .x12 = hashMultiplier
  margin : (s.readReg64 .x8).toNat = g.input.size - 15

theorem SearchGeometry.capacityFits (g : SearchGeometry) : g.capacity ≤ 2 ^ 64 := by
  have bounded := g.count
  unfold SearchGeometry.capacity SnappyReference.blockBound
  omega

theorem SearchState.room {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) :
    g.input.size - (s.readReg64 .x9).toNat + 3 ≤ g.capacity - emitted.size := by
  have valid := h.produced.valid
  have max := valid.inRange
  have budget := valid.budget
  have divBounds : (s.readReg64 .x9).toNat / 6 ≤ g.input.size / 6 :=
    Nat.div_le_div_right max
  have cap : g.capacity = 32 + g.input.size + g.input.size / 6 := rfl
  omega

theorem SearchState.sourceGrant {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) :
    ∀ offset width, offset + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 offset) width = true := by
  rw [h.src, h.size]
  exact h.sourceRead

theorem SearchState.sourceApart {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) :
    ∀ i < (s.readReg64 .x4).toNat, ∀ j < g.capacity - emitted.size,
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j := by
  rw [h.src, h.size, h.cursor]
  intro i inside j fit
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact g.sourceOutput i inside _ (by change j < SnappyReference.blockBound g.input.size - emitted.size at fit; omega)

theorem SearchState.tableApart {g : SearchGeometry} {s : State} {emitted : ByteArray}
    (h : SearchState g s emitted) :
    ∀ i < tableCapacity g.level, ∀ k < 2, ∀ j < g.capacity - emitted.size,
      slotAddress g.scratch i + BitVec.ofNat 64 k ≠ s.readReg64 .x5 + BitVec.ofNat 64 j := by
  rw [h.cursor]
  intro i hi k hk j hj
  rw [BitVec.add_assoc g.output, BitVec.ofNat_add_ofNat]
  exact g.tableOutput i hi k hk _ (by change j < SnappyReference.blockBound g.input.size - emitted.size at hj; omega)

end Snappy.CompressBlock.ARM64
