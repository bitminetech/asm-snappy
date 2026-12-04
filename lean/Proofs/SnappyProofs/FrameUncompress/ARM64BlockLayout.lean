import SnappyProofs.FrameUncompress.ARM64BlockSetup
import SnappyProofs.FrameUncompress.ARM64EntryPrefix

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.GetUncompressedLength.ARM64
  (pullPair savePair storeStack stored_stack_word stored_stack_cells_outside storeStack_permissions
    storeStack_stillReadable)

set_option maxRecDepth 25000
set_option maxHeartbeats 6500000

def elementAddress (s : State) : Addr := s.mem.read64 (s.sp + 96#64) + s.readReg64 .x5

def elementCount (s : State) : Addr := s.mem.read64 (s.sp + 104#64) - s.readReg64 .x5

def chunkOutput (s : State) : Addr := s.readReg64 .x27 + s.readReg64 .x25

def blockStores (s : State) : List (Nat × Addr) :=
  [(96, elementAddress s), (104, elementCount s), (112, chunkOutput s), (120, s.readReg64 .x4)]

theorem blockMemory (base : Addr) (s : State) :
    (blockState base s).mem = storeStack s.sp s.mem (blockStores s) := by
  simp [blockState, blockDescriptorState, setBlockOutputArg, setBlockInputArg, saveBlockOutput,
    setBlockOutput, saveBlockInput, shrinkBlockInput, skipBlockPreamble, pullBlockInput, pullPair,
    savePair, storeStack, blockStores, elementAddress, elementCount, chunkOutput,
    State.writeReg64, State.readReg64, State.setMem, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem blockRegisters (base : Addr) (s : State) :
    (blockState base s).readReg64 .x0 = s.sp + 96#64 ∧
      (blockState base s).readReg64 .x1 = s.sp + 112#64 ∧
      (blockState base s).readReg64 .lr = base + 364#64 ∧
      (blockState base s).sp = s.sp ∧ (blockState base s).status = s.status := by
  simp [blockState, blockDescriptorState, setBlockOutputArg, setBlockInputArg, saveBlockOutput,
    setBlockOutput, saveBlockInput, shrinkBlockInput, skipBlockPreamble, pullBlockInput, pullPair,
    State.writeReg64, State.readReg64, State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write]

private theorem alignedStores (s : State) :
    ∀ value ∈ blockStores s, value.1 < 128 ∧ value.1 % 8 = 0 := by
  intro row member
  simp only [blockStores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem blockWords (base : Addr) (s : State) :
    (blockState base s).mem.read64 (s.sp + 96#64) = elementAddress s ∧
      (blockState base s).mem.read64 (s.sp + 104#64) = elementCount s ∧
      (blockState base s).mem.read64 (s.sp + 112#64) = chunkOutput s ∧
      (blockState base s).mem.read64 (s.sp + 120#64) = s.readReg64 .x4 := by
  rw [blockMemory]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [blockStores] using stored_stack_word s.sp s.mem _ 96
      (by decide) (by decide) (alignedStores s)
  · simpa [blockStores] using stored_stack_word s.sp s.mem _ 104
      (by decide) (by decide) (alignedStores s)
  · simpa [blockStores] using stored_stack_word s.sp s.mem _ 112
      (by decide) (by decide) (alignedStores s)
  · simpa [blockStores] using stored_stack_word s.sp s.mem _ 120
      (by decide) (by decide) (alignedStores s)

def nativeFrame (s : State) : Region := ⟨s.sp, 144⟩
def blockSource (s : State) : Region := ⟨elementAddress s, (elementCount s).toNat⟩
def blockDestination (s : State) : Region := ⟨chunkOutput s, (s.readReg64 .x4).toNat⟩
def blockImage (base : Addr) : Region := ⟨blockBase base, 380⟩

theorem blockOutsideFrame {base : Addr} {s : State} (valid : (nativeFrame s).valid) {a : Addr}
    (outside : ¬(nativeFrame s).contains ⟨a, 1⟩) :
    (blockState base s).mem.cells a = s.mem.cells a := by
  rw [blockMemory]
  apply stored_stack_cells_outside
  intro row occurrence lane width cross
  have offset := (alignedStores s row occurrence).1
  have point := containsOffset valid (i := row.1 + lane) (width := 1)
    (by change row.1 + lane + 1 ≤ 144; omega) (by decide)
  change (nativeFrame s).contains ⟨s.sp + BitVec.ofNat 64 (row.1 + lane), 1⟩ at point
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
  exact outside (cross.symm ▸ point)

theorem blockStateKeepsReadable {base : Addr} {s : State} {ptr : Addr} {count : Nat}
    (readable : s.mem.canRead ptr count = true) :
    (blockState base s).mem.canRead ptr count = true := by
  rw [blockMemory]
  exact storeStack_stillReadable _ _ _ _ _ readable

theorem blockStateKeepsPermission (base : Addr) (s : State) (ptr : Addr) :
    (blockState base s).mem.perm ptr = s.mem.perm ptr := by
  rw [blockMemory]
  exact storeStack_permissions _ _ _ _

end Snappy.FrameUncompress.ARM64
