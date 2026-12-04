import SnappyProofs.FrameUncompress.ARM64BlockLayout
import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 25000
set_option maxHeartbeats 7000000

structure BlockGrants (base : Addr) (s : State) : Prop where
  frame : (nativeFrame s).valid
  code : (blockImage base).valid
  codeImage : Snappy.UncompressBlock.ARM64.ImageLoaded (blockBase base) s.mem
  destinationEnd : EndRepresentable (blockDestination s)
  sourceEnd : EndRepresentable (blockSource s)
  stackAligned : s.sp.toNat % 16 = 0
  frameCode : (nativeFrame s).disjoint (blockImage base)
  frameSource : (nativeFrame s).disjoint (blockSource s)
  outFrame : (blockDestination s).disjoint (nativeFrame s)
  outCode : (blockDestination s).disjoint (blockImage base)
  outSource : (blockDestination s).disjoint (blockSource s)
  returnOutside : ¬(blockImage base).contains ⟨base + 364#64, 1⟩
  stackRead : ReadGrant s.mem (nativeFrame s)
  sourceRead : s.mem.canRead (elementAddress s) (elementCount s).toNat = true
  targetRead : s.mem.allPerm (·.r) (chunkOutput s) (s.readReg64 .x4).toNat = true
  targetWrite : s.mem.canWrite (chunkOutput s) (s.readReg64 .x4).toNat = true

private theorem frameWordOffset {s : State} (valid : (nativeFrame s).valid) {i : Nat} (fits : i < 144) :
    (s.sp + BitVec.ofNat 64 i).toNat = s.sp.toNat + i := by
  have bound : s.sp.toNat + 144 ≤ 2 ^ 64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem regionPoint {r : Region} (valid : r.valid) {a : Addr}
    (member : Snappy.UncompressBlock.ARM64.Region r.base r.size a) : r.contains ⟨a, 1⟩ := by
  obtain ⟨i, small, rfl⟩ := member
  exact containsOffset valid (by omega) (by decide)

private theorem blockImageStable {base : Addr} {s : State} (grants : BlockGrants base s) :
    Snappy.UncompressBlock.ARM64.ImageLoaded (blockBase base) (blockState base s).mem := by
  intro index fit
  let atPC := blockBase base + BitVec.ofNat 64 (4 * index)
  obtain ⟨aligned, allowed, word⟩ := grants.codeImage index fit
  refine ⟨aligned, (allPerm_eq (blockStateKeepsPermission base s) _ _ _).trans allowed, ?_⟩
  refine (read32_eq_of_cells _ _ atPC ?_).trans word
  intro lane small
  have bound : index < 95 := fit
  have location := containsOffset grants.code (i := 4 * index + lane) (width := 1)
    (by change 4 * index + lane + 1 ≤ 380; omega) (by decide)
  have inCode : (blockImage base).contains ⟨atPC + BitVec.ofNat 64 lane, 1⟩ := by
    simpa only [atPC, blockImage, BitVec.ofNat_add, BitVec.add_assoc] using location
  exact blockOutsideFrame grants.frame (fun inside => regionPointDisjoint grants.frameCode inside inCode)

structure BlockLayout (base : Addr) (s live : State) : Prop where
  sourceSpan : Snappy.UncompressBlock.ARM64.sourceSpan live = s.sp + 96#64
  outputSpan : Snappy.UncompressBlock.ARM64.outputSpan live = s.sp + 112#64
  sourceBase : Snappy.UncompressBlock.ARM64.sourceBase live = elementAddress s
  sourceSize : Snappy.UncompressBlock.ARM64.sourceSize live = (elementCount s).toNat
  outputBase : Snappy.UncompressBlock.ARM64.outputBase live = chunkOutput s
  outputSize : Snappy.UncompressBlock.ARM64.outputSize live = (s.readReg64 .x4).toNat
  returnLink : live.readReg64 .lr = base + 364#64
  stack : live.sp = s.sp

theorem blockLayout (base : Addr) (s : State) : BlockLayout base s (blockState base s) := by
  let live := blockState base s
  obtain ⟨arg0, arg1, lr, sp, _⟩ := blockRegisters base s
  obtain ⟨fromAddr, fromCount, toAddr, toCount⟩ := blockWords base s
  have source : live.mem.read64 (live.readReg64 .x0) = elementAddress s := by rw [arg0]; exact fromAddr
  have output : live.mem.read64 (live.readReg64 .x1) = chunkOutput s := by rw [arg1]; exact toAddr
  have n : live.mem.read64 (live.readReg64 .x0 + 8#64) = elementCount s := by
    rw [arg0, BitVec.add_assoc, show 96#64 + 8#64 = 104#64 from rfl]
    exact fromCount
  have m : live.mem.read64 (live.readReg64 .x1 + 8#64) = s.readReg64 .x4 := by
    rw [arg1, BitVec.add_assoc, show 112#64 + 8#64 = 120#64 from rfl]
    exact toCount
  exact ⟨arg0, arg1, source, congrArg (fun value : Addr => value.toNat) n, output,
    congrArg (fun value : Addr => value.toNat) m, lr, sp⟩

private theorem blockDestinationSeparate {base : Addr} {s : State} (grants : BlockGrants base s)
    (layout : BlockLayout base s (blockState base s)) (a : Addr)
    (out : Snappy.UncompressBlock.ARM64.OutputByte (blockState base s) a) :
    ¬(Snappy.UncompressBlock.ARM64.CodeByte (blockState base s) a ∨
      Snappy.UncompressBlock.ARM64.SourceHeaderByte (blockState base s) a ∨
      Snappy.UncompressBlock.ARM64.OutputHeaderByte (blockState base s) a ∨
      Snappy.UncompressBlock.ARM64.SourceByte (blockState base s) a) := by
  let live := blockState base s
  have validOut : (blockDestination s).valid := Nat.le_of_lt grants.destinationEnd
  have validIn : (blockSource s).valid := Nat.le_of_lt grants.sourceEnd
  have atOutput : (blockDestination s).contains ⟨a, 1⟩ := by
    change Snappy.UncompressBlock.ARM64.Region (Snappy.UncompressBlock.ARM64.outputBase live)
      (Snappy.UncompressBlock.ARM64.outputSize live) a at out
    rw [layout.outputBase, layout.outputSize] at out
    exact regionPoint validOut out
  have inFrame (i : Nat) (fits : i + 16 ≤ 144)
      (intersects : Snappy.UncompressBlock.ARM64.Region (s.sp + BitVec.ofNat 64 i) 16 a) :
      (nativeFrame s).contains ⟨a, 1⟩ := by
    obtain ⟨j, small, location⟩ := intersects
    rw [location, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset grants.frame (by change i + j + 1 ≤ 144; omega) (by decide)
  rintro (code | src | dst | payload)
  · exact regionPointDisjoint grants.outCode atOutput (regionPoint grants.code code)
  · change Snappy.UncompressBlock.ARM64.Region (Snappy.UncompressBlock.ARM64.sourceSpan live) 16 a at src
    rw [layout.sourceSpan] at src
    exact regionPointDisjoint grants.outFrame atOutput (inFrame 96 (by decide) src)
  · change Snappy.UncompressBlock.ARM64.Region (Snappy.UncompressBlock.ARM64.outputSpan live) 16 a at dst
    rw [layout.outputSpan] at dst
    exact regionPointDisjoint grants.outFrame atOutput (inFrame 112 (by decide) dst)
  · change Snappy.UncompressBlock.ARM64.Region (Snappy.UncompressBlock.ARM64.sourceBase live)
      (Snappy.UncompressBlock.ARM64.sourceSize live) a at payload
    rw [layout.sourceBase, layout.sourceSize] at payload
    exact regionPointDisjoint grants.outSource atOutput (regionPoint validIn payload)

theorem frameBlockEntry {base : Addr} {s : State} (running : s.status = .Running)
    (grants : BlockGrants base s) (wrapper : Loaded base (blockState base s).mem) :
    Snappy.UncompressBlock.ARM64.CallEntry (blockState base s) := by
  let live := blockState base s
  let layout := blockLayout base s
  have stackExtent : s.sp.toNat + 144 ≤ 2 ^ 64 := grants.frame
  have aligned := grants.stackAligned
  have sp0 : (s.sp + 96#64).toNat = s.sp.toNat + 96 := frameWordOffset grants.frame (i := 96) (by decide)
  have sp1 : (s.sp + 112#64).toNat = s.sp.toNat + 112 := frameWordOffset grants.frame (i := 112) (by decide)
  have slot0 : (nativeFrame s).contains ⟨s.sp + 96#64, 16⟩ :=
    containsOffset grants.frame (i := 96) (by change 112 ≤ 144; decide) (by decide)
  have slot1 : (nativeFrame s).contains ⟨s.sp + 112#64, 16⟩ :=
    containsOffset grants.frame (i := 112) (by change 128 ≤ 144; decide) (by decide)
  have slotRead0 : live.mem.canRead (s.sp + 96#64) 16 = true :=
    blockStateKeepsReadable (grants.stackRead _ _ (by decide) slot0)
  have slotRead1 : live.mem.canRead (s.sp + 112#64) 16 = true :=
    blockStateKeepsReadable (grants.stackRead _ _ (by decide) slot1)
  have stable := blockStateKeepsPermission base s
  have targetRead : live.mem.allPerm (·.r) (chunkOutput s) (s.readReg64 .x4).toNat = true :=
    (allPerm_eq stable _ _ _).trans grants.targetRead
  have targetWrite : live.mem.canWrite (chunkOutput s) (s.readReg64 .x4).toNat = true :=
    (allPerm_eq stable _ _ _).trans grants.targetWrite
  have atLink := wrapper ⟨91, by decide⟩
  change (base + 364#64).toNat % 4 = 0 ∧ live.mem.canExec (base + 364#64) 4 = true ∧ _ at atLink
  have withinCode : (blockBase base).toNat + 4 * Snappy.UncompressBlock.Image.arm64Words.length ≤ 2 ^ 64 := grants.code
  refine ⟨running, blockImageStable grants, withinCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    blockDestinationSeparate grants layout, ?_, ?_, ?_, ?_⟩
  · rw [layout.sourceSpan, sp0]; omega
  · rw [layout.outputSpan, sp1]; omega
  · rw [layout.sourceSpan, sp0]; omega
  · rw [layout.outputSpan, sp1]; omega
  · rw [layout.sourceSpan]; exact slotRead0
  · rw [layout.outputSpan]; exact slotRead1
  · rw [layout.sourceBase, layout.sourceSize]; exact grants.sourceEnd
  · rw [layout.outputBase, layout.outputSize]; exact grants.destinationEnd
  · rw [layout.sourceBase, layout.sourceSize]; exact blockStateKeepsReadable grants.sourceRead
  · rw [layout.outputBase, layout.outputSize]; exact targetRead
  · rw [layout.outputBase, layout.outputSize]; exact targetWrite
  · rw [layout.stack]; exact aligned
  · change (live.readReg64 .lr).toNat % 4 = 0
    rw [layout.returnLink]
    exact atLink.1
  · change live.mem.canExec (live.readReg64 .lr) 4 = true
    rw [layout.returnLink]
    exact atLink.2.1
  · change ¬Snappy.UncompressBlock.ARM64.Region (blockBase base) 380 (live.readReg64 .lr)
    rw [layout.returnLink]
    exact fun member => grants.returnOutside (regionPoint grants.code member)

end Snappy.FrameUncompress.ARM64
