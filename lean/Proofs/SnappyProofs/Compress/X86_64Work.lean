import SnappyProofs.Compress.X86_64ArgumentMemory
import SnappyProofs.Compress.X86_64Preamble
import SnappyProofs.Compress.X86_64EncoderCall

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte Site spanBytes WriteSpan
  sourceBase sourceLength outputBase callerTarget)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def Placement.workingStack (p : Placement) : Extent := slice p.stack 0 104
def Placement.savedStack (p : Placement) : Extent := slice p.stack 104 48
def Placement.table (p : Placement) : Extent := slice p.workspace 8 32768
def Placement.body (p : Placement) : Val := p.target + 24#64
def Placement.bodyAt (p : Placement) (offset : Nat) : Val :=
  p.target + BitVec.ofNat 64 (24 + offset)

private theorem extent_offset {outer : Extent} {off n : Nat} {a : Val}
    (h : (slice outer off n).contains a) (fit : off + n ≤ outer.width) :
    outer.contains a :=
  slice_contains fit h

theorem local_word_in_work {p : Placement} {i : Nat} (wide : i + 8 ≤ 40) {a : Val}
    (h : ContainsByte (p.localBase + BitVec.ofNat 64 i) 8 a) : p.workingStack.contains a := by
  have atSlot : p.localBase + BitVec.ofNat 64 i = p.workingStack.base + BitVec.ofNat 64 (64 + i) := by
    unfold Placement.localBase Placement.workingStack Placement.stack slice
    rw [← BitVec.ofNat_add_ofNat]
    bv_omega
  rw [atSlot] at h
  exact slice_contains (by change 64 + i + 8 ≤ 104; omega) h

theorem link_word_in_work {p : Placement} {a : Val}
    (h : ContainsByte (p.localBase - 8#64) 8 a) : p.workingStack.contains a := by
  have atSlot : p.localBase - 8#64 = p.workingStack.base + 56#64 := by
    change p.entryStack - 88#64 - 8#64 = p.entryStack - 152#64 + 0#64 + 56#64
    bv_omega
  rw [atSlot] at h
  exact slice_contains (offset := 56) (by change 56 + 8 ≤ 104; decide) h

theorem stack_work_contains {p : Placement} {a : Val} (inside : p.workingStack.contains a) :
    p.stack.contains a :=
  extent_offset inside (by change _ ≤ 152; decide)

theorem stack_saved_contains {p : Placement} {a : Val} (inside : p.savedStack.contains a) :
    p.stack.contains a :=
  extent_offset inside (by change _ ≤ 152; decide)

theorem table_in_workspace {p : Placement} {a : Val} (small : 32776 ≤ p.scratchCapacity)
    (inside : p.table.contains a) : p.workspace.contains a :=
  extent_offset inside (by change 8 + 32768 ≤ max p.scratchCapacity 8; omega)

theorem body_extent {p : Placement} {a : Val} {written size : Nat}
    (fit : 24 + written + size ≤ p.outputCapacity) (inside : ContainsByte (p.bodyAt written) size a) :
    p.output.contains a := by
  exact extent_offset (off := 24 + written) inside (by change _ ≤ max p.outputCapacity 8; omega)

theorem body_starts {p : Placement} (written : Nat) :
    p.body + BitVec.ofNat 64 written = p.bodyAt written := by
  unfold Placement.body Placement.bodyAt
  rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc]

theorem body_add {p : Placement} (written extra : Nat) :
    p.bodyAt written + BitVec.ofNat 64 extra = p.bodyAt (written + extra) := by
  unfold Placement.bodyAt
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]

def MemoryAgrees (region : Extent) (before after : Mem) : Prop :=
  ∀ a, region.contains a → after.read a = before.read a

theorem MemoryAgrees.trans {r : Extent} {a b c : Mem}
    (x : MemoryAgrees r a b) (y : MemoryAgrees r b c) : MemoryAgrees r a c :=
  fun address member => (y address member).trans (x address member)

theorem reads_stay_wrapper {base : Val} {before after : Mem} (image : ImageLoaded base before)
    (agree : MemoryAgrees ⟨base, 263⟩ before after) : ImageLoaded base after := by
  intro site member
  refine Eq.trans ?_ (image site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro j within
  have bounds := (site_fits site member).1
  have small := List.mem_range.mp within
  apply congrArg UInt8.ofBitVec
  apply agree
  refine ⟨site.offset + j, by change _ < 263; omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem reads_stay_encoder {base : Val} {before after : Mem}
    (image : Snappy.CompressBlock.X86_64.ImageLoaded base before)
    (agree : MemoryAgrees ⟨base, 864⟩ before after) :
    Snappy.CompressBlock.X86_64.ImageLoaded base after := by
  intro site member
  refine Eq.trans ?_ (image site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro j within
  have bounds := Snappy.CompressBlock.X86_64.siteBound member
  have small := List.mem_range.mp within
  apply congrArg UInt8.ofBitVec
  apply agree
  refine ⟨site.offset + j, by change _ < 864; omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem Entry.work_disjoint {s : Invocation} (entry : Entry s) {region : Extent}
    (borrowed : region ∈ s.place.borrowed) :
    s.place.workingStack.separate region :=
  fun _ h => entry.separatedStack region (by simp [borrowed]) _ (stack_work_contains h)

theorem EncoderArgs.unchanged_away {base : Val} {p : Placement} {s ready : Cpu}
    (a : EncoderArgs base s ready) (sp : s.regs.rsp = p.localBase) {address : Val}
    (outside : ¬p.workingStack.contains address) :
    ready.mem.read address = s.mem.read address := by
  apply a.unaffected
  · rw [sp]
    exact fun hit => outside (link_word_in_work hit)
  · rw [sp]
    exact fun hit => outside (local_word_in_work (i := 8) (by decide) hit)
  · rw [sp]
    exact fun hit => outside (local_word_in_work (i := 16) (by decide) hit)

end Snappy.Compress.X86_64
