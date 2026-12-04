import SnappyProofs.CompressBlock.X86_64ReviewedSites

namespace Snappy.CompressBlock.X86_64

open X86

def popR15 : Site := ⟨853, [0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩⟩
def popR14 : Site := ⟨855, [0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩⟩
def popR13 : Site := ⟨857, [0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩⟩
def popR12 : Site := ⟨859, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩⟩
def popRBP : Site := ⟨861, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩⟩
def popRBX : Site := ⟨862, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩⟩
def retEnd : Site := ⟨863, [0xc3], ⟨.ret, 1⟩⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem found_popR15 : siteAt 853 = some popR15 := by rw [siteAt_reviewed]; decide +kernel
theorem found_popR14 : siteAt 855 = some popR14 := by rw [siteAt_reviewed]; decide +kernel
theorem found_popR13 : siteAt 857 = some popR13 := by rw [siteAt_reviewed]; decide +kernel
theorem found_popR12 : siteAt 859 = some popR12 := by rw [siteAt_reviewed]; decide +kernel
theorem found_popRBP : siteAt 861 = some popRBP := by rw [siteAt_reviewed]; decide +kernel
theorem found_popRBX : siteAt 862 = some popRBX := by rw [siteAt_reviewed]; decide +kernel
theorem found_retEnd : siteAt 863 = some retEnd := by rw [siteAt_reviewed]; decide +kernel

end Snappy.CompressBlock.X86_64
