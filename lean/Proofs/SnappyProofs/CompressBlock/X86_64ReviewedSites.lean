import SnappyProofs.CompressBlock.X86_64Decode

namespace Snappy.CompressBlock.X86_64

/-- The independently reviewed image and instruction table, with each
site located by the preceding instruction sizes. -/
def reviewedSites : List Site :=
  ((Image.x86_64Instructions.zip expectedInstructions).foldl (fun (offset, previous) (bytes, instruction) =>
    (offset + bytes.length, ⟨offset, bytes, instruction⟩ :: previous)) (0, [])).2.reverse

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem sites_reviewed : sites = reviewedSites := by
  decide +kernel

theorem siteAt_reviewed (offset : Nat) :
    siteAt offset = reviewedSites.find? (fun site => site.offset == offset) := by
  unfold siteAt
  rw [sites_reviewed]

end Snappy.CompressBlock.X86_64
