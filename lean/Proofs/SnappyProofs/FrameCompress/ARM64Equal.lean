import SnappyProofs.FrameCompress.ARM64Public

namespace Snappy.FrameCompress.ARM64

theorem equal : SnappyProofs.Equal expected where
  terminates initial entry := by
    obtain ⟨finish, count, trace, run, _, _, _⟩ := replay_completed initial entry
    exact ⟨withCpu initial finish, count, trace, run⟩
  correct := completed_correct
  publicTrace left right agree first second :=
    let result := completed_public left right agree first second
    ⟨result.1, result.2.1⟩
  isolated left right agree first second :=
    completed_public left right agree.1 first second

end Snappy.FrameCompress.ARM64
