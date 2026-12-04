import SnappyProofs.FrameCompress.X86_64Loop

namespace Snappy.FrameCompress.X86_64

open Snappy.ReadLength.X86_64 (Access)

theorem LoopSchedule.relative {s t : Invocation} {position cursor : Nat} {a b : List UInt8}
    {left right : List (List Access)} (same : s.place = t.place) (e1 : Entry s) (e2 : Entry t)
    (rawRelative : EncoderRelative) (one : LoopSchedule s position cursor a left)
    (two : LoopSchedule t position cursor b right) : a = b ∧ left = right := by
  have input : s.place.input.size = t.place.input.size := congrArg (fun p : Placement => p.input.size) same
  have width (i : Nat) : nextWidth s i = nextWidth t i := by
    simp only [nextWidth, remaining, input]
  have item (i : Nat) (block : List UInt8) : itemBytes s i block = itemBytes t i block := by
    simp [itemBytes, chunkBytes, width, same]
  induction one generalizing b right with
  | done pos cur stop =>
    cases two with
    | done _ _ =>
      exact ⟨rfl, congrArg (fun p : Placement => chunkCheckTrace p.code) same⟩
    | more go =>
      rw [← input] at go
      omega
  | @more pos cur block tail before after events go frame seen rest ih =>
    cases two with
    | @done _ _ stop =>
      rw [← input] at stop
      omega
    | @more _ _ block' tail' before' after' events' go' frame' seen' rest' =>
      rw [← width pos] at frame'
      obtain ⟨rfl, traces⟩ := frame.relative same e1 e2 rawRelative frame'
      have packet := item pos block
      rw [← width pos, ← packet] at rest'
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨congrArg (· ++ tail) packet, by rw [seen, seen', traces]⟩

end Snappy.FrameCompress.X86_64
