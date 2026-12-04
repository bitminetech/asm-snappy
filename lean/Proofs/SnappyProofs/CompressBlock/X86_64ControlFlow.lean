import SnappyProofs.CompressBlock.X86_64Prefix

namespace Snappy.CompressBlock.X86_64

open X86

def targetOffset (site : Site) (displacement : Val) : Nat :=
  ((BitVec.ofNat 64 (site.offset + site.instruction.len)) + displacement).toNat

def successors (site : Site) : List Nat :=
  let fallthrough := site.offset + site.instruction.len
  match site.instruction.op with
  | .ret => []
  | .jmp (.rel displacement) => [targetOffset site displacement]
  | .jcc _ displacement => [fallthrough, targetOffset site displacement]
  | _ => [fallthrough]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem linked_successors : sites.all (fun site =>
    (successors site).all (fun offset => (siteAt offset).isSome)) = true := by
  decide +kernel

theorem successor_linked {site : Site} (linked : site ∈ sites) {offset : Nat}
    (destination : offset ∈ successors site) : ∃ next, siteAt offset = some next := by
  have valid := List.all_eq_true.mp linked_successors site linked
  have target := List.all_eq_true.mp valid offset destination
  cases chosen : siteAt offset with
  | none => simp [chosen] at target
  | some next => exact ⟨next, rfl⟩

end Snappy.CompressBlock.X86_64
