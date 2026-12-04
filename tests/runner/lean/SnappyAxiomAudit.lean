import Lean.Util.CollectAxioms
import SnappyProofs

open Lean Elab Command

run_cmd do
  let checked := #[
    ``SnappyProofs.BlockReference.uncompress_agrees,
    ``Snappy.CompressSize.reference_machine_size,
    ``Snappy.CompressSize.reference_capacity,
    ``Snappy.CompressSize.X86_64.division_instruction,
    ``SnappyProofs.Crc32c.maskedTableCrc_eq_ethlib,
    ``Snappy.FrameCompressSize.checkedWords_bltu_correct,
    ``Snappy.FrameCompressSize.checkedWords_agrees_with_reference,
    ``Snappy.FrameCompressSize.ethLib_encodeFrames_fits,
    ``Snappy.ReadLength.scan_matches_reference,
    ``Snappy.ReadLength.reference_result_invariants,
    ``Snappy.ReadLength.ARM64.decodes
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    let axioms ← Lean.collectAxioms declaration
    let unexpected := axioms.filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "{declaration} uses unexpected axioms {unexpected}"
  logInfo m!"Checked the axioms of {checked.size} supporting theorems"
