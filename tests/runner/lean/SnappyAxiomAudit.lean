import Lean.Elab.Command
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
    ``SnappyProofs.Crc32c.table_image_correct,
    ``SnappyProofs.Crc32c.rv64_mask,
    ``Snappy.FrameCompressSize.checkedWords_bltu_correct,
    ``Snappy.FrameCompressSize.checkedWords_agrees_with_reference,
    ``Snappy.FrameCompressSize.ethLib_encodeFrames_fits,
    ``Snappy.FrameCompressSize.ARM64.executes,
    ``Snappy.FrameCompressSize.X86_64.round_add,
    ``Snappy.FrameCompressSize.X86_64.total_add,
    ``Snappy.FrameCompressSize.X86_64.carry_branch,
    ``Snappy.GetUncompressedLength.reference_length,
    ``Snappy.GetUncompressedLength.X86_64.beforeReadLength_effect,
    ``Snappy.GetUncompressedLength.X86_64.continuation,
    ``Snappy.GetUncompressedLength.X86_64.continuation_reference,
    ``Snappy.ReadLength.scan_matches_reference,
    ``Snappy.ReadLength.reference_result_invariants,
    ``Snappy.ReadLength.ARM64.decodes_as_expected,
    ``Snappy.ReadLength.ARM64.enter_steps,
    ``Snappy.ReadLength.ARM64.empty_steps,
    ``Snappy.ReadLength.ARM64.read_byte_step,
    ``Snappy.ReadLength.ARM64.write_length_step,
    ``Snappy.ReadLength.ARM64.bound_guard_steps
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    let axioms ← Lean.collectAxioms declaration
    let unexpected := axioms.filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "{declaration} uses unexpected axioms {unexpected}"
  logInfo m!"Checked the axioms of {checked.size} supporting theorems"
