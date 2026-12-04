import Lean.Elab.Command
import Lean.Util.CollectAxioms
import SnappyProofs

open Lean Elab Command

run_cmd do
  let checked := #[
    ``SnappyProofs.BlockReference.uncompress_agrees,
    ``Snappy.CompressSize.reference_machine_size,
    ``Snappy.CompressSize.reference_capacity,
    ``Snappy.CompressSize.X86_64.divSixShiftAdd_correct,
    ``Snappy.CompressSize.X86_64.execute_result,
    ``Snappy.CompressSize.X86_64.equal,
    ``ARM64.snappy_compress_size.equal,
    ``SnappyProofs.Crc32c.table_image_correct,
    ``Snappy.FrameCompressSize.checkedWords_bltu_correct,
    ``Snappy.FrameCompressSize.checkedWords_agrees_with_reference,
    ``Snappy.FrameCompressSize.ethLib_encodeFrames_fits,
    ``Snappy.FrameCompressSize.ARM64.executes,
    ``Snappy.FrameCompressSize.ARM64.preserves_abi_and_effects,
    ``Snappy.FrameCompressSize.ARM64.instruction_bound,
    ``Snappy.FrameCompressSize.ARM64.output_matches_reference,
    ``Snappy.FrameCompressSize.ARM64.access_trace_shape,
    ``Snappy.FrameCompressSize.ARM64.access_trace_public,
    ``Snappy.FrameCompressSize.X86_64.round_add,
    ``Snappy.FrameCompressSize.X86_64.total_add,
    ``Snappy.FrameCompressSize.X86_64.carry_branch,
    ``X86_64.snappy_frame_compress_size.equal,
    ``Snappy.GetUncompressedLength.reference_length,
    ``Snappy.GetUncompressedLength.ARM64.decode_image,
    ``Snappy.GetUncompressedLength.ARM64.reader_call,
    ``Snappy.GetUncompressedLength.ARM64.run_local_reader,
    ``Snappy.GetUncompressedLength.ARM64.publish_steps,
    ``Snappy.GetUncompressedLength.ARM64.reader_arguments,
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
    ``Snappy.ReadLength.ARM64.bound_guard_steps,
    ``Snappy.ReadLength.ARM64.arm64_result,
    ``Snappy.ReadLength.ARM64.Retirement.traceMatches,
    ``ARM64.snappy_read_length.equal,
    ``Snappy.ReadLength.X86_64.invocation_fetched,
    ``Snappy.ReadLength.X86_64.execute_result,
    ``X86_64.snappy_read_length.equal,
    ``Snappy.UncompressBlock.ARM64.live_instruction,
    ``Snappy.UncompressBlock.ARM64.credit_decreases,
    ``Snappy.UncompressBlock.ARM64.grants_conflict_free,
    ``Snappy.UncompressBlock.ARM64.live_call_prefix,
    ``Snappy.UncompressBlock.ARM64.replay_return,
    ``Snappy.UncompressBlock.ARM64.replay_transfer_iteration,
    ``Snappy.UncompressBlock.ARM64.Transfer.advance_cursors,
    ``Snappy.UncompressBlock.ARM64.Transfer.byte_credit_decreases,
    ``Snappy.UncompressBlock.copyBytes_chunk
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in checked do
    let axioms ← Lean.collectAxioms declaration
    let unexpected := axioms.filter fun name => !allowed.contains name
    unless unexpected.isEmpty do
      throwError "{declaration} uses unexpected axioms {unexpected}"
  logInfo m!"Checked the axioms of {checked.size} supporting theorems"
