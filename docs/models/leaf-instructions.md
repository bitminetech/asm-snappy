# Leaf instruction images

Instruction bytes and model dependencies for the length reader and sizing routines.

## Source

- ARM64 model from [Google DeepMind `code-verification` at `b0f729a`](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64).
- x86-64 model from [`x86lean` at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917), used by the [block sizing divider lemma](../../lean/Proofs/SnappyProofs/CompressSize/X86_64.lean).
- [Length reader image](../../lean/Models/SnappyModels/ReadLength.lean) and [framed sizing image](../../lean/Models/SnappyModels/FrameCompressSize.lean).
- Used by the supporting proofs for `snappy_read_length` and `snappy_frame_compress_size`.

## Assumptions

- AArch64 words are little-endian. The x86-64 and RISC-V images list bytes in increasing address order.
- RISC-V branch and jump bytes are taken from the linked ELF after the local relocations are applied.
- Correspondence of the assembler, linker, and disassembler to the executed instructions is trusted in comparisons of the images to build output.
