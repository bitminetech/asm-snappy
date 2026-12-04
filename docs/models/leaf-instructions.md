# Snappy instruction images

Instruction bytes, CRC table and model dependencies for the supporting proofs.

## Source

- ARM64 model from [Google DeepMind `code-verification` at `b0f729a`](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64).
- x86-64 model from [`x86lean` at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917), used by the [block sizing execution proof](../../lean/Proofs/SnappyProofs/CompressSize/X86_64Execution.lean).
- [Length reader image](../../lean/Models/SnappyModels/ReadLength.lean) and [framed sizing image](../../lean/Models/SnappyModels/FrameCompressSize.lean).
- [Block sizing images for all three ISAs](../../lean/Models/SnappyModels/CompressSize.lean).
- [CRC table image](../../lean/Models/SnappyModels/Crc32cTable.lean).
- CI compares the recorded entry bytes with the linked Linux runners and benches and the macOS and Windows archives. It compares the CRC table with all seven library archives.
- The [uncompressed length images](../../lean/Models/SnappyModels/GetUncompressedLength.lean)
  record the ARM64 and x86-64 Linux entries after linking their calls to
  `snappy_read_length`.
- The [ARM64 block decoder image](../../lean/Models/SnappyModels/UncompressBlock.lean)
  supplies the linked instruction words for the supporting fetch, trace and
  transfer proofs.

## Assumptions

- AArch64 words are little-endian. The x86-64 and RISC-V images list bytes in increasing address order.
- RISC-V branch and jump bytes are taken from the linked ELF after the local relocations are applied.
- Correspondence of the assembler, linker, and disassembler to the executed instructions is trusted in comparisons of the images to build output.

## Equal claims

CI obtains the registered contract and its Lean imports from the commit in
the repository-level `SNAPPY_EXPECTED_COMMIT` setting. The proof job compiles
each candidate theorem separately, checks its exact type and axioms with
extension loading disabled, and replays its imports with Lean 4.36.0 in a
fresh kernel. The [claim registry](../../lean/equal-claims.json) records the
contract and callable profiles for each checked target.

For each registered callable, CI compares the complete
reviewed instruction image at the symbol in every supported archive and
linked runner. The ELF executable mapping, PE image base and executable text,
or Mach-O executable segment gives the link address. The loader may apply a
uniform slide. It must map those pages with the checked code bytes intact.
The comparison applies reviewed in-image RISC-V branch relocations and
ARM64 COFF direct-call relocations. It rejects other object relocations and
loader fixups that can touch the function. For a recorded direct call, CI
verifies its destination against the exact loaded symbol for the previously
checked callee and rejects circular proof dependencies. The external caller establishes the entry address and return
continuation, machine features, and live memory grants specified by the
contract.

The check trusts Lean 4.36.0, the pinned ISA models, the artifact producers,
the GitHub Actions run and artifact provenance, and the pinned LLVM tools
(`llvm-nm`, `llvm-objdump` and `llvm-readobj`) for symbol, executable-section
and relocation extraction.
