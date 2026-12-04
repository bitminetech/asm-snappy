# Snappy instruction images

Instruction bytes, CRC table and model dependencies for the supporting proofs.

## Source

- ARM64 model from [Google DeepMind `code-verification` at `b0f729a`](https://github.com/google-deepmind/code-verification/tree/b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b/arm64-semantics/Arm64).
- x86-64 model from [`x86lean` at `2a32a6e`](https://github.com/jyh/x86lean/tree/2a32a6ec0b5ddfe625f3720ac647082830390917), used by the [block sizing execution proof](../../lean/Proofs/SnappyProofs/CompressSize/X86_64Execution.lean).
- RV64 model from [`sail-riscv-lean` at `51c635c`](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f) with [`lean-sail` at `0794631`](https://github.com/rems-project/lean-sail/tree/079463134b9c50450b8393e1566a09fc492a34d9). The [Lean 4.36.0 build](../../lean/Models/riscv/build-riscv.sh) elaborates the pinned Sail definitions and uses the [asm-crypto scalar platform profile](https://github.com/bitminetech/asm-crypto/blob/1e94a58415b9c69c17ea0395cb23c97ef98a54a2/lean/Models/SailPlatform/LeanRV64D/RiscvExtras.lean). The build extracts the exact RVFI packet field accessor used by instruction fetch and disables native code generation for proof-only model definitions.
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
- The [ARM64 compressor wrapper image](../../lean/Models/SnappyModels/Compress.lean)
  includes the direct call to the verified block encoder. Its capacity check
  uses fixed shifts and additions to compute the division by six for a 32-bit input length.
- The [x86-64 compressor wrapper image](../../lean/Models/SnappyModels/CompressX86.lean)
  includes the direct call to the verified block encoder. Its capacity check
  computes division by six with a fixed multiply and shift for a 32-bit input length.
- The [ARM64 framed compressor image](../../lean/Models/SnappyModels/FrameCompress.lean)
  includes the direct calls to the verified CRC-32C and block encoder images.
- The [x86-64 framed compressor image](../../lean/Models/SnappyModels/FrameCompressX86.lean)
  includes direct calls to the verified CRC-32C and block encoder images.
- The [x86-64 framed decoder image](../../lean/Models/SnappyModels/FrameUncompressX86.lean)
  includes direct calls to the length reader, block decoder, and CRC-32C images.
- The [RISC-V framed decoder image](../../lean/Models/SnappyModels/FrameUncompressRISCV64.lean)
  records the linked RV64GC instructions after call relaxation and branch relocation.

## Assumptions

- AArch64 words are little-endian. The x86-64 and RISC-V images list bytes in increasing address order.
- RISC-V branch and jump bytes are taken from the linked ELF after the local relocations are applied.
- The Linux RV64 leaf proofs use Sail's sequential ordinary-RAM profile with its checked physical access conditions. The artifact checker records linked entry alignment and executable bytes needed by Sail's word and halfword fetches.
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
direct-call relocations in ARM64 COFF, x86-64 COFF, and x86-64 Mach-O. It
rejects unreviewed object relocations and loader fixups that can touch the
function. For a recorded direct call, CI
verifies its destination against the exact loaded symbol for the previously
checked callee and rejects circular proof dependencies. The external caller establishes the entry address and return
continuation, machine features, and live memory grants specified by the
contract.

For CRC-32C, CI decodes ARM64 `ADR`, x86-64 RIP-relative `LEA`, and RV64
`AUIPC`/`ADDI` references and compares all 256 table words at their targets.
The x86-64 Mach-O archive check applies the registered signed displacement
relocation. The RV64 check validates the paired relocations and archive
table target separately because link-time alignment can move the table
relative to the function. The receipt records each table extent and digest.

The check trusts Lean 4.36.0, the pinned ISA models, the artifact producers,
the GitHub Actions run and artifact provenance, and the pinned LLVM tools
(`llvm-nm`, `llvm-objdump` and `llvm-readobj`) for symbol, executable-section
and relocation extraction.
