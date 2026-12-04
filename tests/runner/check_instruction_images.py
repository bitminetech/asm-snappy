"""Compare supporting Lean images with the pinned build tools' output."""

import hashlib
from pathlib import Path
import re
import subprocess


MODELS = Path("lean/Models/SnappyModels")
ENTRIES = {
    "ReadLength": "snappy_read_length",
    "FrameCompressSize": "snappy_frame_compress_size",
    "CompressSize": "snappy_compress_size",
}
ARM64_ENTRIES = {"UncompressBlock": "snappy_uncompress_block"}
LINUX_ENTRIES = {"GetUncompressedLength": "snappy_get_uncompressed_length"}
FORMATS = {
    "x86_64": ("x86_64Instructions", 1),
    "arm64": ("arm64Words", 4),
    "riscv64": ("riscv64Instructions", 1),
}
HEX_WORD = re.compile(r"0x[0-9a-fA-F]+")
RAW_INSTRUCTION = re.compile(r"^\s*[0-9a-f]+:[ \t]*([0-9a-f ]+)[ \t]+\t")
LABEL = re.compile(r"^\s*[0-9a-f]+ <([^>]+)>:\s*$")


def image_words(module, name, width):
    source = (MODELS / f"{module}.lean").read_text(encoding="utf-8")
    match = re.search(rf"^def {name} : [^\n]+ := #?\[(.*?)^\]", source, re.M | re.S)
    if not match or re.sub(r"[\[\],\s]", "", HEX_WORD.sub("", match[1])):
        raise ValueError(f"expected a literal image for {module}.{name}")
    words = HEX_WORD.findall(match[1])
    if not words:
        raise ValueError(f"empty image for {module}.{name}")
    return b"".join(int(word, 16).to_bytes(width, "little") for word in words)


def objdump(binary, *flags):
    return subprocess.run(["llvm-objdump", *flags, str(binary)], check=True,
                          capture_output=True, text=True).stdout


def entry_bytes(binary, symbol, size, isa):
    active = False
    code = bytearray()
    for line in objdump(binary, "-d", f"--disassemble-symbols={symbol}").splitlines():
        label = LABEL.match(line)
        if label:
            if active:
                break
            active = label[1] == symbol
        elif active and (instruction := RAW_INSTRUCTION.match(line)):
            for word in instruction[1].split():
                raw = bytes.fromhex(word)
                code.extend(raw if isa == "x86_64" else raw[::-1])
            if len(code) >= size:
                break
    return bytes(code)


def archive_text(binary, section):
    data = bytearray()
    for line in objdump(binary, "-s", f"--section={section}").splitlines():
        if match := re.match(r"^\s*[0-9a-f]+[ ]([0-9a-f ]{35})", line):
            data.extend(bytes.fromhex(match[1]))
    return bytes(data)


def main():
    entries = {(module, isa): image_words(module, name, width)
               for module in ENTRIES for isa, (name, width) in FORMATS.items()}
    entries.update({(module, "arm64"): image_words(module, *FORMATS["arm64"])
                    for module in ARM64_ENTRIES})
    entries.update({(module, isa): image_words(module, *FORMATS[isa])
                    for module in LINUX_ENTRIES for isa in ("x86_64", "arm64")})
    table = image_words("Crc32cTable", "tableWords", 4)
    if len(table) != 1024:
        raise ValueError("CRC table must contain 256 words")
    for isa in FORMATS:
        for os_name in ("linux", "windows", "macos"):
            if isa == "riscv64" and os_name != "linux":
                continue
            directory = Path(f"build/{os_name}-{isa}")
            archive = directory / "libasm-snappy.a"
            section = "__text" if os_name == "macos" else ".text"
            if not archive_text(archive, section).endswith(table):
                raise SystemExit(f"{archive}: CRC table differs from the Lean image")
            print(f"PASS CRC table {archive} {hashlib.sha256(archive.read_bytes()).hexdigest()}")
            binaries = (directory / "runner", directory / "bench") if os_name == "linux" else (archive,)
            functions = ENTRIES
            if isa == "arm64":
                functions = functions | ARM64_ENTRIES
            if os_name == "linux" and isa in ("x86_64", "arm64"):
                functions = functions | LINUX_ENTRIES
            for binary in binaries:
                for module, entry in functions.items():
                    symbol = "_" + entry if os_name == "macos" and module not in {"ReadLength", "UncompressBlock"} else entry
                    expected = entries[module, isa]
                    actual = entry_bytes(binary, symbol, len(expected), isa)
                    if actual != expected:
                        raise SystemExit(f"{binary} {symbol}: got {actual.hex()}, expected {expected.hex()}")
                print(f"PASS instruction images {binary} {hashlib.sha256(binary.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
