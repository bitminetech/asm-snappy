"""Check the complete position-independent leaf image in each archive and runner."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


instructions = runpy.run_path(str(Path(__file__).with_name("check_instruction_images.py")))
objdump = instructions["objdump"]
FORMATS = instructions["FORMATS"]
ARCH = {
    "x86_64": ("elf64-x86-64", "coff-x86-64", "mach-o 64-bit x86-64"),
    "arm64": ("elf64-littleaarch64", "coff-arm64", "mach-o arm64"),
    "riscv64": ("elf64-littleriscv",),
}
SYSTEMS = ("linux", "windows", "macos")


def symbol_address(binary, symbol):
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", str(binary)], text=True)
    addresses = re.findall(rf"^([0-9a-f]+) [Tt] {re.escape(symbol)}$", symbols, re.M)
    address, = addresses
    return int(address, 16)


def section_bytes(binary, section):
    output = objdump(binary, "-s", f"--section={section}")
    dumps = re.split(r"^Contents of section .*:\n", output, flags=re.M)
    _, dump = dumps
    # The 35-character field contains up to four 4-byte groups, followed by
    # the printable rendering. Decode the bytes without disassembling labels.
    blocks = re.findall(r"^\s*([0-9a-f]+) ([0-9a-f ]{35})", dump, re.M)
    start = int(blocks[0][0], 16)
    data = bytearray()
    for address, words in blocks:
        if int(address, 16) != start + len(data):
            raise ValueError(f"{binary}: noncontiguous {section}")
        data.extend(bytes.fromhex(words))
    return start, data


def archive_relocations(binary, section):
    blocks = objdump(binary, "-r").split(f"RELOCATION RECORDS FOR [{section}]:")
    if len(blocks) > 2:
        raise ValueError(f"{binary}: multiple relocation tables for {section}")
    if len(blocks) == 1:
        return []
    values = re.findall(r"^([0-9a-f]+)\s+(\S+)\s+(\S+)\s*$",
                        blocks[1].split("RELOCATION RECORDS FOR [")[0], re.M)
    return [(int(offset, 16), kind, symbol) for offset, kind, symbol in values]


def relocation_touches(site, kind, symbol, address, size):
    if kind == "R_RISCV_ALIGN":
        if not re.fullmatch(r"\*ABS\*\+0x[0-9a-f]+", symbol):
            raise ValueError(f"unexpected alignment relocation value {symbol}")
        width = int(symbol.split("+")[1], 16)
    elif kind.startswith("R_RISCV_RVC_"):
        width = 2
    elif kind == "R_RISCV_CALL_PLT":
        width = 8
    elif kind in ("R_RISCV_BRANCH", "R_RISCV_JAL", "R_RISCV_PCREL_HI20", "R_RISCV_PCREL_LO12_I", "R_RISCV_RELAX"):
        width = 4
    else:
        width = 16
    return site + width > address and site < address + size


def relocate_riscv_branches(binary, address, body, relocations, rebase=lambda address: address):
    # RISC-V archives can retain relocations for branches whose targets and
    # displacements stay inside the callable image.
    out = bytearray(body)
    made = []
    # Each pair gives the source and instruction positions of one immediate bit.
    layouts = {
        "R_RISCV_BRANCH": (4, 13, [(12, 31), (11, 7)] +
                           [(bit, bit + 20) for bit in range(5, 11)] +
                           [(bit, bit + 7) for bit in range(1, 5)]),
        "R_RISCV_JAL": (4, 21, [(20, 31), (11, 20)] +
                        [(bit, bit) for bit in range(12, 20)] +
                        [(bit, bit + 20) for bit in range(1, 11)]),
        "R_RISCV_RVC_BRANCH": (2, 9, [(8, 12), (7, 6), (6, 5), (5, 2), (4, 11), (3, 10), (2, 4), (1, 3)]),
        "R_RISCV_RVC_JUMP": (2, 12, [(11, 12), (10, 8), (9, 10), (8, 9), (7, 6), (6, 7),
                                     (5, 2), (4, 11), (3, 5), (2, 4), (1, 3)]),
    }
    for site, kind, symbol in relocations:
        if kind not in layouts:
            raise ValueError(f"{binary}: unmodeled {kind} at {site:#x}")
        width, bits, positions = layouts[kind]
        offset = site - address
        if offset < 0 or offset + width > len(body):
            raise ValueError(f"{binary}: relocation crosses the reviewed image boundary")
        destination = rebase(symbol_address(binary, symbol))
        disp = destination - site
        if not address <= destination < address + len(body) or disp % 2 or not -(1 << (bits - 1)) <= disp < 1 << (bits - 1):
            raise ValueError(f"{binary}: invalid local branch target {symbol}")
        word = int.from_bytes(out[offset:offset + width], "little")
        for src, dst in positions:
            word = (word & ~(1 << dst)) | ((disp >> src & 1) << dst)
        out[offset:offset + width] = word.to_bytes(width, "little")
        made.append({"site": hex(site), "type": kind, "destination": hex(destination)})
    return out, made


def verify_calls(binary, address, body, isa, calls):
    for offset, symbol in calls.items():
        if isa == "arm64" and offset % 4 == 0 and 0 <= offset <= len(body) - 4:
            word = int.from_bytes(body[offset:offset + 4], "little")
            if word >> 26 != 0b100101:
                raise ValueError(f"{binary}: expected a direct BL at {offset:#x}")
            displacement = ((word & 0x3ffffff) ^ (1 << 25)) - (1 << 25)
            destination = address + offset + 4 * displacement
        elif isa == "x86_64" and 0 <= offset <= len(body) - 5 and body[offset] == 0xe8:
            displacement = int.from_bytes(body[offset + 1:offset + 5], "little", signed=True)
            destination = address + offset + 5 + displacement
        elif isa == "riscv64" and offset % 2 == 0 and 0 <= offset <= len(body) - 4:
            word = int.from_bytes(body[offset:offset + 4], "little")
            if word & 0xfff != 0x0ef:
                raise ValueError(f"{binary}: expected a direct JAL to the link register at {offset:#x}")
            imm = ((word >> 31) << 20 | (word >> 12 & 0xff) << 12 |
                   (word >> 20 & 1) << 11 | (word >> 21 & 0x3ff) << 1)
            destination = address + offset + ((imm ^ (1 << 20)) - (1 << 20))
        else:
            raise ValueError(f"{binary}: unmodeled direct call at {offset:#x}")
        if destination != symbol_address(binary, symbol):
            raise ValueError(f"{binary}: direct call at {offset:#x} differs from its reviewed callee")


def relocate_arm64_calls(binary, address, body, relocations, calls):
    out = bytearray(body)
    made = []
    for site, kind, symbol in relocations:
        offset = site - address
        if kind != "IMAGE_REL_ARM64_BRANCH26" or calls.get(offset) != symbol:
            raise ValueError(f"{binary}: unreviewed {kind} at {site:#x}")
        if out[offset:offset + 4] != bytes.fromhex("00000094"):
            raise ValueError(f"{binary}: expected a BL with a zero addend at {site:#x}")
        destination = symbol_address(binary, symbol)
        disp = destination - site
        if disp % 4 or not -(1 << 27) <= disp < (1 << 27):
            raise ValueError(f"{binary}: ARM64 branch to {symbol} would require a veneer")
        word = 0x94000000 | ((disp // 4) & 0x3ffffff)
        out[offset:offset + 4] = word.to_bytes(4, "little")
        made.append({"site": hex(site), "type": kind, "destination": hex(destination)})
    return out, made


def relocate_x86_calls(binary, address, body, relocations, calls, os_name):
    kind_for_os = {"windows": "IMAGE_REL_AMD64_REL32", "macos": "X86_64_RELOC_BRANCH"}
    out, applied = bytearray(body), []
    pending = dict(calls)
    for site, kind, symbol in relocations:
        offset = site - address - 1
        if (kind != kind_for_os.get(os_name) or pending.pop(offset, None) != symbol
                or not 0 <= offset <= len(body) - 5 or body[offset:offset + 5] != b"\xe8\0\0\0\0"):
            raise ValueError(f"{binary}: unreviewed x86-64 call relocation at {site:#x}")
        destination = symbol_address(binary, symbol)
        out[offset + 1:offset + 5] = (destination - site - 4).to_bytes(4, "little", signed=True)
        applied.append({"site": hex(site), "type": kind, "destination": hex(destination)})
    return out, applied


def relax_riscv_calls(binary, address, body, relocations, calls, expected):
    pairs = sorted(record for record in relocations if record[1] == "R_RISCV_CALL_PLT")
    remaining, checked, applied = list(relocations), [], []
    pending = dict(calls)
    for before, (site, kind, symbol) in enumerate(pairs):
        offset = site - address
        linked_offset = offset - 4 * before
        relax = (site, "R_RISCV_RELAX", "*ABS*")
        if (not 0 <= offset <= len(body) - 8 or (checked and site < checked[-1][0] + 8)
                or pending.pop(linked_offset, None) != symbol or relax not in remaining
                or body[offset:offset + 8] != bytes.fromhex("97000000e7800000")):
            raise ValueError(f"{binary}: unexpected AUIPC/JALR pair at {site:#x}")
        remaining.remove((site, kind, symbol))
        remaining.remove(relax)
        checked.append((site, linked_offset))
        applied.append({"site": hex(site), "type": kind, "destination": hex(symbol_address(binary, symbol)),
                        "linkedOffset": linked_offset})

    def rebase(location):
        if any(site < location < site + 8 for site, _ in checked):
            raise ValueError(f"{binary}: address at {location:#x} falls inside a relaxed call")
        return location - 4 * sum(site + 8 <= location for site, _ in checked)

    # Bind the raw archive's call relocation to the same symbol verified in
    # the runner. Link-time alignment can change the external displacement.
    out = bytearray(body)
    for site, linked_offset in reversed(checked):
        out[site - address:site - address + 8] = expected[linked_offset:linked_offset + 4]
    rest = []
    for site, kind, symbol in remaining:
        linked_site = rebase(site)
        linked_offset = linked_site - address
        if linked_offset not in pending:
            rest.append((linked_site, kind, symbol))
            continue
        offset = site - address
        # An explicit JAL has no size relaxation. Bind its symbol and check
        # the zero-addend instruction before using the runner's displacement.
        if (kind != "R_RISCV_JAL" or pending.pop(linked_offset) != symbol
                or not 0 <= offset <= len(body) - 4
                or body[offset:offset + 4] != bytes.fromhex("ef000000")):
            raise ValueError(f"{binary}: unexpected RISC-V JAL relocation at {site:#x}")
        out[linked_offset:linked_offset + 4] = expected[linked_offset:linked_offset + 4]
        applied.append({"site": hex(site), "type": kind, "destination": hex(symbol_address(binary, symbol)),
                        "linkedOffset": linked_offset})
    if pending:
        raise ValueError(f"{binary}: missing RISC-V call relocations at {sorted(pending)}")
    out, branches = relocate_riscv_branches(binary, address, out, rest, rebase)
    return out, applied + branches


def check_load_fixups(binary, address, size, executable_extent, os_name):
    private = objdump(binary, "-p") if os_name != "macos" else ""
    if os_name == "linux":
        reloc = subprocess.check_output(["llvm-readobj", "--relocations", "--expand-relocs", str(binary)], text=True)
        offsets = re.findall(r"Offset: 0x([0-9A-Fa-f]+)", reloc)
        bases = [int(offset, 16) for offset in offsets]
        loads = re.findall(r"^\s*LOAD off\s+0x[0-9a-f]+ vaddr 0x([0-9a-f]+).*\n"
                           r"\s*filesz 0x([0-9a-f]+) memsz 0x[0-9a-f]+ flags r-x$", private, re.M)
        if sum(int(base, 16) <= address and address + executable_extent <= int(base, 16) + int(length, 16)
               for base, length in loads) != 1:
            raise ValueError(f"{binary}: image is outside the executable LOAD mapping")
    elif os_name == "windows":
        (preferred,) = re.findall(r"^ImageBase\s+([0-9a-f]+)$", private, re.M)
        base = int(preferred, 16)
        reloc = subprocess.check_output(["llvm-readobj", "--coff-basereloc", str(binary)], text=True)
        bases = [base + int(offset, 16) for offset in re.findall(r"Address: 0x([0-9A-Fa-f]+)", reloc)]
    else:
        headers = objdump(binary, "--macho", "--private-headers")
        (start, length), = re.findall(r"segname __TEXT\s+vmaddr (0x[0-9a-f]+).*?filesize (\d+)"
                                      r"\s+maxprot r-x\s+initprot r-x", headers, re.S)
        if not int(start, 16) <= address < address + executable_extent <= int(start, 16) + int(length):
            raise ValueError(f"{binary}: image is outside the executable __TEXT mapping")
        if "LC_DYLD_CHAINED_FIXUPS" in headers:
            raise ValueError(f"{binary}: chained fixups require separate validation")
        fixups = objdump(binary, "--macho", "--rebase", "--bind", "--weak-bind", "--lazy-bind")
        bases = [int(value, 16) for value in re.findall(r"^__\S+\s+__\S+\s+(0x[0-9a-fA-F]+)", fixups, re.M)]
    if any(address - 15 <= base < address + size for base in bases):
        raise ValueError(f"{binary}: relocation or load fixup can touch the reviewed image")


def relocate_x86_data(binary, address, body, relocations, regions):
    fields = {address + region["ripLea"] + 3: region["archiveSigned"] for region in regions
              if "archiveSigned" in region}
    if len(relocations) != len(fields):
        raise ValueError(f"{binary}: unexpected Mach-O data relocation count")
    relocated, applied = bytearray(body), []
    for site, kind, target in relocations:
        offset = site - address
        if kind != "X86_64_RELOC_SIGNED" or fields.pop(site, None) != target or not 0 <= offset <= len(body) - 4:
            raise ValueError(f"{binary}: unexpected Mach-O data relocation at {site:#x}")
        addend = int.from_bytes(body[offset:offset + 4], "little", signed=True)
        resolved = symbol_address(binary, target) + addend - (site + 4)
        relocated[offset:offset + 4] = resolved.to_bytes(4, "little", signed=True)
        applied.append({"address": hex(site), "kind": kind, "target": target, "addend": addend})
    return relocated, applied


def riscv_data_words(binary, body, site, register):
    if not 0 <= site <= len(body) - 8:
        raise ValueError(f"{binary}: the AUIPC/ADDI pair crosses the reviewed image boundary")
    high = int.from_bytes(body[site:site + 4], "little")
    low = int.from_bytes(body[site + 4:site + 8], "little")
    if high & 0xfff != register << 7 | 0x17 or low & 0xfffff != register << 15 | register << 7 | 0x13:
        raise ValueError(f"{binary}: expected AUIPC/ADDI to the reviewed data register")
    return high, low


def riscv_data_displacement(high, low):
    high = (high ^ (1 << 31)) - (1 << 31)
    low = ((low >> 20) ^ (1 << 11)) - (1 << 11)
    return (high & ~0xfff) + low


def relocate_riscv_data(binary, address, body, relocations, regions):
    out, applied, destinations = bytearray(body), [], {}
    remaining = list(relocations)
    for region in regions:
        site = region["auipc"]
        high, low = riscv_data_words(binary, out, site, region["register"])
        slot = address + site
        target, anchor = region["archiveHigh"], region["archiveAnchor"]
        pair = ((slot, "R_RISCV_PCREL_HI20", target), (slot, "R_RISCV_RELAX", "*ABS*"),
                (slot + 4, "R_RISCV_PCREL_LO12_I", anchor), (slot + 4, "R_RISCV_RELAX", "*ABS*"))
        for record in pair:
            if record not in remaining:
                raise ValueError(f"{binary}: missing reviewed RISC-V data relocation {record}")
            remaining.remove(record)
        if symbol_address(binary, anchor) != slot or high >> 12 or low >> 20:
            raise ValueError(f"{binary}: the data pair must have the reviewed anchor and zero addends")
        destination = symbol_address(binary, target)
        # The linker can remove alignment bytes between the function and its
        # table. Verify the archive target separately and compare instruction
        # selectors with the linked image using its reviewed displacement.
        displacement = region["offset"] - site
        upper = (displacement + 0x800) >> 12
        if not -(1 << 19) <= upper < 1 << 19:
            raise ValueError(f"{binary}: the linked table displacement exceeds the AUIPC/ADDI range")
        high |= (upper & 0xfffff) << 12
        low |= (displacement & 0xfff) << 20
        out[site:site + 8] = high.to_bytes(4, "little") + low.to_bytes(4, "little")
        destinations[site] = destination
        applied.append({"site": hex(slot), "type": "R_RISCV_PCREL_HI20/R_RISCV_PCREL_LO12_I",
                        "destination": hex(destination), "linkedDisplacement": displacement})
    out, branches = relocate_riscv_branches(binary, address, out, remaining)
    return out, applied + branches, destinations


def verify_data(binary, address, body, text, text_address, relocations, regions, isa, os_name, archive,
                archive_data):
    records = []
    for region in regions:
        data = instructions["image_words"](region["image"], region["words"], 4)
        site = region[{"arm64": "adr", "x86_64": "ripLea", "riscv64": "auipc"}[isa]]
        base = archive_data.get(site, address + region["offset"])
        start = base - text_address
        if not 0 <= start <= len(text) - len(data):
            raise ValueError(f"{binary}: read-only data falls outside the reviewed section")
        if isa == "arm64" and 0 <= site <= len(body) - 4:
            word = int.from_bytes(body[site:site + 4], "little")
            imm = ((word >> 5) & 0x7ffff) << 2 | ((word >> 29) & 3)
            offset = (imm ^ (1 << 20)) - (1 << 20)
            matches = (word & 0x9f000000 == 0x10000000 and word & 31 == region["register"]
                       and address + site + offset == base)
        elif isa == "x86_64" and 0 <= site <= len(body) - 7:
            rex, opcode, modrm = body[site:site + 3]
            register = ((rex & 4) << 1) | ((modrm >> 3) & 7)
            offset = int.from_bytes(body[site + 3:site + 7], "little", signed=True)
            matches = (rex & 0xfb == 0x48 and opcode == 0x8d and modrm & 0xc7 == 5
                       and register == region["register"] and address + site + 7 + offset == base)
        elif isa == "riscv64":
            high, low = riscv_data_words(binary, body, site, region["register"])
            matches = site + riscv_data_displacement(high, low) == region["offset"]
        else:
            matches = False
        if not matches:
            raise ValueError(f"{binary}: the reviewed instruction does not reach the read-only data")
        if text[start:start + len(data)] != data:
            raise ValueError(f"{binary}: read-only data bytes differ from the reviewed Lean image")
        if archive:
            if any(relocation_touches(pc, kind, symbol, base, len(data)) for pc, kind, symbol in relocations):
                raise ValueError(f"{binary}: relocation touches the reviewed read-only data")
        else:
            check_load_fixups(binary, base, len(data), len(data), os_name)
        records.append({"image": region["image"], "address": hex(base), "length": len(data),
                        "reference": hex(address + site), "sha256": hashlib.sha256(data).hexdigest()})
    return records


def verify(binary, symbol, expected, isa, os_name, archive, calls, executable_extent=None, linked_alignment=None,
           data_regions=()):
    format_name = ARCH[isa][SYSTEMS.index(os_name)]
    section = "__text" if os_name == "macos" else ".text"
    section_headers = objdump(binary, "-h")
    if section_headers.count(f"file format {format_name}\n") != 1:
        raise ValueError(f"{binary}: expected a single {format_name} image")
    address = symbol_address(binary, symbol)
    if linked_alignment is not None and (
            archive or type(linked_alignment) is not int or linked_alignment <= 0 or address % linked_alignment):
        raise ValueError(f"{binary}: incompatible linked alignment for {symbol}")
    (length, vma), = re.findall(rf"^\s*\d+ {section}\s+([0-9a-f]+) ([0-9a-f]+) TEXT$", section_headers, re.M)
    start, data = section_bytes(binary, section)
    offset = address - start
    relocations = []
    if archive:
        relocations = [(site + start, kind, target) for site, kind, target in archive_relocations(binary, section)]
    archive_calls = archive and isa == "riscv64" and calls
    size = len(expected)
    if archive_calls:
        # Each AUIPC/JALR pair expands the archive range by four bytes,
        # which can bring later call relocations into that range.
        for site, kind, _ in sorted(relocations):
            if kind == "R_RISCV_CALL_PLT" and address <= site < address + size:
                size += 4
        if size > len(expected) + 4 * len(calls):
            raise ValueError(f"{binary}: unexpected RISC-V call relocation count")
    extent = size if executable_extent is None else executable_extent
    if type(extent) is not int or extent < size:
        raise ValueError(f"{binary}: executable extent is shorter than the reviewed image")
    if start != int(vma, 16) or not 0 <= offset <= len(data) - extent or offset + extent > int(length, 16):
        raise ValueError(f"{binary}: {symbol} is outside the executable section")
    body = data[offset:offset + size]
    applied = []
    archive_data = {}
    if archive:
        in_body = [relocation for relocation in relocations if relocation_touches(*relocation, address, size)]
        if archive_calls:
            if data_regions:
                raise ValueError(f"{binary}: combined RISC-V call and data relocations need a reviewed mapping")
            body, applied = relax_riscv_calls(binary, address, body, in_body, calls, expected)
        elif isa == "riscv64" and data_regions:
            body, applied, archive_data = relocate_riscv_data(binary, address, body, in_body, data_regions)
        elif isa == "riscv64":
            body, applied = relocate_riscv_branches(binary, address, body, in_body)
        elif isa == "arm64" and calls:
            body, applied = relocate_arm64_calls(binary, address, body, in_body, calls)
        elif isa == "x86_64" and calls:
            body, applied = relocate_x86_calls(binary, address, body, in_body, calls, os_name)
        elif isa == "x86_64" and os_name == "macos" and data_regions:
            body, applied = relocate_x86_data(binary, address, body, in_body, data_regions)
        elif in_body:
            raise ValueError(f"{binary}: unmodeled archive relocation in {symbol}")
    else:
        check_load_fixups(binary, address, size, extent, os_name)
    if body != expected:
        raise ValueError(f"{binary}: bytes at {symbol} differ from the reviewed Lean image")
    if not archive_calls:
        verify_calls(binary, address, body, isa, calls)
    record = {"sha256": hashlib.sha256(binary.read_bytes()).hexdigest(), "symbol": symbol,
              "linkedAddress": hex(address), "textAddress": hex(start), "textOffset": hex(offset),
              "length": size, "localRelocations": applied}
    if data_regions:
        record["readOnlyData"] = verify_data(binary, address, body, data, start, relocations, data_regions, isa,
                                             os_name, archive, archive_data)
    if not archive:
        record["executableExtent"] = extent
        record["fetchPadding"] = data[offset + size:offset + extent].hex()
        if linked_alignment is not None:
            record["linkedAlignment"] = linked_alignment
    return record


def images(build, claim, scope):
    isa = claim["isa"]
    expected = instructions["image_words"](claim["image"], *FORMATS[isa])
    calls = build / f"linux-{isa}" / "calls.txt"
    recorded = claim.get("calls", [])
    actual = {callee for caller, callee in (row.split() for row in calls.read_text().splitlines())
              if caller == claim["function"]}
    if actual != {call["callee"] for call in recorded}:
        raise ValueError(f"{claim['function']}: registered callees differ from the build")
    checked = {}
    for os_name, profile in claim["profiles"].items():
        directory = build / f"{os_name}-{isa}"
        archive = directory / "libasm-snappy.a"
        runner = directory / ("runner.exe" if os_name == "windows" else "runner")
        symbol = profile["symbol"]
        targets = {call["offset"]: scope[call["callee"], isa]["profiles"][os_name]["symbol"]
                   for call in recorded}
        checked[f"{os_name}-{isa}"] = {
            "profile": profile["abi"],
            "loadMapping": "pc = linkedAddress + loader slide; instruction offsets unchanged",
            "runner": verify(runner, symbol, expected, isa, os_name, False, targets,
                             profile.get("executableExtent"), profile.get("linkedAlignment"), claim.get("readOnlyData", ())),
            "archive": verify(archive, symbol, expected, isa, os_name, True, targets,
                              data_regions=claim.get("readOnlyData", ())),
        }
    return checked


if __name__ == "__main__":
    build = Path(sys.argv[1])
    claims = json.loads(Path(sys.argv[2]).read_text())["claims"]
    scope = {(claim["function"], claim["isa"]): claim for claim in claims}
    checked = [images(build, claim, scope) for claim in claims]
    print(json.dumps(checked))
