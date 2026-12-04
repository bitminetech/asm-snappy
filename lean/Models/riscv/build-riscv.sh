#!/bin/sh
# Build the pinned Sail RV64 kernel definitions under the Snappy Lean toolchain.
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 OUTPUT_DIR" >&2
    exit 2
fi
sources=$(cd "$(dirname "$0")" && pwd)
compat="$sources/RiscvCompatibility.lean"
case "$(lean --version)" in
    "Lean (version 4.36.0,"*) ;;
    *) echo "Snappy's RV64 model requires Lean 4.36.0" >&2; exit 1 ;;
esac

mkdir -p "$1"
out=$(cd "$1" && pwd)
cd "$out"

checkout() {
    dir=$1
    remote=$2
    revision=$3
    if [ ! -d "$dir/.git" ]; then
        git init -q "$dir"
    fi
    if ! git -C "$dir" cat-file -e "$revision^{commit}" 2>/dev/null; then
        git -C "$dir" fetch -q --depth=1 "$remote" "$revision"
    fi
    git -C "$dir" checkout -q --detach "$revision"
    test "$(git -C "$dir" rev-parse HEAD)" = "$revision"
    git -C "$dir" diff --quiet HEAD --
}

checkout sail-riscv-lean https://github.com/opencompl/sail-riscv-lean 51c635c460125ac87955d061fcd902ce03b8011f
checkout lean-sail https://github.com/rems-project/lean-sail 079463134b9c50450b8393e1566a09fc492a34d9

lean -DwarningAsError=true -R "$(dirname "$compat")" -c RiscvCompatibility.c "$compat"
digest=$(python3 -c 'import hashlib, pathlib, sys; print(hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest())' "$compat")
plugin="$out/RiscvCompatibility-$digest.so"
leanc -DLEAN_EXPORTING -shared -o "$plugin" RiscvCompatibility.c
mkdir -p platform/LeanRV64D
profile="$sources/platform/LeanRV64D/RiscvExtras.lean"
# Match the scalar platform profile pinned in asm-crypto@1e94a58415b9c69c17ea0395cb23c97ef98a54a2.
printf '%s  %s\n' fe2cd0410d6af4770e4bdd8b1820c9735eeb52b00f53052d5dfc67fc72f0ac93 "$profile" | sha256sum -c -
cp "$profile" platform/LeanRV64D/
printf '%s\n' leanprover/lean4:v4.36.0 > lean-toolchain
python3 - "$plugin" <<'PY'
import json
import re
from pathlib import Path
import sys

hook = json.dumps("--plugin=" + sys.argv[1] + "=initialize_RiscvCompatibility")
rvfi = Path("sail-riscv-lean/LeanRV64D/RvfiDii.lean").read_text()
imports = "\n".join(re.findall(r"^import [A-Za-z0-9_.]+$", rvfi, flags=re.M))
packet, = re.findall(r"^def _get_RVFI_DII_Instruction_Packet_rvfi_insn \([^\n]+\) : [^\n]+ :=\n  [^\n]+", rvfi,
                     flags=re.M)
# FetchRvfi references this packet accessor. Copy its exact declaration
# from the pinned tree without elaborating the rest of the debug interface.
Path("platform/LeanRV64D/RvfiDii.lean").write_text(
    f"{imports}\nnoncomputable section\nnamespace LeanRV64D.Functions\n\n"
    f"{packet}\n\nend LeanRV64D.Functions\n")
Path("lakefile.toml").write_text(f"""
name = "snappy-sail"
fixedToolchain = true
moreLeanArgs = ["--tstack=400000", {hook}]

[[lean_lib]]
name = "LeanRV64D"
srcDir = "sail-riscv-lean"

[[lean_lib]]
name = "SnappySailPlatform"
srcDir = "platform"
roots = ["LeanRV64D.RiscvExtras", "LeanRV64D.RvfiDii"]

[[require]]
name = "Sail"
path = "lean-sail"
""")
PY
lake build +LeanRV64D.InstsEnd:olean +LeanRV64D.DecodeExt:olean +LeanRV64D.Fetch:olean
