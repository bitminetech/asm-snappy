"""Check registered equal theorems against the externally pinned Lean environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


WORKFLOW = ".github/workflows/ci.yml"
REGISTRY = "lean/equal-claims.json"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
SYSTEMS = {"x86_64": {"linux", "windows", "macos"}, "arm64": {"linux", "windows", "macos"},
           "riscv64": {"linux"}}
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def read_scope(trusted):
    claims = json.loads((trusted / REGISTRY).read_text())["claims"]
    seen = set()
    for claim in claims:
        key = claim["function"], claim["isa"]
        if not re.fullmatch(r"snappy_[a-z0-9_]+", key[0]) or key in seen or claim["proof"] != "equal":
            raise ValueError(f"invalid or duplicate equal claim {key}")
        seen.add(key)
        if set(claim["profiles"]) != SYSTEMS[key[1]]:
            raise ValueError(f"{key}: each supported OS must have one profile")
        for field in ("image", "expectedModule", "expected", "proofModule", "theorem"):
            if not IDENT.fullmatch(claim[field]):
                raise ValueError(f"{key}: invalid Lean identifier {claim[field]!r}")
        if claim["proofModule"] == claim["expectedModule"]:
            raise ValueError(f"{key}: candidate and expected claims need separate modules")
        for field in ("expectedModule", "proofModule"):
            if not claim[field].startswith("SnappyProofs."):
                raise ValueError(f"{key}: proof module outside SnappyProofs")
    return claims


def stable_requirements(contents):
    # The documented statuses are generated from CI receipts; keep all other
    # bytes, including the table dimensions and everything in the contract.
    tick = "✅".encode()
    return re.sub(rb"^(\| (?:ARM64|x86-64|RISC-V) \|)(?: (?:"
                  + tick + rb")? \|){4}$", rb"\1  |  |  |  |", contents, flags=re.M)


def check_context(args, claims):
    for path, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        if not re.fullmatch(r"[0-9a-f]{40}", revision) or git(path, "rev-parse", "HEAD").decode().strip() != revision:
            raise ValueError(f"{path}: checkout must be the full recorded Git revision")
    if args.candidate == args.trusted or args.trusted.is_relative_to(args.candidate):
        raise ValueError("the checker requires a separate expected checkout")
    if Path(__file__).resolve() != args.trusted / "tests/runner/check_equal.py":
        raise ValueError("use the checker from the externally pinned checkout")
    fixed = [WORKFLOW, REGISTRY, "lean/Reference", "lean/Imports", "lean/Models",
             "lakefile.toml", "lake-manifest.json", "lean-toolchain", "platform",
             "tests/runner/macos.sh", "tests/runner/runner.c"]
    fixed.extend("lean/Proofs/" + claim["expectedModule"].replace(".", "/") + ".lean" for claim in claims)
    subprocess.run(["git", "-C", str(args.candidate), "diff", "--quiet", args.revision, args.commit, "--", *fixed],
                   check=True)
    for name in ("block.md", "framing.md"):
        path = "docs/reference/" + name
        trusted = git(args.trusted, "show", f"{args.revision}:{path}")
        candidate = git(args.candidate, "show", f"{args.commit}:{path}")
        if stable_requirements(candidate) != stable_requirements(trusted):
            raise ValueError(f"{path}: requirements differ from the reviewed revision")
    if (args.trusted / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError(f"expected the {TOOLCHAIN} toolchain")


def docker(image, directory, mounts):
    command = ["docker", "run", "--rm", "--network", "none", "--read-only", "--tmpfs", "/tmp",
               "--workdir", str(directory)]
    for path, mode in mounts:
        command.extend(("-v", f"{path}:{path}:{mode}"))
    return command + [image]


def check_theorems(args, claims, image):
    if not claims:
        return
    trusted = args.trusted
    targets = sorted({f"+{claim['expectedModule']}:olean" for claim in claims})
    subprocess.run(["lake", "build", *targets], cwd=trusted, check=True)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=trusted, text=True).strip()
    lean = Path(shutil.which("lean")).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if not version.startswith("Lean (version 4.36.0,"):
        raise ValueError(f"unexpected Lean toolchain: {version}")
    for claim in claims:
        with tempfile.TemporaryDirectory(prefix="snappy-proof-") as scratch:
            work = Path(scratch)
            candidate = work / "candidate"
            audit = work / "audit"
            module = claim["proofModule"]
            relative = Path(*module.split("."))
            source = (candidate / relative).with_suffix(".lean")
            source.parent.mkdir(parents=True)
            source.write_bytes(git(args.candidate, "show", f"{args.commit}:lean/Proofs/{relative}.lean"))
            local_mounts = ((trusted, "ro"), (lean.parent.parent, "ro"))
            compile_cmd = docker(image, candidate, ((candidate, "rw"), *local_mounts))
            output = source.with_suffix(".olean")
            subprocess.run(compile_cmd + ["env", f"LEAN_PATH={lean_path}", str(lean),
                                          "-DwarningAsError=true", "--tstack=120000",
                                          "-R", str(candidate), "-o", str(output), str(source)], check=True)
            # Lean resolves a root namespace from one search-path provider.
            # Populate that provider solely with the independent dependency
            # build and the candidate proof module's outputs.
            shutil.copytree(trusted / ".lake/build/lib/lean/SnappyProofs", audit / "SnappyProofs")
            replay = (audit / relative).with_suffix(".olean")
            replay.parent.mkdir(parents=True, exist_ok=True)
            if replay.exists():
                raise ValueError(f"the expected dependency build contains the candidate module: {module}")
            for extension in ("", ".server", ".private"):
                artifact = output.with_name(output.name + extension)
                if extension and not artifact.exists():
                    continue
                if artifact.resolve() != artifact or not artifact.is_file():
                    raise ValueError(f"missing or redirected proof output: {artifact}")
                shutil.copyfile(artifact, replay.with_name(replay.name + extension))
            command = docker(image, audit, ((audit, "ro"), *local_mounts))
            command += ["env", f"LEAN_PATH={audit}:{lean_path}",
                        f"PATH={lean.parent}:/usr/bin:/bin"]
            checker = trusted / "tests/runner/lean/CheckEqual.lean"
            subprocess.run(command + [str(lean), "-DwarningAsError=true", "--run", str(checker),
                                      module, claim["expectedModule"], claim["theorem"], claim["expected"]], check=True)
            subprocess.run(command + [str(lean.with_name("leanchecker")), "--fresh", module], check=True)


def issue(args):
    claims = read_scope(args.trusted)
    check_context(args, claims)
    if not claims:
        raise ValueError("the externally selected commit registers no equal claims")
    platform = args.trusted / "platform/linux"
    image = subprocess.check_output(["docker", "build", "--quiet", str(platform)], text=True).strip().splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise ValueError(f"invalid comparison image identifier {image!r}")
    check_theorems(args, claims, image)
    command = docker(image, args.trusted, ((args.trusted, "ro"), (args.build, "ro")))
    artifacts = json.loads(subprocess.check_output(
        command + ["python3", "-I", "tests/runner/check_equal_image.py", str(args.build), REGISTRY], text=True
    ))
    checked = [{**claim, "artifacts": images} for claim, images in zip(claims, artifacts, strict=True)]
    receipt = {
        "candidate": args.commit, "expectedCommit": args.revision, "ciRun": os.environ["GITHUB_RUN_ID"],
        "ciAttempt": os.environ["GITHUB_RUN_ATTEMPT"], "toolchain": TOOLCHAIN, "permittedAxioms": AXIOMS,
        "workflowSHA256": hashlib.sha256((args.trusted / WORKFLOW).read_bytes()).hexdigest(),
        "imageComparisonToolchain": image, "checked": checked,
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Checked {len(checked)} equal claims at {args.commit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("candidate", "trusted", "build", "output"):
        parser.add_argument(f"--{argument}", type=lambda value: Path(value).resolve(), required=True)
    for argument in ("revision", "commit"):
        parser.add_argument(f"--{argument}", required=True)
    issue(parser.parse_args())
