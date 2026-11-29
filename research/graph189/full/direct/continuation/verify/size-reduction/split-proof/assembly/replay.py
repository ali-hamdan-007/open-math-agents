"""Reproduce the modular composition of the complete Graph 189 reduction tree."""

import argparse
import gzip
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "fbcf1e2c48527cbf8d36994216152bc082a723e5"
SMALL_PARENT = "193e51e2bbc028b61004e8ea42d94cb98813b9ee"
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
VERIFY = Path("research/graph189/full/direct/continuation/verify")
REGISTERED = Path("FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean")
PARENT_NAME = "WrittenOnTheWallII.GraphConjecture189.conjecture189"
IMPORT = re.compile(r"^(?:public\s+)?import\s+(?:all\s+)?(\w+(?:\.\w+)*)", re.M)
GUARD = "Graph189ExactTreeGuard"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def git_file(repo, commit, path):
    return git(repo, "cat-file", "blob", f"{commit}:{path}")


def stage_focused(repo, formal_conjectures, output):
    parent = VERIFY.parent / "parent"
    with tempfile.TemporaryDirectory() as scratch:
        files = ["make-focused.py", "Graph189ParentAssembly.lean"]
        generator, assembly = [Path(scratch) / name for name in files]
        for path in (generator, assembly):
            path.write_bytes(git_file(repo, BASE, parent / path.name))
        subprocess.run(
            [sys.executable, generator, assembly, formal_conjectures / REGISTERED,
             output / "Graph189ParentFocused.lean", "--modular-cut"],
            check=True,
        )


def stage_five(repo, output):
    for suffix in ("Original", "FourExterior", "LeafNeighbors", "TwoDeletion", "TwoOrdinary"):
        name = f"Graph189Five{suffix}.lean"
        (output / name).write_bytes(git_file(repo, BASE, VERIFY / name))
    (output / "Graph189FiveTriangleExchange.lean").unlink(missing_ok=True)
    patch = git_file(repo, BASE, VERIFY / "size-reduction/parent-assembly/degree-five.patch")
    subprocess.run(["patch", "-s", "-p1"], cwd=output, input=patch, check=True)

    original = output / "Graph189FiveOriginal.lean"
    compact = original.read_text().replace("Graph189FiveOriginal", "Graph189FiveOriginalCompact")
    (output / "Graph189FiveOriginalCompact.lean").write_text(compact)
    original.unlink()


def stage_six(repo, output):
    """Restore the shared six-degree Cadre lemmas from the previously checked single file."""
    source = git_file(repo, SMALL_PARENT, f"proofs/{PARENT_NAME}.lean").decode()
    part = re.search(
        r"^-- Source module Graph189UpstreamShortOrder\nsection\n(.*?)^end\n(?=-- Source module)",
        source, re.M | re.S,
    )
    lines = part[1].splitlines(keepends=True)
    prefix = "".join(lines[:4])
    bounds = [0]
    for pos, line in enumerate(lines):
        if re.match(r"^(?:lemma|theorem|def|abbrev) ", line):
            size = sum(len(item.encode()) for item in lines[bounds[-1]:pos])
            if size >= 21000:
                option = lines[pos - 1].startswith("set_option ")
                bounds.append(pos - int(option))
    bounds.append(len(lines))

    previous = "Graph189ParentFocused"
    for i, (start, end) in enumerate(zip(bounds, bounds[1:]), 1):
        name = f"Graph189UpstreamShortOrderSlice{i}"
        text = f"import {previous}\n" + (prefix if start else "") + "".join(lines[start:end])
        if end < len(lines):
            text += "end Aux\nend OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R2\n"
        (output / (name + ".lean")).write_text(text)
        previous = name
    (output / "Graph189UpstreamShortOrder.lean").write_text(f"import {previous}\n")


def stage_sources(repo, formal_conjectures, output):
    stage_focused(repo, formal_conjectures, output)
    stage_five(repo, output)
    stage_six(repo, output)
    entries = json.loads(gzip.decompress((HERE / "inputs.json.gz").read_bytes()))
    archive = io.BytesIO(gzip.decompress((HERE / "split-modules.tar.gz").read_bytes()))
    with tarfile.open(fileobj=archive) as contents:
        for name, (origin, expected) in entries.items():
            file = output / (name + ".lean")
            if origin == "@overlay":
                file.write_bytes(contents.extractfile(file.name).read())
            elif origin == "@here":
                shutil.copyfile(HERE / file.name, file)
            elif not origin.startswith("@"):
                file.write_bytes(git_file(repo, BASE, origin))
            if sha256(file.read_bytes()).hexdigest() != expected:
                raise ValueError(f"Source checksum mismatch for {name}")
    print(f"Verified all {len(entries)} modular source files.", flush=True)
    return entries


def check_guard(output, entries):
    shutil.copyfile(HERE / (GUARD + ".lean"), output / (GUARD + ".lean"))
    search_paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *search_paths])))
    toolchain = subprocess.check_output(["lean", "--version"], env=env)
    fingerprints = {}

    def build(name):
        if name in fingerprints:
            return fingerprints[name]
        source = output / (name + ".lean")
        data = source.read_bytes()
        digest = sha256(toolchain + PIN.encode() + data)
        for dependency in IMPORT.findall(data.decode()):
            if dependency in entries:
                digest.update(build(dependency).encode())
        signature = digest.hexdigest()
        log = output / (name + ".log")
        compiled = output / (name + ".olean")
        stamp = output / (name + ".source-hash")
        reusable = (compiled.is_file() and log.is_file() and stamp.is_file()
                    and stamp.read_text() == signature)
        if not reusable:
            print(f"Checking {name}", flush=True)
            with log.open("w") as log_file:
                result = subprocess.run(
                    ["lean", "-j1", "-o", compiled.name, source.name], cwd=output, env=env,
                    stdout=log_file, stderr=subprocess.STDOUT,
                )
            if result.returncode:
                raise RuntimeError(f"{name}: Lean exited {result.returncode}\n{log.read_text()[-4000:]}")
            stamp.write_text(signature)
        fingerprints[name] = signature
        return signature

    build(GUARD)
    report = (output / (GUARD + ".log")).read_text()
    expected = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in re.sub(r"\s+", " ", report):
        raise RuntimeError(f"Unexpected axiom report: {report}")
    print(expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("output", type=Path, help="a dedicated directory for the modular build")
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    formal_conjectures = args.formal_conjectures.resolve()
    if git(formal_conjectures, "rev-parse", "HEAD").decode().strip() != PIN:
        raise SystemExit("The Formal Conjectures checkout has a different revision.")
    repo = Path(git(HERE, "rev-parse", "--show-toplevel").decode().strip())
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    marker = output / ".graph189-modular-build"
    if any(output.iterdir()) and not marker.is_file():
        raise SystemExit("Choose a new output directory for this assembly build.")
    marker.touch()

    entries = stage_sources(repo, formal_conjectures, output)
    if not args.prepare_only:
        check_guard(output, entries)


if __name__ == "__main__":
    main()
