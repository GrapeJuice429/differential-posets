#!/usr/bin/env python3
"""Reproduce the independent review of the two paper libraries."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "lean"
PAPERS = {"CriticalGroups": ("critical", 6, 21), "TorsionRealization": ("realization", 16, 46)}
BASE = "bda2febe4a5754c2e054b00ae0cc057db1322ea3"
SNAPSHOT = "74d62139341cc1f9b211881f79a9b19fd1dcaa4b69636e1acafa3ea8e938d69b"
ENVIRONMENT = re.compile(rb"\\begin\{(theorem|proposition|lemma|corollary|claim)\}(.*?)\\end\{\1\}", re.S)
DIAGNOSTIC = re.compile(r"\b(?:PANIC\b|sorryAx\b|(?:error|warning)(?:\([^)]+\))?:)", re.I)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def run(*args, env=None, reference=None):
    print("Running", " ".join(Path(arg).name for arg in args), flush=True)
    proc = subprocess.run(args, cwd=LEAN, env=env, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.strip()
    require(proc.returncode == 0 and not DIAGNOSTIC.search(text), text or str(args))
    if reference:
        expected = (HERE / reference).read_text(encoding="utf-8")
        require(text.split() == expected.split(), f"Mismatch against {reference}\n{text}")
    return text


def digest(data):
    return hashlib.sha256(data).hexdigest()


def frozen_inputs():
    # Check the review sources and their expected output even when the user
    # runs this command without the main verifier. A blank Lean file exits 0.
    entries = [row.split("  ", 1) for row in (ROOT / "SHA256SUMS").read_text().splitlines()]
    review = {name: sha for sha, name in entries if name.startswith("review/")}
    files = {f"review/{p.name}": p for p in HERE.iterdir()
             if p.is_file() and p.suffix in {".lean", ".log", ".py", ".sha256"}}
    require(len(review) == 19 and review.keys() == files.keys(), "Review file list mismatch")
    for name, path in files.items():
        require(review[name] == digest(path.read_bytes()), "Changed review file " + name)
    paths = [*LEAN.glob("*.lean"), LEAN / "lakefile.toml", LEAN / "lake-manifest.json",
             LEAN / "lean-toolchain", ROOT / "sources/critical.tex", ROOT / "sources/realization.tex"]
    rows = sorted((p.relative_to(ROOT).as_posix(), digest(p.read_bytes())) for p in paths)
    content = "".join(f"{sha}  {name}\n" for name, sha in rows)
    require(len(rows) == 438 and digest(content.encode()) == SNAPSHOT,
            "The Lean sources, configuration or manuscripts differ from the reviewed snapshot.")


def manuscripts(git):
    hashes = []
    for name, count, _ in PAPERS.values():
        path = f"sources/{name}.tex"
        blocks = [m[0] for m in ENVIRONMENT.finditer((ROOT / path).read_bytes())]
        require(len(blocks) == count, f"Unexpected number of statements in {name}")
        if git:
            old = subprocess.check_output(["git", "show", BASE + ":" + path], cwd=ROOT)
            require(blocks == [m[0] for m in ENVIRONMENT.finditer(old)], path)
        hashes.extend(f"{digest(b)}  {name}/{i}" for i, b in enumerate(blocks, 1))
    require(hashes == (HERE / "baseline.sha256").read_text().splitlines(),
            "Numbered manuscript statements differ from the earlier release.")
    print("Matched 438 inputs and 22 original numbered statements.", flush=True)


def inventories(scratch):
    # The frozen modules use one import per line. The kernel driver independently
    # reads compiled imports and requires the same set of project modules.
    paths = {p.stem: p for p in LEAN.glob("*.lean") if p.stem not in {"Audit", "ReplayProofs"}}
    imports = {m: set(re.findall(r"^import\s+(\w+)$", p.read_text(encoding="utf-8"), re.M))
               & paths.keys() for m, p in paths.items()}
    groups = {"All": set(paths)}
    for root in PAPERS:
        seen = set()
        todo = [root]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(imports[name])
        groups[root] = seen
    groups["Combined"] = set.union(*(groups[m] for m in PAPERS))
    require(len(paths) == 431 and len(groups["Combined"]) == 429, "Source inventory mismatch")
    for label, modules in groups.items():
        (scratch / (label + ".mods")).write_text("".join(m + "\n" for m in sorted(modules)))


def applications():
    examples = HERE / "ExternalExamples.lean"
    require(len(re.findall(r"^example\b", examples.read_text(encoding="utf-8"), re.M)) == 3,
            "Expected three application examples")
    total = 0
    for stem in ("CritUse", "TorsionUse", "ExactModulusCheck", "Connect"):
        path = HERE / (stem + ".lean")
        names = re.findall(r"^#print axioms (\S+)\s*$", path.read_text(encoding="utf-8"), re.M)
        text = run("lake", "env", "lean", path)
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
        require(names and len(names) == len(reports), text or stem)
        for target, (name, deps) in zip(names, reports):
            require((name == target or name.endswith("." + target))
                    and {a.strip() for a in deps.split(",")} <= AXIOMS, text)
        total += len(reports)
    require(total == 14, "Expected fourteen axiom reports")
    require(not run("lake", "env", "lean", examples), "Example diagnostics")
    run("lake", "env", "lean", "--run", HERE / "Control.lean", reference="Control.log")
    print("Checked 14 axiom reports, 3 extra examples and both kernel controls.", flush=True)


def replay(scratch, label, *roots):
    env = dict(os.environ, REVIEW_CASES=str(scratch), REVIEW_LEDGERS=str(scratch))
    text = run("lake", "env", "lean", "--run", HERE / "KernelAudit.lean", label, *roots,
               env=env, reference=label + ".log")
    require(text.endswith("PASS " + label), text)
    records = (scratch / (label + ".ledger")).read_text(encoding="utf-8").splitlines()
    rows = (line.split("\t") for line in records)
    logical = {(n, k) for _, n, k, status, *_ in rows if status == "logical"}
    if label in PAPERS:
        path = HERE / (label + "Statements.lean")
        names = set(re.findall(r"^#check (\S+)$", path.read_text(encoding="utf-8"), re.M))
        require(len(names) == PAPERS[label][2] and
                all((n, "theorem") in logical for n in names), f"{label} theorem list mismatch")
        run("lake", "env", "lean", path, reference=label + "Statements.log")
        print(f"Matched {len(names)} distinct theorem signatures.", flush=True)
    print(text, flush=True)
    return logical


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true", help="Also read the earlier manuscript commit.")
    parser.add_argument("--numeric", action="store_true", help="Include the NumPy calculations.")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10) and __debug__, "Use Python 3.10+ with assertions enabled.")
    frozen_inputs()
    manuscripts(args.git)
    print(run("lake", "build").splitlines()[-1], flush=True)
    applications()
    if args.numeric:
        print(run(sys.executable, HERE / "numerical.py", reference="numerical.log"), flush=True)
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        inventories(scratch)
        first, second = [replay(scratch, label, label) for label in PAPERS]
        both = replay(scratch, "Combined", *PAPERS)
        require(first | second == both and len(first & second) == 213, "Declaration overlap mismatch")
        require(len(both) == 11164 and sum(k == "theorem" for _, k in both) == 8571,
                "Unexpected combined declaration counts")
    frozen_inputs()
    print("Independent review checks passed.")


if __name__ == "__main__":
    main()
