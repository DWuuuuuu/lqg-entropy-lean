"""Build and replay this standalone Lean checkpoint. Python 3.9+ and Lake on PATH."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
# (named theorems, definitions, typed examples)
COUNTS = {
    "AnalyticProfile": (5, 1, 0), "AnalyticProfileChecks": (0, 0, 4),
    "Uniqueness": (15, 0, 0), "UniquenessChecks": (0, 0, 10),
    "Crossing": (17, 4, 0), "CrossingChecks": (0, 0, 13),
    "Reversal": (16, 0, 0), "ReversalChecks": (0, 0, 11),
    "Perimeter": (12, 0, 0), "PerimeterChecks": (0, 0, 10),
    "MapSize": (17, 0, 0), "MapSizeChecks": (0, 0, 13),
    "Exploration": (10, 0, 0), "ExplorationChecks": (0, 0, 8),
    "LQGEntropy": (36, 9, 0), "TriangleRefinements": (11, 0, 0),
    "SurfaceEntropy": (9, 1, 0), "DistancePair": (15, 5, 0),
    "SurfaceChecks": (0, 0, 8),
    "DiskReview": (10, 0, 0), "Beyond": (9, 0, 0), "StageChecks": (0, 0, 8),
    "EntropyBridges": (11, 0, 0), "Checks": (0, 0, 19),
    "ReviewChecks": (0, 0, 12), "Examples": (0, 0, 11),
}
PIN = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(*args, source=None):
    p = subprocess.run(args, cwd=ROOT, input=source, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout.strip()

def ensure(condition, reason):
    if not condition:
        raise SystemExit(reason)

def main():
    files = sorted(ROOT.glob("*.lean"))
    ensure({f.stem for f in files} == set(COUNTS), "Check target list")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    ensure(pin == PIN, "Review Mathlib revision")
    print(run("lake", "--wfail", "build").splitlines()[-1], flush=True)
    actual = run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD")
    ensure(actual == pin, "Mathlib checkout differs from manifest")
    compiler = run("lake", "env", "lean", "--version")
    ensure("version 4.37.0," in compiler, "Check Lean version")
    decls = []
    for f in files:
        s = f.read_text()
        ensure(not re.search(r"\b(sorry|sorryAx|admit|axiom|partial|unsafe|extern|native_decide|run_cmd|implemented_by|set_option|opaque)\b", s), f"Unsafe token in {f.name}")
        found = re.findall(r"^(theorem|def|structure) (\w+)", s, re.M)
        counts = (sum(k == "theorem" for k, _ in found), sum(k in ("def", "structure") for k, _ in found),
                  len(re.findall(r"^example ", s, re.M)))
        ensure(counts == COUNTS[f.stem], f"Check declarations in {f.name}: {counts}")
        decls.extend((kind, f"{f.stem}.{name}") for kind, name in found)
    names = [name for _, name in decls]
    ensure(len(set(names)) == len(names), "Duplicate names")
    imports = "".join(f"import {m}\n" for m in COUNTS)
    def probe(s):
        return run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", source=imports+s)
    report = probe("".join(f"#print axioms {n}\n" for n in names))
    seen = []
    for line in re.sub(r"\n[ \t]+", " ", report).splitlines():
        m = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        ensure(m and set((m[2] or "").split(", ")) <= ALLOWED | {""}, "Check axiom report: "+line)
        seen.append(m[1])
    ensure(Counter(seen) == Counter(names), "Incomplete audit")
    print("Axiom audit passed for", len(names), "named declarations", flush=True)
    statements = probe("".join(("#check " if k == "theorem" else "#print ") + n + "\n" for k,n in decls))
    lib = ROOT / ".lake/build/lib/lean"
    built = {f.relative_to(lib).as_posix() for f in lib.rglob("*.olean")}
    ensure(built == {m+".olean" for m in COUNTS}, "Unexpected project module set")
    # The compiler's LeanChecker, with an explicit inventory instead of a package walk.
    if "--replay-cli" in sys.argv:
        replay = run("lake", "env", "leanchecker", "--verbose", *COUNTS)
    else:
        driver = """import LeanChecker
open Lean
#eval show IO Unit from do
  for mod in """ + json.dumps(list(COUNTS)) + """ do
    let n := mod.toName
    replayFromImports n
    IO.println s!"replaying {n}"
"""
        replay = run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", source=driver)
    ensure(Counter(replay.splitlines()) == Counter("replaying "+m for m in COUNTS),
           "Unexpected kernel replay\n"+replay[:1500])
    th, defs, tests = map(sum,zip(*COUNTS.values()))
    verdict = f"PASS | {th} theorems, {defs} definitions incl. structures, {tests} examples, {len(COUNTS)} modules replayed"
    inputs = files + [ROOT/name for name in ("lean-toolchain","lakefile.toml","lake-manifest.json","verify.py")]
    lines = [verdict, compiler, "Mathlib "+pin, "See LEAN_PROGRESS.md for the mathematical scope.",
             "", "Axioms", report, "", "Kernel replay", *sorted(replay.splitlines()),
             "", "Statement inventory", statements, "", "SHA-256 inputs"]
    lines.extend(hashlib.sha256(f.read_bytes()).hexdigest()+"  "+f.name for f in inputs)
    output = "\n".join(lines)+"\n"
    if "--check" in sys.argv:
        old = (ROOT / "verification.txt").read_text().splitlines()
        # The compiler string includes the host architecture.
        ensure(old[:1] + old[2:] == output.splitlines()[:1] + output.splitlines()[2:],
               "Verification record differs from the checked sources")
    else:
        (ROOT / "verification.txt").write_text(output)
    print(verdict, flush=True)

if __name__ == "__main__":
    main()
