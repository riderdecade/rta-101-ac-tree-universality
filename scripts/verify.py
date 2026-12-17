"""Rebuild, print axiom dependencies and replay the theorem closure."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*command, capture=False):
    print("+", " ".join(command), flush=True)
    done = subprocess.run(command, cwd=ROOT, check=True, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE if capture else None)
    if capture:
        print(done.stdout, flush=True)
        return done.stdout


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--cache", action="store_true", help="fetch Mathlib build products first")
    opts = args.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sources = [ROOT / "RTA101.lean", *sorted((ROOT / "RTA101").rglob("*.lean"))]
    forbidden = re.compile(r"\b(sorry|admit|sorryAx|native_decide|implemented_by)\b"
                           r"|^\s*(?:(?:private|protected|public)\s+)*(axiom|unsafe)\b")
    for path in sources:
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if forbidden.search(line):
                raise SystemExit(f"Review forbidden construct at {path}:{i}")
    print(f"Scanned {len(sources)} Lean files.", flush=True)
    run(sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v")
    if opts.cache:
        run("lake", "exe", "cache", "get")
    run("lake", "build")
    # Re-run the commands even if Lake reports a cache hit.
    report = run("lake", "env", "lean", "RTA101/Audit.lean", capture=True)
    if not re.search(r"RTA101_KERNEL_REPLAY_SUCCESS roots=\d+ constants=\d+", report):
        raise SystemExit("Kernel replay did not report success")
    for thm in ("decideUniversal", "decideUniversal_correct", "decideUniversal_rewriting",
                "decision_relabel_regression", "gridCover", "linearSubsetFlat_proved",
                "fixedSchemeTest_correct", "fixedSchemeTest_iff",
                "universalBySearch_correct", "universalViaLinearVAS_correct",
                "nonuniversality_iff_search", "relabel_changes_detection"):
        if f"'RTA101.{thm}'" not in report:
            raise SystemExit(f"Missing axiom report for {thm}")
    print("Verification passed.")


if __name__ == "__main__":
    main()
