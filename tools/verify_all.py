#!/usr/bin/env python3
"""Verify all problems in Balllvin/no-more-guessing.

Checks:
1. Every problem folder has EXPLAINER.md (non-empty, plain-English intro, zero em dashes) and metadata.json.
2. Every Lean 4 proof (.lean) has zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `implemented_by`/`extern`.
3. Every Physics problem passes `physics_check.py` (when proposal.json is present) and validates `claim.json` & `run.py`
   (no forbidden network/subprocess imports, valid exact rational interval or reproducible claim).
4. Optional `--run-physics` (or `--run-fast`) actually executes `run.py` in isolated Python (`-I`) and verifies its
   last-line JSON output against `claim.json` via `tools/physics_claim.py`!
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = os.path.join(ROOT, "tools")
sys.path.insert(0, TOOLS)
import physics_check  # noqa: E402
import physics_claim  # noqa: E402
import physics_evidence_check  # noqa: E402

LEAN_FORBIDDEN = re.compile(
    r"^\s*(?:axiom|opaque)\b|\bsorry\b|\bnative_decide\b|\bimplemented_by\b|\bextern\b",
    re.M,
)

def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src

def check_problem_dir(pdir: str, run_physics: bool, max_seconds: int) -> list[str]:
    errs = []
    rel = os.path.relpath(pdir, ROOT)
    explainer = os.path.join(pdir, "EXPLAINER.md")
    meta_path = os.path.join(pdir, "metadata.json")
    if not os.path.isfile(explainer):
        errs.append(f"{rel}: missing EXPLAINER.md")
    else:
        txt = open(explainer, encoding="utf-8").read()
        if len(txt.strip()) < 400:
            errs.append(f"{rel}: EXPLAINER.md is too short ({len(txt.strip())} chars)")
        if "\u2014" in txt:
            errs.append(f"{rel}: EXPLAINER.md contains em dash")
    if not os.path.isfile(meta_path):
        errs.append(f"{rel}: missing metadata.json")
        meta = {}
    else:
        try:
            meta = json.load(open(meta_path, encoding="utf-8"))
        except Exception as e:
            errs.append(f"{rel}: invalid metadata.json ({e})")
            meta = {}

    # Check any Lean files (both top-level and inside subdirectories like lean/)
    lean_files = []
    for root_dir, _dirs, files in os.walk(pdir):
        for f in sorted(files):
            if f.endswith(".lean"):
                lean_files.append(os.path.relpath(os.path.join(root_dir, f), pdir))
    lean_files.sort()
    for lf in lean_files:
        lpath = os.path.join(pdir, lf)
        src = open(lpath, encoding="utf-8").read()
        code = strip_lean_comments(src)
        for m in LEAN_FORBIDDEN.finditer(code):
            errs.append(f"{rel}/{lf}: forbidden Lean token {m.group(0).strip()!r}")

    # Check Physics proposal + evidence if present
    prop_path = os.path.join(pdir, "proposal.json")
    run_path = os.path.join(pdir, "run.py")
    claim_path = os.path.join(pdir, "claim.json")
    readme_path = os.path.join(pdir, "README.md")

    if os.path.isfile(prop_path):
        try:
            prop = json.load(open(prop_path, encoding="utf-8"))
            perrs = physics_check.check(prop, f"{prop.get('id', '')}.json")
            for pe in perrs:
                errs.append(f"{rel}/proposal.json: {pe}")
        except Exception as e:
            errs.append(f"{rel}/proposal.json: {e}")

    if os.path.isfile(run_path) or os.path.isfile(claim_path):
        for req in (run_path, claim_path, readme_path):
            if not os.path.isfile(req):
                errs.append(f"{rel}: missing {os.path.basename(req)}")
        if os.path.isfile(run_path):
            rtxt = open(run_path, encoding="utf-8").read()
            bad = sorted(set(physics_evidence_check.FORBIDDEN_IMPORT.findall(rtxt)))
            if bad:
                errs.append(f"{rel}/run.py: forbidden imports {bad}")
        if os.path.isfile(claim_path):
            try:
                claim = json.load(open(claim_path, encoding="utf-8"))
                if "interval" in claim:
                    physics_claim.interval(claim["interval"], "claimed")
                elif "result" in claim:
                    physics_claim.tolerance(claim)
                else:
                    errs.append(f"{rel}/claim.json: must contain 'interval' or 'result'")
            except Exception as e:
                errs.append(f"{rel}/claim.json: {e}")

        est_sec = meta.get("runtime_seconds") or 999
        if run_physics and os.path.isfile(run_path) and os.path.isfile(claim_path) and est_sec <= max_seconds:
            env = dict(os.environ)
            env.update({
                "OMP_NUM_THREADS": "1",
                "OPENBLAS_NUM_THREADS": "1",
                "MKL_NUM_THREADS": "1",
            })
            t0 = time.time()
            proc = subprocess.run(
                [sys.executable, "-I", run_path],
                capture_output=True,
                text=True,
                env=env,
                timeout=600,
            )
            dt = time.time() - t0
            if proc.returncode != 0:
                errs.append(f"{rel}/run.py exited {proc.returncode}: {proc.stderr[-300:]}")
            else:
                claim = json.load(open(claim_path, encoding="utf-8"))
                ok, msg = physics_claim.compare(claim, proc.stdout)
                if ok:
                    print(f"  [VERIFIED RUN {dt:.1f}s] {rel}: {msg}")
                else:
                    errs.append(f"{rel}/run.py claim mismatch: {msg}")

    if not lean_files and not os.path.isfile(run_path):
        errs.append(f"{rel}: contains neither a .lean proof nor a run.py physics script")

    return errs

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-physics", action="store_true", help="Execute physics run.py scripts and verify claims")
    ap.add_argument("--max-seconds", type=int, default=600, help="Only execute physics scripts with runtime_seconds <= N")
    args = ap.parse_args()

    probs_root = os.path.join(ROOT, "problems")
    pdirs = []
    if os.path.isdir(probs_root):
        for domain in sorted(os.listdir(probs_root)):
            ddir = os.path.join(probs_root, domain)
            if not os.path.isdir(ddir):
                continue
            for slug in sorted(os.listdir(ddir)):
                sdir = os.path.join(ddir, slug)
                if os.path.isdir(sdir):
                    pdirs.append(sdir)

    all_errs = []
    for pdir in pdirs:
        errs = check_problem_dir(pdir, args.run_physics, args.max_seconds)
        if errs:
            all_errs.extend(errs)
        else:
            print(f"OK  {os.path.relpath(pdir, ROOT)}")

    # Also validate studio/data.json
    studio_data = os.path.join(ROOT, "studio", "data.json")
    if os.path.isfile(studio_data):
        try:
            d = json.load(open(studio_data, encoding="utf-8"))
            print(f"OK  studio/data.json ({len(d)} problems)")
        except Exception as e:
            all_errs.append(f"studio/data.json: invalid JSON ({e})")

    if all_errs:
        print("\nFAILED:")
        for e in all_errs:
            print(" -", e)
        return 1
    print(f"\nALL CHECKS PASSED ({len(pdirs)} problems checked).")
    return 0

if __name__ == "__main__":
    sys.exit(main())
