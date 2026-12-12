#!/usr/bin/env python3
"""Finite text checks for the s50 --wfail fixes (packet base efb5d7c2).

This script does NOT run Lean. It checks, deterministically on the
repository text, that:
  1. the four touched modules contain none of the deprecated tokens
     flagged in check-build.log, no sorry/admit/axiom declaration and
     no linter-disabling set_option;
  2. the four main endpoint theorems are still present by name;
  3. relative to the packet base commit, the only removed theorem
     signature lines are the three binder-name-only renames, and the
     signatures of the six `omit`-affected theorems plus those three
     are unchanged after normalising the underscore prefixes.

The Lean build evidence itself is recorded in
noisy5-wfailfix-506.md (kernel-checked there, not here).
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = "efb5d7c2b31c3d67c062e92681874b39ccd2ba30"

FILES = [
    "AssemblyP1/StatisticalFano.lean",
    "AssemblyP1/Noisy5BLStatistic.lean",
    "AssemblyP1/Noisy5SameLengthSeparation.lean",
    "AssemblyP1/Noisy5TwoDefectLower.lean",
]

ENDPOINTS = {
    "AssemblyP1/StatisticalFano.lean": "fano_of_pairwise_kl",
    "AssemblyP1/Noisy5BLStatistic.lean": "simultaneous_success_of_query_index",
    "AssemblyP1/Noisy5SameLengthSeparation.lean": "same_length_class_kl_ge",
    "AssemblyP1/Noisy5TwoDefectLower.lean": "feasible5U_full_length_combined",
}

# Theorems whose signature first line is allowed to change, and then
# only by an underscore prefix on a binder name.
RENAMED = {
    "AssemblyP1/Noisy5TwoDefectLower.lean": ["twoDefect_primitive", "add_mod_eq_iff"],
    "AssemblyP1/Noisy5SameLengthSeparation.lean": ["hasDerivAt_scalarKL_one_sub"],
}

# Theorems that gained an `omit ... in` for an unused section instance
# variable. Their signature text (from the theorem line) must be
# byte-identical to the base.
OMITTED = {
    "AssemblyP1/StatisticalFano.lean": [
        "mixture_pos",
        "posterior_nonneg",
        "posterior_sum_one",
        "posterior_isPmf",
    ],
    "AssemblyP1/Noisy5SameLengthSeparation.lean": [
        "slice_lineZero",
        "sum_slice_eq_zero",
    ],
}

FORBIDDEN = re.compile(
    r"\b(dif_pos|dif_neg|if_pos|if_neg|push_neg|haveI)\b"
    r"|Set\.mem_setOf_eq"
    r"|\b(sorry|admit)\b"
    r"|^\s*axiom\b"
    r"|set_option[^\n]*linter",
    re.MULTILINE,
)


def fail(message: str) -> None:
    print(f"FAIL: {message}", file=sys.stderr)
    raise SystemExit(1)


def signature(text: str, name: str) -> str:
    """Theorem signature lines from `theorem <name>` up to (excluding) `:=`."""
    match = re.search(rf"(?m)^theorem {re.escape(name)}\b", text)
    if not match:
        fail(f"theorem {name} not found")
    lines = text[match.start() :].splitlines()
    out: list[str] = []
    for line in lines:
        if ":=" in line:
            out.append(line.split(":=", 1)[0].rstrip())
            break
        out.append(line)
    else:
        fail(f"theorem {name}: no ':=' terminator found")
    return "\n".join(out)


def normalised(sig: str) -> str:
    for new, old in [("_hd0", "hd0"), ("_hdl", "hdl"), ("_hL", "hL"), ("_ht", "ht")]:
        sig = sig.replace(f"({new} :", f"({old} :")
    return sig


def git_show(path: str) -> str:
    proc = subprocess.run(
        ["git", "show", f"{BASE}:{path}"],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    if proc.returncode != 0:
        fail(f"git show {BASE}:{path} failed: {proc.stderr.strip()}")
    return proc.stdout


def main() -> int:
    # 1. Forbidden tokens absent; endpoints present.
    for path in FILES:
        text = (ROOT / path).read_text(encoding="utf-8")
        hit = FORBIDDEN.search(text)
        if hit:
            fail(f"{path}: forbidden/leftover token {hit.group(0)!r}")
        endpoint = ENDPOINTS[path]
        if not re.search(rf"(?m)^theorem {re.escape(endpoint)}\b", text):
            fail(f"{path}: endpoint theorem {endpoint} missing")
        print(f"PASS tokens+endpoint {path} ({endpoint})")

    # 2. Signatures preserved relative to the packet base.
    for path, names in {**RENAMED, **OMITTED}.items():
        base_text = git_show(path)
        cur_text = (ROOT / path).read_text(encoding="utf-8")
        for name in names:
            before = signature(base_text, name)
            after = signature(cur_text, name)
            if path in RENAMED and name in RENAMED[path]:
                after_cmp = normalised(after)
            else:
                after_cmp = after
            if before != after_cmp:
                fail(
                    f"{path}: signature of {name} changed beyond binder-name "
                    f"underscores.\n--- base ---\n{before}\n--- current ---\n{after}"
                )
            print(f"PASS signature preserved {path}::{name}")

    # 3. Only allowed theorem signature lines were removed vs base.
    proc = subprocess.run(
        ["git", "diff", BASE, "--", *FILES],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    if proc.returncode != 0:
        fail(f"git diff {BASE} failed: {proc.stderr.strip()}")
    allowed = {n for names in RENAMED.values() for n in names}
    removed = set()
    for line in proc.stdout.splitlines():
        if line.startswith("-") and not line.startswith("---"):
            m = re.search(r"\btheorem\s+(\w+)", line)
            if m:
                removed.add(m.group(1))
    if not removed <= allowed:
        fail(f"unexpected removed theorem signature lines: {sorted(removed - allowed)}")
    print(f"PASS removed signature lines within allowlist {sorted(removed)}")

    # 4. Build configuration untouched vs base.
    proc = subprocess.run(
        ["git", "diff", "--name-only", BASE, "--", "lakefile.lean", "lean-toolchain"],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    if proc.stdout.strip():
        fail(f"lakefile/toolchain changed vs base: {proc.stdout.strip()}")
    print("PASS lakefile.lean and lean-toolchain unchanged vs base")

    print("verify_506_s50_wfailfix: all checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
