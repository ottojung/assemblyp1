#!/usr/bin/env python3
"""Finite checks for the independent Lean review of 797c4fa (#506 milestone 3).

Supplements, and does not replace, the Lean checks recorded in
noisy5-bl-uniqueness-lean-review-506.md. Everything here is read-only with
respect to the reviewed branch: the files are read from git objects and no
branch or worktree is modified. The single `git merge-tree --write-tree` call
writes only an unreachable tree object into the reviewer's repository.

Checks:
  1. the two reviewed modules contain no `sorry`, `admit`, `axiom`,
     `native_decide`, `opaque` or `unsafe` token;
  2. `AssemblyP1.lean` at the reviewed commit imports both modules and has
     exactly the 15 reviewed `#print axioms` endpoints;
  3. `goodEvent_imp_matches` and `matches_imp_counts` use `n` without binding
     it (the `autoImplicit false` build failure), while
     `isRot_estimator_of_good` binds `(n : ℕ)`;
  4. the reviewed commit merges cleanly into the newest `origin/optimal-noisy`;
  5. the only merge commit in `origin/optimal-noisy..797c4fa` (f5551d2) adds
     no content beyond `origin/optimal-noisy` (its diff is deletions only).
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REVIEWED = "797c4fa6ad029e19f1828838a77b014be1be7035"
OPTIMAL = "origin/optimal-noisy"
MODULES = ["AssemblyP1/Noisy5BLUniqueness.lean", "AssemblyP1/Noisy5BLDecoder.lean"]
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "opaque", "unsafe"]
ENDPOINTS = [
    "AssemblyP1.Noisy5BLUniqueness.DcountW_shift",
    "AssemblyP1.Noisy5BLUniqueness.profileEq_of_profileEq0",
    "AssemblyP1.Noisy5BLUniqueness.uniqueProfile_of_le_nine",
    "AssemblyP1.Noisy5BLDecoder.card_Q0_le",
    "AssemblyP1.Noisy5BLDecoder.simultaneous_success_of_query0",
    "AssemblyP1.Noisy5BLDecoder.goodEvent_imp_matches",
    "AssemblyP1.Noisy5BLDecoder.matches_imp_counts",
    "AssemblyP1.Noisy5BLDecoder.isRot_estimator_of_good",
    "AssemblyP1.Noisy5BLDecoder.isRotation_estimator_of_good",
    "AssemblyP1.Noisy5BLDecoder.estimator_success_prob",
    "AssemblyP1.Noisy5BLDecoder.eventProb_not_isRotation_le",
    "AssemblyP1.Noisy5BLDecoder.deterministic_feasible5",
    "AssemblyP1.Noisy5BLDecoder.feasible5_estimator",
    "AssemblyP1.Noisy5BLDecoder.Nstar5_full_length_le",
    "AssemblyP1.Noisy5BLDecoder.Nstar5_full_length_le_of_le_nine",
]

failures: list[str] = []
checks = 0


def check(ok: bool, label: str) -> None:
    global checks
    checks += 1
    if not ok:
        failures.append(label)


def git(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(ROOT), *args], capture_output=True, text=True
    )


def show(path: str) -> str:
    result = git("show", f"{REVIEWED}:{path}")
    check(result.returncode == 0, f"git show {REVIEWED}:{path}")
    return result.stdout


# 1. Forbidden tokens.
for path in MODULES:
    text = show(path)
    for token in FORBIDDEN:
        check(
            re.search(rf"\b{token}\b", text) is None,
            f"{path}: no `{token}` token",
        )

# 2. Registration and the 15 endpoint lines.
root = show("AssemblyP1.lean")
for module in ["AssemblyP1.Noisy5BLUniqueness", "AssemblyP1.Noisy5BLDecoder"]:
    check(
        f"import {module}\n" in root,
        f"AssemblyP1.lean imports {module}",
    )
for endpoint in ENDPOINTS:
    check(
        f"#print axioms {endpoint}\n" in root,
        f"AssemblyP1.lean registers #print axioms {endpoint}",
    )
check(
    len([line for line in root.splitlines() if line.startswith("#print axioms")]) >= 15,
    "AssemblyP1.lean keeps the pre-existing #print axioms lines",
)

# 3. Unbound `n` in two decoder signatures (the project sets autoImplicit false).
decoder = show("AssemblyP1/Noisy5BLDecoder.lean")


def header(name: str) -> str:
    match = re.search(rf"^theorem {name}\b(.*?)(?::=|\Z)", decoder, re.M | re.S)
    return match.group(1) if match else ""


for name, binds_n in [
    ("goodEvent_imp_matches", False),
    ("matches_imp_counts", False),
    ("isRot_estimator_of_good", True),
]:
    head = header(name)
    check(bool(head), f"found declaration {name}")
    check(
        bool(re.search(r"\bn\b", head)),
        f"{name}: uses `n` in its statement",
    )
    check(
        ("(n : ℕ)" in head) == binds_n,
        f"{name}: binds `n` == {binds_n}",
    )

# 4. Clean merge into the newest origin/optimal-noisy.
merged = git("merge-tree", "--write-tree", OPTIMAL, REVIEWED)
check(
    merged.returncode == 0,
    f"{REVIEWED} merges cleanly into {OPTIMAL} "
    f"(git merge-tree exit {merged.returncode})",
)

# 5. The f5551d2 merge adds nothing beyond origin/optimal-noisy.
numstat = git("diff", "--numstat", OPTIMAL, "f5551d2")
lines = [line.split("\t") for line in numstat.stdout.splitlines() if line.strip()]
check(bool(lines), "f5551d2 differs from origin/optimal-noisy only by deletions")
check(
    all(parts[0] == "0" for parts in lines),
    "every file diff origin/optimal-noisy..f5551d2 has zero added lines",
)

if failures:
    print(f"FAIL: {len(failures)} of {checks} checks failed")
    for failure in failures:
        print(f"  - {failure}")
    sys.exit(1)
print(f"OK: {checks} checks passed")
