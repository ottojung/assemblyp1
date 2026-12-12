#!/usr/bin/env python3
"""Finite static checks for the merge-history claims of the #506 tail review.

Standard library plus the local `git` executable. It checks the ancestry and
merge facts recorded in `noisy5-bl-tail-lean-review-506.md` against the exact
commits named there. It does not check any Lean proof (the kernel does that),
and it does not replace the branch verifiers.

The commits are on `origin` branches and must be present in the object
database (fetch them first if needed). Run from anywhere inside the clone:

    python3 docs/research/verify_506_bltlrev_review.py
"""
from __future__ import annotations

import subprocess
import sys

# Exact commits reviewed on 2026-12-12.
OPTIMAL_NOISY = "704ed1f0"           # newest origin/optimal-noisy at review time
LEANBL2 = "b8459457"                # tip of research/506-s49-leanbl2-20261212
LEANBL3 = "ce91a341"                # tip of research/506-s49-leanbl3-20261212
LEANBL3_MERGE_OPT = "d9308494"       # optimal-noisy tip merged into leanbl3
LEANBL3_BASE = "0492b159"            # first parent of ce91a341
LEANBL3_MERGE_BL2 = "12afaf41"       # earlier merge of leanbl2 into leanbl3
LEANBL3_MERGE_BL2_BASE = "e9922c3"   # first parent of 12afaf41

checks = 0


def ok(cond: bool, msg: str) -> None:
    global checks
    checks += 1
    if not cond:
        raise AssertionError(f"FAILED: {msg}")


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args], text=True, capture_output=True, check=check
    )


def exists(rev: str) -> bool:
    return git("cat-file", "-e", f"{rev}^{{commit}}", check=False).returncode == 0


def tree(rev: str) -> str:
    return git("rev-parse", f"{rev}^{{tree}}").stdout.strip()


def clean_merge_tree(a: str, b: str) -> str | None:
    """Tree of the automatic merge of commits a and b, or None on conflict."""
    run = git("merge-tree", "--write-tree", a, b, check=False)
    if run.returncode != 0:
        return None
    return run.stdout.splitlines()[0].strip()


for name, rev in [
    ("optimal-noisy", OPTIMAL_NOISY),
    ("leanbl2", LEANBL2),
    ("leanbl3", LEANBL3),
    ("leanbl3 merged optimal-noisy", LEANBL3_MERGE_OPT),
    ("leanbl3 first parent", LEANBL3_BASE),
    ("leanbl3 earlier leanbl2 merge", LEANBL3_MERGE_BL2),
    ("leanbl3 branch base", LEANBL3_MERGE_BL2_BASE),
]:
    ok(exists(rev), f"commit {name} ({rev}) is present")

# leanbl2 adds a single commit on top of optimal-noisy: no merge commits.
merges = git("rev-list", "--merges", f"{OPTIMAL_NOISY}..{LEANBL2}").stdout.split()
ok(merges == [], f"leanbl2 range has no merge commits (found {merges})")

# Every merge on leanbl3 is a pure merge: its tree is exactly the automatic
# merge tree of its two parents (no manual resolution, right or wrong).
ok(tree(LEANBL3_MERGE_BL2) == clean_merge_tree(LEANBL3_MERGE_BL2_BASE, LEANBL2),
   "12afaf41 tree equals the clean merge of e9922c3 and b8459457")
ok(tree(LEANBL3) == clean_merge_tree(LEANBL3_BASE, LEANBL3_MERGE_OPT),
   "ce91a341 tree equals the clean merge of 0492b159 and d9308494")

# The optimal-noisy commit merged into leanbl3 is an ancestor of the newest
# optimal-noisy, and the later optimal-noisy commits are documentation only.
ok(git("merge-base", "--is-ancestor", LEANBL3_MERGE_OPT, OPTIMAL_NOISY,
       check=False).returncode == 0,
   "d9308494 is an ancestor of the newest optimal-noisy 704ed1f0")
later = git("diff", "--name-only", LEANBL3_MERGE_OPT, OPTIMAL_NOISY).stdout.split()
ok(all(path.startswith("docs/research/") for path in later),
   "d9308494..704ed1f0 touches only docs/research")

# Both reviewed branches merge cleanly into the newest optimal-noisy.
ok(clean_merge_tree(OPTIMAL_NOISY, LEANBL2) is not None,
   "leanbl2 merges cleanly into newest optimal-noisy")
merged = clean_merge_tree(OPTIMAL_NOISY, LEANBL3)
ok(merged is not None, "leanbl3 merges cleanly into newest optimal-noisy")

# The merged root registers each module once and prints its endpoints.
root = git("cat-file", "blob", f"{merged}:AssemblyP1.lean").stdout
ok(root.count("import AssemblyP1.Noisy5BLTail") == 1,
   "AssemblyP1.lean imports Noisy5BLTail once")
ok(root.count("import AssemblyP1.Noisy5BLStatistic") == 1,
   "AssemblyP1.lean imports Noisy5BLStatistic once")
ok(root.count("#print axioms AssemblyP1.Noisy5BLTail.") == 5,
   "AssemblyP1.lean prints five Noisy5BLTail endpoints")
ok(root.count("#print axioms AssemblyP1.Noisy5BLStatistic.") == 7,
   "AssemblyP1.lean prints seven Noisy5BLStatistic endpoints")

print(f"all {checks} merge-history checks passed")
sys.exit(0)
