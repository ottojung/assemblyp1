#!/usr/bin/env python3
"""Mechanical checks for m2-uab-status-506.md (standard library only).

This verifier checks cited files/labels exist and key quoted identifiers
appear. It does NOT check the mathematics.
"""
from __future__ import annotations

import sys
from pathlib import Path

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS: list[str] = []


def check(cond: bool, msg: str) -> None:
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def has(text: str, needle: str) -> bool:
    if MUTATE and needle == "Proposition SPREAD":
        return False
    return needle in text


ROOT = Path(__file__).resolve().parents[2]
NOTE = ROOT / "docs/research/m2-uab-status-506.md"
check(NOTE.exists(), "status note exists")
note = read(NOTE) if NOTE.exists() else ""

# Cited local files must exist.
CITED = [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/list-completeness-map-v2-506.md",
    "docs/research/list-completeness-map-v2-506-review.md",
    "docs/research/m2-gap-map-506.md",
    "docs/research/length-ordered-tournament-506.md",
    "docs/research/contest-residuals-beyond-506.md",
    "docs/research/bl-contest-residual-506.md",
    "docs/research/near-twin-residual-506.md",
    "docs/research/uniform-near-twin-contest-506.md",
    "docs/research/bl-logclose-orbit-506.md",
    "docs/research/tournament-bl-logsep-506.md",
    "docs/research/medium-and-dominant-runs-506.md",
    "docs/research/periodic-run-counts-506.md",
    "docs/research/long-genome-marker-proposer-506.md",
    "docs/research/long-exact-repeat-proposer-506.md",
    "docs/research/x7-q3-506.md",
    "docs/research/bal-highp-506.md",
    "docs/research/bal-meter-506.md",
    "docs/research/two-meter-506.md",
    "docs/research/bal-two-meters-506.md",
    "docs/research/highp-contest-residual-506.md",
    "docs/research/verify_506_m2_uab_status.py",
]
for rel in CITED:
    check((ROOT / rel).exists(), f"cited file exists: {rel}")

# Key source identifiers / labels.
v2 = read(ROOT / "docs/research/list-completeness-map-v2-506.md")
for needle in [
    "U(a)",
    "U(b)",
    "Proposition SPREAD",
    "Theorem M2-C",
    "F_min",
    "R(k) = 4.02/ln 2 + 42 + 6 log2 k",
    "SHADOW",
    "SAMECTX",
    "BAL",
    "TWO",
    "O2",
    "HIGH-P",
    "SPREAD2",
    "C/R(k)",
]:
    check(has(v2, needle), f"v2 map contains: {needle}")

cr = read(ROOT / "docs/research/contest-residuals-beyond-506.md")
for needle in ["Family I", "Family II", "Theorem R", "L_cp(C,k)", "obstruction-shaped"]:
    check(has(cr, needle), f"contest-residuals-beyond contains: {needle}")

bl = read(ROOT / "docs/research/bl-contest-residual-506.md")
for needle in ["B=L residual boundary", "Lemma S", "d_log(L)", "tau_*(L)"]:
    check(has(bl, needle), f"bl-contest-residual contains: {needle}")

nt = read(ROOT / "docs/research/near-twin-residual-506.md")
for needle in ["Theorem R", "g0 = gcd(|S|, |g|)", "beta(f_*)"]:
    check(has(nt, needle), f"near-twin-residual contains: {needle}")

orb = read(ROOT / "docs/research/bl-logclose-orbit-506.md")
for needle in ["near-period orbit of log-close rivals", "D_g(delta)", "Lipschitz"]:
    check(has(orb, needle), f"bl-logclose-orbit contains: {needle}")

lo = read(ROOT / "docs/research/length-ordered-tournament-506.md")
check(has(lo, "Theorem LO-F"), "length-ordered-tournament contains Theorem LO-F")

scope = read(ROOT / "docs/research/joint-input-linear-goal-506.md")
for needle in ["1/20", "O(nL)"]:
    check(has(scope, needle), f"scope lock contains: {needle}")

# Note must keep conservative markers.
for needle in [
    "no new theorem, no closure claim, no label change",
    "milestone 2 is not claimed closed",
    "Theorem M2-C remains conditional",
    "obstruction-shaped",
]:
    check(has(note, needle), f"status note contains: {needle}")

# Note must cite the balanced/near-twin residual notes by name.
for needle in [
    "bal-highp-506.md",
    "bal-meter-506.md",
    "two-meter-506.md",
    "highp-contest-residual-506.md",
    "near-twin-residual-506.md",
    "bl-logclose-orbit-506.md",
]:
    check(has(note, needle), f"status note cites: {needle}")

if FAILS:
    print(f"FAIL: {len(FAILS)} checks failed / {N_CHECKS} total")
    for f in FAILS:
        print(" -", f)
    sys.exit(1)

print(f"OK: {N_CHECKS} checks passed")
