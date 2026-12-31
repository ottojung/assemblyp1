#!/usr/bin/env python3
"""Mechanical checks for m2-status-failclosed-506.md (standard library only).

This verifier checks required sections/links exist and key fail-closed
status phrases/identifiers appear. It does NOT check the mathematics.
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
NOTE = ROOT / "docs/research/m2-status-failclosed-506.md"
check(NOTE.exists(), "fail-closed status note exists")
note = read(NOTE) if NOTE.exists() else ""

# Required sections.
for heading in [
    "# M2 fail-closed status: non-empty U(a)/U(b) open sets",
    "## 0. Fail-closed rule",
    "## 1. Definitions (imported)",
    "## 2. Current merged evidence boundary",
    "## 3. U(a): exact open/non-empty sets (imported, fail-closed)",
    "## 4. U(b): contest residual sets not excluded (imported, fail-closed)",
    "## 5. Conservative conclusion (fail-closed)",
    "## 6. Evidence / verifier",
    "## References",
]:
    check(has(note, heading), f"note has section: {heading}")

# Required fail-closed / no-closure markers.
for needle in [
    "fail-closed bookkeeping snapshot; no new theorem, no closure claim, no label change",
    "milestone 2 is not claimed closed",
    "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`",
    "obstruction-shaped",
    "No entry below is a closure claim.",
    "not excluded / obstruction-shaped",
]:
    check(has(note, needle), f"note contains fail-closed marker: {needle}")

# U(a) regime rows must be present with explicit status.
for needle in [
    "| `L < 400` | **empty** |",
    "| `R4` (`h >= K4`) | **empty** |",
    "| `h = L`, `L >= 400` (`R0`) | **nonempty** (proved witness family remains) |",
    "| `L < h < 2L` (band), `L >= 400` | **open (no explicit member on record)** |",
    "| `2L <= h < K`, `L >= 400` (long range) | **nonempty by named witnesses** (membership numerical in cited notes) |",
    "| `R3` (`K <= h < K4`), `L >= 400` | **open (no named open witness on record)** |",
]:
    check(has(note, needle), f"note contains U(a) regime row: {needle[:70]}")

# U(b) families must be present.
for needle in [
    "Family I (`B=L` log-close rivals)",
    "Family II (`B>L` near-twin residual)",
    "L_cp(C,k)",
    "tau_*(L)",
    "d_log(L)",
    "Theorem R",
]:
    check(has(note, needle), f"note contains U(b) marker: {needle}")

# Key named witnesses / identifiers.
for needle in [
    "Proposition SPREAD",
    "SPREAD2",
    "SHADOW",
    "SAMECTX",
    "BAL",
    "TWO",
    "O2",
    "HIGH-P",
    "H_NP0",
    "H_FM",
    "H_RMs",
    "H_RMm",
    "Res400",
    "F_min",
]:
    check(has(note, needle), f"note contains identifier: {needle}")

# Cited local files must exist.
CITED = [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/list-completeness-map-v2-506.md",
    "docs/research/list-completeness-map-v2-506-review.md",
    "docs/research/m2-gap-map-506.md",
    "docs/research/m2-uab-status-506.md",
    "docs/research/m2-uab-refresh2-506.md",
    "docs/research/length-ordered-tournament-506.md",
    "docs/research/contest-residuals-beyond-506.md",
    "docs/research/bl-contest-residual-506.md",
    "docs/research/near-twin-residual-506.md",
    "docs/research/uniform-near-twin-contest-506.md",
    "docs/research/bl-logclose-orbit-506.md",
    "docs/research/tournament-bl-logsep-506.md",
    "docs/research/short-read-shared-verify-506.md",
    "docs/research/dense-long-read-sound-506.md",
    "docs/research/near-power-proposer-506.md",
    "docs/research/full-length-marker-proposer-506.md",
    "docs/research/almost-constant-proposer-506.md",
    "docs/research/medium-and-dominant-runs-506.md",
    "docs/research/periodic-run-counts-506.md",
    "docs/research/long-genome-marker-proposer-506.md",
    "docs/research/long-exact-repeat-proposer-506.md",
    "docs/research/x7-q3-506.md",
    "docs/research/x7-residual-506.md",
    "docs/research/bl-balanced-band-endpattern-506.md",
    "docs/research/two-block-certificates-506.md",
    "docs/research/bl-balanced-spread-nearperiodic-fftcert-506.md",
    "docs/research/bl-balanced-spread-nearconstant-audit-506.md",
    "docs/research/bl-balanced-logclose-contest-residual-506.md",
    "docs/research/bl-balanced-neartwin-contest-residual-506.md",
    "docs/research/bl-neartwin-g02-fourier-506.md",
    "docs/research/bl-neartwin-g02-sdpi3-506.md",
    "docs/research/bl-balanced-sepgen-proofhygiene-506.md",
    "docs/research/bl-balanced-o3-witness-cert-506.md",
    "docs/research/bl-balanced-o3-family-obstruction-506.md",
    "docs/research/two-weighted-multirun-meter-candidate-506.md",
    "docs/research/bl-balanced-highp-meter-506.md",
    "docs/research/verify_506_m2_status_failclosed.py",
]
for rel in CITED:
    check((ROOT / rel).exists(), f"cited file exists: {rel}")

# Source notes contain the key imported identifiers.
v2 = read(ROOT / "docs/research/list-completeness-map-v2-506.md")
for needle in ["U(a)", "U(b)", "Proposition SPREAD", "Theorem M2-C", "F_min", "SPREAD2"]:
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

scope = read(ROOT / "docs/research/joint-input-linear-goal-506.md")
for needle in ["1/20", "O(nL)", "Scope lock"]:
    check(has(scope, needle), f"scope lock contains: {needle}")

if FAILS:
    print(f"FAIL: {len(FAILS)} checks failed / {N_CHECKS} total")
    for f in FAILS:
        print(" -", f)
    sys.exit(1)

print(f"OK: {N_CHECKS} checks passed")
