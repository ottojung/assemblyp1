#!/usr/bin/env python3
"""Mechanical checks for m2-map-refresh-506.md (standard library only).

This verifier checks cited files/identifiers exist and key conservative
status phrases appear. It does NOT check the mathematics.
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
NOTE = ROOT / "docs/research/m2-map-refresh-506.md"
check(NOTE.exists(), "refresh note exists")
note = read(NOTE) if NOTE.exists() else ""

# Cited local files must exist.
CITED = [
    "docs/research/joint-input-linear-goal-506.md",
    "docs/research/list-completeness-map-v2-506.md",
    "docs/research/m2-uab-status-506.md",
    "docs/research/m2-gap-map-506.md",
    "docs/research/length-ordered-tournament-506.md",
    "docs/research/contest-residuals-beyond-506.md",
    "docs/research/bl-contest-residual-506.md",
    "docs/research/near-twin-residual-506.md",
    "docs/research/uniform-near-twin-contest-506.md",
    "docs/research/bl-logclose-orbit-506.md",
    "docs/research/tournament-bl-logsep-506.md",
    "docs/research/bl-neartwin-g02-obstruction-506.md",
    "docs/research/bl-neartwin-g02-obstruction-506-audit.md",
    "docs/research/bl-neartwin-g02-chicontract-506.md",
    "docs/research/bl-neartwin-g02-chicontract-506-audit.md",
    "docs/research/bl-balanced-33-l72-search-506.md",
    "docs/research/bl-balanced-33-l72-search-506-audit.md",
    "docs/research/bl-balanced-23-l60-search-506.md",
    "docs/research/bl-balanced-23-l60-search-506-audit.md",
    "docs/research/bl-neartwin-g02-ratio-scan-506.md",
    "docs/research/bl-neartwin-g02-ratio-scan-506-audit.md",
    "docs/research/verify_506_m2_map_refresh.py",
]
for rel in CITED:
    check((ROOT / rel).exists(), f"cited file exists: {rel}")

# Key source identifiers / anchors.
v2 = read(ROOT / "docs/research/list-completeness-map-v2-506.md")
for needle in [
    "U(a)",
    "U(b)",
    "Proposition SPREAD",
    "Theorem M2-C",
    "F_min",
    "SHADOW",
    "SAMECTX",
    "BAL",
    "TWO",
    "O2",
    "HIGH-P",
    "SPREAD2",
    "H_NP0",
    "H_FM",
    "H_RMs",
    "H_RMm",
]:
    check(has(v2, needle), f"v2 map contains: {needle}")

uab = read(ROOT / "docs/research/m2-uab-status-506.md")
for needle in [
    "U(a)",
    "U(b)",
    "no new theorem, no closure claim, no label change",
    "milestone 2 is not claimed closed",
    "Theorem M2-C remains conditional",
]:
    check(has(uab, needle), f"m2-uab-status contains: {needle}")

scope = read(ROOT / "docs/research/joint-input-linear-goal-506.md")
for needle in ["1/20", "O(nL)", "Scope lock"]:
    check(has(scope, needle), f"scope lock contains: {needle}")

lo = read(ROOT / "docs/research/length-ordered-tournament-506.md")
check(has(lo, "Theorem LO-F"), "length-ordered-tournament contains Theorem LO-F")

for path, needle, label in [
    ("docs/research/bl-neartwin-g02-obstruction-506.md", "A-count projection", "g0 obstruction"),
    ("docs/research/bl-neartwin-g02-chicontract-506.md", "constant-factor", "g0 chicontract"),
    ("docs/research/bl-balanced-33-l72-search-506.md", "L=72", "33-l72 search"),
    ("docs/research/bl-balanced-23-l60-search-506.md", "L=60", "23-l60 search"),
    ("docs/research/bl-neartwin-g02-ratio-scan-506.md", "ratio scan", "g0 ratio scan"),
    ("docs/research/contest-residuals-beyond-506.md", "Family I", "contest residuals"),
    ("docs/research/contest-residuals-beyond-506.md", "Family II", "contest residuals"),
    ("docs/research/near-twin-residual-506.md", "Theorem R", "near-twin residual"),
    ("docs/research/bl-logclose-orbit-506.md", "near-period orbit of log-close rivals", "logclose orbit"),
]:
    check(has(read(ROOT / path), needle), f"{label} contains: {needle}")

# Note must keep conservative markers.
for needle in [
    "no new theorem, no closure claim, no label change",
    "No U(a)/U(b) label change is forced",
    "Milestone 2 is not claimed closed",
    "Theorem M2-C remains conditional",
    "obstruction-shaped",
    "default: no label changes",
]:
    check(has(note, needle), f"refresh note contains: {needle}")

# Note must name the newly merged notes.
for needle in [
    "bl-neartwin-g02-obstruction-506.md",
    "bl-neartwin-g02-chicontract-506.md",
    "bl-balanced-33-l72-search-506.md",
    "bl-balanced-23-l60-search-506.md",
    "bl-neartwin-g02-ratio-scan-506.md",
    "m2-uab-status-506.md",
    "list-completeness-map-v2-506.md",
]:
    check(has(note, needle), f"refresh note mentions: {needle}")

# The note should state no boundary change for each listed note.
check(note.count("No (default).") >= 5, "refresh note marks each listed note as no label change")
check("No U(a) change; no U(b) boundary/resolution change." in note or "No U(a)/U(b) boundary change." in note,
      "refresh note states no U(a)/U(b) boundary change")

print(f"verify_506_m2_map_refresh: {N_CHECKS} checks, {len(FAILS)} failures")
for f in FAILS:
    print(f"  FAIL: {f}")
raise SystemExit(1 if FAILS else 0)
