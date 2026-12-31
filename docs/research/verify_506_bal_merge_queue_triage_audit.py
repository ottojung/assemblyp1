#!/usr/bin/env python3
"""Verify the BAL merge-queue triage audit note (#506 M2).

Stdlib only. Checks required sections/markers exist.
"""
from __future__ import annotations

from pathlib import Path
import sys

NOTE = Path(__file__).with_name("bal-merge-queue-triage-506-audit.md")

REQUIRED = [
    "# BAL merge queue triage audit (#506 M2)",
    "## Scope lock",
    "## Method",
    "## Branch triage (promising / PASS-audited candidates)",
    "## Verifier runs (this packet)",
    "## Conclusion",
    "## Ledger",
    "Base: `origin/optimal-noisy`",
    "No merge performed.",
    "No M2 closure claim.",
    "origin/research/506-s51-baltwometersaudit-20261225",
    "origin/research/506-s51-m2balmeter-20261226",
    "OK: 347 checks passed (blocks A B C H L)",
    "OK: 82 checks passed (5 blocks: A B C D E)",
    "recommendation",
    "hold",
    "byte-identically",
]


def main() -> int:
    if not NOTE.exists():
        print(f"FAIL: missing note: {NOTE}")
        return 1
    text = NOTE.read_text(encoding="utf-8")
    missing = [marker for marker in REQUIRED if marker.lower() not in text.lower()]
    if missing:
        print("FAIL: missing required markers:")
        for marker in missing:
            print(f"  - {marker}")
        return 1
    # basic structural sanity: table has header separator
    if "|---" not in text:
        print("FAIL: missing markdown table separator")
        return 1
    print(f"OK: {NOTE.name} contains required sections/markers ({len(REQUIRED)} checks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
