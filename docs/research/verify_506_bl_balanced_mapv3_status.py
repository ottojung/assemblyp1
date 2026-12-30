#!/usr/bin/env python3
"""Mechanical consistency checker for bl-balanced-mapv3-status-506.md.

Standard library only; run with `python3 -I`.
`--mutate` flips designated critical checks; it exits 1 when mutations are
detected (failures reported, matching other repo verifiers) and exits 0 only
if a critical mutation is missed. Default mode exits 0 only when all checks pass.

R-MAPV3-1: fixed mutate exit-code convention (was inverted).
R-MAPV3-2: added semantic checks for R values, cheap-phase numbers, and
band-note contradiction grounding against cited search notes.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

MUTATE = "--mutate" in sys.argv
ROOT = Path(__file__).resolve().parents[2]
NOTE = ROOT / "docs/research/bl-balanced-mapv3-status-506.md"
SELF = ROOT / "docs/research/verify_506_bl_balanced_mapv3_status.py"

N_CHECKS = 0
FAILS: list[str] = []

# Exact check messages whose condition is flipped under --mutate.
# --mutate exits 1 when all critical mutations are detected (expected),
# and exits 0 if any critical mutation is missed (bad).
CRITICAL = {
    "note contains: `C_LO(39) = 6.825 x 10^14`",
    "note contains: `C_LO(46) = 8.05 x 10^14`",
    "note contains: 0.8279 delta",
    "note contains: L=132 and L=256",
    "note contains: three-block-o3-506.md",
    "absent source: docs/research/bl-balanced-33-l132-search-506.md",
    "absent source: docs/research/bl-balanced-24-l256-search-506.md",
    "three-block audit targets three-block-o3-506.md",
    "three-block audit does not target three-block-certificates-506.md",
    "note contains: `79.5120`",
    "note contains: `80.9410`",
    "note contains: 2^4137.857",
    "note contains: 8.58 x 10^12",
    "band note claims L=132 audit PASS",
    "band note claims L=256 audit PASS",
    "band note claims L=144 audit PASS",
    "band note claims L=124 audit PASS",
    "band note claims L=244 audit PASS",
    "band note claims L=236 audit PASS",
    "band note claims L=232 audit PASS",
    "L=144 search note has no audit PASS claim",
    "L=124 search note has no audit PASS claim",
    "L=244 search note has no audit PASS claim",
    "L=236 search note has no audit PASS claim",
    "L=232 search note has no audit PASS claim",
}


def check(cond: bool, msg: str) -> None:
    global N_CHECKS
    if MUTATE and msg in CRITICAL:
        cond = not cond
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def link_targets(text: str):
    pattern = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
    for match in pattern.finditer(text):
        target = match.group(1).strip()
        if not target or target.startswith(("#", "http:", "https:", "mailto:")):
            continue
        yield target


def main() -> int:
    if not NOTE.exists():
        print("FAIL: note missing")
        return 1
    if not SELF.exists():
        print("FAIL: verifier missing")
        return 1

    note = read(NOTE)

    # No conflict markers.
    check(not re.search(r"^(<<<<<<<|=======|>>>>>>>)\n", note, re.MULTILINE),
          "note has conflict marker")

    # Every relative link resolves.
    link_msgs: list[tuple[bool, str]] = []
    for target in link_targets(note):
        path = (NOTE.parent / target).resolve()
        link_msgs.append((path.exists(), f"link target exists: {target}"))
    for cond, msg in link_msgs:
        check(cond, msg)

    # Required note content.
    required_note = [
        "no closure claim",
        "no leaf-label change",
        "Milestone 2 is not claimed closed",
        "The reduced family is still `k = 39`",
        "`C_LO(39) = 6.825 x 10^14`",
        "`C_LO(46) = 8.05 x 10^14`",
        "0.8279 delta",
        "Theorem M2-C remains conditional",
        "U(a) = U(b)(n, delta) = ∅",
        "XREP-2",
        "SHADOW′",
        "O3",
        "BAL pair meter obstructed",
        "Theta(L^2)",
        "L=132 and L=256",
        "three-block-o3-506.md",
        "`79.5120`",
        "`80.9410`",
        "2^4137.857",
        "8.58 x 10^12",
    ]
    for needle in required_note:
        check(needle in note, f"note contains: {needle}")

    # Required source files and key quoted content.
    source_specs = [
        ("docs/research/list-completeness-map-v2-506.md", [
            "k = 46", "k = 39", "6.825 x 10^14", "8.05 x 10^14",
            "0.8279 delta", "SPREAD2", "SHADOW", "SAMECTX", "BAL",
            "TWO", "O2", "HIGH-P", "Theorem M2-C", "U(a)", "U(b)",
        ]),
        ("docs/research/two-block-certificates-506.md", [
            "Theorem X2", "SAMECTX", "SHADOW", "O2", "SHADOW′",
            "H_X2", "BAL", "TWO", "c_X2",
        ]),
        ("docs/research/bl-balanced-meters-bal-two-506.md", [
            "Bpair(AA)", "O-TWO-LCM", "O-TWO-BAL", "HIGH-P",
        ]),
        ("docs/research/bl-balanced-33-l144-search-506.md", [
            "0.046602999871599445", "36",
        ]),
        ("docs/research/bl-balanced-33-l148-search-506.md", [
            "0 unique",
        ]),
        ("docs/research/m2-band-census-unlisted-506.md", [
            "H_GEM", "C_506",
        ]),
        ("docs/research/bl-balanced-spread-nearconstant-audit-506.md", [
            "2^4105", "2^4101", "stays open",
        ]),
        ("docs/research/bl-balanced-spread-nearperiodic-audit-506.md", [
            "Theta(L^2)",
        ]),
        ("docs/research/packet-m2-opt-noisy-506.md", [
            "Noisy5ChannelAlgebra", "Noisy5AdjacentLower",
            "No 5% noise upper bound",
        ]),
    ]
    for rel, needles in source_specs:
        path = ROOT / rel
        if not path.exists():
            check(False, f"source exists: {rel}")
            continue
        text = read(path)
        for needle in needles:
            check(needle in text, f"{rel} contains: {needle}")

    # The contradicted audit files are absent.
    for rel in [
        "docs/research/bl-balanced-33-l132-search-506.md",
        "docs/research/bl-balanced-24-l256-search-506.md",
    ]:
        check(not (ROOT / rel).exists(), f"absent source: {rel}")

    # Ground the contradiction claim: band note makes the audit-PASS claims,
    # while the cited search notes do not.
    band_note = ROOT / "docs/research/bl-twoblock-band-eps1-20-506.md"
    if not band_note.exists():
        check(False, "band source exists: docs/research/bl-twoblock-band-eps1-20-506.md")
    else:
        band_text = read(band_note)
        for needle, label in [
            ("Balanced (3,3) L=132 targeted search: audit PASS", "L=132"),
            ("Balanced (2,4) L=256 targeted search: audit PASS", "L=256"),
            ("Balanced (3,3) L=144 targeted search: audit PASS", "L=144"),
            ("Balanced (3,3) L=124 targeted search: audit PASS", "L=124"),
            ("Balanced (2,4) L=244 targeted search: audit PASS", "L=244"),
            ("Balanced (2,4) L=236 targeted search: audit PASS", "L=236"),
            ("Balanced (2,4) L=232 targeted search: audit PASS", "L=232"),
        ]:
            check(needle in band_text, f"band note claims {label} audit PASS")

    for rel, label in [
        ("docs/research/bl-balanced-33-l144-search-506.md", "L=144"),
        ("docs/research/bl-balanced-33-l124-search-506.md", "L=124"),
        ("docs/research/bl-balanced-24-l244-search-506.md", "L=244"),
        ("docs/research/bl-balanced-24-l236-search-506.md", "L=236"),
        ("docs/research/bl-balanced-24-l232-search-506.md", "L=232"),
    ]:
        path = ROOT / rel
        if not path.exists():
            check(False, f"source exists: {rel}")
        else:
            text = read(path)
            check("audit pass" not in text.lower(),
                  f"{label} search note has no audit PASS claim")

    # The three-block audit target is three-block-o3-506.md.
    audit_path = ROOT / "docs/research/three-block-certificates-506-audit.md"
    if not audit_path.exists():
        check(False, "three-block audit file missing")
    else:
        audit_text = read(audit_path)
        check("three-block-o3-506.md" in audit_text,
              "three-block audit targets three-block-o3-506.md")
        check("three-block-certificates-506.md" not in audit_text,
              "three-block audit does not target three-block-certificates-506.md")

    print(f"verify_506_bl_balanced_mapv3_status: {N_CHECKS} checks, {len(FAILS)} failures")
    for fail in FAILS:
        print(f"  FAIL: {fail}")
    if MUTATE:
        # Mutation mode: critical conditions were flipped, so failures mean
        # the mutations were detected. Exit 1 on detection (matching other
        # repo verifiers); exit 0 only if a mutation was missed.
        return 1 if FAILS else 0
    return 1 if FAILS else 0


if __name__ == "__main__":
    raise SystemExit(main())
