#!/usr/bin/env python3
"""Verify the F1 repair for two-block-certificates-506.md (issue #506 M2).

Checks that the h>2L truth-cases section no longer contains the unsupported
exhaustiveness overclaim, while retaining the explicitly witnessed facts.
Stdlib only.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NOTE = ROOT / "docs/research/two-block-certificates-506.md"
REPAIR = ROOT / "docs/research/two-block-certificates-repair-506.md"


def main() -> int:
    note = NOTE.read_text(encoding="utf-8")
    repair = REPAIR.read_text(encoding="utf-8")

    checks: list[tuple[str, bool]] = []

    # Locate the target section.
    start = note.find("### Truth cases for h above about 2L (full regime)")
    end = note.find("\n---\n\nOracle runs at", start)
    checks.append(("target section present", start != -1 and end != -1 and end > start))
    section = note[start:end] if start != -1 and end != -1 else ""

    # F1 overclaim strings must be absent from the repaired section.
    forbidden = [
        "only truth subtypes",
        "exact certified subclasses",
        "The four witness types above (`SAMECTX`, `SHADOW`, `SHADOW′`, `O2`) are the exact certified subclasses",
    ]
    for s in forbidden:
        checks.append((f"forbidden absent: {s[:60]}", s not in section))

    # Repaired boundary wording must be present.
    required = [
        "explicitly witnessed** examples",
        "not** claimed to be exhaustive over `C_506(L) ∩ {h > 2L}`",
        "Known remaining/open cases (not an exhaustive partition):",
        "Witnessed certified examples for h > 2L (not exhaustive):",
        "No claim is made that these are the only certified subclasses of `C_506(L)` with `h > 2L`.",
    ]
    for s in required:
        checks.append((f"required present: {s[:60]}", s in section))

    # Supported witness facts must remain.
    witness_facts = [
        "| `SAMECTX` | `h >> 2L` (e.g. `h = 7724` at `L = 1000`) | 40 | 8000 | full | **end patterns** | 62 end-pattern certificates; ISO holds; outside `H_RM` by (R1) |",
        "| `SHADOW` | `h > 2L` but marginal (e.g. `h = 6603` at `L = 1000`) | 39 | 8000 | full | **two-block pattern** `(offset 378, span 621)` | Separates the long run `A^{998}C` from the shadowed medium run `A^{~500}C`; end-pattern count 2 (shadowed match); ISO fails harmlessly |",
        "| `SHADOW′` | `h > 2L` with ISO-breaking variant (e.g. `h = 6603` at `L = 1000`) | 39 | 8000 | full | **two-block refutation** | All windows have contiguous certificates; the false head `A^{998}G` is refuted by `(offset 378, span 621)` of count 0; ISO fails |",
        "| `O2` | `h > 2L` (e.g. `h = 7000` at `L = 1000`) | 39 | 8000 | full | **end patterns** | 204 end-pattern certificates; (W1) holds; outside `H_RM` by (R1) |",
        "certificates/refutations are recounted in §6 and verified by the verifier block [H]",
    ]
    for s in witness_facts:
        checks.append((f"witness fact present: {s[:60]}", s in section))

    # Known remaining/open case labels remain (not claimed exhaustive).
    remaining = [
        "Band-type truths",
        "O3-type truths",
        "Meter-dominated truths",
        "Unrefutable false heads",
        "Lemma B1 and Witness B2",
        "Proposition MB",
    ]
    for s in remaining:
        checks.append((f"remaining case present: {s}", s in section))

    # Repair note documents the boundary.
    repair_required = [
        "F1 overclaim (repaired)",
        "not** claimed to be exhaustive",
        "No exhaustive classification of `C_506(L) ∩ {h > 2L}`",
        "M2 remains open",
    ]
    for s in repair_required:
        checks.append((f"repair note: {s[:60]}", s in repair))

    ok = all(v for _, v in checks)
    for name, v in checks:
        print(f"{'OK' if v else 'FAIL'}  {name}")
    print(f"{'PASS' if ok else 'FAIL'}  {sum(v for _,v in checks)}/{len(checks)} checks")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
