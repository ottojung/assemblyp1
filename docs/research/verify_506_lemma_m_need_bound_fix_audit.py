#!/usr/bin/env python3
"""Audit verifier for the Lemma M need-bound corrected packet (#506 M2).

Checks the audit note/target packet consistency and rechecks the arithmetic
fact. No M2 closure claim.
Run with:
  python3 -I docs/research/verify_506_lemma_m_need_bound_fix_audit.py
"""
from __future__ import annotations

import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT_NOTE = ROOT / "docs/research/506-lemma-m-need-bound-lean-ready-506-fix-audit.md"
TARGET_NOTE = ROOT / "docs/research/506-lemma-m-need-bound-lean-ready-506-fix.md"
TARGET_VERIFIER = ROOT / "docs/research/verify_506_lemma_m_need_bound_fix.py"
TARGET_WORKTREE = Path("/mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemma_m_lean_fix_506")
TARGET_NOTE_EXTERNAL = TARGET_WORKTREE / "docs/research/506-lemma-m-need-bound-lean-ready-506-fix.md"
TARGET_VERIFIER_EXTERNAL = TARGET_WORKTREE / "docs/research/verify_506_lemma_m_need_bound_fix.py"


def ceil_log2(h: int) -> int:
    assert h >= 2
    return (h - 1).bit_length()


def need(h: int) -> int:
    return 2 * h + h * ceil_log2(h) + 1


def read(path: Path) -> str:
    assert path.exists(), f"missing: {path}"
    return path.read_text(encoding="utf-8")


def resolve_target() -> tuple[Path, Path]:
    if TARGET_NOTE.exists() and TARGET_VERIFIER.exists():
        return TARGET_NOTE, TARGET_VERIFIER
    return TARGET_NOTE_EXTERNAL, TARGET_VERIFIER_EXTERNAL


def check_arithmetic() -> None:
    for h in range(2, 5000):
        clog = ceil_log2(h)
        assert 2 ** (clog - 1) < h <= 2 ** clog
        n = need(h)
        hf = math.factorial(h)
        assert hf <= h ** h
        assert h ** h <= 2 ** (h * clog)
        assert (4 ** h) * hf < 2 ** n
    # Larger symbolic checks.
    for h in [5000, 20000, 100000, 10**6]:
        clog = ceil_log2(h)
        n = need(h)
        assert 2 ** (clog - 1) < h <= 2 ** clog
        assert 2 * h + h * clog < n
        lhs_log2 = 2 * h + math.lgamma(h + 1) / math.log(2)
        assert lhs_log2 < n


def check_note_markers(note: str) -> None:
    required = [
        "PASS (defensible)",
        "No M2 closure claim",
        "no `.lean` file",
        "local Lemma M support fact",
        "4^h * h! < 2^need(h)",
        "need(h) = 2*h + h*ceil(log2 h) + 1",
        "tournament-bgl-506.md",
        "C1 (provenance pointer)",
        "C2 (uncompiled candidate hygiene)",
        "C3 (mutation exit wording)",
    ]
    for marker in required:
        assert marker in note, f"missing audit marker: {marker}"
    forbidden = [
        "M2 closed",
        "closes milestone 2",
        "Lean-checked",
        "typechecked",
    ]
    for marker in forbidden:
        assert marker.lower() not in note.lower(), f"forbidden closure/Lean claim: {marker}"


def check_target_note(note: str) -> None:
    required = [
        "no M2 closure claim",
        "No `.lean` file added",
        "not compiled",
        "Lean candidate, not compiled",
        "Lemma M",
        "need(h) = 2*h + h*ceil(log2 h) + 1",
        "4^h * h! < 2^need(h)",
        "tournament-bgl-506.md",
    ]
    for marker in required:
        assert marker in note, f"missing target marker: {marker}"
    forbidden = [
        "closes M2",
        "milestone 2 is closed",
        "compiled and typechecked",
        "proof checked in Lean",
    ]
    for marker in forbidden:
        assert marker.lower() not in note.lower(), f"forbidden target claim: {marker}"


def check_target_verifier_runs(verifier: Path) -> None:
    proc = subprocess.run(
        [sys.executable, "-I", str(verifier)],
        cwd=str(verifier.parents[2]),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "OK" in proc.stdout, proc.stdout + proc.stderr

    proc_mut = subprocess.run(
        [sys.executable, "-I", str(verifier), "--mutate"],
        cwd=str(verifier.parents[2]),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_mut.returncode == 1, proc_mut.stdout + proc_mut.stderr
    out = proc_mut.stdout + proc_mut.stderr
    assert "MUTATION FAIL: missing 2*h" in out, out
    assert "MUTATION FAIL: floor-log step breaks" in out, out


def check() -> None:
    audit = read(AUDIT_NOTE)
    check_note_markers(audit)

    target_note_path, target_verifier_path = resolve_target()
    target_note = read(target_note_path)
    target_verifier = read(target_verifier_path)
    check_target_note(target_note)
    check_arithmetic()
    check_target_verifier_runs(target_verifier_path)

    # The corrected packet must not add a Lean file; the candidate is only an uncompiled block.
    lower = target_note.lower()
    assert ("no `.lean` file added" in lower) or ("does **not** add a `.lean` file" in lower), "missing no-lean-file claim"
    # Historical mention of the old file is allowed; the actual file must not exist.
    lean_candidate = target_note_path.parent.parent / "FormalProofs" / "LemmaMNeedBound506.lean"
    assert not lean_candidate.exists(), f"unexpected Lean file present: {lean_candidate}"

    print("OK")


def mutate() -> None:
    # If we wrongly accept a closure claim, that should be detected.
    bad = "This closes M2."
    try:
        check_target_note(bad)
    except AssertionError:
        print("MUTATION FAIL: closure claim detected")
        sys.exit(1)
    print("MUTATION UNDETECTED: closure claim")
    sys.exit(1)


if __name__ == "__main__":
    if "--mutate" in sys.argv:
        mutate()
    check()
