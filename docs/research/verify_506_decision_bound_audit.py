#!/usr/bin/env python3
"""Fail-closed audit checks for the #506 M2 decision-bound packet.

Confirms:
- the target verifier passes (extracted from the audited commit or supplied dir);
- the target note/verifier contain the claimed scope markers;
- the audit note records the concrete FAIL findings.

This is an audit verifier, not a proof and not a closure claim.
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT_NOTE = ROOT / "docs/research/decision-bound-506-20261231-audit.md"
TARGET_NOTE_NAME = "docs/research/decision-bound-506-20261231.md"
TARGET_VERIFIER_NAME = "docs/research/verify_506_decision_bound.py"
TARGET_COMMIT = "149395ddb6f0c3ff52a2ae306cde98add92bba86"
ALT_REPO = Path("/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo")


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def need(text: str, marker: str, ctx: str, problems: list[str]) -> None:
    if marker not in text:
        problems.append(f"missing marker in {ctx}: {marker!r}")


def load_target_files() -> tuple[str, str]:
    # Prefer explicit --target-dir.
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "--target-dir":
        d = Path(args[1])
        return read(d / TARGET_NOTE_NAME), read(d / TARGET_VERIFIER_NAME)
    # Try local alternate repo (where the audited commit was inspected).
    if ALT_REPO.exists():
        note = subprocess.run(
            ["git", "-C", str(ALT_REPO), "show", f"{TARGET_COMMIT}:{TARGET_NOTE_NAME}"],
            check=True, capture_output=True, text=True,
        ).stdout
        verifier = subprocess.run(
            ["git", "-C", str(ALT_REPO), "show", f"{TARGET_COMMIT}:{TARGET_VERIFIER_NAME}"],
            check=True, capture_output=True, text=True,
        ).stdout
        return note, verifier
    # Try current repo object store.
    note = subprocess.run(
        ["git", "-C", str(ROOT), "show", f"{TARGET_COMMIT}:{TARGET_NOTE_NAME}"],
        check=True, capture_output=True, text=True,
    ).stdout
    verifier = subprocess.run(
        ["git", "-C", str(ROOT), "show", f"{TARGET_COMMIT}:{TARGET_VERIFIER_NAME}"],
        check=True, capture_output=True, text=True,
    ).stdout
    return note, verifier


def run_target_verifier(verifier_text: str) -> str:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "verify_506_decision_bound.py"
        p.write_text(verifier_text, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-I", str(p)],
            capture_output=True, text=True, check=False,
        )
    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise SystemExit(f"target verifier failed unexpectedly:\n{out}")
    return out.strip()


def main() -> None:
    problems: list[str] = []
    if not AUDIT_NOTE.exists():
        raise SystemExit(f"missing audit note: {AUDIT_NOTE}")
    audit = read(AUDIT_NOTE)

    # Audit note must record fail-closed verdict and key findings.
    for marker in [
        "FAIL (fail-closed)",
        "epsilon=1/20 only",
        "No milestone-2 closure claim",
        "fixed-alignment / mixture mismatch",
        "N_A <= C * N*(B,L,delta)",
        "O(nL)",
        "Mutation: ... --mutate (fails as expected, no --mutate implementation)",
        "exits 0",
        "OK: 3961 checks passed",
        "joint-input-linear-goal-506.md",
    ]:
        need(audit, marker, "audit note", problems)

    try:
        target_note, target_verifier = load_target_files()
    except Exception as e:
        problems.append(f"could not load target packet files: {e}")
        target_note, target_verifier = "", ""

    if target_verifier:
        out = run_target_verifier(target_verifier)
        if out != "OK: 3961 checks passed":
            problems.append(f"target verifier unexpected output: {out!r}")
        # The note's mutate claim is false: script ignores args.
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "verify_506_decision_bound.py"
            p.write_text(target_verifier, encoding="utf-8")
            proc = subprocess.run([sys.executable, "-I", str(p), "--mutate"], capture_output=True, text=True)
        mout = ((proc.stdout or "") + (proc.stderr or "")).strip()
        if proc.returncode == 0:
            # This confirms the audit finding (mutate does NOT fail). Record as checked.
            pass
        else:
            problems.append(f"expected --mutate to be ignored/exit 0 (audit finding), got rc={proc.returncode}: {mout!r}")

    if target_note:
        for marker in [
            "epsilon=1/20",
            "No closure of the epsilon=1/20 singleton fibre case as a whole",
            "No general lower bound claim",
            "no other noise rates",
            "No `sorry`/`admit`/`axiom` claims",
            "joint-input-linear-goal-506.md",
        ]:
            need(target_note, marker, "target note", problems)
        # The problematic claims must still be present for this audit to apply.
        for marker in [
            "N_A <= C * N*(B,L,delta)",
            "worst-case word-RAM O(nL)",
            "fails as expected, no --mutate implementation",
        ]:
            need(target_note, marker, "target note (audited claim)", problems)

    if problems:
        print("FAIL: decision-bound audit verifier")
        for p in problems:
            print(f"- {p}")
        raise SystemExit(1)

    print("OK: decision-bound audit verifier passed (target verifier reproduced; audit markers present; fail-closed findings recorded)")


if __name__ == "__main__":
    main()
