#!/usr/bin/env python3
"""Finite verifier for the 2026-12-26 part-3 audit claims (506).

Checks mechanical audit claims against the target (uncommitted) part-3 draft:
  - B=L noisy formal-guard theorem/label present with scope/no-overclaim strings;
  - section cites all five B=L LeanProof names;
  - ledger row for thm-noisy-formal-guard exists and cites all five;
  - the five cited Lean declarations exist in AssemblyP1 sources;
  - no forbidden overclaim strings.
Reports the draft-note stray EOF/echo-done hygiene finding (non-fatal status line).
Use --mutate to confirm the verifier fails on a broken mutant.
"""
from __future__ import annotations

import argparse
import os
import re
import tempfile
from pathlib import Path

DEFAULT_TARGET = Path("/mnt/slow-drive/workspace/assemblyp1-session51-20261223/papersec8-part3")

SECTION_REL = Path("paper/sections/08-algorithmic-complexity.tex")
LEDGER_REL = Path("paper/sections/b-epistemic-ledger.tex")
DRAFT_REL = Path("docs/research/paper-section8-noisy-draft-506.md")

REQUIRED_SECTION = [
    r"\subsection{Formalized word-RAM guard at $\varepsilon=1/20$, $B=L$}",
    r"\label{subsec:noisy-formal-guard}",
    r"\label{thm:noisy-formal-guard}",
    "progress report on milestone~3, not its",
    "completion, and it does not remove the conditional status of",
    r"The capstone still requires $B=L$",
    r"for $B>L$ the existence of a feasible",
    "remains the open milestone-2 upper bound.",
    "do not",
    "claim that milestone~3 is complete",
    "or any general lower bound",
    r"in the special case $B=L$",
]
FORBIDDEN_SECTION = [
    "completes milestone 3",
    "for all $B\\ge L$ the guard",
    "general lower bound is proved",
    "other noise rates are handled",
]
FIVE_REFS = [
    ("Noisy5BLGuardCapstone", "e43_guardSampleSize_general"),
    ("Noisy5BLGuardSampleSize", "sampleSize_le_const_mul_Nstar5"),
    ("Noisy5BLGuardSampleSize", "guardSample_le_const_mul_Nstar5"),
    ("Noisy5BLGuardSampleSize", "exists_feasible5"),
    ("Noisy5BLGuardSampleSize", "feasible5_sampleSize"),
]


def read(p: Path) -> str:
    return p.read_text(encoding="utf-8")


def lean_decl_exists(lean_root: Path, module: str, decl: str) -> bool:
    candidates = list(lean_root.rglob("*.lean"))
    mod_file = None
    for p in candidates:
        rel = p.relative_to(lean_root).with_suffix("")
        modname = ".".join(rel.parts)
        if modname == module or modname.endswith("." + module):
            mod_file = p
            break
    if mod_file is None:
        return False
    text = read(mod_file)
    pat = re.compile(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+"
                     + re.escape(decl) + r"\b")
    if pat.search(text):
        return True
    name = decl.split(".")[-1]
    if name != decl:
        pat2 = re.compile(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+)*"
                          r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+"
                          + re.escape(name) + r"\b")
        return bool(pat2.search(text))
    return False


def ledger_row(text: str, label: str) -> str:
    lines = text.splitlines()
    # find the line containing label, then capture forward until row terminator
    start = None
    for i, line in enumerate(lines):
        if label in line:
            start = i
            break
    if start is None:
        return ""
    # capture backward to include row start (optional) and forward to \\
    block = []
    # go backward to previous blank/addlinespace/midrule line
    j = start
    while j > 0 and not lines[j-1].strip().startswith(r'\addlinespace') and not lines[j-1].strip().startswith(r'\midrule'):
        j -= 1
        if lines[j].strip() == '':
            j += 1
            break
    for k in range(j, len(lines)):
        block.append(lines[k])
        if lines[k].rstrip().endswith('\\\\'):
            break
    return '\n'.join(block)


def mutate(section: str, ledger: str, draft: str) -> tuple[str, str, str]:
    # break a real substantive property (remove a cited LeanProof name)
    bad_section = section.replace("e43_guardSampleSize_general", "e43_guardSampleSize_general_MUT", 1)
    return bad_section, ledger, draft


def norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s)


def check(target: Path) -> list[str]:
    errors: list[str] = []
    section = read(target / SECTION_REL)
    ledger = read(target / LEDGER_REL)
    draft = read(target / DRAFT_REL)
    lean_root = target / "AssemblyP1"
    section_n = norm_ws(section)

    for needle in REQUIRED_SECTION:
        if needle not in section and norm_ws(needle) not in section_n:
            errors.append(f"section missing required string: {needle}")
    for needle in FORBIDDEN_SECTION:
        if needle.lower() in section.lower() or norm_ws(needle).lower() in section_n.lower():
            errors.append(f"section contains forbidden overclaim string: {needle}")

    for mod, decl in FIVE_REFS:
        ref = r"\LeanProof{" + mod + "}{" + decl + "}"
        if ref not in section:
            errors.append(f"section missing LeanProof {mod}.{decl}")
        if not lean_decl_exists(lean_root, mod, decl):
            errors.append(f"Lean declaration missing: {mod}.{decl}")

    row = ledger_row(ledger, "thm-noisy-formal-guard")
    if not row:
        errors.append("ledger missing thm-noisy-formal-guard row")
    else:
        for mod, decl in FIVE_REFS:
            ref = r"\LeanProof{" + mod + "}{" + decl + "}"
            if ref not in row:
                errors.append(f"ledger row missing LeanProof {mod}.{decl}")
        if "kernel" not in row.lower():
            errors.append("ledger row missing kernel status")

    # hygiene finding (reported but treated as an audit finding to confirm)
    lines = draft.rstrip("\n").splitlines()
    if len(lines) >= 2 and lines[-2:] == ["EOF", "echo done"]:
        print("NOTE: audit finding confirmed: draft note ends with stray EOF/echo done lines")
    else:
        print("NOTE: draft note stray EOF/echo done lines not present (repaired or different)")

    return errors


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", type=Path, default=DEFAULT_TARGET)
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        target = args.target
        section = read(target / SECTION_REL)
        ledger = read(target / LEDGER_REL)
        draft = read(target / DRAFT_REL)
        ms, ml, md = mutate(section, ledger, draft)
        with tempfile.TemporaryDirectory() as td:
            t = Path(td)
            (t / SECTION_REL).parent.mkdir(parents=True, exist_ok=True)
            (t / LEDGER_REL).parent.mkdir(parents=True, exist_ok=True)
            (t / DRAFT_REL).parent.mkdir(parents=True, exist_ok=True)
            (t / SECTION_REL).write_text(ms, encoding="utf-8")
            (t / LEDGER_REL).write_text(ml, encoding="utf-8")
            (t / DRAFT_REL).write_text(md, encoding="utf-8")
            os.symlink(target / "AssemblyP1", t / "AssemblyP1")
            errs = check(t)
        if errs:
            print("verify_506_paper_section8_part3_audit.py --mutate: FAIL (expected)")
            return 0
        print("verify_506_paper_section8_part3_audit.py --mutate: PASS (unexpected)")
        return 1

    errors = check(args.target)
    if errors:
        for e in errors:
            print(f"ERROR: {e}")
        return 1
    print("paper Section 8 part 3 audit verification: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
