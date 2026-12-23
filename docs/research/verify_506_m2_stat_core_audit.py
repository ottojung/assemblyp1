#!/usr/bin/env python3
"""Independent audit verifier for docs/research/m2-stat-core-506.md.

No code reuse from verify_506_m2_stat_core.py. Standard library only.
Checks:
  - required sections/ledger fields and scope-lock tokens are present exactly;
  - key repaired claims are present and stale false claims are absent;
  - cited gap-map entries exist and carry the claimed labels/status snippets;
  - cited source notes exist;
  - composition3 Theorem 3.1'' / Proposition 5.1'' conditional claims match
    the source note in the required repaired form;
  - no false "proved statistical target" / "milestone 2 complete" claim.
This is a mechanical/documentary audit verifier, not a proof checker.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NOTE = ROOT / "m2-stat-core-506.md"
GAP = ROOT / "m2-gap-map-506.md"
COMP = ROOT / "composition3-promise-506.md"
COMP_AUDIT = ROOT / "composition3-audit-506.md"


def read(p: Path) -> str:
    if not p.is_file():
        raise SystemExit(f"FAIL: missing {p}")
    return p.read_text(encoding="utf-8")


def must(name: str, cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"FAIL: {name}: {msg}")
    print(f"ok: {name}")


def find_entry(gap: str, eid: str) -> str:
    m = re.search(rf"^ENTRY {re.escape(eid)}\s*$", gap, re.MULTILINE)
    must(f"gap-has-{eid}", bool(m), f"ENTRY {eid} not found")
    start = m.start()
    m2 = re.search(r"^ENTRY [A-Z0-9]+\s*$|^## 3\. Open leaves\s*$", gap[m.end():], re.MULTILINE)
    end = m.end() + (m2.start() if m2 else len(gap) - m.end())
    return gap[start:end]


def entry_field(block: str, field: str) -> str:
    m = re.search(rf"^{re.escape(field)}:\s*(.*)$", block, re.MULTILINE)
    return m.group(1).strip() if m else ""


def entry_status(block: str) -> str:
    m = re.search(r"STATUS:\s*<<(.*?)>>", block, re.DOTALL)
    return re.sub(r"\s+", " ", m.group(1)).strip() if m else ""


def check_note() -> None:
    note = read(NOTE)
    for heading in [
        "## 1. Main question: is the statistical target known to be reachable?",
        "## 2. Attempted proof and exact obstruction",
        "## 3. Classification of open leaves O1-O7",
        "## 4. Plain-words summary",
        "**Ledger**",
    ]:
        must(f"section:{heading[:40]}", heading in note, "missing heading/section")
    for field in ["Question:", "Result:", "Epistemic class:", "Assumptions:", "Evidence:", "Failed approaches:", "Recommended next packet:", "Branch and commit:"]:
        must(f"ledger:{field}", field in note, "missing ledger field")

    # scope lock tokens
    for tok in [
        "exactly epsilon = 1/20 symmetric substitution",
        "primitive circular singleton own-length L-spectrum fibre truths of unknown length h >= L >= 2",
        "n iid uniform-start oriented reads of common length L",
        "estimator gets neither h nor B",
        "N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8",
        "worst-case word-RAM O(nL) for n >= 1",
    ]:
        must(f"scope:{tok[:45]}", tok in note, "missing scope-lock token")

    # main claim
    must("main-claim-no", "**Result: NO.** The merged notes do **not** prove the statistical target with unbounded running time." in note,
         "main NO claim missing or altered")
    must("no-unconditional-estimator", "no length-blind estimator achieving N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8 at exactly epsilon = 1/20 is known from the merged notes" in note,
         "explicit no-known-estimator claim missing")

    # repaired X6' claim
    must("x6-closed", "X6' (dense, R4 = {h >= K4}): (P-complete) and (P-sound) PROVED-AUDITED on full home class H_6 (dense-long-read-sound-506.md; gap map E09, PROVED-AUDITED, PASS with repairs; conditional on the audited `#550`/`#551`/`#553` imports)." in note,
         "repaired X6' full-closure claim missing")
    must("x6-no-open-sound", "X6' (dense, R4 = {h >= K4}): (P-complete) PROVED on full home class H_6, audited (projected-dense-prefix-506.md §1, P17; dense-certified-prefix-506.md §1, P16), conditional on the audited `#550`/`#551`/`#553` imports. (P-sound) is **OPEN**." not in note,
         "stale false X6' P-sound-open claim still present")
    must("no-blanket-no-psound", "No branch has a proved (P-sound) clause" not in note,
         "stale blanket 'No branch has a proved (P-sound) clause' still present")

    # X7' attribution repair
    must("x7-e31-e32-split", "(P-sound) is PROVED-AUDITED for the fixed-Q arm (every fixed Q, E31) and for the extended span-p/strip/multi-cycle arms (E33, E35, E37) at their stated scopes; (P-complete) is PROVED-AUDITED on subclasses H_7^Q (E32), H_7''^Q (E34), strip/multi-cycle home slices (E35/E36/E38) at their stated scopes." in note,
         "repaired X7' attribution missing")

    # no false completion claims
    lowered = note.lower()
    must("no-proved-stat-target", "proves the statistical target" not in lowered and "statistical target is proved" not in lowered and "statistical target is achievable." not in lowered,
         "false proved-statistical-target claim present")
    must("no-m2-complete", "m2 is complete" not in lowered and "milestone 2 is complete" not in lowered and "closes m2" not in lowered,
         "false M2 completion claim present")
    must("no-lower-bound-claim", "lower bound proves" not in lowered,
         "lower-bound claim present")
    must("no-new-estimator", "no new estimator, no lower bound, no lean" in note.lower(),
         "epistemic boundary missing")

    # Theorem 3.1'' / Prop 5.1'' references
    must("thm-quoted", "Theorem 3.1'' (composition3 §5.1) gives a *conditional* result" in note,
         "Theorem 3.1'' conditional statement missing")
    must("prop-quoted", "The proof of Theorem 3.1'' uses no cross-length (US) separation statement." in note and "Proposition 5.1''" in note,
         "Proposition 5.1'' statement missing")
    must("x5-5-open-not-needed", "The uniform B > L upper bound N* <= C B^4 t/L (X5 item 5) is OPEN and not needed by the theorem." in note,
         "X5(5) OPEN/not-needed claim missing")

    # O7 / shared self-check
    must("o7-present", "O7 (shared (P-sound) certificate self-check) blocking difficulty: INTERFACE" in note,
         "O7 classification missing")

    # repair note
    must("repair-note", "Repair note (2026-12-23, independent audit `research/506-s50-m2stataudit-20261223`)" in note,
         "dated repair note missing")


def check_gap_entries() -> None:
    gap = read(GAP)
    expected = {
        "E03": ("PROVED-AUDITED", "X1' dispatch", "PROVED"),
        "E04": ("PROVED-AUDITED", "X2' confidence conversion", "PROVED"),
        "E05": ("PROVED-AUDITED", "X3' promise selector", "PROVED"),
        "E06": ("PROVED-AUDITED", "X4 regime partition", "PROVED"),
        "E07": ("PROVED-AUDITED", "X5(1,4)", "PROVED for items 1-4"),
        "E09": ("PROVED-AUDITED", "X6' dense branch R4", "PROVED here"),
        "E10": ("OPEN", "X7' dense-intermediate branch R3", "OPEN"),
        "E13": ("OPEN", "X8' middle-band branch R2", "OPEN"),
        "E16": ("OPEN", "X9' near-full branch R1", "OPEN"),
        "E18": ("OPEN", "X10' full-read branch R0", "open"),
        "E20": ("PROVED-AUDITED", "X10' guard half for |S|>L (Psi_long)", "Corollary SG-ALL"),
        "E21": ("REFUTED", "X10' Psi_U guard route", "refuted"),
        "E22": ("OPEN", "X10' decoder remainder", "open"),
        "E23": ("OPEN", "X10' slice (P-sound) at B=L", "OPEN"),
        "E24": ("PROVED-AUDITED", "(H_conn) connectivity hypothesis", "proved here"),
        "E26": ("PROVED-AUDITED", "VERIFY_u shared certificate verifier", "PROVED here"),
        "E27": ("OPEN", "shared (P-sound) certificate self-check", "open for every branch"),
        "E29": ("PROVED-AUDITED", "X10' H_R1 slice (P-sound)", "slice `(P-sound)`"),
        "E31": ("PROVED-AUDITED", "X7' at every fixed Q, (P-sound)", "Theorem 3.1 ((P-sound)"),
        "E32": ("PROVED-AUDITED", "X7' at every fixed Q, (P-complete) and promise certification on H7^Q", "Theorem 4.1 ((P-complete)"),
        "E33": ("PROVED-AUDITED", "X7' extended span-p arm, (P-sound)", "Theorem 2.3 ((P-sound)"),
        "E34": ("PROVED-AUDITED", "X7' extended span-p arm, (P-complete) and promise certification on H7''^Q", "Theorem 2.4 ((P-complete)"),
        "E35": ("PROVED-AUDITED", "X7' extended strip arm, (P-sound) and strip (P-complete)", "PROVED here"),
        "E36": ("PROVED-AUDITED", "X7' extended general single-cycle pair arm", "PROVED here conditionally"),
        "E37": ("PROVED-AUDITED", "X7' extended multi-cycle separation arm, (P-sound)", "Theorem 2.2 ((P-sound)"),
        "E38": ("PROVED-AUDITED", "X7' extended multi-cycle arm, (P-complete) on H7M^Q", "Theorem 3.2 ((P-complete)"),
    }
    for eid, (label, node_sub, status_sub) in expected.items():
        block = find_entry(gap, eid)
        got_label = entry_field(block, "LABEL")
        must(f"{eid}-label", got_label == label, f"label {got_label!r} != {label!r}")
        got_node = entry_field(block, "NODE")
        must(f"{eid}-node", node_sub in got_node, f"node {got_node!r} missing {node_sub!r}")
        got_status = entry_status(block)
        must(f"{eid}-status", status_sub.lower() in got_status.lower(), f"status missing {status_sub!r}: {got_status[:120]!r}")


def check_sources() -> None:
    note = read(NOTE)
    # markdown-linked notes
    for m in re.finditer(r"\(([^)\s]+\.md)\)", note):
        name = m.group(1).split("/")[-1]
        if name.startswith("http"):
            continue
        p = ROOT / name
        must(f"source-exists:{name}", p.is_file(), f"cited note missing: {name}")

    comp = read(COMP)
    must("comp-theorem-conditional", "Theorem 3.1'' (promise composition, repaired)." in comp, "composition3 theorem heading missing")
    must("comp-conditional-on-full-home", "Suppose `X1'`, `X2'`, `X4` and `X5` (items 1-4) hold, and suppose `X6'`-`X10'` hold on their full home classes:" in comp,
         "composition3 conditional hypothesis missing")
    must("comp-prop-511", "Proposition 5.1''." in comp, "Proposition 5.1'' missing")
    must("comp-no-us", "The proof of Theorem 3.1'' uses no pairwise separation statement, and in particular no cross-length `(US)`." in comp,
         "Proposition 5.1'' no-US claim missing")
    must("comp-x5-5-open", "The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` (item 5) is **OPEN**" in comp,
         "composition3 X5(5) OPEN claim missing")

    audit = read(COMP_AUDIT)
    must("comp-audit-item7-pass", "| 7 | Theorem 3.1'' and its conditional statement | **PASS** |" in audit,
         "composition3 audit item 7 PASS missing")
    must("comp-audit-item9-pass", "| 9 | Cross-length `(US)` not needed; only `X5` items 1-4 used | **PASS** |" in audit,
         "composition3 audit item 9 PASS missing")


def check_scope_hygiene() -> None:
    note = read(NOTE)
    # note should not add gap-map entry
    must("no-entry-block", not re.search(r"^ENTRY\s+E\d+", note, re.MULTILINE), "note contains a gap-map ENTRY block")
    must("mentions-no-gapmap-label-change", "No gap-map label changed" in note, "repair note does not record no gap-map label change")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true", help="run mutation self-tests")
    args = ap.parse_args()

    check_note()
    check_gap_entries()
    check_sources()
    check_scope_hygiene()

    if args.self_test:
        # Mutation: stale X6' claim must be detected.
        note = read(NOTE)
        bad = note.replace(
            "X6' (dense, R4 = {h >= K4}): (P-complete) and (P-sound) PROVED-AUDITED on full home class H_6 (dense-long-read-sound-506.md; gap map E09, PROVED-AUDITED, PASS with repairs; conditional on the audited `#550`/`#551`/`#553` imports).",
            "X6' (dense, R4 = {h >= K4}): (P-complete) PROVED on full home class H_6, audited (projected-dense-prefix-506.md §1, P17; dense-certified-prefix-506.md §1, P16), conditional on the audited `#550`/`#551`/`#553` imports. (P-sound) is **OPEN**.",
        )
        must("selftest-mutated", bad != note, "mutation did not apply")
        try:
            NOTE.write_text(bad, encoding="utf-8")
            failed = False
            try:
                check_note()
            except SystemExit:
                failed = True
            must("selftest-catches-stale-x6", failed, "mutated stale X6' claim was not detected")
        finally:
            NOTE.write_text(note, encoding="utf-8")

        # Mutation: false completion claim must be detected.
        bad2 = note.replace("**Result: NO.** The merged notes do **not** prove the statistical target with unbounded running time.",
                            "**Result: YES.** The merged notes prove the statistical target with unbounded running time.")
        try:
            NOTE.write_text(bad2, encoding="utf-8")
            failed = False
            try:
                check_note()
            except SystemExit:
                failed = True
            must("selftest-catches-false-yes", failed, "mutated YES claim was not detected")
        finally:
            NOTE.write_text(note, encoding="utf-8")
        print("ok: self-test mutations caught")

    print("OK: m2-stat-core audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
