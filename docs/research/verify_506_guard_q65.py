#!/usr/bin/env python3
"""Finite structural and statement-level checks for q65 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness.

It parses declarations (comments stripped, whitespace normalised) and compares
each declaration exactly:
  * every theorem of the six new Noisy5BLGuardVUMChain modules is pinned by
    exact normalised statement, with completeness and duplicate-name checks;
  * the modules define nothing (no def/instance/structure/...) and their
    import lists are pinned exactly;
  * no sorry/admit/axiom/constant/native_decide/unsafe/partial/extern/
    implemented_by/opaque, no private/protected/local/scoped/attributed or
    indented declarations;
  * no `6 <= u` anywhere in the code of the new modules, and no original
    `6 <= u` chain link is called instead of its `_any` counterpart;
  * the cost constants of every module are pinned exactly (by the statements
    themselves) and the chain-link dependencies are present;
  * the raw `6 <= u` source census equals the pinned census, the remaining
    (no `_any` counterpart) sites are the pinned 6 in 3 modules, and the note
    states them;
  * E43 gap-map entry has exactly one AUDIT/AUDIT-STATUS/NOTE/STATUS line;
    AUDIT/AUDIT-STATUS is the q63 review's, NOTE cites this note Section 7,
    STATUS is the one in the note, and the label is still OPEN;
  * the note says E43 stays OPEN and has a complete Ledger;
  * AssemblyP1.lean carries the six imports and the 16 `#print axioms`
    registration lines;
  * a statement-level mutation suite is rejected (each mutation is re-run
    through the same pin set).

The printed check count covers accepted verification only.
It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q65-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def norm(s: str) -> str:
    return " ".join(s.split())


NAME_END = r"(?![A-Za-z0-9_'])"
DECL_MODIFIERS = r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
INDENTED_DECL = re.compile(
    rf"(?m)^[ \t]+(?:@\[[^\n]*\]\s*)?{DECL_MODIFIERS}(?:theorem|lemma|def|instance|structure|class|inductive|abbrev|example)\b")
MODIFIED_DECL = re.compile(
    rf"(?m)^(?:@\[[^\n]*\]\s*)?(?:private|protected|noncomputable|local|scoped)\s+(?:theorem|lemma|def)\b")


def declarations(code: str):
    result = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(theorem|lemma)\s+([A-Za-z0-9_']+)" + NAME_END, code, re.M):
        name = m.group(2)
        i = m.end()
        depth = 0
        while i < len(code):
            c = code[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and code.startswith(":=", i):
                break
            i += 1
        else:
            raise Fail(f"unterminated declaration {name}")
        result.append((name, norm(code[m.start():i])))
    return result


def definitions(code: str):
    bad = []
    for m in re.finditer(
            r"^[ \t]*(?:@\[[^\n]*\]\s*)?" + DECL_MODIFIERS
            + r"(def|instance|structure|class|inductive|abbrev|example|axiom|constant|opaque)\b",
            code, re.M):
        rest = code[m.end():].lstrip()
        name = rest.split(None, 1)[0] if rest else "<unnamed>"
        bad.append(name)
    return bad


def load(path: Path) -> str:
    check(path.exists(), f"missing file: {path}")
    return path.read_text()


def expect_exact(decls, expected):
    got_names = [n for n, _ in decls]
    exp_names = [n for n, _ in expected]
    check(got_names == exp_names,
          f"declaration name list mismatch: got {got_names}, expected {exp_names}")
    for (gn, gs), (en, es) in zip(decls, expected):
        check(gn == en, f"name mismatch {gn} != {en}")
        check(gs == norm(es), f"statement mismatch for {en}:\nGOT: {gs}\nEXP: {norm(es)}")


def mentions(code: str, name: str) -> bool:
    """Whole-identifier occurrence, so `NAME_any` does not match `NAME`."""
    return re.search(rf"(?<![A-Za-z0-9_']){re.escape(name)}(?![A-Za-z0-9_'])", code) is not None


# ---- pinned statements (exact, from the built modules) ----
Noisy5BLGuardVUMChain40 = [
    ('e43_letter_total_runsW_any', """theorem e43_letter_total_runsW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) : ∃ t K, Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L)) st t (1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K) ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_letter_total_boundW_any', """theorem e43_letter_total_boundW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) : ∃ t K, Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L)) st t K ∧ K ≤ 800271 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

Noisy5BLGuardVUMChain45 = [
    ('e43_global_runsW_any', """theorem e43_global_runsW_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L) (h : GuardIn20W0 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

Noisy5BLGuardVUMChain49 = [
    ('e43_global_runsW_small_any', """theorem e43_global_runsW_small_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre49 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

Noisy5BLGuardVUMChain50 = [
    ('e43_global_runsW1_any', """theorem e43_global_runsW1_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L) (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW_small1_any', """theorem e43_global_runsW_small1_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL17 : L ≤ 17) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

Noisy5BLGuardVUMChain51 = [
    ('e43_global_runsW_cond_any', """theorem e43_global_runsW_cond_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : B2Fits n L) (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW_of_fit_any', """theorem e43_global_runsW_of_fit_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : B2Fits n L) (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW_small97_any', """theorem e43_global_runsW_small97_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL97 : L ≤ 97) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW_gate135_any', """theorem e43_global_runsW_gate135_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL135 : L ≤ 135) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]

Noisy5BLGuardVUMChain52 = [
    ('lGuard_runs_big_any', """theorem lGuard_runs_big_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) : ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if AssemblyP1.Noisy5BLGuardQ7.SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if AssemblyP1.Noisy5BLGuardRAM21.allOK L n u hn hL0 g rr then 1 else 0))"""),
    ('bigCode_runsW52_any', """theorem bigCode_runsW52_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (h18 : 18 ≤ L) : ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ('e43_runsW52_any', """theorem e43_runsW52_any {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1)) (hCb1 : 1 < cbW) (hG6 : 6 ≤ gBaseW n L u) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW52_any', """theorem e43_global_runsW52_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW52_of_setup_any', """theorem e43_global_runsW52_of_setup_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h18 : 18 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
    ('e43_global_runsW_all_any', """theorem e43_global_runsW_all_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"""),
]


MODULES = [
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain40.lean", Noisy5BLGuardVUMChain40,
     ['import AssemblyP1.Noisy5BLGuardRAM40', 'import AssemblyP1.Noisy5BLGuardVUMChain35']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain45.lean", Noisy5BLGuardVUMChain45,
     ['import AssemblyP1.Noisy5BLGuardRAM45', 'import AssemblyP1.Noisy5BLGuardVUMChain35']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain49.lean", Noisy5BLGuardVUMChain49,
     ['import AssemblyP1.Noisy5BLGuardRAM49', 'import AssemblyP1.Noisy5BLGuardVUMChain45']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain50.lean", Noisy5BLGuardVUMChain50,
     ['import AssemblyP1.Noisy5BLGuardRAM50', 'import AssemblyP1.Noisy5BLGuardVUMChain35']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain51.lean", Noisy5BLGuardVUMChain51,
     ['import AssemblyP1.Noisy5BLGuardRAM51', 'import AssemblyP1.Noisy5BLGuardVUMChain50']),
    (ROOT / "AssemblyP1/Noisy5BLGuardVUMChain52.lean", Noisy5BLGuardVUMChain52,
     ['import AssemblyP1.Noisy5BLGuardRAM52', 'import AssemblyP1.Noisy5BLGuardVUMChain33',
      'import AssemblyP1.Noisy5BLGuardVUMChain34', 'import AssemblyP1.Noisy5BLGuardVUMChain51']),
]

REMAINING = {
    "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}

CENSUS = {
    "Noisy5BLGuardRAM11": 1,
    "Noisy5BLGuardRAM18": 4,
    "Noisy5BLGuardRAM19": 2,
    "Noisy5BLGuardRAM21": 2,
    "Noisy5BLGuardRAM22": 2,
    "Noisy5BLGuardRAM23": 2,
    "Noisy5BLGuardRAM24": 2,
    "Noisy5BLGuardRAM25": 2,
    "Noisy5BLGuardRAM26": 1,
    "Noisy5BLGuardRAM29": 6,
    "Noisy5BLGuardRAM31": 1,
    "Noisy5BLGuardRAM33": 7,
    "Noisy5BLGuardRAM34": 10,
    "Noisy5BLGuardRAM35": 1,
    "Noisy5BLGuardRAM37": 3,
    "Noisy5BLGuardRAM40": 2,
    "Noisy5BLGuardRAM45": 1,
    "Noisy5BLGuardRAM49": 1,
    "Noisy5BLGuardRAM50": 2,
    "Noisy5BLGuardRAM51": 4,
    "Noisy5BLGuardRAM52": 6,
    "Noisy5BLGuardCost": 1,
    "Noisy5BLGuardLayout": 2,
    "Noisy5BLGuardSampleSize": 2,
}

REG_LINES = [
    'import AssemblyP1.Noisy5BLGuardVUMChain40',
    'import AssemblyP1.Noisy5BLGuardVUMChain45',
    'import AssemblyP1.Noisy5BLGuardVUMChain49',
    'import AssemblyP1.Noisy5BLGuardVUMChain50',
    'import AssemblyP1.Noisy5BLGuardVUMChain51',
    'import AssemblyP1.Noisy5BLGuardVUMChain52',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain40.e43_letter_total_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain40.e43_letter_total_boundW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain45.e43_global_runsW_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain49.e43_global_runsW_small_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain50.e43_global_runsW1_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain50.e43_global_runsW_small1_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_cond_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_of_fit_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_small97_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain51.e43_global_runsW_gate135_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.lGuard_runs_big_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.bigCode_runsW52_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_runsW52_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW52_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW52_of_setup_any',
    '#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW_all_any',
]

NOTE_HEADINGS = [
    "## 0. Result",
    "## 1. Re-threading `3 <= u`: `RAM40`",
    "## 2. Re-threading `3 <= u`: `RAM45`",
    "## 3. Re-threading `3 <= u`: `RAM49`",
    "## 4. Re-threading `3 <= u`: `RAM50`",
    "## 5. Re-threading `3 <= u`: `RAM51`",
    "## 6. Re-threading `3 <= u`: `RAM52`",
    "## 7. E43",
    "## 8. Environment and checks",
    "## Ledger",
]

NOTE_STRINGS = [
    "Noisy5BLGuardVUMChain40.lean", "Noisy5BLGuardVUMChain45.lean",
    "Noisy5BLGuardVUMChain49.lean", "Noisy5BLGuardVUMChain50.lean",
    "Noisy5BLGuardVUMChain51.lean", "Noisy5BLGuardVUMChain52.lean",
    "E43 stays OPEN", "67 occurrences in 24 guard modules",
    "800008 * (n * L + 1)", "800271 * (n * L + 1)",
    "803542 * (n * L + 1)", "803843 * (n * L + 1)",
    "400000 * (n * L + 1)", "800000 * (n * L + 1)",
    "6 in 3", "width diagnostics at `u + 34`",
    "verify_506_guard_q65.py", "m2-gap-map-506.md",
    "Build completed successfully (10127 jobs)",
    "gap-map checks passed", "research documentation integrity checks passed",
]

LEDGER_FIELDS = [
    "- **Question.**", "- **Result.**", "- **Epistemic class.**", "- **Assumptions.**",
    "- **Evidence.**", "- **Failed approaches.**", "- **Recommended next packet.**",
    "- **Branch and commit.**",
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
          "partial", "extern", "implemented_by"]

LINKS = {
    "Noisy5BLGuardVUMChain40.lean": ["e43_after_pre_runs_any"],
    "Noisy5BLGuardVUMChain45.lean": ["e43_after_pre_runs_any"],
    "Noisy5BLGuardVUMChain49.lean": ["e43_global_runsW_any"],
    "Noisy5BLGuardVUMChain50.lean": ["e43_after_pre_runs_any", "e43_global_runsW1_any"],
    "Noisy5BLGuardVUMChain51.lean": ["e43_global_runsW1_any", "e43_global_runsW_cond_any",
                                    "e43_global_runsW_of_fit_any"],
    "Noisy5BLGuardVUMChain52.lean": ["bndGuard_runsW_any", "lGuard_runs_big_any",
                                    "smallCode_runsW_any", "bigCode_runsW52_any",
                                    "e43_runsW52_any", "e43_global_runsW52_any",
                                    "e43_global_runsW_small97_any",
                                    "e43_global_runsW52_of_setup_any"],
}

# originals that still carry `6 <= u`; the `_any` modules must not call them
FORBIDDEN_ORIGINALS = {
    "Noisy5BLGuardVUMChain40.lean": ["e43_after_pre_runs"],
    "Noisy5BLGuardVUMChain45.lean": ["e43_after_pre_runs"],
    "Noisy5BLGuardVUMChain49.lean": ["e43_global_runsW"],
    "Noisy5BLGuardVUMChain50.lean": ["e43_after_pre_runs", "e43_global_runsW1"],
    "Noisy5BLGuardVUMChain51.lean": ["e43_global_runsW1", "e43_global_runsW_cond",
                                    "e43_global_runsW_of_fit"],
    "Noisy5BLGuardVUMChain52.lean": ["bndGuard_runsW", "lGuard_runs_big", "smallCode_runsW",
                                    "bigCode_runsW52", "e43_runsW52", "e43_global_runsW52",
                                    "e43_global_runsW_small97", "e43_global_runsW52_of_setup"],
}


# ---- artifact-level checks (shared by the accepted run and every mutation) ----

def module_checks(mod_texts: dict) -> None:
    for path, expected, imports in MODULES:
        src = mod_texts.get(path, "")
        code = strip_comments(src)
        decls = declarations(code)
        names = [n for n, _ in decls]
        check(len(names) == len(set(names)), f"duplicate declaration names in {path}")
        check(definitions(code) == [],
              f"unexpected non-theorem declarations in {path}: {definitions(code)}")
        for bad in BANNED:
            check(re.search(rf"\b{re.escape(bad)}\b", code) is None,
                  f"banned token {bad!r} in {path}")
        check(INDENTED_DECL.search(code) is None, f"indented declaration in {path}")
        check(MODIFIED_DECL.search(code) is None, f"modified declaration in {path}")
        expect_exact(decls, expected)
        got_imports = [l.strip() for l in code.splitlines() if l.strip().startswith("import ")]
        check(got_imports == imports, f"{path.name} import list mismatch: {got_imports}")
        check("6 ≤ u" not in code and "6 <= u" not in code,
              f"{path.name} still contains 6 <= u in code")
        check("3 ≤ u" in code or "3 <= u" in code, f"{path.name} missing 3 <= u")
        decl_code = code[code.index("theorem "):]
        for link in LINKS[path.name]:
            check(mentions(decl_code, link), f"{path.name} missing chain link {link}")
        for old in FORBIDDEN_ORIGINALS[path.name]:
            check(not mentions(decl_code, old),
                  f"{path.name} still calls the 6 <= u original {old}")


def census_checks() -> None:
    got = {}
    for p in sorted((ROOT / "AssemblyP1").glob("Noisy5BLGuardRAM*.lean")):
        c = p.read_text().count("6 ≤ u")
        if c:
            got[p.stem] = c
    for extra in ["Noisy5BLGuardLayout", "Noisy5BLGuardSampleSize", "Noisy5BLGuardCost"]:
        c = (ROOT / f"AssemblyP1/{extra}.lean").read_text().count("6 ≤ u")
        if c:
            got[extra] = c
    check(got == CENSUS, f"6 <= u census mismatch: {got}")
    check(sum(CENSUS.values()) == 67, "census total is not 67")
    check(sum(REMAINING.values()) == 6, "remaining total is not 6")
    check(set(REMAINING) <= set(CENSUS), "remaining modules are not in the census")


def assembly_checks(asm_text: str) -> None:
    for line in REG_LINES:
        check(line in asm_text, f"AssemblyP1.lean missing registration line: {line}")


def note_checks(note_text: str) -> None:
    check("E43 stays OPEN" in note_text, "note must say E43 stays OPEN")
    for heading in NOTE_HEADINGS:
        check(re.search(rf"(?m)^{re.escape(heading)}$", note_text) is not None,
              f"note missing heading: {heading}")
    for s in NOTE_STRINGS:
        check(s in note_text, f"note missing required string: {s}")
    for field in LEDGER_FIELDS:
        check(field in note_text, f"note missing ledger field: {field}")
    for mod, count in REMAINING.items():
        check(f"`{mod.replace('Noisy5BLGuard', '')}` {count}" in note_text,
              f"note missing remaining site {mod} {count}")


def extract_e43(map_text: str) -> dict:
    m = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", map_text)
    check(m is not None, "E43 entry not found")
    block = m.group(1)
    fields = {}
    for key in ["NODE", "LABEL", "NOTE", "AUDIT", "AUDIT-STATUS", "STATUS"]:
        pat = re.compile(rf"(?m)^{key}:\s*(.*)$")
        matches = pat.findall(block)
        check(len(matches) == 1, f"E43 has {len(matches)} {key} lines (expected 1)")
        fields[key] = matches[0].strip()
    return fields


def map_checks(map_text: str, note_text: str) -> None:
    e43 = extract_e43(map_text)
    check(e43["LABEL"] == "OPEN", f"E43 label is not OPEN: {e43['LABEL']}")
    # R-Q65-1 (2026-12-23): the base `origin/optimal-noisy` moved from
    # `8d000a9e` to `b19e4b6b`, which integrates the q64 review; the E43
    # AUDIT is therefore the q64 review, not q63's.  The pin follows the
    # merge and still requires E43 to stay OPEN.
    check("lean-506-guard-q64-review-506.md" in e43["AUDIT"],
          "E43 AUDIT should cite the last merged review (q64)")
    check("PASS with repairs R-Q64-1..4, E43 stays OPEN" in e43["AUDIT-STATUS"],
          "E43 AUDIT-STATUS mismatch")
    check("lean-506-guard-q65-506.md" in e43["NOTE"], "E43 NOTE should cite q65 note")
    check("§7" in e43["NOTE"], "E43 NOTE should cite section 7")
    note_status_m = re.search(r'(?m)^STATUS:\s*(<<.*?>>)\s*$', note_text)
    check(note_status_m is not None, "note missing STATUS line")
    note_status = note_status_m.group(1)
    check(e43["STATUS"] == note_status, "E43 STATUS does not match note STATUS")
    check("E43 stays OPEN" in e43["STATUS"], "E43 STATUS must say stays OPEN")
    check("q65 re-threads RAM40 and RAM45-RAM52 at 3 <= u" in e43["STATUS"],
          "E43 STATUS missing q65 summary")


def run_checks() -> None:
    module_checks({p: load(p) for p, _, _ in MODULES})
    census_checks()
    assembly_checks(load(ROOT / "AssemblyP1.lean"))
    note_checks(load(NOTE))
    map_checks(load(MAP), load(NOTE))


def mutation(name: str, mutate) -> None:
    global MUTATIONS
    MUTATIONS += 1
    try:
        mod_texts, note_text, map_text, asm_text = mutate()
        module_checks(mod_texts)
        census_checks()
        assembly_checks(asm_text)
        note_checks(note_text)
        map_checks(map_text, note_text)
    except Fail:
        return
    raise Fail(f"mutation survived: {name}")


def main() -> None:
    run_checks()
    accepted = CHECKS

    base = {p: load(p) for p, _, _ in MODULES}
    note = load(NOTE)
    gmap = load(MAP)
    asm = load(ROOT / "AssemblyP1.lean")

    def m(mods=None, note_t=None, map_t=None, asm_t=None):
        d = dict(base)
        if mods:
            d.update(mods)
        return (d,
                note_t if note_t is not None else note,
                map_t if map_t is not None else gmap,
                asm_t if asm_t is not None else asm)

    def mut_e43(field: str, new: str) -> str:
        m43 = re.search(r"(?ms)^ENTRY E43\n(.*?)(?:\nENTRY |\Z)", gmap)
        assert m43
        block = m43.group(0)
        new_block, count = re.subn(rf"(?m)^{field}: .*$", f"{field}: {new}", block, count=1)
        assert count == 1
        return gmap[:m43.start()] + new_block + gmap[m43.end():]

    def mut_status(new_status: str) -> str:
        return re.sub(r'(?m)^STATUS: <<.*?>>$', f'STATUS: {new_status}', note, count=1)

    paths = {p.name: p for p, _, _ in MODULES}
    p40 = paths["Noisy5BLGuardVUMChain40.lean"]
    p45 = paths["Noisy5BLGuardVUMChain45.lean"]
    p49 = paths["Noisy5BLGuardVUMChain49.lean"]
    p50 = paths["Noisy5BLGuardVUMChain50.lean"]
    p51 = paths["Noisy5BLGuardVUMChain51.lean"]
    p52 = paths["Noisy5BLGuardVUMChain52.lean"]

    mutation("40 cost 800271->800270",
             lambda: m({p40: base[p40].replace("K ≤ 800271 * (n * L + 1)",
                                              "K ≤ 800270 * (n * L + 1)", 1)}))
    mutation("40 drop e43_after_pre_runs_any call",
             lambda: m({p40: base[p40].replace("e43_after_pre_runs_any", "e43_after_pre_runs")}))
    mutation("45 cost 803542->803541",
             lambda: m({p45: base[p45].replace("K ≤ 803542 * (n * L + 1)",
                                              "K ≤ 803541 * (n * L + 1)", 1)}))
    mutation("49 cost 803843->803842",
             lambda: m({p49: base[p49].replace("K ≤ 803843 * (n * L + 1)",
                                              "K ≤ 803842 * (n * L + 1)", 1)}))
    mutation("50 cost 803542->803541",
             lambda: m({p50: base[p50].replace("K ≤ 803542 * (n * L + 1)",
                                              "K ≤ 803541 * (n * L + 1)", 1)}))
    mutation("50 small1 cost 803843->803842",
             lambda: m({p50: base[p50].replace("K ≤ 803843 * (n * L + 1)",
                                              "K ≤ 803842 * (n * L + 1)", 1)}))
    mutation("51 cond cost 803542->803541",
             lambda: m({p51: base[p51].replace("K ≤ 803542 * (n * L + 1)",
                                              "K ≤ 803541 * (n * L + 1)", 1)}))
    mutation("51 weaken 3<=u to 2<=u",
             lambda: m({p51: base[p51].replace("(hu3 : 3 ≤ u)", "(hu3 : 2 ≤ u)", 1)}))
    mutation("52 lGuard cost 400000->399999",
             lambda: m({p52: base[p52].replace("K ≤ 400000 * (n * L + 1)",
                                              "K ≤ 399999 * (n * L + 1)", 1)}))
    mutation("52 bigCode cost 800000->799999",
             lambda: m({p52: base[p52].replace("K ≤ 800000 * (n * L + 1)",
                                              "K ≤ 799999 * (n * L + 1)", 1)}))
    mutation("52 e43_runsW52 cost 800008->800007",
             lambda: m({p52: base[p52].replace("K ≤ 800008 * (n * L + 1)",
                                              "K ≤ 800007 * (n * L + 1)", 1)}))
    mutation("52 global cost 803542->803541",
             lambda: m({p52: base[p52].replace("K ≤ 803542 * (n * L + 1)",
                                              "K ≤ 803541 * (n * L + 1)", 1)}))
    mutation("52 all cost 803843->803842",
             lambda: m({p52: base[p52].replace("K ≤ 803843 * (n * L + 1)",
                                              "K ≤ 803842 * (n * L + 1)", 1)}))
    mutation("52 reintroduce 6<=u binder",
             lambda: m({p52: base[p52].replace("(hu3 : 3 ≤ u)",
                                              "(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)", 1)}))
    mutation("52 change output register",
             lambda: m({p52: base[p52].replace("regVal t outOK =", "regVal t rSave =", 1)}))
    mutation("40 add private def",
             lambda: m({p40: base[p40] + "\nprivate def sneaky : Nat := 1\n"}))
    mutation("45 add attributed theorem",
             lambda: m({p45: base[p45] + "\n@[simp] theorem sneaky2 : True := trivial\n"}))
    mutation("49 add indented theorem",
             lambda: m({p49: base[p49] + "\n  theorem sneaky3 : True := trivial\n"}))
    mutation("50 add local instance",
             lambda: m({p50: base[p50] + "\nlocal instance : Inhabited Nat := ⟨0⟩\n"}))
    mutation("51 add extra import",
             lambda: m({p51: "import AssemblyP1.Noisy5BLGuardRAM1\n" + base[p51]}))
    mutation("missing reg line",
             lambda: m(asm_t=asm.replace(
                 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain52.e43_global_runsW_all_any\n", "")))
    mutation("missing import",
             lambda: m(asm_t=asm.replace(
                 "import AssemblyP1.Noisy5BLGuardVUMChain51\n", "")))
    mutation("E43 label PROVED",
             lambda: m(map_t=mut_e43("LABEL", "PROVED-AUDITED")))
    mutation("E43 status loses OPEN",
             lambda: m(map_t=gmap.replace("E43 stays OPEN. q65", "E43 closed. q65", 1),
                       note_t=note.replace("E43 stays OPEN. q65", "E43 closed. q65", 1)))
    mutation("E43 audit swapped to q62 review",
             lambda: m(map_t=mut_e43("AUDIT",
                 "[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md) §Overall")))
    mutation("note loses census count",
             lambda: m(note_t=note.replace("67 occurrences in 24 guard modules",
                                          "66 occurrences in 24 guard modules")))
    mutation("note loses ledger",
             lambda: m(note_t=note.replace("## Ledger", "## Ledger notes")))
    mutation("note loses cost 803542",
             lambda: m(note_t=note.replace("803542 * (n * L + 1)", "803541 * (n * L + 1)")))
    mutation("note loses remaining 6 in 3",
             lambda: m(note_t=note.replace("6 in 3", "10 in 5")))
    mutation("note status removed",
             lambda: m(note_t=re.sub(r'(?m)^STATUS:.*\n', '', note, count=1)))
    mutation("note status diverges from map",
             lambda: m(note_t=mut_status("<<E43 stays OPEN. divergent.>>")))

    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
