#!/usr/bin/env python3
"""Finite structural and statement-level checks for q56 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM52`` is pinned by the SHA-256 of
    its normalised whole statement (binders and type up to the proof for
    theorems, the whole body for definitions), with a completeness check that
    rejects a new unpinned declaration of any form and a duplicate-name
    check;
  * the exact normalised statement of each of the eight registered endpoints:
    ``b2Code_runs_any`` (termination in ``6 L + 11`` at any width, with no
    claim about cell ``2``'s value), ``supIn_at``, ``lGuard_runs_big``
    (``18 <= L``, ``K <= 400000 (nL + 1)``), ``bigCode_runsW52``
    (``K <= 800000 (nL + 1)``), ``e43_runsW52`` (the conditional cell-``2``
    input ``L <= 17 -> memVal st 2 = 2 * 56 ^ (L - 1)``,
    ``K <= 800008 (nL + 1)``), ``e43_global_runsW52``
    (``K <= 803542 (nL + 1)``), and ``e43_global_runsW52_of_setup`` /
    ``e43_global_runsW_all`` (``K <= 803843 (nL + 1)``);
  * no registered statement mentions ``B2Fits`` or ``hfit``;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the exact ordered registration list of the ``RAM52`` lines in
    ``AssemblyP1.lean`` (comments stripped) and the module import;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note, the
    ``AUDIT``/``AUDIT-STATUS`` pair still quotes the q56 review's verdict and
    the label is still ``OPEN``;
  * the note still says E43 stays OPEN and still records ``B2Fits`` as not
    discharged as a fact;
  * a finite computation (exact integers, not a proof) of the cost
    arithmetic and of the q55 sharp point ``L = 136, u = 3,
    n = 19040000000``: the fit fails there while ``18 <= L``, so the point is
    inside the new branch's range;
  * a mutation suite (statement, bound, branch, registration, gap-map and
    note mutations) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM52 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM52.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q56-506.md"

CHECKS = 0
MUTATIONS = 0


class Fail(Exception):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------------------
# source handling
# ---------------------------------------------------------------------------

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


def signature(src: str, name: str, kind: str = "theorem") -> str:
    """The normalised binders-and-type part of a declaration."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    depth = 0
    i = 0
    while i < len(rest) - 1:
        ch = rest[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", i):
            break
        i += 1
    return norm(rest[:i])


NEXT = re.compile(
    r"^(?:@\[|(?:private |protected |noncomputable |partial |unsafe |"
    r"scoped |local )*(?:theorem|lemma|def|abbrev|structure|inductive|"
    r"class|instance|example|macro|syntax|notation|elab|macro_rules|"
    r"attribute|mutual|set_option|open|namespace|section|end)\b)", re.M)


def full_decl(src: str, name: str, kind: str) -> str:
    """The normalised whole declaration of a definition or structure."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    nxt = NEXT.search(rest)
    if nxt:
        rest = rest[:nxt.start()]
    return norm(rest)


def decl_text(src: str, kind: str, name: str) -> str:
    if kind in ("theorem", "lemma"):
        return signature(src, name, kind)
    return full_decl(src, name, kind)


DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)

# The declaration keywords, anywhere in the text (DECL only matches them at a
# line start; this pattern is used for the completeness check).
DECLKW = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro_rules|macro|syntax|notation|elab|mutual)\b")


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

# name -> (kind, SHA-256 of the normalised whole statement) for every
# declaration of Noisy5BLGuardRAM52.
WHOLE_52 = {
    "b2One": ("abbrev", "39588d7b6926b242f0924d396b462a204ecc5e3b2fc0621282df4718fcd5808f"),
    "b2Body_runs_any": ("theorem", "23caebf3e78537495f58455993a4b6a674597e96372a3b5bd7fb168182c303c5"),
    "b2Loop_runs_any": ("theorem", "068be441844dae291e2944590b75207b3300ff240b95177933d3466ad0160d7f"),
    "b2Code_runs_any": ("theorem", "730945efd28657be8202ade3bd6d58a047a198056a2949d08753b39d0091f917"),
    "lGuard_runs_big": ("theorem", "204100320e51c3bdb20d4ae2605db74788d34af3a348a19d76c52b692cc54b24"),
    "bigCode_runsW52": ("theorem", "4b6b1944e73add747aa268ffe0c79004d8be38d2649f1416a576a4b5348172a8"),
    "supIn_at": ("theorem", "5de47d7a58e11e5029c4416c28cb0f4abc0329d9d131c21af40eda44c22189af"),
    "e43_runsW52": ("theorem", "16b2e16f4e55b7154ae4c57003aba2e298327195757aedf988fecf42f18ca9e2"),
    "e43_global_runsW52": ("theorem", "995ba92a3b6a6eddd54da32b71d663b6637ce6899a1a7535c6ad99bc7efe035e"),
    "e43_global_runsW52_of_setup": ("theorem", "0b319d8bcaeb2e7606ca4eaa87795beccaaedbd4c78472bacf3689c17444159e"),
    "e43_global_runsW_all": ("theorem", "105f6a5de9f59a939dd247960739674df31fe2aa3905d609c3e3937f81c2eb68"),
}

# The exact normalised statements of the registered endpoints.
EXPECT_SIG = {
    "b2Code_runs_any":
        '{w : ℕ} (s : State w) (L : ℕ) (hL1 : 1 ≤ L) (hw : 56 < 2 ^ w) (hL : regVal s rL = L) : ∃ t, Runs b2Code s t (6 * L + 11) ∧ regVal t 0 = regVal s 0 ∧ regVal t 1 = regVal s 1 ∧ (∀ x, x < 2 ^ w → x ≠ 2 → memVal t x = memVal s x)',
    "supIn_at":
        '{n L u B2 : ℕ} {st : State (width n L)} {g : DNARead L} {rr : Fin n → DNARead L} (hLa : LayoutW n L u) (hbin : GuardIn20W st L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (h2 : memVal st 2 = B2) : SupIn st L n u B2 (rbW n L u) (gbW n L u) g rr',
    "lGuard_runs_big":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) : ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧ regVal t outOK = (if L ≤ 17 then (if AssemblyP1.Noisy5BLGuardQ7.SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) else (if AssemblyP1.Noisy5BLGuardRAM21.allOK L n u hn hL0 g rr then 1 else 0))',
    "bigCode_runsW52":
        '{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) (h18 : 18 ≤ L) : ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)',
    "e43_runsW52":
        '{L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hbin : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1)) (hCb1 : 1 < cbW) (hG6 : 6 ≤ gBaseW n L u) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)',
    "e43_global_runsW52":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_global_runsW52_of_setup":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h18 : 18 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_global_runsW_all":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
}

REG_52 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.b2Code_runs_any",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.supIn_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.lGuard_runs_big",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.bigCode_runsW52",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_runsW52",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW52",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW52_of_setup",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM52.e43_global_runsW_all",
]

# The q56 review still cited by the E43 AUDIT line.
REVIEW = "[lean-506-guard-q56-review-506.md](lean-506-guard-q56-review-506.md) §Overall"

REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q56-1..4, E43 stays OPEN**")

NOTE_CITATION = "[lean-506-guard-q56-506.md](lean-506-guard-q56-506.md) §3. E43"

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# finite computations (evidence, not a proof)
# ---------------------------------------------------------------------------

def word_exp(n: int, L: int) -> int:
    return (n * L + L + 2).bit_length() - 1 + 8


def width(n: int, L: int) -> int:
    return 16 * word_exp(n, L)


def fits(n: int, L: int) -> bool:
    return 2 * 56 ** (L - 1) < 2 ** width(n, L)


def cost_arithmetic() -> bool:
    return (7 + 200600 <= 800008 and 1 + 3533 + 800008 == 803542
            and 1 + 300 + 803542 == 803843 and 1 + 7000 <= 400000
            and 7 + 800000 <= 800008)


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram52: str, main: str, gap: str, note: str) -> None:
    r52 = strip_comments(ram52)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r52)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM52")
    check(set(found) == set(WHOLE_52), "not every declaration of RAM52 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r52) if name}
    for name, (kind, h) in WHOLE_52.items():
        check(kinds[name] == kind, f"the kind of {name} changed")
        check(sha(decl_text(r52, kind, name)) == h, f"the statement of {name} changed")
    # Completeness: DECL only sees a declaration that starts a line, so a
    # declaration appended to the end of an existing line would otherwise
    # escape the pin set.  Every declaration keyword must belong to a DECL
    # match.
    for m in DECLKW.finditer(r52):
        line_start = r52.rfind("\n", 0, m.start()) + 1
        d = DECL.match(r52, line_start)
        check(d is not None and d.start() <= m.start() < d.end(),
              f"declaration keyword {m.group(0)!r} is not in a pinned declaration")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r52), f"forbidden {tok} in RAM52")

    for name, expected in EXPECT_SIG.items():
        sig = signature(r52, name)
        check(sig == expected, f"the statement of {name} changed")
        # The new endpoints carry no word-fit hypothesis.
        check("B2Fits" not in sig and "hfit" not in sig,
              f"{name} mentions the word fit")

    # registration (comments are stripped, so a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM52\b", ln)]
    check(reg == REG_52, "the RAM52 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM52" for ln in main.splitlines()),
          "Noisy5BLGuardRAM52 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(mnote is not None and norm(mnote.group(1)) == NOTE_CITATION,
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    maudit = re.search(r"^AUDIT: (.*)$", block43, re.M)
    check(maudit is not None and norm(maudit.group(1)) == REVIEW,
          "the E43 AUDIT no longer cites the q56 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q56 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check("Noisy5BLGuardRAM52" in mstat.group(1),
          "the E43 STATUS does not mention the q56 module")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still records what is proved and what is not
    noted = norm(note)
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "B2Fits remains false in general",
        "so it is an eliminated hypothesis, not a discharged fact",
        "no multi-word or modular arithmetic is needed",
        "`e43_global_runsW52` (`C = 803542`)",
        "`e43_global_runsW_all`",
        "`GateFacts n L u`",
        "E43 stays OPEN",
        # Exact prose facts added by the q56 review (R-Q56-4): each survived a
        # mutation before the pin.
        "runs in `6 L + 11` steps",
        "1 + 3533 + 800008 = 803542",
        "fails at `L = 136` at the gate-minimal `n`",
        "`C = 803843`, `18 <= L`), and `e43_global_runsW_all`",
        "`18 <= L`) and `e43_global_runsW_all` (`C = 803843`, every",
    ]:
        check(marker in noted, "the note no longer records: " + marker)

    # finite computation (evidence, not a proof)
    check(cost_arithmetic(), "the cost arithmetic does not reproduce the constants")
    check(18 <= 136, "the q55 sharp point is not in the L >= 18 branch")
    check(not fits(19040000000, 136),
          "the fit holds at the q55 sharp point")
    check(fits(19040000000, 136) == False and width(19040000000, 136) == 784,
          "the width at the q55 sharp point is not 784")


def run_mutations(ram52: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new52, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new52, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            CHECKS = saved
            return
        CHECKS = saved
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, src):
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    # statement-level Lean mutations
    expect_fail(sub("K ≤ 803542 * (n * L + 1)", "K ≤ 803541 * (n * L + 1)", ram52),
                main, gap, note, "global constant changed")
    expect_fail(sub("K ≤ 803843 * (n * L + 1)", "K ≤ 803842 * (n * L + 1)", ram52),
                main, gap, note, "setup constant changed")
    expect_fail(sub("(h18 : 18 ≤ L) (st : State (width n L))",
                    "(h18 : 17 ≤ L) (st : State (width n L))", ram52),
                main, gap, note, "big branch weakened")
    expect_fail(sub("(h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1))",
                    "(h2 : True)", ram52),
                main, gap, note, "cell-2 input removed")
    expect_fail(sub("Runs (e43CodeW n L) st t K", "Runs (bigCodeW n L) st t K", ram52),
                main, gap, note, "e43 code changed")
    expect_fail(sub("K ≤ 400000 * (n * L + 1)", "K ≤ 400001 * (n * L + 1)", ram52),
                main, gap, note, "lGuard constant changed")
    expect_fail(sub("K ≤ 800000 * (n * L + 1)", "K ≤ 800001 * (n * L + 1)", ram52),
                main, gap, note, "bigCode constant changed")
    expect_fail(sub("6 * L + 11", "6 * L + 12", ram52),
                main, gap, note, "b2Code time changed")
    expect_fail(sub("(∀ x, x < 2 ^ w → x ≠ 2 → memVal t x = memVal s x)",
                    "(∀ x, x < 2 ^ w → memVal t x = memVal s x)", ram52),
                main, gap, note, "b2Code frame weakened")
    expect_fail(sub("regVal t 1 = regVal s 1", "regVal t 1 = regVal s 0", ram52),
                main, gap, note, "b2Code preservation changed")
    expect_fail(sub("theorem supIn_at", "theorem b2One", ram52),
                main, gap, note, "duplicate declaration name in RAM52")
    expect_fail(ram52.replace("end AssemblyP1.Noisy5BLGuardRAM52",
                              "theorem extra : True := trivial\n\nend AssemblyP1.Noisy5BLGuardRAM52"),
                main, gap, note, "new unpinned declaration in RAM52")
    expect_fail(ram52.replace("end AssemblyP1.Noisy5BLGuardRAM52",
                              "end AssemblyP1.Noisy5BLGuardRAM52 theorem extra : True := trivial"),
                main, gap, note, "declaration appended to the end line")

    # registration mutations
    expect_fail(ram52, sub(REG_52[0] + "\n" + REG_52[1], REG_52[1] + "\n" + REG_52[0], main),
                gap, note, "registration order changed")
    expect_fail(ram52, sub(REG_52[7] + "\n", "", main),
                gap, note, "registration removed")
    expect_fail(ram52, sub("import AssemblyP1.Noisy5BLGuardRAM52",
                           "import AssemblyP1.Noisy5BLGuardRAM51", main),
                gap, note, "RAM52 import removed")

    # gap-map and note mutations (applied to the E43 entry only)
    def in_e43(fn, src):
        blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
        if len(blocks) != 1:
            raise Fail("the E43 entry is not unique")
        b = blocks[0]
        return src[:b.start()] + fn(b.group(0)) + src[b.end():]

    expect_fail(ram52, main,
                in_e43(lambda b: b.replace("LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), gap),
                note, "E43 label changed")
    expect_fail(ram52, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: " + NOTE_CITATION + "\nNOTE: duplicate", 1), gap),
                note, "duplicate NOTE line")
    expect_fail(ram52, main,
                in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<mutated ", 1), gap),
                note, "E43 STATUS changed")
    expect_fail(ram52, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: [lean-506-guard-q55-506.md](lean-506-guard-q55-506.md) §3. E43", 1), gap),
                note, "E43 NOTE re-pointed")
    expect_fail(ram52, main,
                in_e43(lambda b: b.replace(
                    "AUDIT: " + REVIEW,
                    "AUDIT: [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md) §Overall", 1), gap),
                note, "E43 AUDIT re-pointed")
    expect_fail(ram52, main,
                in_e43(lambda b: b.replace(
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-Q56-1..4, E43 stays OPEN**>>",
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**>>", 1), gap),
                note, "E43 AUDIT-STATUS weakened")
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M).group(1)
    expect_fail(ram52, main, gap,
                note.replace(note_status, note_status.replace("E43 stays OPEN", "E43 is proved"), 1),
                "note STATUS changed")
    expect_fail(ram52, main, gap,
                note.replace("E43 stays OPEN only for the remaining inputs",
                             "E43 is proved", 1),
                "note opening status changed")
    expect_fail(ram52, main, gap,
                note.replace("so it is an eliminated hypothesis, not a discharged fact",
                             "so it is a discharged fact", 1),
                "note claims a B2 discharge")
    expect_fail(ram52, main, gap,
                note.replace("B2Fits remains false in general",
                             "B2Fits now holds in general", 1),
                "note claims B2Fits holds")
    expect_fail(ram52, main, gap,
                note.replace("## 3. E43", "## 3. Runtime", 1),
                "note E43 section renamed")
    expect_fail(ram52, main, gap,
                note.replace("## Ledger", "## Summary", 1),
                "note Ledger removed")


def main() -> None:
    ram52 = RAM52.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    verify(ram52, main_src, gap, note)
    accepted = CHECKS
    run_mutations(ram52, main_src, gap, note)
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    main()
