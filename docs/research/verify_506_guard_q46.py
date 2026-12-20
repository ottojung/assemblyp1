#!/usr/bin/env python3
"""Finite structural and statement-level checks for q46 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of the three theorems of
    ``Noisy5BLGuardRAM40``, with a completeness check that rejects any new
    unpinned declaration (theorem, lemma, definition, abbreviation,
    structure, inductive, class, instance or example, macro, syntax,
    notation, elaboration rule, attribute or mutual block, whatever its
    modifiers, attributes or indentation);
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)`` for the two-pass
    assembly, ``1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K``
    and ``800008 * (n * L + 1)`` for the E43 composition and
    ``800271 * (n * L + 1)`` for the explicit total constant);
  * the bundle conclusions of the assembly (``GuardIn20W`` and ``SupIn`` at
    the concrete bases) and the ``psiOK`` output of the two E43 theorems;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM40`` lines in
    ``AssemblyP1.lean``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` is exactly this packet's note
    Section 3 citation, the ``STATUS`` quote is the one in the note and the
    label is still ``OPEN``;
  * the note still marks the unfinished pieces as not done (the result rows
    for items (2)-(4), the ``(Q)`` table, the ``56^(L-1)`` loop and the
    remaining prepared inputs) and its opening status still says E43 stays
    OPEN;
  * a mutation suite (statement, cost, constant, registration, gap-map and
    note mutations) is rejected.

The printed check count covers the accepted verification only; checks
performed before a mutant is rejected are not counted.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM40 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM40.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q46-506.md"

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
    """The normalised binders-and-type part of a declaration, without proof."""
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


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

GUARD = ("GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW"
         " (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr")
SUP = ("SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr")
GUARD_T = GUARD.replace("GuardIn20W st ", "GuardIn20W t ")
SUP_T = SUP.replace("SupIn st ", "SupIn t ")

WHOLE = {
    "letterAcc_pre_guard_runs":
        '{n L u : ℕ} (hLa : LayoutW n L u) (hF : UWordFits n L)'
        ' (hnL : 17 ≤ n * L) {g : DNARead L} {rr : Fin n → DNARead L}'
        ' {st : State (width n L)} (h : ' + GUARD + ') (hsup : ' + SUP + ') :'
        ' ∃ t, Runs (.seq (letterAccCode n L) (preCodeW n L)) st t'
        ' (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) ∧'
        ' ' + GUARD_T + ' ∧ ' + SUP_T,
    "e43_letter_total_runsW":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)'
        ' (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L}'
        ' {rr : Fin n → DNARead L} {st : State (width n L)} (h : ' + GUARD + ')'
        ' (hsup : ' + SUP + ') :'
        ' ∃ t K, Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L))'
        ' st t (1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K) ∧'
        ' K ≤ 800008 * (n * L + 1) ∧'
        ' regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_letter_total_boundW":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)'
        ' (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L}'
        ' {rr : Fin n → DNARead L} {st : State (width n L)} (h : ' + GUARD + ')'
        ' (hsup : ' + SUP + ') :'
        ' ∃ t K, Runs (.seq (.seq (letterAccCode n L) (preCodeW n L)) (e43CodeW n L))'
        ' st t K ∧ K ≤ 800271 * (n * L + 1) ∧'
        ' regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM40.letterAcc_pre_guard_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM40.e43_letter_total_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM40.e43_letter_total_boundW",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# every top-level declaration form (with attributes, modifiers and leading
# whitespace), so a new declaration cannot hide behind a different keyword
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram40: str, main: str, gap: str, note: str) -> None:
    r40 = strip_comments(ram40)

    for name, sig in WHOLE.items():
        check(signature(r40, name) == sig, f"declaration {name} changed")

    # the exact costs parsed out of the statements
    for name, cost in (
            ("letterAcc_pre_guard_runs",
             "1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)"),
            ("e43_letter_total_runsW",
             "1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K"),
            ("e43_letter_total_boundW", "800271 * (n * L + 1)")):
        sig = signature(r40, name)
        check(cost in sig, f"the cost of {name} changed")

    # the two-pass assembly leaves both bundles true at the concrete bases
    acc_sig = signature(r40, "letterAcc_pre_guard_runs")
    check(GUARD_T in acc_sig, "the assembled GuardIn20W conclusion changed")
    check(SUP_T in acc_sig, "the assembled SupIn conclusion changed")
    check("Runs (.seq (letterAccCode n L) (preCodeW n L))" in acc_sig,
          "the assembled program changed")

    # the E43 theorems keep the guard's own bound and output
    for name in ("e43_letter_total_runsW", "e43_letter_total_boundW"):
        sig = signature(r40, name)
        check("K ≤ 800008 * (n * L + 1)" in sig if name.endswith("runsW")
              else "K ≤ 800271 * (n * L + 1)" in sig,
              f"the bound of {name} changed")
        check("regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)"
              in sig, f"the output of {name} changed")

    # every declaration of the module is pinned above, whatever its keyword,
    # modifiers, attributes or indentation
    found = [name if name else f"<anonymous {kind}>"
             for kind, name in DECL.findall(r40)]
    check(len(found) == len(set(found)), "duplicate declaration name in the module")
    check(set(found) == set(WHOLE), "not every declaration of the module is pinned")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM40\b", ln)]
    check(reg == REG_BLOCK, "the RAM40 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM40"
              for ln in main.splitlines()),
          "RAM40 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r40), f"forbidden {tok} in RAM40")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) §3. E43",
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN (a label was upgraded or changed)")
    check(re.search(r"^## 3\.", note, re.M) is not None,
          "the note has no section 3 for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the unfinished pieces as not done (no overclaim)
    noted = norm(note)
    for marker in [
        "| (2) The `(Q)` table in-program with `Runs`/spec | Not done; `QTabMem` is still a prepared input. |",
        "| (3) The `56^(L-1)` exponentiation loop with `Runs`/spec | Not done; `B2 = 2 * 56 ^ (L - 1)` is still a parameter. |",
        "| (4) Drop the prepared inputs from `GuardIn20W` and close E43 | Not done: `hAcc` and `hQTab` are still fields of the input bundle",
        "No `Runs` theorem for it exists",
        "there is no proved `Runs` for that loop either",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)
    check("still prepared inputs, so E43 stays OPEN" in noted,
          "the note's opening status no longer says E43 stays OPEN")

    # the note's cost inventory and constants are pinned: a changed constant
    # is a changed claim even when no declaration changes
    check(noted.count("800271") == 7, "the note's 800271 constants changed")
    check(noted.count("800008") == 5, "the note's 800008 constants changed")
    for marker in [
        "the letter pass in `189 (n L + 1)`, the genome pass in `73 (n L + 1)`",
        "`1 + 262 + 800008 = 800271`",
        "the extra sequencing step is absorbed by `nL + 1 >= 2`",
    ]:
        check(marker in noted, "the note's cost inventory changed: " + marker)


def run_mutations(ram40: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new40, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        # checks performed on a rejected mutant are not part of the accepted
        # verification, so they are not counted in the printed total
        saved = CHECKS
        try:
            verify(new40, newmain, newgap, newnote)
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

    # statement-level mutations
    expect_fail(sub("Runs (.seq (letterAccCode n L) (preCodeW n L)) st t"
                    " (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43))",
                    "Runs (.seq (letterAccCode n L) (preCodeW n L)) st t"
                    " (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 42))", ram40),
                main, gap, note, "two-pass cost changed")
    expect_fail(sub("Runs (.seq (letterAccCode n L) (preCodeW n L)) st t",
                    "Runs (.seq (preCodeW n L) (letterAccCode n L)) st t", ram40),
                main, gap, note, "two-pass program reordered")
    expect_fail(sub("K ≤ 800008 * (n * L + 1)", "K ≤ 800007 * (n * L + 1)", ram40),
                main, gap, note, "guard bound changed")
    expect_fail(sub("K ≤ 800271 * (n * L + 1)", "K ≤ 800270 * (n * L + 1)", ram40),
                main, gap, note, "explicit total constant changed")
    expect_fail(sub("(hL2 : 2 ≤ L) (hu3 : 3 ≤ u)", "(hL2 : 2 ≤ L) (hu3 : 2 ≤ u)", ram40),
                main, gap, note, "gate hypothesis weakened")
    expect_fail(sub("SupIn t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr",
                    "SupIn t L n u (2 * 56 ^ (L - 1)) (gbW n L u) (rbW n L u) g rr",
                    ram40), main, gap, note, "reassembled SupIn bases swapped")
    expect_fail(sub("GuardIn20W t L n u (2 * 56 ^ (L - 1)) (rbW n L u)",
                    "GuardIn20W t L n u (2 * 56 ^ (L - 1)) (gbW n L u)", ram40),
                main, gap, note, "reassembled GuardIn20W read base changed")
    expect_fail(sub("regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)",
                    "regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 0 else 1)",
                    ram40), main, gap, note, "output polarity changed")
    expect_fail(sub("(hF : UWordFits n L)", "(hF : UWordFits n (L + 1))", ram40),
                main, gap, note, "width-fit hypothesis changed")
    expect_fail(ram40 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    expect_fail(ram40 + "\nconstant sneaky : False\n", main, gap, note,
                "unpinned constant added")
    expect_fail(ram40 + "\ninductive Sneaky : Type where | mk : Sneaky\n", main, gap, note,
                "unpinned inductive added")
    expect_fail(ram40 + "\nnotation \"Ψ\" => 1\n", main, gap, note,
                "unpinned notation added")
    # registration mutations
    expect_fail(ram40, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram40, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram40, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    expect_fail(ram40, main.replace(REG_BLOCK[0],
                                   REG_BLOCK[0] + "\n#print axioms AssemblyP1.Noisy5BLGuardRAM40", 1),
                gap, note, "extra bare RAM40 registration")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram40, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram40, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram40, main, gap.replace(
        "[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) §3. E43",
        "[lean-506-guard-q45-506.md](lean-506-guard-q45-506.md) §3. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram40, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    expect_fail(ram40, main, gap.replace(e43, re.sub(
        r"^AUDIT: .*\n", "", e43, count=1, flags=re.M), 1), note, "E43 AUDIT removed")
    # note mutations
    expect_fail(ram40, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram40, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")
    expect_fail(ram40, main, gap, sub(
        "| (2) The `(Q)` table in-program with `Runs`/spec | Not done; `QTabMem` is still a prepared input. |",
        "| (2) The `(Q)` table in-program with `Runs`/spec | Done in-program. |", note),
        "note claims the (Q) table done")
    expect_fail(ram40, main, gap, sub(
        "| (3) The `56^(L-1)` exponentiation loop with `Runs`/spec | Not done; `B2 = 2 * 56 ^ (L - 1)` is still a parameter. |",
        "| (3) The `56^(L-1)` exponentiation loop with `Runs`/spec | Done in-program. |", note),
        "note claims the exponentiation loop done")
    expect_fail(ram40, main, gap, sub(
        "| (4) Drop the prepared inputs from `GuardIn20W` and close E43 | Not done: `hAcc` and `hQTab` are still fields of the input bundle",
        "| (4) Drop the prepared inputs from `GuardIn20W` and close E43 | Done: E43 is closed.", note),
        "note claims E43 closed")
    expect_fail(ram40, main, gap, sub("No `Runs` theorem for it exists",
                                     "A `Runs` theorem for it exists", note),
                "note claims the (Q) loop proved")
    expect_fail(ram40, main, gap, sub("there is no proved `Runs` for that loop either",
                                     "there is a proved `Runs` for that loop", note),
                "note claims the exponentiation loop proved")
    expect_fail(ram40, main, gap, sub(
        "hAcc and hQTab are still fields of the input bundle",
        "hAcc and hQTab are no longer fields of the input bundle", note),
        "note claims the prepared inputs dropped")
    expect_fail(ram40, main, gap, sub(
        "still prepared inputs, so E43 stays OPEN",
        "now built in-program, so E43 is closed", note),
        "note opening status claims E43 closed")
    # the note's cost inventory and constants
    expect_fail(ram40, main, gap, note.replace("C = 800271", "C = 800270", 1),
                "note explicit constant changed")
    expect_fail(ram40, main, gap, note.replace("800008", "800007", 1),
                "note guard bound changed")
    expect_fail(ram40, main, gap, note.replace("189 (n L + 1)", "188 (n L + 1)", 1),
                "note letter-pass bound changed")
    expect_fail(ram40, main, gap, note.replace("73 (n L + 1)", "72 (n L + 1)", 1),
                "note genome-pass bound changed")
    expect_fail(ram40, main, gap,
                note.replace("1 + 262 + 800008 = 800271", "1 + 261 + 800008 = 800271", 1),
                "note total decomposition changed")
    expect_fail(ram40, main, gap, note.replace("nL + 1 >= 2", "nL + 1 >= 1", 1),
                "note absorption argument weakened")
    # the NOTE citation is exact, and the import is required
    expect_fail(ram40, main, gap.replace(
        "[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) §3",
        "[x](lean-506-guard-q46-506.md.bak) §3", 1), note,
        "NOTE cites a .bak of the note")
    expect_fail(ram40, main.replace("import AssemblyP1.Noisy5BLGuardRAM40\n", "", 1),
                gap, note, "import removed")


def main_run() -> int:
    try:
        ram40 = RAM40.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram40, main, gap, note)
        run_mutations(ram40, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
