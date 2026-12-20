#!/usr/bin/env python3
"""Finite structural and statement-level checks for q45 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of every theorem of
    ``Noisy5BLGuardRAM39`` and the exact bodies of ``letterSetup``,
    ``zeroAll`` and ``letterAccCode``, with a completeness check that
    rejects any new unpinned declaration (theorem, lemma, definition,
    abbreviation, structure, inductive, class, instance or example, macro,
    syntax, notation, elaboration rule, attribute or mutual block, whatever
    its modifiers, attributes or indentation);
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``17`` for the register setup, ``73`` for the zeroing, ``16 * (n * L)
    + 136 * n + 13`` for the letter pass and ``16 * (n * L) + 136 * n + 105``
    for the assembled pass);
  * the register names and bases loaded by ``letterSetup_runs``
    (``rCnt = cb``, ``rSumBase = n * L + 4``, ``rSqBase = n * L + 8``,
    ``rBase = rb``) and the three zeroed regions of ``zeroAll_runs``;
  * the ``AccMem`` conclusion of ``letterAcc_runs`` at ``n * L + 4``,
    ``n * L + 8`` with ``letterSum rr``/``letterSqSum rr`` and its frame;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM39`` lines in
    ``AssemblyP1.lean``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` is exactly this packet's note
    Section 3 citation, the ``STATUS`` quote is the one in the note and the
    label is still ``OPEN``;
  * the note still marks the unfinished pieces as not done (the result rows
    for items (3)-(5), the ``preCodeW`` assembly, the ``(Q)`` table and the
    ``56^(L-1)`` loop), its quoted cost inventory is the proved one and its
    opening status still says E43 stays OPEN;
  * a mutation suite (statement, cost, base, definition, registration,
    gap-map and note mutations) is rejected.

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
RAM39 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM39.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q45-506.md"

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


def block(src: str, name: str, kind: str = "def") -> str:
    """The normalised full text of a declaration up to the next top-level line."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.strip() and not ln[0].isspace():
            break
        out.append(ln)
    return norm("\n".join(out))


def groups(sig: str) -> list[str]:
    """The top-level bracketed groups of a normalised signature, verbatim."""
    out = []
    i = 0
    while i < len(sig):
        if sig[i] in "({":
            depth = 0
            j = i
            while j < len(sig):
                if sig[j] in "({":
                    depth += 1
                elif sig[j] in ")}":
                    depth -= 1
                if depth == 0:
                    break
                j += 1
            out.append(sig[i:j + 1])
            i = j + 1
        else:
            i += 1
    return out


def group_of(sig: str, name: str) -> str | None:
    """The unique top-level group `(name : ...)`, or None."""
    found = [g for g in groups(sig) if g.startswith("(" + name + " :")]
    return found[0] if len(found) == 1 else None


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

DEFS = {
    "letterSetup":
        '(n L : ℕ) : List Instr := ldList [(rCnt, SBw n L + 0), (rSumBase, SBw n L + 3),'
        ' (rSqBase, SBw n L + 4), (rBase, cellRb)]',
    "zeroAll":
        '(n L : ℕ) : Code := .seq (block (ldList [(rAdr, SBw n L + 0), (rTmp, SBw n L + 14), (rOne, SBw n L + 15)])) (.seq (block zero4) (.seq (block (ldList [(rAdr, SBw n L + 3)])) (.seq (block zero4) (.seq (block (ldList [(rAdr, SBw n L + 4)])) (block zero4)))))',
    "letterAccCode":
        '(n L : ℕ) : Code := .seq (zeroAll n L) (.seq (block (letterSetup n L)) letterPass)',
}

WHOLE = {
    "ldList_runs_of":
        '{w : ℕ} (s : State w) (xs : List (Reg × ℕ)) (v : Reg → ℕ) (K : ℕ)'
        ' (hK : 4 * xs.length + 1 = K) (hnd : (xs.map Prod.fst).Nodup)'
        ' (htmp : rLdTmp ∉ xs.map Prod.fst)'
        ' (hfit : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ w)'
        ' (hm : ∀ r a, (r, a) ∈ xs → memVal s a = v r) :'
        ' ∃ t, Runs (block (ldList xs)) s t K ∧'
        ' (∀ r a, (r, a) ∈ xs → regVal t r = v r) ∧ t.mem = s.mem',
    "letterSetup_runs_of":
        '{n L : ℕ} {st : State (width n L)} {cb rb : ℕ}'
        ' (hCb : memVal st (SBw n L + 0) = cb)'
        ' (hNL4 : memVal st (SBw n L + 3) = n * L + 4)'
        ' (hNL8 : memVal st (SBw n L + 4) = n * L + 8)'
        ' (hRb : memVal st cellRb = rb) :'
        ' ∃ t, Runs (block (letterSetup n L)) st t 17 ∧ regVal t rCnt = cb ∧'
        ' regVal t rSumBase = n * L + 4 ∧ regVal t rSqBase = n * L + 8 ∧'
        ' regVal t rBase = rb ∧ t.mem = st.mem',
    "letterSetup_runs":
        '{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}'
        ' {rr : Fin n → DNARead L} {st : State (width n L)}'
        ' (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :'
        ' ∃ t, Runs (block (letterSetup n L)) st t 17 ∧ regVal t rCnt = cb ∧'
        ' regVal t rSumBase = n * L + 4 ∧ regVal t rSqBase = n * L + 8 ∧'
        ' regVal t rBase = rb ∧ t.mem = st.mem',
    "zeroAll_runs":
        '{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}'
        ' {rr : Fin n → DNARead L} {st : State (width n L)}'
        ' (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)'
        ' (hCbNL : cb ≤ n * L) :'
        ' ∃ t, Runs (zeroAll n L) st t 73 ∧ CntMem t cb (fun _ => 0) ∧'
        ' AccMem t (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0) ∧'
        ' regVal t rAdr = n * L + 11 ∧ regVal t rTmp = 0 ∧ regVal t rOne = 1 ∧'
        ' (∀ x, x < 2 ^ width n L → ¬(cb ≤ x ∧ x < cb + 4) →'
        ' ¬(n * L + 4 ≤ x ∧ x < n * L + 12) → memVal t x = memVal st x)',
    "letterPassAt_runs_frame":
        '{w L n : ℕ} (s : State w) (r : Fin n → DNARead L) (rb cb sb qb : ℕ)'
        ' (hLw : L < 2 ^ w) (hstartAll : rb + n * L + L < 2 ^ w)'
        ' (h4w : 4 < 2 ^ w) (hfitS : n * L + L < 2 ^ w)'
        ' (hfitQ : n * (L * L) + L * L < 2 ^ w) (hfit2 : L * L < 2 ^ w)'
        ' (hw1 : 1 < 2 ^ w)'
        ' (hdisjC : rb + n * L ≤ cb ∨ cb + 4 ≤ rb)'
        ' (hdisjS : rb + n * L ≤ sb ∨ sb + 4 ≤ rb)'
        ' (hdisjQ : rb + n * L ≤ qb ∨ qb + 4 ≤ rb)'
        ' (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)'
        ' (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)'
        ' (hN : regVal s rN = n) (hLr : regVal s rL = L) (hBase : regVal s rBase = rb)'
        ' (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)'
        ' (hSqB : regVal s rSqBase = qb)'
        ' (hReads : ReadsFlat s rb r) (hCnt0 : CntMem s cb (fun _ => 0))'
        ' (hAcc0 : AccMem s sb qb (fun _ => 0) (fun _ => 0)) :'
        ' ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧'
        ' AccMem t sb qb (letterSum r) (letterSqSum r) ∧'
        ' CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧'
        ' regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧'
        ' regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n ∧'
        ' (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →'
        ' (∀ b : DNA, x ≠ encode w (sb + b.val)) →'
        ' (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x)',
    "preserves_zero4":
        "{r : Reg} (h : r ≠ rAdr) : preserves r (block zero4)",
    "preserves_zeroAll_of":
        '{n L : ℕ} {r : Reg} (h1 : r ≠ rLdTmp) (h2 : r ≠ rAdr)'
        ' (h3 : r ≠ rTmp) (h4 : r ≠ rOne) : preserves r (zeroAll n L)',
    "regVal_zeroAll_of":
        '{n L : ℕ} {st t : State (width n L)} {r : Reg}'
        ' (h : Runs (zeroAll n L) st t 73) (h1 : r ≠ rLdTmp) (h2 : r ≠ rAdr)'
        ' (h3 : r ≠ rTmp) (h4 : r ≠ rOne) : regVal t r = regVal st r',
    "dataDisj_layout":
        '{n L u : ℕ} (hLa : LayoutW n L u) (hnL : 17 ≤ n * L) :'
        ' DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u)',
    "letterAcc_runs":
        '{n L u : ℕ} (hLa : LayoutW n L u) (hF : UWordFits n L) (hnL : 17 ≤ n * L)'
        ' {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}'
        ' (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW'
        ' (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :'
        ' ∃ t, Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 105) ∧'
        ' AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) ∧'
        ' CntMem t cbW (fun _ => 0) ∧ regVal t 0 = n ∧ regVal t 1 = L ∧'
        ' (∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →'
        ' ¬(cbW ≤ x ∧ x < cbW + 4) → memVal t x = memVal st x)',
}

REG_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.ldList_runs_of",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.letterSetup_runs_of",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.letterSetup_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.zeroAll_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.letterPassAt_runs_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.preserves_zero4",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.preserves_zeroAll_of",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.regVal_zeroAll_of",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.dataDisj_layout",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM39.letterAcc_runs",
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

def verify(ram39: str, main: str, gap: str, note: str) -> None:
    r39 = strip_comments(ram39)

    for name, body in DEFS.items():
        check(block(r39, name) == norm(body), f"definition {name} changed")

    for name, sig in WHOLE.items():
        check(signature(r39, name) == sig, f"declaration {name} changed")

    # the exact costs parsed out of the statements
    for name, cost in (
            ("letterSetup_runs", "17"),
            ("zeroAll_runs", "73"),
            ("letterPassAt_runs_frame", "16 * (n * L) + 136 * n + 13"),
            ("letterAcc_runs", "16 * (n * L) + 136 * n + 105")):
        sig = signature(r39, name)
        m = re.search(r"Runs .*? t \(?" + re.escape(cost) + r"\)? ∧", sig)
        check(m is not None, f"the cost of {name} changed")

    # the register setup loads the four bundle cells into the four registers
    setup_sig = signature(r39, "letterSetup_runs")
    for reg, value in (("rCnt", "cb"), ("rSumBase", "n * L + 4"),
                       ("rSqBase", "n * L + 8"), ("rBase", "rb")):
        check(f"regVal t {reg} = {value}" in setup_sig,
              f"the setup no longer loads {reg} = {value}")
    for k in ("0", "3", "4"):
        check(f"SBw n L + {k}" in signature(r39, "letterSetup_runs_of"),
              f"the setup no longer reads SBw + {k}")
    check("cellRb" in signature(r39, "letterSetup_runs_of"),
          "the setup no longer reads cellRb")

    # the three zeroed regions and the frame of the zeroing
    zero_sig = signature(r39, "zeroAll_runs")
    check("CntMem t cb (fun _ => 0)" in zero_sig, "the count table is not zeroed")
    check("AccMem t (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0)" in zero_sig,
          "the accumulator regions are not zeroed")
    check("¬(cb ≤ x ∧ x < cb + 4)" in zero_sig and
          "¬(n * L + 4 ≤ x ∧ x < n * L + 12)" in zero_sig,
          "the zeroing frame changed")
    check(group_of(zero_sig, "hCbNL") == "(hCbNL : cb ≤ n * L)",
          "the zeroing no longer assumes cb ≤ n L")

    # the letter-pass frame is at the three encode images
    frame_sig = signature(r39, "letterPassAt_runs_frame")
    for base in ("cb", "sb", "qb"):
        check(f"(∀ b : DNA, x ≠ encode w ({base} + b.val))" in frame_sig,
              f"the letter-pass frame no longer covers {base}")
    check("t.mem x = s.mem x" in frame_sig, "the letter-pass frame conclusion changed")

    # the assembled pass builds the accumulators at the guard's bases
    acc_sig = signature(r39, "letterAcc_runs")
    m = re.search(r"∧ AccMem t (.*?) ∧ CntMem", acc_sig)
    check(m is not None and norm(m.group(1)) ==
          "(n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
          "the assembled accumulator conclusion changed")
    m = re.search(r"Runs \(letterAccCode n L\) st t \(?(.*?)\)? ∧", acc_sig)
    check(m is not None and norm(m.group(1)) == "16 * (n * L) + 136 * n + 105",
          "the assembled cost changed")
    check("¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L)" in acc_sig and
          "¬(cbW ≤ x ∧ x < cbW + 4)" in acc_sig,
          "the assembled frame changed")

    # every declaration of the module is pinned above, whatever its keyword,
    # modifiers, attributes or indentation
    found = [name if name else f"<anonymous {kind}>"
             for kind, name in DECL.findall(r39)]
    check(len(found) == len(set(found)), "duplicate declaration name in the module")
    check(set(found) == set(WHOLE) | set(DEFS),
          "not every declaration of the module is pinned")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM39\.", ln)]
    check(reg == REG_BLOCK, "the RAM39 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM39"
              for ln in main.splitlines()),
          "RAM39 is not imported by the library root")

    # no forbidden constructs
    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r39), f"forbidden {tok} in RAM39")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q45-506.md](lean-506-guard-q45-506.md) §3. E43",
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
        "| (1) The register setup: `ldList` from the bundle cells, with `Runs`/spec | **DONE.**",
        "| (2) The zeroing composition, with `Runs`/spec | **DONE.**",
        "| (3) The assembly with `preCodeW` into `GuardIn20W` | **PARTIAL.**",
        "| (4) The `(Q)` table and the `56^(L-1)` loop | Not done; still prepared inputs. |",
        "| (5) Drop the prepared inputs and close E43 | Not done: E43 stays OPEN. |",
        "The `preCodeW` step rebuilding the `GuardIn20W` record is not proved",
        "No `Runs` theorem for it exists",
        "there is no proved `Runs` for that loop",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)

    # the note's numeric inventory: every cost it quotes is the proved one
    for phrase, k in (("`17` steps", 3), ("`73` steps", 3),
                      ("136 n + 105", 4), ("136 * n + 13", 1)):
        check(noted.count(phrase) == k,
              "the note's cost inventory changed for " + phrase)
    check("loop are not yet done, so E43 stays OPEN" in noted,
          "the note's opening status no longer says E43 stays OPEN")


def run_mutations(ram39: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new39, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        # checks performed on a rejected mutant are not part of the accepted
        # verification, so they are not counted in the printed total
        saved = CHECKS
        try:
            verify(new39, newmain, newgap, newnote)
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
    expect_fail(sub("Runs (block (letterSetup n L)) st t 17",
                    "Runs (block (letterSetup n L)) st t 16", ram39),
                main, gap, note, "register-setup cost changed")
    expect_fail(sub("Runs (zeroAll n L) st t 73", "Runs (zeroAll n L) st t 72", ram39),
                main, gap, note, "zeroing cost changed")
    expect_fail(sub("Runs letterPass s t (16 * (n * L) + 136 * n + 13)",
                    "Runs letterPass s t (16 * (n * L) + 136 * n + 12)", ram39),
                main, gap, note, "letter-pass cost changed")
    expect_fail(sub("Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 105)",
                    "Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 104)",
                    ram39), main, gap, note, "assembled cost changed")
    expect_fail(sub("AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
                    "AccMem t (n * L + 8) (n * L + 4) (letterSum rr) (letterSqSum rr)",
                    ram39), main, gap, note, "accumulator bases swapped")
    expect_fail(sub("AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
                    "AccMem t (n * L + 4) (n * L + 8) (letterSqSum rr) (letterSum rr)",
                    ram39), main, gap, note, "accumulator statistics swapped")
    expect_fail(sub("(hNL4 : memVal st (SBw n L + 3) = n * L + 4)",
                    "(hNL4 : memVal st (SBw n L + 3) = n * L + 5)", ram39),
                main, gap, note, "sum base changed")
    expect_fail(sub("(hCbNL : cb ≤ n * L)", "(hCbNL : cb ≤ n * L + 1)", ram39),
                main, gap, note, "zeroing ordering weakened")
    expect_fail(sub("CntMem t cb (fun _ => 0)", "CntMem t cb (fun _ => 1)", ram39),
                main, gap, note, "count table no longer zeroed")
    expect_fail(sub("¬(n * L + 4 ≤ x ∧ x < n * L + 12)",
                    "¬(n * L + 4 ≤ x ∧ x < n * L + 11)", ram39),
                main, gap, note, "zeroing frame narrowed")
    expect_fail(sub("regVal t rAdr = n * L + 11", "regVal t rAdr = n * L + 10", ram39),
                main, gap, note, "address conclusion changed")
    # definition mutation
    expect_fail(sub(".seq (zeroAll n L) (.seq (block (letterSetup n L)) letterPass)",
                    ".seq (zeroAll n L) (.seq letterPass (block (letterSetup n L)))",
                    ram39), main, gap, note, "assembled program reordered")
    expect_fail(sub("(rSqBase, SBw n L + 4), (rBase, cellRb)]",
                    "(rSqBase, SBw n L + 4), (rBase, cellGb)]", ram39),
                main, gap, note, "setup reads a different cell")
    expect_fail(ram39 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    expect_fail(ram39 + "\nconstant sneaky : False\n", main, gap, note,
                "unpinned constant added")
    expect_fail(ram39 + "\ninductive Sneaky : Type where | mk : Sneaky\n", main, gap, note,
                "unpinned inductive added")
    expect_fail(ram39 + "\nnotation \"Ψ\" => 1\n", main, gap, note,
                "unpinned notation added")
    # registration mutations
    expect_fail(ram39, main.replace(REG_BLOCK[0] + "\n", "", 1), gap, note,
                "registration removed")
    expect_fail(ram39, main.replace(REG_BLOCK[0], REG_BLOCK[0] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration duplicated")
    expect_fail(ram39, main.replace(REG_BLOCK[0] + "\n" + REG_BLOCK[1],
                                   REG_BLOCK[1] + "\n" + REG_BLOCK[0], 1),
                gap, note, "registration reordered")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram39, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram39, main, gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1),
                note, "duplicate STATUS")
    expect_fail(ram39, main, gap.replace(
        "[lean-506-guard-q45-506.md](lean-506-guard-q45-506.md) §3. E43",
        "[lean-506-guard-q44-506.md](lean-506-guard-q44-506.md) §3. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram39, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    expect_fail(ram39, main, gap.replace(e43, re.sub(
        r"^AUDIT: .*\n", "", e43, count=1, flags=re.M), 1), note, "E43 AUDIT removed")
    # note mutations
    expect_fail(ram39, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram39, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")
    expect_fail(ram39, main, gap, sub("| (3) The assembly with `preCodeW` into `GuardIn20W` | **PARTIAL.**",
                                     "| (3) The assembly with `preCodeW` into `GuardIn20W` | **DONE.**", note),
                "note claims the assembly done")
    expect_fail(ram39, main, gap, sub(
        "| (4) The `(Q)` table and the `56^(L-1)` loop | Not done; still prepared inputs. |",
        "| (4) The `(Q)` table and the `56^(L-1)` loop | Done in-program. |", note),
        "note claims the (Q) table done")
    expect_fail(ram39, main, gap, sub(
        "| (5) Drop the prepared inputs and close E43 | Not done: E43 stays OPEN. |",
        "| (5) Drop the prepared inputs and close E43 | Done: E43 is closed. |", note),
        "note claims E43 closed")
    expect_fail(ram39, main, gap, sub(
        "The `preCodeW` step rebuilding the `GuardIn20W` record is not proved",
        "The `preCodeW` step rebuilding the `GuardIn20W` record is proved", note),
        "note claims the preCodeW assembly proved")
    expect_fail(ram39, main, gap, sub("No `Runs` theorem for it exists",
                                     "A `Runs` theorem for it exists", note),
                "note claims the (Q) loop proved")
    expect_fail(ram39, main, gap, sub("there is no proved `Runs` for that loop",
                                     "there is a proved `Runs` for that loop", note),
                "note claims the exponentiation loop proved")
    expect_fail(ram39, main, gap, sub(
        "| (1) The register setup: `ldList` from the bundle cells, with `Runs`/spec | **DONE.**",
        "| (1) The register setup: `ldList` from the bundle cells, with `Runs`/spec | **PARTIAL.**",
        note), "note downgrades a finished row (should still be rejected as a mismatch)")
    # the note's quoted costs and its opening status are pinned too
    expect_fail(ram39, main, gap, sub("in `17` steps without touching memory",
                                     "in `16` steps without touching memory", note),
                "note setup steps changed")
    expect_fail(ram39, main, gap, sub("in `73` steps; it zeroes", "in `72` steps; it zeroes",
                                     note), "note zeroing steps changed")
    expect_fail(ram39, main, gap, sub("`16 (n L) + 136 n + 105` steps",
                                     "`16 (n L) + 136 n + 104` steps", note),
                "note ledger cost changed")
    expect_fail(ram39, main, gap, sub("16 * (n * L) + 136 * n + 13",
                                     "16 * (n * L) + 136 * n + 12", note),
                "note letter-pass cost changed")
    expect_fail(ram39, main, gap, sub("loop are not yet done, so E43 stays OPEN",
                                     "loop are done, so E43 is closed", note),
                "note opening status claims E43 closed")
    # the NOTE citation is exact, and the import is required
    expect_fail(ram39, main, gap.replace(
        "[lean-506-guard-q45-506.md](lean-506-guard-q45-506.md) §3",
        "[x](lean-506-guard-q45-506.md.bak) §3", 1), note,
        "NOTE cites a .bak of the note")
    expect_fail(ram39, main.replace("import AssemblyP1.Noisy5BLGuardRAM39\n", "", 1),
                gap, note, "import removed")


def main_run() -> int:
    try:
        ram39 = RAM39.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram39, main, gap, note)
        run_mutations(ram39, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
