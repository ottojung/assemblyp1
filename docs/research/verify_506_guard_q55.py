#!/usr/bin/env python3
"""Finite structural and statement-level checks for q55 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM51`` is pinned by the SHA-256 of
    its normalised whole statement (binders and type up to the proof for
    theorems, the whole body for definitions), with a completeness check that
    rejects a new unpinned declaration of any form and a duplicate-name
    check;
  * the body of ``B2Fits`` is exactly ``2 * 56 ^ (L - 1) < 2 ^ width n L``;
  * the exact normalised statement of each of the ten registered endpoints:
    the width branch ``b2_lt_width97`` (``35 <= W n L``, ``L <= 97``), its
    sharpness witness ``b2Fits_98_1369568_fails``, the gate branch
    ``b2_lt_width_gate135`` (``gate``, ``2 <= L``, ``3 <= u``, ``L <= 135``),
    its exactness ``gate135_sharp``, the intrinsic-denominator pair
    ``diffSmall_den_eq`` and ``den_lt_width_implies_b2Fits``, the conditional
    theorem ``e43_global_runsW_cond`` with ``(hfit : B2Fits n L)`` and
    ``K <= 803542 * (n L + 1)``, and the three branches
    ``e43_global_runsW_of_fit``, ``e43_global_runsW_small97``,
    ``e43_global_runsW_gate135`` with ``K <= 803843 * (n L + 1)``;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the exact ordered registration list of the ``RAM51`` lines in
    ``AssemblyP1.lean`` (comments stripped) and the module import;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note, the
    ``AUDIT``/``AUDIT-STATUS`` pair quotes the q55 review's verdict and the
    label is still ``OPEN``;
  * the note still says E43 stays OPEN and still marks the general ``B2``
    fit as not done;
  * a finite computation (exact integers, not a proof) of the gate threshold
    ``n_min(L) = 10^7 L (3 + ceilLog2 L + 3)``: the fit holds for every
    ``L <= 135`` and fails at ``136``, matching ``b2_lt_width_gate135`` and
    ``gate135_sharp``;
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
RAM51 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM51.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q55-506.md"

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
# declaration of Noisy5BLGuardRAM51.
WHOLE_51 = {
    "B2Fits": ("def", "123f200dd51d00b908e313260a9bb984b0c49d942527b8218d3e58a8ae8d1f46"),
    "b2Fits_iff": ("theorem", "4b53ccdd2f1d6739a7d2f05f7dc84b019f5a11e69162233944ca763fd1d87119"),
    "width_mono_n": ("theorem", "7954dd19878c3c61e52467a440a036dd23445f3e77b3d13945d717603b1c5f14"),
    "b2Fits_mono_n": ("theorem", "c2847dd6086f9e59f0712edd2ae3636576c15e5fae57c95c9d4a48c2288d3d17"),
    "pow_two_le_of_le": ("theorem", "89efbdfdc0097b1a15e95c749f45e7576dd4b60fb1d61bad0b4201adef599f10"),
    "b2_97_lt": ("theorem", "770d24c001cb6097b75d48528db8cff0a1109f6754a1bd78d69c5cd3ec3169f5"),
    "b2_lt_width97": ("theorem", "abb4e1326fae78545b08ff669fa5bb730359101a83c8166f2211d200317c4aa6"),
    "b2Fits_98_1369568_fails": ("theorem", "4321d28ca924cf985bd73c1d11d38fd8c140c78c13cbac534250ac500bf65b1b"),
    "b2_130_lt": ("theorem", "638a29f666c08719efa905048980e4a9f85b38312459c25dab1566f657a263b3"),
    "b2_135_lt": ("theorem", "6f8c69078ee139b05bb6995ea97339b79cad4f09a641c7b595e913b7b08d1f62"),
    "b2_lt_width_gate135": ("theorem", "5e0a40dfb18ac62032bc39eeb8e8f4e97912d067f7ecea1d222776cefb7c4fdc"),
    "gate135_sharp": ("theorem", "dedd96cbcef7cb12217f9a2715b3d5c824c5462d324668ca4c29ed633224fda2"),
    "diffSmall_den_eq": ("theorem", "b52ca962b0431b7e389ce41020230efa7473ad339dfaa3e2b39c6b796be71c91"),
    "den_lt_width_implies_b2Fits": ("theorem", "1e852097f83ef17bb3a482448ee1278c3a667abb0c31a9d8e38583ab2fcf87a0"),
    "e43_global_runsW_cond": ("theorem", "de5235708a40950e4e55620935349a20894429475e0f13d6341eb604ed450ac6"),
    "e43_global_runsW_of_fit": ("theorem", "ab3d5c74419434126280bc4107c6036e77234e557d7a3e04b0b621014cb941ec"),
    "e43_global_runsW_small97": ("theorem", "336fa9cbd641216f28c664b5852a77add76f95dc12c95eb43dc2676747fa7946"),
    "e43_global_runsW_gate135": ("theorem", "8f136dcff732d229bdf909d7fcad0c797c2a89ae3f0ada9d4ed1550add9a8d9e"),
}

# The exact normalised statements of the registered endpoints.
EXPECT_SIG = {
    "b2_lt_width97":
        '{n L : ℕ} (hW : 35 ≤ W n L) (h97 : L ≤ 97) : B2Fits n L',
    "b2Fits_98_1369568_fails":
        ': ¬ B2Fits 1369568 98',
    "b2_lt_width_gate135":
        '{n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (h135 : L ≤ 135) : B2Fits n L',
    "gate135_sharp":
        ': gate 136 3 19040000000 = true ∧ ¬ B2Fits 19040000000 136',
    "diffSmall_den_eq":
        '{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : (diffSmall hn hL hL2 g w r).den = L * n * (2 * 56 ^ (L - 1))',
    "den_lt_width_implies_b2Fits":
        '{n L : ℕ} (hn : 0 < n) (hL : 0 < L) (h : L * n * (2 * 56 ^ (L - 1)) < 2 ^ width n L) : B2Fits n L',
    "e43_global_runsW_cond":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : B2Fits n L) (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) : ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_global_runsW_of_fit":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hfit : B2Fits n L) (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_global_runsW_small97":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL97 : L ≤ 97) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
    "e43_global_runsW_gate135":
        '{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hL135 : L ≤ 135) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)} (hpre : GuardIn20Pre50 st L n u g rr) : ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧ K ≤ 803843 * (n * L + 1) ∧ regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)',
}

B2FITS_BODY = '(n L : ℕ) : Prop := 2 * 56 ^ (L - 1) < 2 ^ width n L'

REG_51 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.b2_lt_width97",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.b2Fits_98_1369568_fails",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.b2_lt_width_gate135",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.gate135_sharp",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.diffSmall_den_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.den_lt_width_implies_b2Fits",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.e43_global_runsW_cond",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.e43_global_runsW_of_fit",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.e43_global_runsW_small97",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM51.e43_global_runsW_gate135",
]

# The verdict of the q55 review, quoted by the E43 gap-map entry.
REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q55-1..2, E43 stays OPEN**")

REVIEW = "[lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md) §Overall"

NOTE_CITATION = "[lean-506-guard-q55-506.md](lean-506-guard-q55-506.md) §3. E43"

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# the finite gate-threshold computation (evidence, not a proof)
# ---------------------------------------------------------------------------

def word_exp(n: int, L: int) -> int:
    return (n * L + L + 2).bit_length() - 1 + 8


def width(n: int, L: int) -> int:
    return 16 * word_exp(n, L)


def fits(n: int, L: int) -> bool:
    return 2 * 56 ** (L - 1) < 2 ** width(n, L)


def clog(L: int) -> int:
    k = 0
    while (1 << k) < L:
        k += 1
    return k


def gate_min_n(L: int, u: int) -> int:
    return 10 ** 7 * L * (u + clog(L) + 3)


def gate_threshold() -> int:
    L = 2
    while fits(gate_min_n(L, 3), L):
        L += 1
    return L - 1


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram51: str, main: str, gap: str, note: str) -> None:
    r51 = strip_comments(ram51)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r51)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM51")
    check(set(found) == set(WHOLE_51), "not every declaration of RAM51 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r51) if name}
    for name, (kind, h) in WHOLE_51.items():
        check(kinds[name] == kind, f"the kind of {name} changed")
        check(sha(decl_text(r51, kind, name)) == h, f"the statement of {name} changed")
    # Completeness: DECL only sees a declaration that starts a line, so a
    # declaration appended to the end of an existing line would otherwise
    # escape the pin set.  Every declaration keyword must belong to a DECL
    # match.
    for m in DECLKW.finditer(r51):
        line_start = r51.rfind("\n", 0, m.start()) + 1
        d = DECL.match(r51, line_start)
        check(d is not None and d.start() <= m.start() < d.end(),
              f"declaration keyword {m.group(0)!r} is not in a pinned declaration")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r51), f"forbidden {tok} in RAM51")

    check(full_decl(r51, "B2Fits", "def") == B2FITS_BODY,
          "the body of B2Fits changed")
    for name, expected in EXPECT_SIG.items():
        check(signature(r51, name) == expected,
              f"the statement of {name} changed")

    # registration (comments are stripped, so a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM51\b", ln)]
    check(reg == REG_51, "the RAM51 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM51" for ln in main.splitlines()),
          "Noisy5BLGuardRAM51 is not imported by the library root")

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
          "the E43 AUDIT does not cite the q55 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q55 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check("Noisy5BLGuardRAM51" in mstat.group(1),
          "the E43 STATUS does not mention the q55 module")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the remaining items as not done
    noted = norm(note)
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "| (1) Can the guard avoid the `B2` word fit? A different `56 ^ (L - 1)` loop bound? | **No, not without changing the statistic.**",
        "| (2) The exact conditional theorem that remains | **`e43_global_runsW_cond`**",
        "| (3) What must remain a prepared input |",
        "The `B2` fit is still not discharged in general.",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)

    # finite computation of the gate threshold (evidence, not a proof)
    check(gate_threshold() == 135,
          "the finite gate computation does not give the threshold 135")
    # the note's sharpness points must match the proved witnesses (review R-Q55-1)
    check("sharp at `L = 98` (`b2Fits_98_1369568_fails`)" in noted,
          "the note no longer records the width sharpness point and its witness")
    check("fails at `L = 136` with the gate-minimal `n = 19040000000`" in noted,
          "the note no longer records the gate sharpness point and its witness")
    check(gate_min_n(136, 3) == 19040000000,
          "the gate-minimal n at L = 136 is not 19040000000")
    check(clog(136) == 8, "ceilLog2 136 is not 8")
    check(not fits(19040000000, 136),
          "the fit holds at the claimed sharpness point")
    check(all(fits(gate_min_n(L, 3), L) for L in range(2, 136)),
          "the fit fails somewhere below the claimed threshold")


def run_mutations(ram51: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new51, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new51, newmain, newgap, newnote)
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
    expect_fail(sub("(h97 : L ≤ 97)", "(h97 : L ≤ 98)", ram51),
                main, gap, note, "width branch weakened")
    expect_fail(sub("(h135 : L ≤ 135)", "(h135 : L ≤ 136)", ram51),
                main, gap, note, "gate branch weakened")
    expect_fail(sub("¬ B2Fits 1369568 98", "¬ B2Fits 1369569 98", ram51),
                main, gap, note, "sharpness witness changed")
    expect_fail(sub("¬ B2Fits 19040000000 136", "¬ B2Fits 19040000000 135", ram51),
                main, gap, note, "gate sharpness changed")
    expect_fail(sub("¬ B2Fits 19040000000 136", "¬ B2Fits 19040000000 136 ∧ True", ram51),
                main, gap, note, "sharpness conjunction changed")
    expect_fail(sub("Prop := 2 * 56 ^ (L - 1) < 2 ^ width n L",
                    "Prop := 2 * 56 ^ (L - 1) ≤ 2 ^ width n L", ram51),
                main, gap, note, "B2Fits relaxed")
    expect_fail(sub("(hfit : B2Fits n L)", "(hfit : True)", ram51),
                main, gap, note, "fit removed from the conditional theorem")
    expect_fail(sub("K ≤ 803542 * (n * L + 1)", "K ≤ 803541 * (n * L + 1)", ram51),
                main, gap, note, "conditional constant changed")
    expect_fail(sub("K ≤ 803843 * (n * L + 1)", "K ≤ 803842 * (n * L + 1)", ram51),
                main, gap, note, "branch constant changed")
    expect_fail(sub("(hL97 : L ≤ 97)", "(hL97 : L ≤ 17)", ram51),
                main, gap, note, "small97 branch weakened")
    expect_fail(sub("(hL135 : L ≤ 135)", "(hL135 : L ≤ 130)", ram51),
                main, gap, note, "gate135 branch weakened")
    expect_fail(sub("(h : L * n * (2 * 56 ^ (L - 1)) < 2 ^ width n L)",
                    "(h : L * n * 2 < 2 ^ width n L)", ram51),
                main, gap, note, "denominator hypothesis changed")
    expect_fail(sub("theorem b2_130_lt", "theorem b2_135_lt", ram51),
                main, gap, note, "duplicate declaration name in RAM51")
    expect_fail(ram51.replace("end AssemblyP1.Noisy5BLGuardRAM51",
                              "theorem extra : True := trivial\n\nend AssemblyP1.Noisy5BLGuardRAM51"),
                main, gap, note, "new unpinned declaration in RAM51")
    expect_fail(ram51.replace("end AssemblyP1.Noisy5BLGuardRAM51",
                              "end AssemblyP1.Noisy5BLGuardRAM51 theorem extra : True := trivial"),
                main, gap, note, "declaration appended to the end line")

    # registration mutations
    expect_fail(ram51, sub(REG_51[0] + "\n" + REG_51[1], REG_51[1] + "\n" + REG_51[0], main),
                gap, note, "registration order changed")
    expect_fail(ram51, sub(REG_51[4] + "\n", "", main),
                gap, note, "registration removed")
    expect_fail(ram51, sub("import AssemblyP1.Noisy5BLGuardRAM51",
                          "import AssemblyP1.Noisy5BLGuardRAM50", main),
                gap, note, "RAM51 import removed")

    # gap-map and note mutations (applied to the E43 entry only)
    def in_e43(fn, src):
        blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
        if len(blocks) != 1:
            raise Fail("the E43 entry is not unique")
        b = blocks[0]
        return src[:b.start()] + fn(b.group(0)) + src[b.end():]

    expect_fail(ram51, main,
                in_e43(lambda b: b.replace("LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), gap),
                note, "E43 label changed")
    expect_fail(ram51, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: " + NOTE_CITATION + "\nNOTE: duplicate", 1), gap),
                note, "duplicate NOTE line")
    expect_fail(ram51, main,
                in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<mutated ", 1), gap),
                note, "E43 STATUS changed")
    expect_fail(ram51, main,
                in_e43(lambda b: b.replace("NOTE: " + NOTE_CITATION,
                                           "NOTE: [lean-506-guard-q54-506.md](lean-506-guard-q54-506.md) §3. E43", 1), gap),
                note, "E43 NOTE re-pointed")
    expect_fail(ram51, main,
                in_e43(lambda b: b.replace(
                    "AUDIT: [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md) §Overall",
                    "AUDIT: [lean-506-guard-q54-review-506.md](lean-506-guard-q54-review-506.md) §Overall", 1), gap),
                note, "E43 AUDIT re-pointed")
    expect_fail(ram51, main,
                in_e43(lambda b: b.replace(
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-Q55-1..2, E43 stays OPEN**>>",
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**>>", 1), gap),
                note, "E43 AUDIT-STATUS weakened")
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M).group(1)
    expect_fail(ram51, main, gap,
                note.replace(note_status, note_status.replace("E43 stays OPEN", "E43 is proved"), 1),
                "note STATUS changed")
    expect_fail(ram51, main, gap,
                note.replace("E43 stays OPEN.**", "E43 is proved.**", 1),
                "note opening status changed")
    expect_fail(ram51, main, gap,
                note.replace("The `B2` fit is still not discharged\nin general.",
                             "The `B2` fit is now discharged in general.", 1),
                "note claims a general B2 discharge")
    expect_fail(ram51, main, gap,
                note.replace("## Ledger", "## Summary", 1),
                "note Ledger removed")


def main() -> None:
    ram51 = RAM51.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    verify(ram51, main_src, gap, note)
    accepted = CHECKS
    run_mutations(ram51, main_src, gap, note)
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    main()
