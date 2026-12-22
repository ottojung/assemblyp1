#!/usr/bin/env python3
"""Finite structural and statement-level checks for q54 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM50`` is pinned by the SHA-256 of
    its normalised whole statement (binders and type up to the proof for
    theorems, the whole body for definitions and structures), with a
    completeness check that rejects a new unpinned declaration of any form
    and a duplicate-name check;
  * the exact field lists of ``GuardInW1`` (15 fields, no ``hGMem``/``hCnt``),
    ``GuardIn20W1`` (25 more) and ``GuardIn20Pre50`` (8 fields, no
    ``hGMem``/``hCnt``);
  * the exact cost expressions parsed out of the ``Runs`` statements of
    ``zeroAll_reduced_runs1`` (73), ``letterAcc_reduced_runs1``
    (16(nL)+136n+105) and ``setup_runs50``;
  * the ``GuardIn20W1`` hypothesis of ``e43_global_runsW1``, its
    ``803542 * (n L + 1)`` bound and the still-hypothetical ``B2`` fit, and
    the ``(hL17 : L <= 17)`` branch of ``e43_global_runsW_small1`` with its
    ``803843 * (n L + 1)`` bound;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque``;
  * the exact ordered registration list of the ``RAM50`` lines in
    ``AssemblyP1.lean`` (comments stripped) and the module import;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still says E43 stays OPEN and still marks the general ``B2``
    fit as not done;
  * a mutation suite (statement, cost, field-list, registration, gap-map and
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
RAM50 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM50.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q54-506.md"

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


def runs_cost(sig: str, code: str, states: str = "s t") -> str:
    """The exact cost argument of the ``Runs CODE s t COST`` conclusion."""
    marker = "Runs " + code + " " + states + " "
    k = sig.find(marker)
    if k < 0:
        raise Fail(f"no Runs conclusion for {code}")
    rest = sig[k + len(marker):]
    if not rest.startswith("("):
        return re.match(r"\S+", rest).group(0)
    depth = 0
    for i, ch in enumerate(rest):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return norm(rest[1:i])
    raise Fail(f"unbalanced cost for {code}")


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
# declaration of Noisy5BLGuardRAM50.
WHOLE_50 = {
    "GuardInW1": ("structure", "528bf149d3b179d7e720cafc6dc6d0127d0bf04f055986149e56b7eff23a2c87"),
    "GuardIn20W1": ("structure", "84c97e295042fb74666deb335cb5af1c500e75cc1d8bfb35ea141fa4a5dbfc3f"),
    "GuardIn20W0.toGuardIn20W1": ("theorem", "5a659f1e6865b86131f842b24e1a10ed29a2afecb616b42e82b9732d21b541dc"),
    "GuardIn20W1.toGuardIn20W0": ("theorem", "2daf2c80741929458133b4e8896c920402b77d8054886cb446fabd3d28103184"),
    "of_mem_eq_at_two1": ("theorem", "c8ddd5038fb8f209b8f4c9dd253801e6136f7d0d0ac3773f47e22288744dbb05"),
    "guardIn20W_frame_of1": ("theorem", "bea25d49be7212753853eef5a1892dbebdb17a3afaffade331c2610c02afe95e"),
    "zeroAll_reduced_runs1": ("theorem", "0b71f709fff4caf2c1732f72fce8348ca85cd10203bb26386e7cf59700dbcd93"),
    "letterAcc_reduced_runs1": ("theorem", "8b62e5fb7dcad182dfc256aacf9de4ee3c1fa53e220d111c6155ec2625a5921b"),
    "e43_global_runsW1": ("theorem", "001d60872ab08b3e6e4ab54d6686284e08b7aee3b858b822bb1b31113f5e75a7"),
    "GuardIn20Pre50": ("structure", "7e89b2454246bc9113c66245a6bb4cf2cb751221a7e8230cb8ad6b0ef70690bf"),
    "GuardIn20Pre49.toGuardIn20Pre50": ("theorem", "e33022df15cf34bdf0dc42d47157e65477eaa575312d9d9260985589bfa492fb"),
    "setup_runs50": ("theorem", "c4dc9f09817ecabec09f558066af243f2fbf568b4780736265de1eca5b5ccec1"),
    "e43_global_runsW_small1": ("theorem", "cc59ca3098b5a7f922ed38301f8a166bea358806b9fb64a77db9d75ca7c95b52"),
}

# Exact field lists, parsed from the structure declarations.
W1_FIELDS = ["hN", "hL", "hU", "hCb", "hGBase", "hQBase", "hNL4", "hNL8",
             "hU2", "hOne", "hReads", "hGenome", "hCb4", "hQw", "hGw"]
Q1_FIELDS = ["hMem0", "hMemRb", "hMemGb", "hMemL", "hBndBase", "hC0v",
             "hL59v", "hBTv", "hBDenv", "hGBv", "hZero", "hOnev",
             "hBndDisjR", "hDisjG", "hBndW", "hRbW", "hGbW", "hLow", "hSB",
             "hCbOut", "hAcc4Out", "hAcc8Out", "hAccW", "hQOut", "hGBaseOut"]
PRE50_FIELDS = ["hN", "hL", "hU", "hMem0", "hMemRb", "hMemGb", "hReads",
                "hGenome"]

# (declaration, Runs code, exact cost, states)
COSTS = [
    ("zeroAll_reduced_runs1", "(zeroAll n L)", "73", "st t"),
    ("letterAcc_reduced_runs1", "(letterAccCode n L)",
     "16 * (n * L) + 136 * n + 105", "st t"),
    ("setup_runs50", "setupCode49",
     "1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1)))",
     "st t"),
]

REG_50 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.GuardIn20W0.toGuardIn20W1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.GuardIn20W1.toGuardIn20W0",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.of_mem_eq_at_two1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.zeroAll_reduced_runs1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.letterAcc_reduced_runs1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.guardIn20W_frame_of1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.e43_global_runsW1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.setup_runs50",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.e43_global_runsW_small1",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM50.GuardIn20Pre49.toGuardIn20Pre50",
]

# The verdict of the q54 review, quoted by the E43 gap-map entry.
REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q54-1..2, E43 stays OPEN**")

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# The exact GuardIn20W1 conclusion of setup_runs50 (normalised).
SETUP50_CONCL = (
    "GuardIn20W1 t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW "
    "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr"
)


def field_names(decl: str) -> list[str]:
    return re.findall(r"\b(h[A-Za-z0-9]+)\s*:", decl)


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram50: str, main: str, gap: str, note: str) -> None:
    r50 = strip_comments(ram50)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r50)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM50")
    check(set(found) == set(WHOLE_50), "not every declaration of RAM50 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r50) if name}
    for name, (kind, h) in WHOLE_50.items():
        check(kinds[name] == kind, f"the kind of {name} changed")
        check(sha(decl_text(r50, kind, name)) == h, f"the statement of {name} changed")
    # Completeness: DECL only sees a declaration that starts a line, so a
    # declaration appended to the end of an existing line would otherwise
    # escape the pin set.  Every declaration keyword must belong to a DECL
    # match.
    for m in DECLKW.finditer(r50):
        line_start = r50.rfind("\n", 0, m.start()) + 1
        d = DECL.match(r50, line_start)
        check(d is not None and d.start() <= m.start() < d.end(),
              f"declaration keyword {m.group(0)!r} is not in a pinned declaration")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r50), f"forbidden {tok} in RAM50")

    # the smaller bundle: exact field lists, without the two input memories
    w1 = field_names(full_decl(r50, "GuardInW1", "structure"))
    q1 = field_names(full_decl(r50, "GuardIn20W1", "structure"))
    pre = field_names(full_decl(r50, "GuardIn20Pre50", "structure"))
    check(w1 == W1_FIELDS, f"GuardInW1 fields changed: {w1}")
    check(q1 == Q1_FIELDS, f"GuardIn20W1 fields changed: {q1}")
    check(pre == PRE50_FIELDS, f"GuardIn20Pre50 fields changed: {pre}")
    for label, fs in (("GuardInW1", w1), ("GuardIn20W1", q1), ("GuardIn20Pre50", pre)):
        check("hGMem" not in fs, f"{label} prepares the genome region again")
        check("hCnt" not in fs, f"{label} prepares the count table again")
    check(len(w1) == 15 and len(q1) == 25 and len(pre) == 8, "a bundle field count changed")

    for name, code, cost, states in COSTS:
        check(runs_cost(signature(r50, name), code, states) == cost,
              f"the cost of {name} changed: {cost}")

    ssig = norm(signature(r50, "setup_runs50"))
    check(SETUP50_CONCL in ssig, "the GuardIn20W1 conclusion of setup_runs50 changed")
    gsig = norm(signature(r50, "e43_global_runsW1"))
    check("(h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1))" in gsig,
          "e43_global_runsW1 no longer starts from GuardIn20W1")
    check("GuardIn20W0" not in gsig, "e43_global_runsW1 mentions the old bundle")
    check("K ≤ 803542 * (n * L + 1)" in gsig,
          "the global constant of e43_global_runsW1 changed")
    check("(hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L)" in gsig,
          "the B2 fit is no longer a hypothesis of e43_global_runsW1")
    check("L ≤ 17" not in gsig, "e43_global_runsW1 gained an L <= 17 restriction")
    msig = norm(signature(r50, "e43_global_runsW_small1"))
    check("(hL17 : L ≤ 17)" in msig, "e43_global_runsW_small1 lost its L <= 17 branch")
    check("K ≤ 803843 * (n * L + 1)" in msig,
          "the small-branch constant of e43_global_runsW_small1 changed")
    check("GuardIn20Pre50" in msig, "e43_global_runsW_small1 no longer starts from GuardIn20Pre50")

    # registration (comments are stripped, so a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM50\b", ln)]
    check(reg == REG_50, "the RAM50 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM50" for ln in main.splitlines()),
          "Noisy5BLGuardRAM50 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q54-506.md](lean-506-guard-q54-506.md) §3. E43",
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    maudit = re.search(r"^AUDIT: (.*)$", block43, re.M)
    check(maudit is not None and norm(maudit.group(1)) ==
          "[lean-506-guard-q54-review-506.md](lean-506-guard-q54-review-506.md) §Overall",
          "the E43 AUDIT does not cite the q54 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q54 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check("Noisy5BLGuardRAM50" in mstat.group(1),
          "the E43 STATUS does not mention the q54 module")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the remaining items as not done
    noted = norm(note)
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "| (2) Keep the `B2` fit restricted to `L <= 17` | **Kept.**",
        "| (3) What must remain a prepared input |",
        "The `B2` word fit in general.",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram50: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new50, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new50, newmain, newgap, newnote)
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
    expect_fail(sub("Runs (zeroAll n L) st t 73",
                    "Runs (zeroAll n L) st t 72", ram50),
                main, gap, note, "zeroing cost changed")
    expect_fail(sub("16 * (n * L) + 136 * n + 105",
                    "16 * (n * L) + 136 * n + 104", ram50),
                main, gap, note, "letter pass cost changed")
    expect_fail(sub("10 * ceilLog2 (16 * L) + 31",
                    "10 * ceilLog2 (16 * L) + 30", ram50),
                main, gap, note, "setup cost changed")
    expect_fail(sub("hGenome : GenomeFlat st gb g",
                    "hGenome : GenomeFlat st gb g\n  hGMem : GMem st gBase g", ram50),
                main, gap, note, "GuardInW1 prepares the genome region again")
    expect_fail(sub("hDisjG : rb + n * L ≤ gb", "", ram50),
                main, gap, note, "GuardIn20W1 lost a field")
    expect_fail(sub("K ≤ 803542 * (n * L + 1)", "K ≤ 803541 * (n * L + 1)", ram50),
                main, gap, note, "global constant changed")
    expect_fail(sub("(hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L)",
                    "(hfit : True)", ram50),
                main, gap, note, "B2 fit removed from e43_global_runsW1")
    expect_fail(sub("(hL17 : L ≤ 17)", "(hL17 : L ≤ 18)", ram50),
                main, gap, note, "small-branch restriction weakened")
    expect_fail(sub("(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr := by\n  have hLa := layoutW_facts hF hL2\n  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN\n  obtain ⟨s1, hpow",
                    "(gBaseW n L u) (qBaseW n L) (qBaseW n L) g rr := by\n  have hLa := layoutW_facts hF hL2\n  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN\n  obtain ⟨s1, hpow", ram50),
                main, gap, note, "setup_runs50 conclusion changed")
    expect_fail(sub("hGenome : GenomeFlat st (gbW n L u) g",
                    "hGenome : GenomeFlat st (gbW n L u) g\n  hCnt : CntMem st cbW (fun a => readCount g a)", ram50),
                main, gap, note, "GuardIn20Pre50 prepares the count table again")
    expect_fail(sub("theorem of_mem_eq_at_two1", "theorem zeroAll_reduced_runs1", ram50),
                main, gap, note, "duplicate declaration name in RAM50")
    expect_fail(ram50.replace("end AssemblyP1.Noisy5BLGuardRAM50",
                              "theorem extra : True := trivial\n\nend AssemblyP1.Noisy5BLGuardRAM50"),
                main, gap, note, "new unpinned declaration in RAM50")
    expect_fail(ram50.replace("end AssemblyP1.Noisy5BLGuardRAM50",
                              "end AssemblyP1.Noisy5BLGuardRAM50 theorem extra : True := trivial"),
                main, gap, note, "declaration appended to the end line")

    # registration mutations
    expect_fail(ram50, sub(REG_50[0] + "\n" + REG_50[1], REG_50[1] + "\n" + REG_50[0], main),
                gap, note, "registration order changed")
    expect_fail(ram50, sub(REG_50[3] + "\n", "", main),
                gap, note, "registration removed")
    expect_fail(ram50, sub("import AssemblyP1.Noisy5BLGuardRAM50",
                          "import AssemblyP1.Noisy5BLGuardRAM49", main),
                gap, note, "RAM50 import removed")

    # gap-map and note mutations (applied to the E43 entry only)
    def in_e43(fn, src):
        blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
        if len(blocks) != 1:
            raise Fail("the E43 entry is not unique")
        b = blocks[0]
        return src[:b.start()] + fn(b.group(0)) + src[b.end():]

    expect_fail(ram50, main,
                in_e43(lambda b: b.replace("LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), gap),
                note, "E43 label changed")
    expect_fail(ram50, main,
                in_e43(lambda b: b.replace(
                    "NOTE: [lean-506-guard-q54-506.md](lean-506-guard-q54-506.md) §3. E43",
                    "NOTE: [lean-506-guard-q54-506.md](lean-506-guard-q54-506.md) §3. E43\nNOTE: duplicate", 1), gap),
                note, "duplicate NOTE line")
    expect_fail(ram50, main,
                in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<mutated ", 1), gap),
                note, "E43 STATUS changed")
    expect_fail(ram50, main,
                in_e43(lambda b: b.replace(
                    "AUDIT: [lean-506-guard-q54-review-506.md](lean-506-guard-q54-review-506.md) §Overall",
                    "AUDIT: [lean-506-guard-q53-review-506.md](lean-506-guard-q53-review-506.md) §Overall", 1), gap),
                note, "E43 AUDIT re-pointed")
    expect_fail(ram50, main,
                in_e43(lambda b: b.replace(
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-Q54-1..2, E43 stays OPEN**>>",
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**>>", 1), gap),
                note, "E43 AUDIT-STATUS weakened")
    expect_fail(ram50, main,
                in_e43(lambda b: b.replace(
                    "NOTE: [lean-506-guard-q54-506.md](lean-506-guard-q54-506.md) §3. E43",
                    "NOTE: [lean-506-guard-q53-506.md](lean-506-guard-q53-506.md) §3. E43", 1), gap),
                note, "E43 NOTE re-pointed")
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M).group(1)
    expect_fail(ram50, main, gap,
                note.replace(note_status, note_status.replace("E43 stays OPEN", "E43 is proved"), 1),
                "note STATUS changed")
    expect_fail(ram50, main, gap,
                note.replace("E43 stays OPEN.**", "E43 is proved.**", 1),
                "note opening status changed")
    expect_fail(ram50, main, gap,
                note.replace("| (2) Keep the `B2` fit restricted to `L <= 17` | **Kept.**",
                             "| (2) Keep the `B2` fit restricted to `L <= 17` | **Done in general.**", 1),
                "note claims a general B2 discharge")


def main() -> None:
    ram50 = RAM50.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    verify(ram50, main_src, gap, note)
    accepted = CHECKS
    run_mutations(ram50, main_src, gap, note)
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    main()
