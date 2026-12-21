#!/usr/bin/env python3
"""Finite structural and statement-level checks for q50 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM45`` (the reduced bundle, the
    ``(Q)`` builder frame, the reduced letter pass, the reassembly and the
    global E43 theorem) is pinned by the SHA-256 of its normalised whole
    statement (binders and type up to the proof), with a completeness check
    that rejects a new unpinned declaration of any form;
  * the exact program bodies of ``preCode`` and ``globalCode``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``73``, ``16 (n L) + 136 n + 105`` and
    ``(16 L + 136) n + 96 GQ u + 55``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM45`` lines in
    ``AssemblyP1.lean`` and the import of the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still marks the remaining prepared inputs as not done and its
    opening status still says E43 stays OPEN;
  * a mutation suite (statement, cost, program, registration, gap-map and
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
RAM45 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM45.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q50-506.md"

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


def program(src: str, name: str) -> str:
    """The normalised body of a ``def`` (after ``:=``)."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"def {name} not found")
    rest = src[m.end():]
    k = rest.find(":=")
    if k < 0:
        raise Fail(f"def {name} has no body")
    body = rest[k + 2:]
    nxt = re.search(r"^(?:@\[|(?:private |protected |noncomputable |partial |unsafe |"
                    r"scoped |local )*(?:theorem|lemma|def|abbrev|structure|inductive|"
                    r"class|instance|example|macro|syntax|notation|elab|macro_rules|"
                    r"attribute|mutual|set_option|open|namespace|section|end)\b)",
                    body, re.M)
    if nxt:
        body = body[:nxt.start()]
    return norm(body)


def full_decl(src: str, name: str, kind: str) -> str:
    """The normalised whole declaration (signature and body) of a definition."""
    m = re.search(r"^" + kind + r"\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"{kind} {name} not found")
    rest = src[m.end():]
    nxt = re.search(r"^(?:@\[|(?:private |protected |noncomputable |partial |unsafe |"
                    r"scoped |local )*(?:theorem|lemma|def|abbrev|structure|inductive|"
                    r"class|instance|example|macro|syntax|notation|elab|macro_rules|"
                    r"attribute|mutual|set_option|open|namespace|section|end)\b)",
                    rest, re.M)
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


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

# SHA-256 of the normalised whole statement of every declaration of
# Noisy5BLGuardRAM45.  Generated from the reviewed source; a changed binder,
# hypothesis or conclusion changes the hash.
WHOLE_45 = {
    "GuardIn20W.toGuardIn20W0": "efec67d8fd6945866129c4db5754f081d2c909431f54cedc454f8ad5fb85ec77",  # theorem
    "GuardIn20W0": "cdae8be9b7ff5da8579f67477ae57a68b8693901f9fd9c417bc71c803dd022a4",  # structure
    "GuardIn20W0.of_mem_eq_at_two": "df9f9ac682dbefc43270a9061410e1708dcbb9bb361df8e056af9518ae0498ff",  # theorem
    "GuardIn20W0.toGuardIn20W": "c45945fced458673058695b6e3f77d90cc73a88b83c1a13bb1aadbc0db6af211",  # theorem
    "GuardInW0": "23041825897a5b046576737a5a89d0129071dafe8c6d6dfb70184ebd71127ec9",  # structure
    "e43_global_runsW": "1749ceb0425cafe8eba49615339bf33c1f6a30c5296036cdbfa7121d84cd83f7",  # theorem
    "globalCode": "92b48398598335b5960f7fea54e78ca190c2d57c82ef324ac86a86580a9f2d53",  # def
    "guardIn20W_frame_of": "36436253bc6f99a90cf967827d2f247cca40c63163ea0cfdf0276e4ce1cc5ad6",  # theorem
    "letterAcc_reduced_runs": "fef290545fa5fbe77aedd2a2ea0cb2c1628de02e9d200982738ec8a6e22f1371",  # theorem
    "not_acc_of_ge": "21d061b4889819f3775198f475cffc030b4af61bbf0cf3d83c4b2f1c26d6b7ec",  # theorem
    "not_acc_of_ge_nl": "ff9f523afc0950b836620a9b98cf5fa37aca89f87a12ddbc246cc8359ebce3af",  # theorem
    "not_cb_region_of_ge": "fa7e7519ee2ccb0514091e2150ea350f7031406e967f3d75ac7cfb469aac1c3e",  # theorem
    "not_gbase_region_of_ge": "f37e370da7135833f79b9471b992a1930d520adaec97aad4761b59dbb63903bc",  # theorem
    "not_gbase_region_of_le": "e93dd46e288162ac4c1ad0f4f40c4082d91afbf9e5e955b6120ae1d5ce3d1d71",  # theorem
    "not_qtab_low": "9bc68fb388d313c5aa685c9dd930b6e4b2ca893df9810024ef1f91471a72ad54",  # theorem
    "not_qtab_of_ge": "b44770a535fa4b93bb0cc581bfa734f08b52c38e4af4bfa585c219c128922224",  # theorem
    "not_qtab_of_ge_end": "192a8c83a3aba80f7331bfd3dc9ecde8f7dc11f64cdfe63f48728fe75333613b",  # theorem
    "not_regions_SBw": "c55abff503b8ec468823f2d7a0995b9814345bc85a06aa428b623c731bb8268f",  # theorem
    "not_regions_low": "96518ad643be8e4b6cc38f35cf7955b67c196a755e5639b5af16ca4a3d5ad074",  # theorem
    "preCode": "b78730b3151e8ccc383e8fdfd37d94011812400af4a118b6a2967062d3549557",  # def
    "pre_cost_bound": "b65af78773835f841aba9eea2594932089ad320ddcd036e09d278a1596fe3432",  # theorem
    "qBody_memEqExcept": "d22970ca9a5fb147067f7a01e320ff64535b8a1433097fee5457313fc3eebb03",  # theorem
    "qTabCode_memEqExcept": "030a812036e215cd2d8a4e681553049780e13bc26e627eae425ad3bcd9cb0941",  # theorem
    "qTabLoop_aux_frame": "ae495672e3ff8345e04eb72e98510ab83ab8a38606f1dfae728bc47ae3ff6d73",  # theorem
    "zeroAll_reduced_runs": "369bbc69c6ed60e5e98e2f88291ee27b00f7550da26531b57df748681c734b4b",  # theorem
}

PROGS = {
    "preCode": ".seq (.seq b2Code (letterAccCode n L)) (.seq (qTabCode n L) (preCodeW n L))",
    "globalCode": ".seq (preCode n L) (e43CodeW n L)",
}

# (declaration, Runs code, exact cost)
COSTS = [
    ("zeroAll_reduced_runs", "(zeroAll n L)", "73", "st t"),
    ("letterAcc_reduced_runs", "(letterAccCode n L)", "16 * (n * L) + 136 * n + 105", "st t"),
    ("qTabCode_memEqExcept", "(qTabCode n L)", "(16 * L + 136) * n + 96 * GQ u + 55", "s t"),
]

REG_45 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.GuardIn20W0",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.GuardIn20W0.toGuardIn20W",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.GuardIn20W0.of_mem_eq_at_two",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.qBody_memEqExcept",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.qTabLoop_aux_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.qTabCode_memEqExcept",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.guardIn20W_frame_of",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.zeroAll_reduced_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.letterAcc_reduced_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM45.e43_global_runsW",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram45: str, main: str, gap: str, note: str) -> None:
    r45 = strip_comments(ram45)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r45)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM45")
    check(set(found) == set(WHOLE_45), "not every declaration of RAM45 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r45) if name}
    for name in WHOLE_45:
        check(sha(decl_text(r45, kinds[name], name)) == WHOLE_45[name],
              f"the statement of {name} changed")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r45), f"forbidden {tok} in RAM45")

    for name, body in PROGS.items():
        check(program(r45, name) == body, f"the program {name} changed")

    for name, code, cost, states in COSTS:
        check(runs_cost(signature(r45, name), code, states) == cost,
              f"the cost of {name} changed: {cost}")

    # the global theorem's explicit constant
    gsig = norm(signature(r45, "e43_global_runsW"))
    check("803542 * (n * L + 1)" in gsig, "the global E43 constant changed")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM45\b", ln)]
    check(reg == REG_45, "the RAM45 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM45" for ln in main.splitlines()),
          "Noisy5BLGuardRAM45 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q50-506.md](lean-506-guard-q50-506.md) §3. E43",
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    check(re.search(r"^## 3\.", note, re.M) is not None,
          "the note has no section 3 for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the remaining prepared inputs as not done
    noted = norm(note)
    for marker in [
        "| (4) What must remain a prepared input |",
        "No setup program turning the raw input into this layout is formalized, so E43 stays OPEN.",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram45: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new45, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new45, newmain, newgap, newnote)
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

    # statement-level and cost mutations of registered endpoints
    expect_fail(sub("Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 105)",
                    "Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 104)",
                    ram45), main, gap, note, "letter pass cost changed")
    expect_fail(sub("(16 * L + 136) * n + 96 * GQ u + 55",
                    "(16 * L + 136) * n + 96 * GQ u + 54", ram45),
                main, gap, note, "qTab cost changed")
    expect_fail(sub("K ≤ 803542 * (n * L + 1)", "K ≤ 803541 * (n * L + 1)", ram45),
                main, gap, note, "global constant changed")
    expect_fail(sub("Runs (globalCode n L) st t K", "Runs (globalCode n L) st t (K + 1)",
                    ram45), main, gap, note, "global run cost changed")
    expect_fail(sub("¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) → memVal t x = memVal st x",
                    "memVal t x = memVal st x", ram45),
                main, gap, note, "table exception dropped from the reassembly")
    # program mutations
    expect_fail(sub("def preCode (n L : ℕ) : Code :=\n  .seq (.seq b2Code (letterAccCode n L)) (.seq (qTabCode n L) (preCodeW n L))",
                    "def preCode (n L : ℕ) : Code :=\n  .seq (.seq b2Code (qTabCode n L)) (.seq (letterAccCode n L) (preCodeW n L))",
                    ram45), main, gap, note, "pipeline order changed")
    expect_fail(sub("def globalCode (n L : ℕ) : Code := .seq (preCode n L) (e43CodeW n L)",
                    "def globalCode (n L : ℕ) : Code := .seq (e43CodeW n L) (preCode n L)",
                    ram45), main, gap, note, "global code structure changed")
    # registration mutations
    expect_fail(ram45, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM45.e43_global_runsW\n", "", 1),
        gap, note, "registration removed")
    expect_fail(ram45, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM45.e43_global_runsW\n",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM45.e43_global_runsW\n"
        "#print axioms AssemblyP1.Noisy5BLGuardRAM45.GuardIn20W0\n", 1),
        gap, note, "registration added")
    # gap map mutations, applied inside the E43 entry only
    def in_e43(text, old, new):
        i = text.find("ENTRY E43")
        k = text.find("ENTRY ", i + 1)
        block = text[i:k]
        if old not in block:
            raise Fail("gap mutation source not found: " + old)
        return text[:i] + block.replace(old, new, 1) + text[k:]

    expect_fail(ram45, main, in_e43(gap, "LABEL: OPEN", "LABEL: CLOSED"), note,
                "gap map label upgraded")
    expect_fail(ram45, main, in_e43(gap, "NOTE: [lean-506-guard-q50-506.md]",
                                   "NOTE: [lean-506-guard-q49-506.md]"), note,
                "gap map note citation changed")
    expect_fail(ram45, main, in_e43(gap, "STATUS: <<E43 stays OPEN",
                                   "STATUS: <<E43 is CLOSED"), note,
                "gap map status changed")
    # note mutations
    expect_fail(ram45, main, gap, note.replace(
        "No setup program turning the raw input into this layout is formalized, so E43 stays OPEN.",
        "The setup program is formalized.", 1),
        "note overclaims the outer setup")
    expect_fail(ram45, main, gap, note.replace("STATUS: <<E43 stays OPEN",
                                              "STATUS: <<E43 is CLOSED", 1),
                "note status changed")


def main() -> int:
    ram45 = RAM45.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    try:
        verify(ram45, main_src, gap, note)
        run_mutations(ram45, main_src, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
