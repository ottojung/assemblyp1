#!/usr/bin/env python3
"""Finite structural and statement-level checks for q49 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM44`` (the group body, the group
    loop and the concrete ``(Q)`` table builder) is pinned by the SHA-256 of
    its normalised whole statement (binders and type up to the proof), with a
    completeness check that rejects a new unpinned declaration of any form;
  * the exact program bodies of ``qTabLoad``, ``qTabArith``, ``qTabLoop``
    and ``qTabCode``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``(16 L + 136) * |qGroup j| + 95``,
    ``(16 L + 136) * (sum of m group cardinalities) + 96 m + 1``,
    ``(16 L + 136) * n + 96 * GQ u + 1`` and
    ``(16 L + 136) * n + 96 * GQ u + 55``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM44`` lines in
    ``AssemblyP1.lean``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still marks the unfinished pieces as not done and its opening
    status still says E43 stays OPEN;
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
RAM44 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM44.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q49-506.md"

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


def runs_cost(sig: str, code: str) -> str:
    """The exact cost argument of the ``Runs CODE s t COST`` conclusion."""
    marker = "Runs " + code + " s t "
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
                    r"attribute|mutual|set_option|open|namespace|section|end)\b)", rest, re.M)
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
# Noisy5BLGuardRAM44.  Generated from the reviewed source; a changed binder,
# hypothesis or conclusion changes the hash.
WHOLE_44 = {
    "QInv_frame": "453639bba655ad701d1411d84570889cf59e82de8b3dcf96c31cec05a54e0ee0",
    "qBody_runs": "54b24af99881fc1c5e72345e866854e35749dca7c69a82dfb0ba116707c48430",
    "qTabLoop": "fb94abbd39b0b2d408a7d2632fb0e8d8871c6d411d04f8771c921072738e06e5",
    "qTabLoop_aux": "6a72a6a6c8b6db90b2d3eed936ad7294002e79fc1c43aee9e84ea34a3d52b79a",
    "qTabLoop_runs": "db44c615aef2d2363eacefcf699048fe4f78816f9e45a55658ccfbfb6140238c",
    "qTabLoad": "302d76f5df9d6bc790501bfce6d3faeeb77795972e620566ae7ebf8ac5c1a865",
    "qTabArith": "b472ab2ee5b9ff9a271df1e8535752cc4347b6d6e104d308607ae1eaef47f0f7",
    "qTabCode": "972195703bbcbd58c45fe91dba631da92d9cbc2d49e6737a529eb102b8a36280",
    "qTabArith_length": "ed2765f3c22ff1d0f264555fab0fd87ba7b054acdba9536ee637a81a55da59d9",
    "qTabLoad_runs": "819b562797f34e3f3e4ad1dd671015478c9b9424f9b260793679ea0a926c9b46",
    "qTabArith_runs": "d6bf8bb1223e1e00153e6c0e612bc03e5dfa9691b812b8bc8a395f7d2e484993",
    "qTabCode_runs": "8eb976c6c2c55416b830818821a64ad08c5d8d8689f1e5328f6145e6fddc6a94",
    "qTab_pre_bundle_runs": "47e75d8511c683adddd20381c259230e4cb44f15cea0b60da2b5020bcb42c67d",
}

PROGS = {
    "qTabLoad": "ldList [(rQBase, SBw n L + 2), (rBase, cellRb), (rU2, SBw n L + 5), "
                "(rAdr, SBw n L + 0)]",
    "qTabArith": "[.imm rOne 1, .imm rTmp 0, .imm rNine 9, .imm rG 0, "
                 ".imm rTmp2 6, .bin .mul rGt rU2 rTmp2, .imm rTmp2 13, "
                 ".bin .add rGt rGt rTmp2, .mov rGr rGt]",
    "qTabLoop": ".loop rGr qBody",
    "qTabCode": ".seq (.seq (block (qTabLoad n L)) (block qTabArith)) "
                "(.seq (block zero4) qTabLoop)",
}

# (declaration, Runs code, exact cost)
COSTS = [
    ("qBody_runs", "qBody", "(16 * L + 136) * (qGroup n (GQ u) j).card + 95"),
    ("qTabLoop_aux", "qTabLoop",
     "(16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card) + 96 * m + 1"),
    ("qTabLoop_runs", "qTabLoop", "(16 * L + 136) * n + 96 * GQ u + 1"),
    ("qTabCode_runs", "(qTabCode n L)", "(16 * L + 136) * n + 96 * GQ u + 55"),
]

REG_44 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.QInv_frame",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qBody_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabLoad_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabArith_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabLoop_aux",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabLoop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTab_pre_bundle_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram44: str, main: str, gap: str, note: str) -> None:
    r44 = strip_comments(ram44)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r44)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM44")
    check(set(found) == set(WHOLE_44), "not every declaration of RAM44 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r44) if name}
    for name in WHOLE_44:
        check(sha(decl_text(r44, kinds[name], name)) == WHOLE_44[name],
              f"the statement of {name} changed")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r44), f"forbidden {tok} in RAM44")

    for name, body in PROGS.items():
        check(program(r44, name) == body, f"the program {name} changed")

    for name, code, cost in COSTS:
        check(runs_cost(signature(r44, name), code) == cost,
              f"the cost of {name} changed: {cost}")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM44\b", ln)]
    check(reg == REG_44, "the RAM44 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM44" for ln in main.splitlines()),
          "Noisy5BLGuardRAM44 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q49-506.md](lean-506-guard-q49-506.md) §3. E43",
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

    # the note still marks the unfinished pieces as not done
    noted = norm(note)
    for marker in [
        "| (4) Feed `B2` and drop `hAcc`/`hQTab` | Not done",
        "`B2`, `hAcc` and `hQTab` are still fields of",
        "no structure without them is assembled",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram44: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new44, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new44, newmain, newgap, newnote)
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
    expect_fail(sub("Runs qBody s t ((16 * L + 136) * (qGroup n (GQ u) j).card + 95)",
                    "Runs qBody s t ((16 * L + 136) * (qGroup n (GQ u) j).card + 94)",
                    ram44), main, gap, note, "qBody cost changed")
    expect_fail(sub("(16 * L + 136) * n + 96 * GQ u + 1", "(16 * L + 136) * n + 96 * GQ u + 2",
                    ram44), main, gap, note, "qTabLoop cost changed")
    expect_fail(sub("(16 * L + 136) * n + 96 * GQ u + 55", "(16 * L + 136) * n + 96 * GQ u + 54",
                    ram44), main, gap, note, "qTabCode cost changed")
    expect_fail(sub("QInv t (qBaseW n L) u rr (j + 1)", "QInv t (qBaseW n L) u rr j",
                    ram44), main, gap, note, "invariant advance weakened")
    expect_fail(sub("regVal t rGr = GQ u - (j + 1)", "regVal t rGr = GQ u - j",
                    ram44), main, gap, note, "group counter conclusion changed")
    expect_fail(sub("∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card",
                    "∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + 1 + i)).card",
                    ram44), main, gap, note, "loop sum shifted")
    # program mutations
    expect_fail(sub("def qTabArith : List Instr :=\n  [.imm rOne 1, .imm rTmp 0, .imm rNine 9, .imm rG 0,",
                    "def qTabArith : List Instr :=\n  [.imm rOne 1, .imm rTmp 0, .imm rNine 8, .imm rG 0,",
                    ram44), main, gap, note, "qTabArith constant changed")
    expect_fail(sub("def qTabLoop : Code := .loop rGr qBody",
                    "def qTabLoop : Code := .loop rG qBody", ram44),
                main, gap, note, "qTabLoop counter changed")
    expect_fail(sub("(.seq (block zero4) qTabLoop)", "(seq (block zero4) qTabLoop)",
                    ram44), main, gap, note, "qTabCode structure changed")
    # registration mutation
    expect_fail(ram44, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabCode_runs\n", "", 1),
        gap, note, "registration removed")
    expect_fail(ram44, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabCode_runs\n",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qTabCode_runs\n"
        "#print axioms AssemblyP1.Noisy5BLGuardRAM44.qBody_runs\n", 1),
        gap, note, "registration added")
    # gap map mutations, applied inside the E43 entry only
    def in_e43(text, old, new):
        i = text.find("ENTRY E43")
        k = text.find("ENTRY ", i + 1)
        block = text[i:k]
        if old not in block:
            raise Fail("gap mutation source not found: " + old)
        return text[:i] + block.replace(old, new, 1) + text[k:]

    expect_fail(ram44, main, in_e43(gap, "LABEL: OPEN", "LABEL: CLOSED"), note,
                "gap map label upgraded")
    expect_fail(ram44, main, in_e43(gap, "NOTE: [lean-506-guard-q49-506.md]",
                                   "NOTE: [lean-506-guard-q48-506.md]"), note,
                "gap map note citation changed")
    expect_fail(ram44, main, in_e43(gap, "STATUS: <<E43 stays OPEN",
                                   "STATUS: <<E43 is CLOSED"), note,
                "gap map status changed")
    # note mutations
    expect_fail(ram44, main, gap, note.replace(
        "| (4) Feed `B2` and drop `hAcc`/`hQTab` | Not done",
        "| (4) Feed `B2` and drop `hAcc`/`hQTab` | Done", 1),
        "note overclaims the bundle")
    expect_fail(ram44, main, gap, note.replace("STATUS: <<E43 stays OPEN",
                                              "STATUS: <<E43 is CLOSED", 1),
                "note status changed")


def main() -> int:
    ram44 = RAM44.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    try:
        verify(ram44, main_src, gap, note)
        run_mutations(ram44, main_src, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
