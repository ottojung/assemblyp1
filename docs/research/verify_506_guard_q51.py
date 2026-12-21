#!/usr/bin/env python3
"""Finite structural and statement-level checks for q51 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM46`` (the register aliases, the
    ``SBw`` computation, the doubling loop, the setup and finish blocks, the
    whole ``powCode`` theorem and the ``B2`` word-fit counterexample) is
    pinned by the SHA-256 of its normalised whole statement (binders and
    type up to the proof for theorems, the whole body for definitions),
    with a completeness check that rejects a new unpinned declaration of
    any form;
  * the exact program bodies of ``powSetup``, ``powBody``, ``powLoop``,
    ``powFinish`` and ``powCode``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``11 * j + 10``, ``17``, ``7`` and
    ``11 * Nat.log 2 (n * L + L + 2) + 36``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM46`` lines in
    ``AssemblyP1.lean`` (comments stripped, so a commented-out line does not
    count) and the import of the module;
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
RAM46 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM46.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q51-506.md"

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
# Noisy5BLGuardRAM46.  Generated from the source; a changed binder,
# hypothesis or conclusion changes the hash.
WHOLE_46 = {
    "rN": "3b2de573725b42cdb9f241c47764e1f26d5016a1c6ca8cd6200e8170d60cfb68",  # abbrev
    "rL": "d1af648d8b43baab11e5aec2ced8e427d663447ec32effa61d384cba155c9bef",  # abbrev
    "rOne": "11d9dbcd43bfe352ecb2cd1249048c82d80fade48e0586022ca7d663b577bde1",  # abbrev
    "rC": "997d62222c40e09f9f21b7ca7587f314138017836f74be2b58ab4d5281f38f18",  # abbrev
    "rT": "c9896b1e8e277cb98456d97d56168b0ea53a6eb91e8bdd49c292a45c47ff156e",  # abbrev
    "rM1": "4e9e352e462b185b24e51e43238ac7927325332f9916f885f3a973131b5d11f5",  # abbrev
    "rM": "ee878f3b905cd5052d20e7ac7acefe30e8134dbfbb5c2509e98d3b769b0d498c",  # abbrev
    "rPw": "1450b2fe676be6617be780e68992e539c12386e13c7d9ad4a62a8271d314492d",  # abbrev
    "rSB": "a2af3f633d404b1050c48c61661897bf8368785b09b4193d71831a57d211d959",  # abbrev
    "rP": "d5a27e7e07cb9d244827d579b82f63d33f2386c3cf9538c71fed6d33d43a3a2d",  # abbrev
    "rC256": "0ff081ca9ab246628f59ffafadf57feb5187792c2f2ed128440eba179b9b4102",  # abbrev
    "rTwo": "28f2fbc872460060d96a4fafffb764cadb93f87e6a0e4e6d7e952220e121a970",  # abbrev
    "powSetup": "3bf8b72aae19004147dc7b1e821c1a70df90caf3f8f0fe40d4bac5080a14c5c0",  # def
    "powBody": "0491892d185f7e80355bbd61c601b2171a528dc9f2a4421a6ef30ae66b52154f",  # def
    "powLoop": "04ad2088b2ed80c9948850a6eca9c2e95101f75d35c31b7871a4bbcb7c00cd90",  # def
    "powFinish": "5d4888ff6f8773c94b692fb8f4953eec85aaf4161394ddb43813271e2edb5780",  # def
    "powCode": "73dd60570f5fc4c610dbadf10334715729cf808dd276cf19a0e8986ca89eb7db",  # def
    "powSetup_length": "fe3e3acaeed83ebe604c4244ded320dccb5b28d4991a65f0b478d40d0f8de07e",  # theorem
    "powBody_length": "71ea0d7ac3e100a3c9c2dadbc4c8a77e5352988fc7c01a91dd5eb65bcff5a1f8",  # theorem
    "powFinish_length": "a374f0b7b624b0d2c8bff7df9009caa0cfe80a0173f3da9f3e5fd93790ef1702",  # theorem
    "powBody_runs": "b17fc68b786e18cddddbbfe5d435067602d64982eb9775b72262a1c68b4dbbc6",  # theorem
    "ite_lt_succ": "707f10507e6fc7e85a1f9c1660fb45a1f778af6706c31e028e84dc964858d2b9",  # theorem
    "powLoop_runs": "1255689f9be92909dc0a066b6fbaed26438a526afd9c9481ab9321dba46954b8",  # theorem
    "powSetup_runs": "e5b3bf43d187f0ecc4e41f0707a6e51db8967b34e102d5d345578532bc2d3491",  # theorem
    "two_pow_log_mul": "99d5faf91963f5a4a059995414099b3a13094737edbd01680d43bb9104c1c3fe",  # theorem
    "pw_mul_pw_eq_SBw": "3ac157372fe03a7153a9245b3caa8f954cba9257826b89de892a5dec55226636",  # theorem
    "pw_mul_pw_lt_width": "93701b0c9793a4b58e26c41daf51f8c8ae4562b34d450fe35b3646582c8e9260",  # theorem
    "two_pow_log_mul_lt": "c671a57fc3bfe1559b5a31a4f608426e6d05afea28bb216a2672dd5256a4948b",  # theorem
    "two_pow_log_mul_sq_lt": "3510981675c1e1f839ccc6417ecf95c06c802be4c96a64e27d80efae1f588d91",  # theorem
    "powFinish_runs": "f9b7434a38ee93756d7b8363a95c997afffe2c38cd97f088140f48a5bc832ef1",  # theorem
    "m_le_pw_sq": "f2d2aa87ccf2de354c55d0ca287431bae5dfaaf782223daecfbe2c4147ae625d",  # theorem
    "pw_sq_add_sq_le_cube": "c110dd0ced47461af0e9cb0e02972661b451af97e5787775801fa7377991fd46",  # theorem
    "pow_work_bounds": "a71bdf6b99d7253758376e0a1f29d168dd2a5626683aff24e757cf44855e82a5",  # theorem
    "NoStoreInstr": "397c924d84f0cdc6e900ef97980fab45623cb4cdcc61b0379d134c651978cd27",  # def
    "NoStore": "e19eaeb882d2c21cc21da1fc3390ca69ab0d0c27632243f2fe804c0ee944ff59",  # def
    "Runs.mem_eq_of_noStore": "13300f73cee104e9c3fdd67975c4458db29ff98e1af307d1de6082b362014e3b",  # theorem
    "noStore_block": "29f5c0ead821a8fccc36ccab1c0f9505ac99b8309f40e9a9fa988b9e7fc09622",  # theorem
    "noStore_powCode": "71539a9c0c0828d4784826f2aa31ba0dd06012ee1a6245dc1b9bc246dfa8881e",  # theorem
    "powCode_runs": "7f79c38322499833a897eda6c7b31ae706e41132998c826f006658ecc491eadf",  # theorem
    "b2_fit_fails": "ec18ab58823eace1b7a1431f96a4f39743d0a202d44014f80303c7571f5acf25",  # theorem
    "b2_fit_fails_gated": "b3ae1df7b28df3a5ce7e6c701d770a703eb43b7c346cb2a37b2100f7938d78e6",  # theorem
}

PROGS = {
    "powSetup": "[.bin .mul rM rN rL, .bin .add rM rM rL, .imm rTwo 2, "
                ".bin .add rM rM rTwo, .imm rOne 1, .bin .add rM1 rM rOne, "
                ".imm rP 1, .imm rC 1]",
    "powBody": "[.bin .add rT rP rP, .bin .lt rC rT rM1]",
    "powLoop": ".loop rC (.seq (block powBody) (.branch rC (block [.mov rP rT]) .skip))",
    "powFinish": "[.imm rC256 256, .bin .mul rPw rP rC256, .bin .mul rSB rPw rPw]",
    "powCode": ".seq (block powSetup) (.seq powLoop (block powFinish))",
}

# (declaration, Runs code, exact cost)
COSTS = [
    ("powLoop_runs", "powLoop", "11 * j + 10", "s t"),
    ("powSetup_runs", "(block powSetup)", "17", "s (execBlock powSetup s)"),
    ("powFinish_runs", "(block powFinish)", "7", "s (execBlock powFinish s)"),
    ("powCode_runs", "powCode", "11 * Nat.log 2 (n * L + L + 2) + 36", "s t"),
]

REG_46 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powLoop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powSetup_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powFinish_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.b2_fit_fails",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM46.b2_fit_fails_gated",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram46: str, main: str, gap: str, note: str) -> None:
    r46 = strip_comments(ram46)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r46)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM46")
    check(set(found) == set(WHOLE_46), "not every declaration of RAM46 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r46) if name}
    for name in WHOLE_46:
        check(sha(decl_text(r46, kinds[name], name)) == WHOLE_46[name],
              f"the statement of {name} changed")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r46), f"forbidden {tok} in RAM46")

    for name, body in PROGS.items():
        check(program(r46, name) == body, f"the program {name} changed")

    for name, code, cost, states in COSTS:
        check(runs_cost(signature(r46, name), code, states) == cost,
              f"the cost of {name} changed: {cost}")

    # the counterexamples' statements
    bsig = norm(signature(r46, "b2_fit_fails"))
    check("¬ (2 * 56 ^ (40 - 1) < 2 ^ width 2 40)" in bsig,
          "the B2 counterexample statement changed")
    gsig = norm(signature(r46, "b2_fit_fails_gated"))
    check("∃ n L u, GateFacts n L u ∧ ¬ (2 * 56 ^ (L - 1) < 2 ^ width n L)" in gsig,
          "the gated B2 counterexample statement changed")

    # registration (comments are stripped, so a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM46\b", ln)]
    check(reg == REG_46, "the RAM46 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM46" for ln in main.splitlines()),
          "Noisy5BLGuardRAM46 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q51-506.md](lean-506-guard-q51-506.md) §3. E43",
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
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "| (2) Drop `hCnt`/`hGMem` from the bundle | **Not done.**",
        "| (4) What must remain a prepared input |",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram46: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new46, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new46, newmain, newgap, newnote)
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
    expect_fail(sub("Runs powLoop s t (11 * j + 10)",
                    "Runs powLoop s t (11 * j + 9)", ram46),
                main, gap, note, "loop cost changed")
    expect_fail(sub("Runs (block powSetup) s (execBlock powSetup s) 17",
                    "Runs (block powSetup) s (execBlock powSetup s) 16", ram46),
                main, gap, note, "setup cost changed")
    expect_fail(sub("Runs (block powFinish) s (execBlock powFinish s) 7",
                    "Runs (block powFinish) s (execBlock powFinish s) 6", ram46),
                main, gap, note, "finish cost changed")
    expect_fail(sub("11 * Nat.log 2 (n * L + L + 2) + 36",
                    "11 * Nat.log 2 (n * L + L + 2) + 35", ram46),
                main, gap, note, "global setup cost changed")
    expect_fail(sub("regVal t rSB = SBw n L", "regVal t rSB = Pw n L", ram46),
                main, gap, note, "SBw conclusion weakened")
    expect_fail(sub("regVal t rN = n ∧ regVal t rL = L ∧ t.mem = s.mem",
                    "regVal t rN = n ∧ t.mem = s.mem", ram46),
                main, gap, note, "preservation dropped")
    expect_fail(sub("¬ (2 * 56 ^ (40 - 1) < 2 ^ width 2 40)",
                    "¬ (2 * 56 ^ (41 - 1) < 2 ^ width 2 40)", ram46),
                main, gap, note, "counterexample numerals changed")
    expect_fail(sub("GateFacts n L u ∧ ¬ (2 * 56 ^ (L - 1) < 2 ^ width n L)",
                    "GateFacts n L u ∧ ¬ (2 * 56 ^ (L - 2) < 2 ^ width n L)", ram46),
                main, gap, note, "gated counterexample exponent changed")
    # program mutations
    expect_fail(sub("def powBody : List Instr := [.bin .add rT rP rP, .bin .lt rC rT rM1]",
                    "def powBody : List Instr := [.bin .lt rC rT rM1, .bin .add rT rP rP]",
                    ram46), main, gap, note, "loop body order changed")
    expect_fail(sub(".branch rC (block [.mov rP rT]) .skip",
                    ".branch rC .skip .skip", ram46),
                main, gap, note, "loop branch changed")
    expect_fail(sub(".bin .mul rSB rPw rPw", ".bin .mul rSB rPw rP", ram46),
                main, gap, note, "final square changed")
    # registration mutations
    expect_fail(ram46, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs\n", "", 1),
        gap, note, "registration removed")
    expect_fail(ram46, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs\n",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs\n"
        "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powSetup_runs\n", 1),
        gap, note, "registration added")
    expect_fail(ram46, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs\n",
        "/-\n#print axioms AssemblyP1.Noisy5BLGuardRAM46.powCode_runs\n-/\n", 1),
        gap, note, "registration commented out")
    # gap map mutations, applied inside the E43 entry only
    def in_e43(text, old, new):
        i = text.find("ENTRY E43")
        k = text.find("ENTRY ", i + 1)
        block = text[i:k]
        if old not in block:
            raise Fail("gap mutation source not found: " + old)
        return text[:i] + block.replace(old, new, 1) + text[k:]

    expect_fail(ram46, main, in_e43(gap, "LABEL: OPEN", "LABEL: CLOSED"), note,
                "gap map label upgraded")
    expect_fail(ram46, main, in_e43(gap, "NOTE: [lean-506-guard-q51-506.md]",
                                   "NOTE: [lean-506-guard-q50-506.md]"), note,
                "gap map note citation changed")
    expect_fail(ram46, main, in_e43(gap, "STATUS: <<E43 stays OPEN",
                                   "STATUS: <<E43 is CLOSED"), note,
                "gap map status changed")
    # note mutations
    expect_fail(ram46, main, gap, note.replace(
        "| (4) What must remain a prepared input |",
        "| (4) Everything is done |", 1),
        "note overclaims the outer setup")
    expect_fail(ram46, main, gap, note.replace("STATUS: <<E43 stays OPEN",
                                              "STATUS: <<E43 is CLOSED", 1),
                "note status changed")
    expect_fail(ram46, main, gap, note.replace(
        "E43 stays OPEN", "E43 is CLOSED", 1),
        "opening status changed")


def dump() -> None:
    r46 = strip_comments(RAM46.read_text())
    for kind, name in DECL.findall(r46):
        if not name:
            continue
        print(f'    "{name}": "{sha(decl_text(r46, kind, name))}",  # {kind}')


def main() -> int:
    if "--dump" in __import__("sys").argv:
        dump()
        return 0
    ram46 = RAM46.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    try:
        verify(ram46, main_src, gap, note)
        run_mutations(ram46, main_src, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
