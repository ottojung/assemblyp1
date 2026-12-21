#!/usr/bin/env python3
"""Finite structural and statement-level checks for q52 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM47`` (the register aliases, the
    source invariant, the store engine, the preparation block, the concrete
    cell values and programs, the store phase and the setup theorem) is
    pinned by the SHA-256 of its normalised whole statement (binders and type
    up to the proof for theorems, the whole body for definitions), with a
    completeness check that rejects a new unpinned declaration of any form;
  * the exact program bodies of ``addrCode``, ``cellCode``, ``offsets``,
    ``specs``, ``prepCode``, ``setupCode`` and ``flat``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``5``, ``2 * (flat specs).length + 1`` and
    ``1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (2 * (flat specs).length + 1))``);
  * the exact ``GuardIn20W0`` conclusion of ``setup_runs`` and the exact
    field list of ``GuardIn20Pre``;
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM47`` lines in
    ``AssemblyP1.lean`` (comments stripped, so a commented-out line does not
    count) and the import of the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``AUDIT`` cites this review's Overall
    section with its verdict, the ``NOTE`` cites this packet's note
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
RAM47 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM47.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q52-506.md"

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
# Noisy5BLGuardRAM47.  Generated from the source; a changed binder,
# hypothesis or conclusion changes the hash.
WHOLE_47 = {
    "rN": "3b2de573725b42cdb9f241c47764e1f26d5016a1c6ca8cd6200e8170d60cfb68",  # abbrev
    "rL": "d1af648d8b43baab11e5aec2ced8e427d663447ec32effa61d384cba155c9bef",  # abbrev
    "rU": "619c1e902a335950b6bedf89f862f165104ab59e283c909dd531d0f5990b8bb3",  # abbrev
    "rV": "77a71bf2a77fce6fc38edc310373953799d85797b0147701f6a2d02e591c8ec9",  # abbrev
    "rT": "c9896b1e8e277cb98456d97d56168b0ea53a6eb91e8bdd49c292a45c47ff156e",  # abbrev
    "rSB": "a2af3f633d404b1050c48c61661897bf8368785b09b4193d71831a57d211d959",  # abbrev
    "rK": "8910f56a746dd3e666798ebb7005e61f9de69382bf22bdb5e700013b990b91fe",  # abbrev
    "rAdr": "bd4ee9527eaf596c5f75a5b799c020b286f80d82068b802f0c81b2c5839224cb",  # abbrev
    "rW": "d5a27e7e07cb9d244827d579b82f63d33f2386c3cf9538c71fed6d33d43a3a2d",  # abbrev
    "rY": "41035b22a3ddbdba88612a1c57beae9a47d3ab155963c380658187beb1bc38de",  # abbrev
    "Src": "211c449e92d1eb49d4504673abd356d3316c70c004ce6aafbf4824b360b7aa18",  # structure
    "Src.execBlock": "13df2528a0e6d6c5f66e178770afbbb1a737471ffbbd92d6c563c82107cac81e",  # theorem
    "preservesInstr_imm": "4c29cd62d929262ffdfce4c99405b793025e37e1552d5bd51cfd6aab2a923339",  # theorem
    "preservesInstr_bin": "618a88f75cb15c48512cbeeb05ef37f130371636b505dd44051657bbedf05fb0",  # theorem
    "preservesInstr_load": "216820b662fecf5a53cad873127b9859d3dd4d1a04207b05cac60922e17fffd3",  # theorem
    "preservesInstr_mov": "390ff109cc3476be5698aca1194251b02d8f736f946edb47b78e10233ee808bd",  # theorem
    "regVal_store": "b9910094f881c82972e4fd50a718401dcb4bb737b47128090f89c3c6bf999108",  # theorem
    "addrCode": "37e79021602050befc29564c6de153a64f7a7761b34407e3fe558590b86f8e8b",  # def
    "addrCode_runs": "e7aee08678302339c2e21bd2cc1193fcd690ae4a97af6d785eac4d51b790ff8a",  # theorem
    "flat": "b5fb8ebbfa29dac58f37c7a56c42e6cb9b13cfbe546027b5b7a1faaf03605cf1",  # def
    "cells_exec": "344f6db691272926fc07558d9fde1c0aa926ae11028b7a8269c12dd50b4a74b8",  # theorem
    "cells_runs": "8d195567b94f83373a7c4983cdf5f23d9ff99e12f213480ca0867818ecdeb16b",  # theorem
    "prepCode": "3475b4f1c949f76679854a845566300948e41436e2cb8c2eb7cb238a62cf509f",  # def
    "prepCode_length": "143661bcc81459e62311454babfe5f6d0dc802b4cc7308cc125c78e0ffb6499c",  # theorem
    "prep_runs": "a19d69d7cf0e106e62973eae4701dfa1870343402e3dd8b3557b6ffb57c9427d",  # theorem
    "cellValue": "453f566e4f610c4e99f61f6a40c81b64b5f3094bfcb05e6599ecee290123e85c",  # def
    "valCode": "6cbe4d4c4aecec7816aee79847c7abd4307bde289d5ca1417845b66f4a28e3ca",  # def
    "cellCode": "15f312f2033ecc3b3c956bfd922d9696f7bc9e7ef733160024d790906536aa84",  # def
    "offsets": "da0f2e880ecbc74263e6e5e856f17d5a5dafec2ece66ed209f292b74bec472cd",  # def
    "specs": "6fc54399972b7956377538868c80eaa9d03c4691a3c96188dacf9c9197ae63b6",  # def
    "specs_fst": "0b620a651810ea40f5d137d14cd0eda308b7f72db58fd78e16d62c0c032cbdc4",  # theorem
    "nine_GQ_lt": "c59007ea3380a0928940a73452373836c9cbb5301cc7daa59658bc3156589b21",  # theorem
    "GQ_lt": "d21e22b0a13bc931b02aa3cfda854549f789fe61557045deecccfe768582e903",  # theorem
    "six_u_lt": "898b9aa1349aba9e39fe9f1785df31d28c4427589a1de434e3176b83b69bc505",  # theorem
    "two_L_lt": "ba243c29133bd8c93262b9b703107086c5186d96b90b094705fc94372fdeb304",  # theorem
    "val_nL_add": "27f763d9d5863b028769984aabe5950d848a1df87d11cfcc2ebf4ce6bb5af349",  # theorem
    "val_u_add": "6e03162d6d9ab9c0367e3897ab21aa425f46859adb110944896ac37af6009868",  # theorem
    "val_const_mul_L": "85943139bc6b45b72172105fd7d837e5470f9ed34f7e33b2c1fa0d3815184419",  # theorem
    "cbW_lt": "633a23956993f72b1d3caad72d8017f4caf5d684cb121ec2be779cb3a6be5a56",  # theorem
    "qBase_lt": "a98cd9bff660065f8b7dac7d4a2de69bab3b037484e9e91eae8c58beda66a2f5",  # theorem
    "val_gBase": "f64034b795192f482338f43821d272b2e90da85c9bec2f805e812d60cc07ec97",  # theorem
    "val_bDen": "42eed0bc7112c3885891241f6f8d987807c292ca7d0cb10f5a036dcb8b43523f",  # theorem
    "val_GB": "56fbf7dc16afc29c5c8ce054ce31f190118deee72ef7e4c5289b0b5f83873587",  # theorem
    "addrCode_src": "3cd4d6534f62d714bda74719705607673e64cd543c3a3f1b0baa9a80fedd4429",  # theorem
    "addrCode_memSafe": "0a735e56a09cad7e48a19eb40cc56e0b8a6c4a67fe03d66b443b184efcdcebcc",  # theorem
    "cell_spec": "7d866e75c4ef92e1598210397cf3ec8518c5eae2d21a54a8dbb19284c6c2c545",  # theorem
    "scratch_runs": "464ec952f2fafde6d5d8a73cd19b595d7c736cbfbc08036ed2a447263ad3a2e9",  # theorem
    "setupCode": "c7b0ca239b2b305d371ac45c3183006dd9532bf502bcbafc4ad66501c4942e9d",  # def
    "GuardIn20Pre": "81351038c57e270f47c99656daf14c051d5b3dccbd3af192c423f0a170bbb1bd",  # structure
    "hOffNe8": "44cf4482898cb666bed22166f9660b78493e570bee806ed8427b352003f2e5c1",  # theorem
    "hOffNe11": "34d05f0cb2a5f79e84dbe598b068bab77af2f18be1def010791c6dfef15231fd",  # theorem
    "hOffLe": "d66ca0df4195b04a48f81e2afd44d095952efb9025eaa0db53cd51b08cf482a7",  # theorem
    "setup_runs": "9a622d87d0651ac03a02e67254ec4fe960d0161771ca0b2bfb9a93fd12775ffd",  # theorem
}


PROGS = {
    "addrCode": "[.imm rK k, .bin .add rAdr rSB rK]",
    "cellCode": "addrCode k ++ valCode k",
    "offsets": "[0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16]",
    "specs": "offsets.map (fun k => (k, cellCode k))",
    "prepCode": "[.imm rK 1, .load rU rK]",
    "setupCode": ".seq powCode (.seq (block prepCode) (block (flat specs)))",
    "flat": "specs.flatMap (fun p => p.2 ++ [Instr.store rAdr rV])",
}

# (declaration, Runs code, exact cost, states)
COSTS = [
    ("prep_runs", "(block prepCode)", "5", "s (execBlock prepCode s)"),
    ("scratch_runs", "(block (flat specs))", "2 * (flat specs).length + 1", "s t"),
    ("setup_runs", "setupCode",
     "1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (2 * (flat specs).length + 1))",
     "st t"),
]

REG_47 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM47.cells_exec",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM47.cells_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM47.prep_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM47.scratch_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM47.setup_runs",
]

# The verdict of the q52 review, quoted verbatim by the E43 gap-map entry.
REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q52-1..6, E43 stays OPEN**")

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# The exact GuardIn20W0 conclusion of setup_runs (normalised).
SETUP_CONCL = (
    "GuardIn20W0 t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW "
    "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr"
)

PRE_FIELDS = ["hN", "hL", "hU", "hMem0", "hMemRb", "hMemGb", "hBnd", "hBT",
              "hReads", "hGenome", "hGMem", "hCnt"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram47: str, main: str, gap: str, note: str) -> None:
    r47 = strip_comments(ram47)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r47)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM47")
    check(set(found) == set(WHOLE_47), "not every declaration of RAM47 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r47) if name}
    for name in WHOLE_47:
        check(sha(decl_text(r47, kinds[name], name)) == WHOLE_47[name],
              f"the statement of {name} changed")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r47), f"forbidden {tok} in RAM47")

    for name, body in PROGS.items():
        check(program(r47, name) == body, f"the program {name} changed")

    for name, code, cost, states in COSTS:
        check(runs_cost(signature(r47, name), code, states) == cost,
              f"the cost of {name} changed: {cost}")

    ssig = norm(signature(r47, "setup_runs"))
    check(SETUP_CONCL in ssig, "the GuardIn20W0 conclusion of setup_runs changed")
    presig = norm(signature(r47, "GuardIn20Pre", "structure"))
    for f in PRE_FIELDS:
        check(re.search(r"\b" + f + r"\b", presig) is not None,
              f"GuardIn20Pre lost the field {f}")

    # registration (comments are stripped, so a commented-out line does not count)
    reg = [norm(ln) for ln in strip_comments(main).splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM47\b", ln)]
    check(reg == REG_47, "the RAM47 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM47" for ln in main.splitlines()),
          "Noisy5BLGuardRAM47 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q52-506.md](lean-506-guard-q52-506.md) §3. E43",
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    maudit = re.search(r"^AUDIT: (.*)$", block43, re.M)
    check(maudit is not None and norm(maudit.group(1)) ==
          "[lean-506-guard-q52-review-506.md](lean-506-guard-q52-review-506.md) §Overall",
          "the E43 AUDIT does not cite the q52 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q52 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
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


def run_mutations(ram47: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new47, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new47, newmain, newgap, newnote)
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

    # statement-level and cost mutations
    expect_fail(sub("Runs (block prepCode) s (execBlock prepCode s) 5",
                    "Runs (block prepCode) s (execBlock prepCode s) 6", ram47),
                main, gap, note, "prep cost changed")
    expect_fail(sub("Runs (block (flat specs)) s t (2 * (flat specs).length + 1)",
                    "Runs (block (flat specs)) s t (2 * (flat specs).length)", ram47),
                main, gap, note, "store cost changed")
    expect_fail(sub("11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 +",
                    "11 * Nat.log 2 (n * L + L + 2) + 35) + (1 + 5 +", ram47),
                main, gap, note, "setup cost changed")
    expect_fail(sub("GuardIn20W0 t L n u (2 * 56 ^ (L - 1))",
                    "GuardIn20W0 t L n u (2 * 56 ^ L)", ram47),
                main, gap, note, "GuardIn20W0 conclusion changed")
    expect_fail(sub("hBT : memVal st (SBw n L + 11) = bT L u",
                    "hBT : memVal st (SBw n L + 11) = bT L (u + 1)", ram47),
                main, gap, note, "prepared cell weakened")
    # program mutations
    expect_fail(sub("def offsets : List ℕ := [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16]",
                    "def offsets : List ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16]",
                    ram47), main, gap, note, "offsets changed")
    expect_fail(sub("def prepCode : List Instr := [.imm rK 1, .load rU rK]",
                    "def prepCode : List Instr := [.imm rK 2, .load rU rK]", ram47),
                main, gap, note, "prep address changed")
    expect_fail(sub("def addrCode (k : ℕ) : List Instr := [.imm rK k, .bin .add rAdr rSB rK]",
                    "def addrCode (k : ℕ) : List Instr := [.imm rK k, .bin .add rAdr rSB rSB]",
                    ram47), main, gap, note, "address base changed")
    expect_fail(sub("def flat (specs : List (ℕ × List Instr)) : List Instr :=\n  specs.flatMap (fun p => p.2 ++ [Instr.store rAdr rV])",
                    "def flat (specs : List (ℕ × List Instr)) : List Instr :=\n  specs.flatMap (fun p => p.2 ++ [Instr.store rAdr rK])",
                    ram47), main, gap, note, "store source changed")
    # registration mutations
    expect_fail(ram47, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM47.scratch_runs\n", "", 1),
        gap, note, "registration removed")
    expect_fail(ram47, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM47.setup_runs\n",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM47.setup_runs\n"
        "#print axioms AssemblyP1.Noisy5BLGuardRAM47.prep_runs\n", 1),
        gap, note, "registration added")
    expect_fail(ram47, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM47.cells_runs\n",
        "/-\n#print axioms AssemblyP1.Noisy5BLGuardRAM47.cells_runs\n-/\n", 1),
        gap, note, "registration commented out")

    # gap map mutations, applied inside the E43 entry only
    def in_e43(text, old, new):
        i = text.find("ENTRY E43")
        k = text.find("ENTRY ", i + 1)
        block = text[i:k]
        if old not in block:
            raise Fail("gap mutation source not found: " + old)
        return text[:i] + block.replace(old, new, 1) + text[k:]

    expect_fail(ram47, main, in_e43(gap, "LABEL: OPEN", "LABEL: CLOSED"), note,
                "gap map label upgraded")
    expect_fail(ram47, main, in_e43(gap, "NOTE: [lean-506-guard-q52-506.md]",
                                   "NOTE: [lean-506-guard-q51-506.md]"), note,
                "gap map note citation changed")
    expect_fail(ram47, main, in_e43(gap, "STATUS: <<E43 stays OPEN",
                                   "STATUS: <<E43 is CLOSED"), note,
                "gap map status changed")
    expect_fail(ram47, main, in_e43(gap,
        "AUDIT: [lean-506-guard-q52-review-506.md](lean-506-guard-q52-review-506.md) §Overall",
        "AUDIT: [lean-506-guard-q51-review-506.md](lean-506-guard-q51-review-506.md) §Overall"),
        note, "gap map audit re-pointed")
    expect_fail(ram47, main, in_e43(gap,
        "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
        "**PASS with repairs R-Q52-1..6, E43 stays OPEN**>>",
        "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**>>"),
        note, "gap map audit-status changed")

    # note mutations
    expect_fail(ram47, main, gap, note.replace(
        "| (2) Drop `hCnt`/`hGMem` from the bundle | **Not done.**",
        "| (2) Drop `hCnt`/`hGMem` from the bundle | **Done.**", 1),
        "note overclaims dropping hCnt/hGMem")
    expect_fail(ram47, main, gap, note.replace(
        "| (4) What must remain a prepared input |",
        "| (4) Everything is done |", 1),
        "note overclaims the outer setup")
    expect_fail(ram47, main, gap, note.replace("STATUS: <<E43 stays OPEN",
                                              "STATUS: <<E43 is CLOSED", 1),
                "note status changed")
    expect_fail(ram47, main, gap,
                re.sub(r"E43 stays\s+OPEN", "E43 is CLOSED", note, count=1),
                "opening status changed")
    expect_fail(ram47, main, gap, note.replace("## 3. E43", "## 3. Something else", 1),
                "note section 3 heading changed")


def dump() -> None:
    r47 = strip_comments(RAM47.read_text())
    for kind, name in DECL.findall(r47):
        if not name:
            continue
        print(f'    "{name}": "{sha(decl_text(r47, kind, name))}",  # {kind}')


def main() -> int:
    if "--dump" in __import__("sys").argv:
        dump()
        return 0
    ram47 = RAM47.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    try:
        verify(ram47, main_src, gap, note)
        run_mutations(ram47, main_src, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
