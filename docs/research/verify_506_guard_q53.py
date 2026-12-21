#!/usr/bin/env python3
"""Finite structural and statement-level checks for q53 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM48`` and
    ``Noisy5BLGuardRAM49`` is pinned by the SHA-256 of its normalised whole
    statement (binders and type up to the proof for theorems, the whole
    body for definitions), with a completeness check that rejects a new
    unpinned declaration of any form and a duplicate-name check;
  * the exact program bodies of ``bndA``..``bndF`` (the six chunks of the
    ``bndBase`` value code), ``offsets48``, ``specs48``, ``btBody``,
    ``btSetup``, ``btLoop``, ``btFinish``, ``btCode`` and ``setupCode49``;
  * the exact cost expressions parsed out of the ``Runs`` statements of
    ``scratch_runs48``, ``btLoop_runs``, ``btCode_runs`` and
    ``setup_runs49``;
  * the exact ``GuardIn20W0`` conclusion of ``setup_runs49`` and the exact
    field list of ``GuardIn20Pre49`` (neither ``hBnd`` nor ``hBT``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in
    either module;
  * the exact ordered registration lists of the ``RAM48`` and ``RAM49``
    lines in ``AssemblyP1.lean`` (comments stripped, so a commented-out
    line does not count) and the import of both modules;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``AUDIT`` cites this review's Overall
    section with its verdict, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still says E43 stays OPEN and still marks ``hCnt``/``hGMem``
    and the ``B2`` fit as not done;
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
RAM48 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM48.lean"
RAM49 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM49.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q53-506.md"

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
    nxt = NEXT.search(body)
    if nxt:
        body = body[:nxt.start()]
    return norm(body)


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
# declaration of Noisy5BLGuardRAM48 and Noisy5BLGuardRAM49.
WHOLE_48 = {
    "bndBaseW_eq": ("theorem", "b77f99c11a60070e3dcb764ec2a7389ed067054d1fd092e8ba71d687feb68f6e"),
    "bndA": ("def", "53787277a728b380b1d2e2d07b9a8949ca9cbe8e1d580a525905e5c5fd28ef42"),
    "bndB": ("def", "2a32675eb61c5bfea1e8fdbdb151979b95a8e8cfba8bc38104029ad02a54db35"),
    "bndC": ("def", "f101c0b63e77cb18d72ed2ebc097afda7d73f67b4b460e98e25f1488846f6b69"),
    "bndD": ("def", "bb230fe511df7239849d4b634d823fa4af3a5ab67cec91100a7b7ad384acf26c"),
    "bndE": ("def", "f1acb1b7712bcaca0253648c8815f4ebe092700c7b88cdfbe56701ded576c44e"),
    "bndF": ("def", "454619943be24b85753ed798b471581836f8451ac8cbc24165d3ed6f07318abd"),
    "valCode8_eq": ("theorem", "5828667a9c6e7efb4d3b65f5c9f78a4ec232a6b26c46d09119993939e51ff476"),
    "bndA_val": ("theorem", "e86637dd76d2ca8dd9df428c01de495e4067ea1aad81fd949669d2a8cbf6a72a"),
    "bndA_frame": ("theorem", "2be543db3ee2d16f8c7ce6694989ef82b8ccabacf98784ed425ad4b2084a438a"),
    "bndB_val": ("theorem", "5a0cffb24678271550c84648b1deadf00417d4c288a2ceac831527e29848d0d4"),
    "bndB_frame": ("theorem", "fd69eb4b2c059a8cde130aab83be97b60656d953b0b89b735446aee98eec8d13"),
    "bndC_val": ("theorem", "a7a210d61f6bae279833b928f7811ce48c3c277207df2964040811c0d2358a78"),
    "bndC_frame": ("theorem", "04f0098603e44bfe7509b1d6c55d8b39a34a7ad9367135b52882fe6ae76ef9e9"),
    "bndD_val": ("theorem", "8a510dc4f672815018419a05e8949d13058ff86620e17711892958b2a211dc40"),
    "bndD_frame": ("theorem", "f633082bfc6d6e4498d399ccf05e7c6f8ea4bcca0447c37e935fd331e632512b"),
    "bndE_val": ("theorem", "3211c43af73a24ec3ba891cdbd8697bd0df8eb267feb1495b7b46248c1131c4b"),
    "bndE_frame": ("theorem", "f5eeb81ae3d9d8d09e49017f788e564c81a5dbd36965f5ccd766e6a1b8616be0"),
    "bndF_val": ("theorem", "7330c2a5ecce6160463cf3aca07c0887b522cc21c7d73558524d5fc6b880c949"),
    "bnd_head_le": ("theorem", "9ca3e9667a991cbbd3fd485b89c902f6d8b873aac04a9d70c3f2d2fb13ae9a46"),
    "bnd_headY_le": ("theorem", "a142cc8993c03b85be0f652e2af51aff31cb65cf09d26fcedb6e4223e8faeb45"),
    "bnd_headYT_le": ("theorem", "2ad19252a024bc6f696f1c5982bcc031fb1c866a011ab12538a0d0e641cab735"),
    "val_bndBase": ("theorem", "ef162caed5d9469b01298f332f06cf5641907f63aad5bf0915781d359d42fec2"),
    "offsets48": ("def", "3f24f2ad39042e36d305a5c348c578e05abf55307d5e2c5c632e284a1d682641"),
    "specs48": ("def", "b24e54aa40a80264ee19ce34589de7df7804ec15ea36574965e2818fa07c5bb9"),
    "specs48_fst": ("theorem", "9783f5571db47ba373a5ac2c130c408649665ab030a2bd834828088f1c78e015"),
    "hOffNe11_48": ("theorem", "6a201996202a36f613998d1cb3ad891af9a513cf14ad36d23243d5ee7b3ae925"),
    "hOffLe48": ("theorem", "847183d3be4cc383902af1d803d1ad9290d0abbdb9b767e14083e4ca4ddc7926"),
    "scratch_runs48": ("theorem", "95319c55d7bca5259ced54b42b1712cf9e5e580787636f6faeff1afd42346629"),
    "setupCode48": ("def", "3d45904248af012ef2f9064d77bda27b4c6574d27917808d12cf9dff0159ef71"),
    "GuardIn20Pre48": ("structure", "c40f27b06a0894430b41020fc0fb5d9baa48f4feecc49acc3eeee2fd584b3d44"),
    "setup_runs48": ("theorem", "ac718849ec18403ea087550d829e96b21cdc0b508d952b47f163469a13661264"),
}

WHOLE_49 = {
    "bin_div_val": ("theorem", "0aa89d182000eedd6fb5f272e033f1ae8546d3c1cada887855a05fda5ded1099"),
    "div_pow_two_eq_zero": ("theorem", "bdd99a533c8c6f4bfaf2157e19e08b21f1ec691f57bb186b8d5daeac5492ca27"),
    "clog_two_succ": ("theorem", "5fc7a611ea85ffca73bdb48593b4f045d018c0baf279c306c98b67a7a833a0f9"),
    "btBody": ("def", "9af7d24fc1d7ed2715c31912ebc7da471dedb3bdd6dfdd0b1a1b0d45c364c341"),
    "btSetup": ("def", "426b95e0cf2b1d3c9e37b1be3182ae23fca742415a1ad73a91e6437f47b85fef"),
    "btLoop": ("def", "57b6b335ed8c96c2af257fe4a1505252794d4d0d39b8b68bcb60e126f92b6da3"),
    "btFinish": ("def", "e48d3eb761e59e884129cdf5efaa725f1bdb0bbf90018a4ac869d212b2573035"),
    "btCode": ("def", "58aced2fed2ca2410f67908fbad59046f9e335811405efd17d170f76b7ce7e64"),
    "btSetup_length": ("theorem", "e2c69c13e30b18f479d3c6050fa22df636f0882390947d78931c55cd93cb36c1"),
    "btBody_length": ("theorem", "621909728e305b324dcaabe5c8c5d92a1f843e4c4c6691bf14a30a5dfde10b19"),
    "btFinish_length": ("theorem", "760173316cbe93ab35591643ff6defd3ff1edb4738cd3b49f622a76c826d7b4a"),
    "btBody_frame": ("theorem", "9894a8749c2c7cdcfe69df61677c789cc090f018b48b423533d6eac34f0c24a7"),
    "btBody_runs": ("theorem", "a35ab8155a648e5e0c3189547edde9ce0fdcfd66ebf2b97d298c41b505fec1cb"),
    "btLoop_runs": ("theorem", "b36f9d76fedf29e60b189008fa8572df39d32fdb4a9379f84cc1662c6c7679ae"),
    "sixteen_L_lt_width": ("theorem", "f5eb6ac0ee43bfd9e40e42f62a3a7ea82bd179ce869209a0e334d169c022c593"),
    "btCode_runs": ("theorem", "755c19f584a4bad629650d0b98a4af95e9bdf5dbacd0e732d28025267f48f060"),
    "setupCode49": ("def", "cd1c284e25fdba629b549e25933a8754951cf1f12a7a3677e08eb29fe68dcb8c"),
    "GuardIn20Pre49": ("structure", "617c9c911690c6b338fc9c6f85917d8463ee28fa525074283e587392875598a5"),
    "setup_runs49": ("theorem", "54d69443792e9e0c4bd7bb9be5b5d351cf0371d603d7368aab93c54e16445615"),
    "flat_specs48_length": ("theorem", "6d529d8f7b8e786f47ad56ccfd495119b9aa3a5dd9c5c983d4fc70161d84474e"),
    "e43_global_runsW_small": ("theorem", "038be410d41f88655600bfb528370ff965fbd5f8196db13cc89d8d776d0c26b7"),
}

# The chunk programs of the bndBase value code and the store layout.
PROGS48 = {
    "bndA": "[.bin .mul rT rN rL, .imm rK 2, .bin .mul rY rL rK]",
    "bndB": "[.imm rK 6, .bin .mul rW rU rK, .imm rK 25, .bin .add rW rW rK, .imm rK 9, .bin .mul rW rW rK]",
    "bndC": "[.imm rV 102, .bin .add rV rW rV]",
    "bndD": "[.bin .add rV rV rY]",
    "bndE": "[.bin .add rV rV rT]",
    "bndF": "[.bin .add rV rV rSB]",
    "offsets48": "[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16]",
    "specs48": "offsets48.map (fun k => (k, cellCode k))",
}

# The bT program.
PROGS49 = {
    "btBody": "[.imm rK 2, .bin .div rW rW rK, .imm rY 1, .bin .add rT rT rY]",
    "btSetup": "[.imm rK 16, .bin .mul rW rL rK, .imm rY 1, .bin .sub rW rW rY, .imm rT 0]",
    "btLoop": ".loop rW (block btBody)",
    "btFinish": "[.imm rK 4, .bin .add rV rU rK, .bin .add rV rV rT, .imm rK 64, .bin .mul rV rV rK, .imm rK 11, .bin .add rAdr rSB rK, .store rAdr rV]",
    "btCode": ".seq (block btSetup) (.seq btLoop (block btFinish))",
    "setupCode49": ".seq powCode (.seq (block prepCode) (.seq btCode (block (flat specs48))))",
}

# (module, declaration, Runs code, exact cost, states)
COSTS = [
    (48, "scratch_runs48", "(block (flat specs48))",
     "2 * (flat specs48).length + 1", "s t"),
    (49, "btLoop_runs", "btLoop", "10 * Nat.clog 2 (x + 1) + 1", "s t"),
    (49, "btCode_runs", "btCode", "10 * ceilLog2 (16 * L) + 31", "s t"),
    (49, "setup_runs49", "setupCode49",
     "1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1)))",
     "st t"),
]

REG_48 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM48.val_bndBase",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM48.scratch_runs48",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM48.setup_runs48",
]

REG_49 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM49.btLoop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM49.btCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM49.setup_runs49",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM49.flat_specs48_length",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM49.e43_global_runsW_small",
]

# The verdict of the q53 review, quoted verbatim by the E43 gap-map entry.
REVIEW_VERDICT = ("Overall for merge into `optimal-noisy`: "
                  "**PASS with repairs R-Q53-1..7, E43 stays OPEN**")

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

# The exact GuardIn20W0 conclusion of setup_runs49 (normalised).
SETUP49_CONCL = (
    "GuardIn20W0 t L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW "
    "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr"
)

PRE49_FIELDS = ["hN", "hL", "hU", "hMem0", "hMemRb", "hMemGb",
                "hReads", "hGenome", "hGMem", "hCnt"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram48: str, ram49: str, main: str, gap: str, note: str) -> None:
    r48 = strip_comments(ram48)
    r49 = strip_comments(ram49)

    for label, src, pinned in (("RAM48", r48, WHOLE_48), ("RAM49", r49, WHOLE_49)):
        found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(src)]
        check(len(found) == len(set(found)), f"duplicate declaration name in {label}")
        check(set(found) == set(pinned), f"not every declaration of {label} is pinned")
        kinds = {name: kind for kind, name in DECL.findall(src) if name}
        for name, (kind, h) in pinned.items():
            check(kinds[name] == kind, f"the kind of {name} changed")
            check(sha(decl_text(src, kind, name)) == h, f"the statement of {name} changed")
        # Completeness: DECL only sees a declaration that starts a line, so a
        # declaration appended to the end of an existing line would otherwise
        # escape the pin set.  Every declaration keyword must belong to a
        # DECL match.
        for m in DECLKW.finditer(src):
            line_start = src.rfind("\n", 0, m.start()) + 1
            d = DECL.match(src, line_start)
            check(d is not None and d.start() <= m.start() < d.end(),
                  f"declaration keyword {m.group(0)!r} of {label} is not in a pinned declaration")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r48), f"forbidden {tok} in RAM48")
        check(not re.search(r"\b" + tok + r"\b", r49), f"forbidden {tok} in RAM49")

    for name, body in PROGS48.items():
        check(program(r48, name) == body, f"the program {name} changed")
    for name, body in PROGS49.items():
        check(program(r49, name) == body, f"the program {name} changed")

    for mod, name, code, cost, states in COSTS:
        src = r48 if mod == 48 else r49
        check(runs_cost(signature(src, name), code, states) == cost,
              f"the cost of {name} changed: {cost}")

    ssig = norm(signature(r49, "setup_runs49"))
    check(SETUP49_CONCL in ssig, "the GuardIn20W0 conclusion of setup_runs49 changed")
    presig = norm(signature(r49, "GuardIn20Pre49", "structure"))
    for f in PRE49_FIELDS:
        check(re.search(r"\b" + f + r"\b", presig) is not None,
              f"GuardIn20Pre49 lost the field {f}")
    check(not re.search(r"\bhBnd\b", presig), "GuardIn20Pre49 prepares the bndBase cell again")
    check(not re.search(r"\bhBT\b", presig), "GuardIn20Pre49 prepares the bT cell again")

    # registration (comments are stripped, so a commented-out line does not count)
    for mod, reg_expected in ((48, REG_48), (49, REG_49)):
        reg = [norm(ln) for ln in strip_comments(main).splitlines()
               if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM" + str(mod) + r"\b", ln)]
        check(reg == reg_expected, f"the RAM{mod} registration list changed")
        check(any(norm(ln) == f"import AssemblyP1.Noisy5BLGuardRAM{mod}"
                  for ln in main.splitlines()),
              f"Noisy5BLGuardRAM{mod} is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q53-506.md](lean-506-guard-q53-506.md) §3. E43",
          "the E43 NOTE does not cite this packet's note Section 3")
    check(re.search(r"^LABEL: OPEN$", block43, re.M) is not None,
          "the E43 label is not OPEN")
    maudit = re.search(r"^AUDIT: (.*)$", block43, re.M)
    check(maudit is not None and norm(maudit.group(1)) ==
          "[lean-506-guard-q53-review-506.md](lean-506-guard-q53-review-506.md) §Overall",
          "the E43 AUDIT does not cite the q53 review")
    mast = re.search(r"^AUDIT-STATUS: <<(.*)>>$", block43, re.M)
    check(mast is not None and norm(mast.group(1)) == norm(REVIEW_VERDICT),
          "the E43 AUDIT-STATUS is not the q53 review verdict")
    check(re.search(r"^## 3\. E43$", note, re.M) is not None,
          "the note has no section 3 'E43' for the E43 NOTE citation")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block43, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    check(mstat is not None and norm(mstat.group(1)) == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check("OPEN" in mstat.group(1), "the E43 STATUS does not say OPEN")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")

    # the note still marks the remaining items as not done
    noted = norm(note)
    mstatus_par = re.search(r"^Status:.*?(?=\n\s*\n)", note, re.M | re.S)
    check(mstatus_par is not None, "the note has no opening Status paragraph")
    check("E43 stays OPEN" in norm(mstatus_par.group(0)),
          "the note's opening status no longer says E43 stays OPEN")
    for marker in [
        "| (3) Drop `hCnt`/`hGMem` from the bundle | **Not done.**",
        "| (4) Keep the `B2` fit restricted to `L <= 17` | **Done on the `L <= 17` branch.**",
        "| (5) What must remain a prepared input |",
        "E43 stays OPEN",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)


def run_mutations(ram48: str, ram49: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new48, new49, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new48, new49, newmain, newgap, newnote)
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
    expect_fail(sub("regVal (execBlock (valCode 8) s) rV = bndBaseW n L u",
                    "regVal (execBlock (valCode 8) s) rV = gBaseW n L u", ram48),
                ram49, main, gap, note, "val_bndBase conclusion changed")
    expect_fail(sub("2 * (flat specs48).length + 1", "2 * (flat specs48).length", ram48),
                ram49, main, gap, note, "scratch cost changed")
    expect_fail(sub("[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16]",
                    "[0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16]", ram48),
                ram49, main, gap, note, "offsets48 dropped cell 8")
    expect_fail(sub("bndF : List Instr := [.bin .add rV rV rSB]",
                    "bndF : List Instr := [.bin .add rV rV rK]", ram48),
                ram49, main, gap, note, "bndF instruction changed")
    expect_fail(ram48.replace("end AssemblyP1.Noisy5BLGuardRAM48",
                              "theorem extra : True := trivial\n\nend AssemblyP1.Noisy5BLGuardRAM48"),
                ram49, main, gap, note, "new unpinned declaration in RAM48")
    expect_fail(sub("theorem valCode8_eq", "theorem bndA_length", ram48),
                ram49, main, gap, note, "duplicate declaration name in RAM48")
    expect_fail(ram48,
                sub("10 * Nat.clog 2 (x + 1) + 1", "9 * Nat.clog 2 (x + 1) + 1", ram49),
                main, gap, note, "loop cost changed")
    expect_fail(ram48,
                sub("[.imm rK 2, .bin .div rW rW rK, .imm rY 1, .bin .add rT rT rY]",
                    "[.imm rK 2, .bin .div rW rW rK, .imm rY 1, .bin .add rT rT rK]", ram49),
                main, gap, note, "loop body changed")
    expect_fail(ram48,
                sub("10 * ceilLog2 (16 * L) + 31", "10 * ceilLog2 (16 * L) + 30", ram49),
                main, gap, note, "bT code cost changed")
    expect_fail(ram48,
                sub("hCnt : CntMem st cbW (fun a => readCount g a)",
                    "hCnt : CntMem st cbW (fun a => readCount g a)\n  hBT : memVal st (SBw n L + 11) = bT L u", ram49),
                main, gap, note, "GuardIn20Pre49 prepares the bT cell again")
    expect_fail(ram48,
                sub("(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr := by\n  have hLa := layoutW_facts hF hL2",
                    "(gBaseW n L u) (qBaseW n L) (qBaseW n L) g rr := by\n  have hLa := layoutW_facts hF hL2", ram49),
                main, gap, note, "setup_runs49 conclusion changed")

    # registration mutations
    expect_fail(ram48, ram49,
                sub(REG_48[0] + "\n" + REG_48[1], REG_48[1] + "\n" + REG_48[0], main),
                gap, note, "registration order changed")
    expect_fail(ram48, ram49,
                sub(REG_49[1] + "\n", "", main),
                gap, note, "registration removed")
    expect_fail(ram48, ram49,
                sub("import AssemblyP1.Noisy5BLGuardRAM48",
                    "import AssemblyP1.Noisy5BLGuardRAM47", main),
                gap, note, "RAM48 import removed")

    # gap-map and note mutations (applied to the E43 entry only)
    def in_e43(fn, src):
        blocks = list(re.finditer(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", src, re.M | re.S))
        if len(blocks) != 1:
            raise Fail("the E43 entry is not unique")
        b = blocks[0]
        return src[:b.start()] + fn(b.group(0)) + src[b.end():]

    expect_fail(ram48, ram49, main,
                in_e43(lambda b: b.replace("LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), gap),
                note, "E43 label changed")
    expect_fail(ram48, ram49, main,
                in_e43(lambda b: b.replace(
                    "NOTE: [lean-506-guard-q53-506.md](lean-506-guard-q53-506.md) §3. E43",
                    "NOTE: [lean-506-guard-q53-506.md](lean-506-guard-q53-506.md) §3. E43\nNOTE: duplicate", 1), gap),
                note, "duplicate NOTE line")
    expect_fail(ram48, ram49, main,
                in_e43(lambda b: b.replace("STATUS: <<", "STATUS: <<mutated ", 1), gap),
                note, "E43 STATUS changed")
    expect_fail(ram48, ram49, main,
                in_e43(lambda b: b.replace(
                    "AUDIT: [lean-506-guard-q53-review-506.md](lean-506-guard-q53-review-506.md) §Overall",
                    "AUDIT: [lean-506-guard-q52-review-506.md](lean-506-guard-q52-review-506.md) §Overall", 1), gap),
                note, "E43 AUDIT re-pointed")
    expect_fail(ram48, ram49, main,
                in_e43(lambda b: b.replace(
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
                    "**PASS with repairs R-Q53-1..7, E43 stays OPEN**>>",
                    "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**>>", 1), gap),
                note, "E43 AUDIT-STATUS weakened")
    expect_fail(ram48.replace("end AssemblyP1.Noisy5BLGuardRAM48",
                              "end AssemblyP1.Noisy5BLGuardRAM48 theorem extra : True := trivial"),
                ram49, main, gap, note, "declaration appended to the end line")
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M).group(1)
    expect_fail(ram48, ram49, main, gap,
                note.replace(note_status, note_status.replace("E43 stays OPEN", "E43 is proved"), 1),
                "note STATUS changed")
    expect_fail(ram48, ram49, main, gap,
                note.replace("E43 stays OPEN.**", "E43 is proved.**", 1),
                "note opening status changed")
    expect_fail(ram48, ram49, main, gap,
                note.replace("**Done on the `L <= 17` branch.**", "**Done in general.**", 1),
                "note claims a general B2 discharge")


def main() -> None:
    ram48 = RAM48.read_text()
    ram49 = RAM49.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    verify(ram48, ram49, main_src, gap, note)
    accepted = CHECKS
    run_mutations(ram48, ram49, main_src, gap, note)
    print(f"OK: {accepted} checks, {MUTATIONS} mutations rejected")


if __name__ == "__main__":
    main()
