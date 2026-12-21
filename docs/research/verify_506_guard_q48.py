#!/usr/bin/env python3
"""Finite structural and statement-level checks for q48 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * every declaration of ``Noisy5BLGuardRAM43`` (the ``(Q)`` group setup,
    the invariant ``QInv`` and the one-group read loop) is pinned by the
    SHA-256 of its normalised whole statement (binders and type up to the
    proof), with a completeness check that rejects a new unpinned
    declaration of any form;
  * the exact program bodies of ``zero8``, ``qPreA2``, ``qPreB1``,
    ``qStore``, ``qPreD``, ``qAdv``, ``qBody``, ``qHalfCode``, ``qPreCode``
    and ``QInv``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``9``, ``5``, ``7``, ``13``, ``33``, ``73``, ``87`` and
    ``(16 * L + 136) * (qGroup n (GQ u) j).card + 7``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    module;
  * the exact ordered registration list of the ``RAM43`` lines in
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
RAM43 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM43.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q48-506.md"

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
# Noisy5BLGuardRAM43.  Generated from the reviewed source; a changed binder,
# hypothesis or conclusion changes the hash.
WHOLE_43 = {
    "rQBase": "8e138618aa268a045f0b8a3e446d51c182f11e241310a20faba618f4d130836f",
    "rNine": "c98ba1efcaaf93697859de1b07bb7285194b676c3bab534e2001a4ad6575aaef",
    "subReads": "630a2ac3e4a8d32b08f87d05272dc94930da02f1c1b1e78818591a1043524b95",
    "readsMem_ofFn_tail": "c004351166568dfdc21071ac46bc8969f281e249f9d330d48f6390358a6051ed",
    "readsMem_subReads": "ea980fb01443ac6c43dd561f23df9274a5d64ac8b962f3d4eba1b245cbfedcc7",
    "readsMem_shift_succ": "5f985980c564c4b8dfda211c3163a31d40e8ca3b45921e7668152c834b87dce3",
    "readsMem_groupPrefix": "7536862620671fdc7807fc4d0cddff204b72465ddcb486331e312d90bf2e186f",
    "readsMem_groupReads": "aed82607fe1a4cbcf8df972c50cc952a470d65f61a0f770e579153c96962c7c9",
    "MemEqExcept": "afa9f6a6a608492a8b19905bf4d8555a7b4433ce770c915d33b46b308273713a",
    "memEqExcept_refl": "775c90554606d418151c9f043195a4b62eac6b350e6141208bb7456794bc942b",
    "memEqExcept_trans": "c582d5edbaaa12bfef8d6ed3d89d96c1cf7d440d8d88011ed4554603ad019a46",
    "memEqExcept_weaken": "6701151067e6eb0eb67e752dd6eace6ce33a1f17e4edb98953960b3952d86e31",
    "memEqExcept_of_mem_eq": "30ea36e8552aff85da0737d60f1808bb9fc0b14320a84cda834bae65ec21a76e",
    "memEqExcept_of_frame": "f43b55f7e0e871d7a02b7f1572c719dcbdc48acbd8be1a79ba216f54b438adae",
    "memEqExcept_store": "6883f4339a8cf0a21399ec2efc66750cfb726b599e70e4e7ac44ef5794af7854",
    "zero8": "72d30b507830aae149f4ee36239d1325fefb1f59c24376f81b49506456c44d11",
    "zero8_runs": "60994b9787a00f9186e0e1063fdab8856270bdbb5bb92c92ad92434213446c57",
    "writtenReg": "9e7e208ebc783f03c48a407e57c4f280b65ff92b9ec0646745b7a770e0ebf317",
    "writtenCode": "47881b24ab46a9262bd6616f7576aa37b4dcbdd72fd4ae2eacd9673dd758b06e",
    "preserves_iff": "cef847e32cd1b0272e4bbd3350012fc177083c763eb4277cf8e2d87060f09517",
    "preserves_of_subset": "9794e5bf7970c75aaf64b9b295c3ac8f5ae742fc5a41c0150d4b49881eeffb95",
    "regVal_of_run_frame": "92bc06bad504f44a09d6b8f4438cce61f0607538218d77b5447f4e75f16466c8",
    "mem_eq_of_memVal_eq": "696a4bd6005b03855e27917c03c82f699d3c5c35cb305325818fa0e957da8291",
    "regVal_execBlock_of_preserves": "10bc6185d5574d96f108e03094eddd0e26acb28ee63b55072e4389ebfb660d66",
    "decidablePreserves": "39d5bb4138a87120288e802fd3d6845cb1bc0bb5acb1ca902cef52ba48ecd8d1",
    "qPreA2": "daaa32a5adbf559274c962f0930fe7ece301ea1232e51ecb6fdc4b5e95b84ce4",
    "qPreA2_length": "a05780b140592710fed1e6b703b6408acb84df93d1a8576fd82ac1fca7396203",
    "qPreA2_runs": "37cf166ee76c9e819119648e4df5287a5c4a25155a73cf643af7a5792a495727",
    "qPreB1": "d25d87e662fe511d58250da287418af23f09fc1cc1dd5edae9d4086853889f32",
    "qPreB1_length": "d8ccebc296318b8c8676bcf6d437a1d72908e349a61ddf37560c6fd2155e11c3",
    "qPreB1_runs": "4a4040dac43206d2161b3a9f00378aa10b0d1b96175f4ec7c868e4601c10d70e",
    "qStore": "84604490dd0cf1378847f59496da0aee3ba6c4d1a97877c75a0f0f1eba1f7c56",
    "qStore_length": "252a78a391deb61ab5b086577b49093e0ea535c1b3411b0b663cb39af632dd43",
    "qStore_runs": "9c08d2ba415b80773144e839fc6a82164c6f1c1c342cf137dd6dbd0d5a7397fc",
    "qPreD": "df731ac4efafaf2284af19d482e355151c189e594355b8dc833ad5094c973bf6",
    "qPreD_length": "ddcbd9df093ecb54e0d2d9e106461438720c730ff883750fd0f1cfb2b2bd4b55",
    "qPreD_runs": "6b4ee0603a4818c6ebce8c797119560c623cf62087f9d5044953de48923fa2ab",
    "qHalfCode": "0f02fe89d09febcfa85d6e613d3d7f6662f5c55117a6611c35fbf74e2891a448",
    "qAfterA": "c4dbfe170a7a18a7ea796d9c6e940736c924e2dc4f0f3a93fe4498a33008213f",
    "qPreCode": "a80ee486912143b89c98a8b7edf40b7ef32e294a9001f17af6784bc8e62a5e11",
    "qHalfCode_runs": "26ff2eb6ba67764a68eec88fe8d98341179d46686445462a01f225b0d7df436b",
    "qPreCode_runs": "a0f8a3e90b530f90ecfeb665a2072fdd99342971d2d16ac6d938aad202aa9c70",
    "QInv": "d509727f59a5e65cea4e8fd4baac1b396db1c3400a03afd07b5642866368f3b1",
    "QInv_zero": "ff00b63d1520d042d59bf3d6a3ea974ab6c80c40e932e060e57a4e2020fd8c03",
    "QInv.mono": "fa8f8bbc5d399d3f63fe556543f841ba009e984ebb798691252d107a05dd6618",
    "qTabMem_of_QInv": "07bc7f313b11e94b6922363da895949ef231f6356e214179ba287fadacc8b119",
    "QInv_step": "4e77aa4a9976ffbbc73a4d93e63471f383da235fbf2d31e08afe5da63859889b",
    "qtab_out": "daf487cdd305fbce3c8171f25154f0a0c01037bc819d8827e8df058f17a7ef2e",
    "readsFlat_of_memEqExcept": "4e171bea70e9093e41f2eab70ca8c4c7956958b0c544f0a83d45e823cac87bf6",
    "reads_disj_qtab": "7cf1278005b3989745050ede626b1595114aba53bde72959f3e32a0f07272b29",
    "qstart_reads_fit": "529d2e406a40fc22928bf355284ae56b762ab6a4ee321cc0edf71b0d26289b7b",
    "qsum1_fit": "25a6ec455b62c5542c8522bdef3d8e86fc02fad2bcad7cf22fae304c63f46cb1",
    "qsum5_fit": "3eaddfc21937d4637249e944c8898d1eec8c799a966bc62ca780d138edbe9dd0",
    "cb_le_qsum": "b20627cae8390bd1010379c18aa38362be2f52dac7a5728d5da37a39b7f4d23b",
    "cb_le_rb": "1f850b029c0e4583827b831640a6fa6f550f98eb575f396f6eb80652fa15dc19",
    "qsum_le_rb": "2eabfd1a85d5ad1fe48ec9250d4cc7e744c4d8d8ad84e039817dc7b19261ea17",
    "card_le_n": "d0d5cb4ba3e602a299f05b15c4e325daae043fa4ea2aaad9c57a5b54aff81a21",
    "memEqExcept_of_readFrame": "c903945b7d0396e85aa89be09d97f3319fb0db34dac91d4ff4c1bb5524713538",
    "acc_pred_sub": "55b42edd091c84474af2a522bcdba9644942238a3267bceb1948f10e0b02a0c7",
    "qAdv": "241ce38dd097e8b0e78ba5434b53c40c6e2ca68a87d82d545e8468a5eb04dfb4",
    "qBody": "2ceaa0ea7d981253aaae7b3df3eb1c36133933114dfa3b3e8dd813db1edff189",
    "qPreCode_written_sub": "1127b328f1aeb1005fbe48386bec6007808f2f94bc751a54186df09e7d11b8ce",
    "cb_le_read_start": "47c03b971a09b17a42f23d28a8e7b47f65f32be255aa13e96e99aaba9bba3b7c",
    "qsum1_le_rb": "9084f8b415eb9ba185d17da2249473e3822bcb2efb4583ab5f8ccc06f3e13680",
    "qReadAdv_runs": "da3a9e40793d1c2152b7aaf8ba1d0563ba72cd2d11aa073d5d8d45d5124e8eb3",
}

PROGS = {
    "zero8": ".seq (block zero4) (.seq (.prim (.bin .add rAdr rAdr rOne)) (block zero4))",
    "qPreA2": "[.bin .mul rTmp rTmp rL, .bin .add rPtr rTmp rBase, .mov rI rCard, .imm rTmp 0]",
    "qPreB1": "[.bin .mul rGptr rG rNine, .bin .add rGptr rGptr rQBase]",
    "qStore": "[.store rGptr rCard, .mov rAdr rGptr, .bin .add rAdr rAdr rOne]",
    "qPreD": "[.imm rCnt cbW, .mov rSumBase rGptr, .bin .add rSumBase rSumBase rOne, "
             ".mov rSqBase rGptr, .imm rTmp2 5, .bin .add rSqBase rSqBase rTmp2]",
    "qAdv": "[.bin .add rG rG rOne, .bin .sub rGr rGr rOne]",
    "qBody": ".seq qPreCode (.seq (.loop rI outerBody) (block qAdv))",
    "qHalfCode": ".seq (.seq (block qCardBlock) (block qPreA2)) "
                 "(.seq (.seq (block qPreB1) (block qStore)) "
                 "(.seq (block zero4) (.seq (.prim (Instr.bin .add rAdr rAdr rOne)) "
                 "(block zero4))))",
    "qAfterA": ".seq (.seq (block qPreB1) (block qStore)) "
               "(.seq (block zero4) (.seq (.prim (Instr.bin .add rAdr rAdr rOne)) "
               "(block zero4)))",
    "qPreCode": ".seq qHalfCode (block qPreD)",
}

# (declaration, Runs code, exact cost)
COSTS = [
    ("qPreA2_runs", "(block qPreA2)", "9"),
    ("qPreB1_runs", "(block qPreB1)", "5"),
    ("qStore_runs", "(block qStore)", "7"),
    ("qPreD_runs", "(block qPreD)", "13"),
    ("zero8_runs", "zero8", "33"),
    ("qHalfCode_runs", "qHalfCode", "73"),
    ("qPreCode_runs", "qPreCode", "87"),
    ("qReadAdv_runs", "(.seq (.loop rI outerBody) (block qAdv))",
     "(16 * L + 136) * (qGroup n (GQ u) j).card + 7"),
]

REG_43 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.readsMem_subReads",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.readsMem_groupReads",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.zero8_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qPreA2_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qPreB1_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qStore_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qPreD_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qHalfCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qPreCode_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.QInv_step",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qTabMem_of_QInv",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qtab_out",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qReadAdv_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram43: str, main: str, gap: str, note: str) -> None:
    r43 = strip_comments(ram43)

    found = [name if name else f"<anonymous {kind}>" for kind, name in DECL.findall(r43)]
    check(len(found) == len(set(found)), "duplicate declaration name in RAM43")
    check(set(found) == set(WHOLE_43), "not every declaration of RAM43 is pinned")
    kinds = {name: kind for kind, name in DECL.findall(r43) if name}
    for name in WHOLE_43:
        check(sha(decl_text(r43, kinds[name], name)) == WHOLE_43[name],
              f"the statement of {name} changed")

    for tok in FORBIDDEN:
        check(not re.search(r"\b" + tok + r"\b", r43), f"forbidden {tok} in RAM43")

    for name, body in PROGS.items():
        check(program(r43, name) == body, f"the program {name} changed")

    for name, code, cost in COSTS:
        check(runs_cost(signature(r43, name), code) == cost,
              f"the cost of {name} changed: {cost}")

    # registration
    reg = [norm(ln) for ln in main.splitlines()
           if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM43\b", ln)]
    check(reg == REG_43, "the RAM43 registration list changed")
    check(any(norm(ln) == "import AssemblyP1.Noisy5BLGuardRAM43" for ln in main.splitlines()),
          "Noisy5BLGuardRAM43 is not imported by the library root")

    # the gap-map entry
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q48-506.md](lean-506-guard-q48-506.md) §3. E43",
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
        "| (1) The `(Q)` group loop and the `QTabMem` assembly | **Partly done.**",
        "| (2) Feed `B2` from the `56^(L-1)` loop and drop `hAcc`/`hQTab` | Not done",
        "| (3) Close E43 | Not done",
        "| (4) What must remain a prepared input |",
        "The single group body.",
        "`qTabLoop_runs`",
        "`qTabCode_runs`",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)
    check("so E43 stays OPEN" in noted or "E43 stays OPEN" in noted,
          "the note's opening status no longer says E43 stays OPEN")


def run_mutations(ram43: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS, CHECKS

    def expect_fail(new43, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        saved = CHECKS
        try:
            verify(new43, newmain, newgap, newnote)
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

    # statement-level mutations of registered endpoints
    expect_fail(sub("Runs (block qPreA2) s t 9", "Runs (block qPreA2) s t 10", ram43),
                main, gap, note, "qPreA2 cost changed")
    expect_fail(sub("Runs qPreCode s t 87", "Runs qPreCode s t 86", ram43),
                main, gap, note, "qPreCode cost changed")
    expect_fail(sub("Runs qHalfCode s t 73", "Runs qHalfCode s t 74", ram43),
                main, gap, note, "qHalfCode cost changed")
    expect_fail(sub("regVal t rI = (qGroup n (GQ u) j).card",
                    "regVal t rI = (qGroup n (GQ u) j).card + 1", ram43),
                main, gap, note, "read count conclusion changed")
    expect_fail(sub("QInv t qbase u rr (j + 1)", "QInv t qbase u rr j",
                    ram43), main, gap, note, "invariant advance weakened")
    expect_fail(sub("MemEqExcept s t (fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨",
                    "MemEqExcept s t (fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 8) ∨",
                    ram43), main, gap, note, "memory frame narrowed")
    # program mutations
    expect_fail(sub("def qAdv : List Instr := [.bin .add rG rG rOne, .bin .sub rGr rGr rOne]",
                    "def qAdv : List Instr := [.bin .add rG rG rOne, .bin .sub rGr rGr rOne, .imm rTmp 0]",
                    ram43), main, gap, note, "qAdv program changed")
    expect_fail(sub("def qStore : List Instr := [.store rGptr rCard, .mov rAdr rGptr, .bin .add rAdr rAdr rOne]",
                    "def qStore : List Instr := [.store rGptr rCard, .mov rAdr rGptr, .bin .add rAdr rAdr rOne, .imm rTmp 0]",
                    ram43), main, gap, note, "qStore program changed")
    # cost mutation of the read loop
    expect_fail(sub("Runs (.seq (.loop rI outerBody) (block qAdv)) s t ((16 * L + 136) * (qGroup n (GQ u) j).card + 7)",
                    "Runs (.seq (.loop rI outerBody) (block qAdv)) s t ((16 * L + 135) * (qGroup n (GQ u) j).card + 7)",
                    ram43), main, gap, note, "read advance cost changed")
    # registration mutation
    expect_fail(ram43, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qReadAdv_runs\n", "", 1),
        gap, note, "registration removed")
    expect_fail(ram43, main.replace(
        "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qReadAdv_runs\n",
        "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qReadAdv_runs\n"
        "#print axioms AssemblyP1.Noisy5BLGuardRAM43.qBody_runs\n", 1),
        gap, note, "registration added")
    # gap map mutations, applied inside the E43 entry only
    def in_e43(text, old, new):
        i = text.find("ENTRY E43")
        k = text.find("ENTRY ", i + 1)
        block = text[i:k]
        if old not in block:
            raise Fail("gap mutation source not found: " + old)
        return text[:i] + block.replace(old, new, 1) + text[k:]

    expect_fail(ram43, main, in_e43(gap, "LABEL: OPEN", "LABEL: CLOSED"), note,
                "gap map label upgraded")
    expect_fail(ram43, main, in_e43(gap, "NOTE: [lean-506-guard-q48-506.md]",
                                   "NOTE: [lean-506-guard-q47-506.md]"), note,
                "gap map note citation changed")
    expect_fail(ram43, main, in_e43(gap, "STATUS: <<E43 stays OPEN",
                                   "STATUS: <<E43 is CLOSED"), note,
                "gap map status changed")
    # note mutations
    expect_fail(ram43, main, gap, note.replace("The single group body.",
                                              "The single group body is proved.", 1),
                "note overclaims the group body")
    expect_fail(ram43, main, gap, note.replace("STATUS: <<E43 stays OPEN",
                                              "STATUS: <<E43 is CLOSED", 1),
                "note status changed")


def main() -> int:
    ram43 = RAM43.read_text()
    main_src = MAIN.read_text()
    gap = MAP.read_text()
    note = NOTE.read_text()
    try:
        verify(ram43, main_src, gap, note)
        run_mutations(ram43, main_src, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
