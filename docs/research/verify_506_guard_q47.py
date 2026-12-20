#!/usr/bin/env python3
"""Finite structural and statement-level checks for q47 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact whole-statement declarations (binders and type, so an added
    or removed hypothesis is caught) of the pinned theorems of
    ``Noisy5BLGuardRAM41`` (the ``56^(L-1)`` loop) and
    ``Noisy5BLGuardRAM42`` (the start of the ``(Q)`` table), with a
    completeness check that rejects any new unpinned declaration;
  * the exact program bodies of ``b2Setup``, ``b2Body``, ``b2Loop``,
    ``b2Store``, ``b2Code`` and ``qCardBlock``;
  * the exact cost expressions parsed out of the ``Runs`` statements
    (``6 * k + 1`` and ``a * 56 ^ k`` in ``b2Loop_runs``, ``6 * L + 11``
    in ``b2Code_runs`` and ``b2Code_runs_small``,
    ``(16 * L + 136) * full.length + 1`` in ``readLoop_runs`` and ``15``
    in ``qCardBlock_runs``);
  * no ``sorry``/``admit``/``axiom``/``constant``/``native_decide``/
    ``unsafe``/``partial``/``extern``/``implemented_by``/``opaque`` in the
    two modules;
  * the exact ordered registration lists of the ``RAM41`` and ``RAM42``
    lines in ``AssemblyP1.lean``;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note
    Section 3, the ``STATUS`` quote is the one in the note and the label is
    still ``OPEN``;
  * the note still marks the unfinished pieces as not done (the result rows
    for items (1), (3) and (4), the ``(Q)`` group loop and the ``QTabMem``
    assembly) and its opening status still says E43 stays OPEN;
  * a mutation suite (statement, cost, program, registration, gap-map and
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
RAM41 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM41.lean"
RAM42 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM42.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q47-506.md"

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
    m = re.search(r"Runs " + re.escape(code) + r" s t (\((?:[^()]|\([^()]*\))*\)|\S+)", sig)
    if not m:
        raise Fail(f"no Runs conclusion for {code}")
    tok = m.group(1)
    if tok.startswith("(") and tok.endswith(")"):
        tok = tok[1:-1]
    return tok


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
                    r"attribute|mutual)\b)",
                    body, re.M)
    if nxt:
        body = body[:nxt.start()]
    return norm(body)


# ---------------------------------------------------------------------------
# golden values
# ---------------------------------------------------------------------------

WHOLE_41 = {
    "b2Setup_length":
        ': b2Setup.length = 4',
    "b2Body_length":
        ': b2Body.length = 2',
    "b2Store_length":
        ': b2Store.length = 2',
    "b2Loop_runs":
        '{w : ℕ} (s : State w) (a k : ℕ) (hK : regVal s rKB = k) (hAcc : regVal s rAccB = a) (hC : regVal s rC56 = 56) (hOne : regVal s rOne = 1) (hFit : ∀ i ≤ k, a * 56 ^ i < 2 ^ w) : ∃ t, Runs b2Loop s t (6 * k + 1) ∧ regVal t rKB = 0 ∧ regVal t rAccB = a * 56 ^ k ∧ regVal t rC56 = 56 ∧ regVal t rOne = 1 ∧ (∀ r : Reg, r ∉ [rKB, rAccB] → regVal t r = regVal s r) ∧ t.mem = s.mem',
    "b2Code_runs":
        '{w : ℕ} (s : State w) (L : ℕ) (hL1 : 1 ≤ L) (hw : 56 < 2 ^ w) (hL : regVal s rL = L) (hFit : 2 * 56 ^ (L - 1) < 2 ^ w) : ∃ t, Runs b2Code s t (6 * L + 11) ∧ regVal t rAccB = 2 * 56 ^ (L - 1) ∧ memVal t 2 = 2 * 56 ^ (L - 1) ∧ regVal t 0 = regVal s 0 ∧ regVal t 1 = regVal s 1 ∧ (∀ x, x < 2 ^ w → x ≠ 2 → memVal t x = memVal s x)',
    "b2Code_runs_small":
        '{n L : ℕ} (hL2 : 2 ≤ L) (hL17 : L ≤ 17) (s : State (width n L)) (hL : regVal s rL = L) : ∃ t, Runs b2Code s t (6 * L + 11) ∧ regVal t rAccB = 2 * 56 ^ (L - 1) ∧ memVal t 2 = 2 * 56 ^ (L - 1) ∧ regVal t 0 = regVal s 0 ∧ regVal t 1 = regVal s 1 ∧ (∀ x, x < 2 ^ width n L → x ≠ 2 → memVal t x = memVal s x)',
}

WHOLE_42 = {
    "qTabMem_iff":
        '{w n L u : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L} : QTabMem s base n L u r ↔ ∀ j : Fin (GQ u), QTabMemAt s base n L u r j',
    "mem_of_memVal":
        '{w : ℕ} {s : State w} {a v : ℕ} (h : memVal s a = v) : s.mem (encode w a) = encode w v',
    "groupReads_length":
        '{n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) : (groupReads rr j).length = qStop n (GQ u) j.val - qStart n (GQ u) j.val',
    "groupReads_get":
        '{n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) {k : ℕ} (hk : k < (groupReads rr j).length) : (groupReads rr j).get ⟨k, hk⟩ = rr ⟨qStart n (GQ u) j.val + k, by rw [groupReads_length] at hk have := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt omega⟩',
    "sumL_read_fit":
        '{n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) {full : List (DNARead L)} (hFullN : full.length ≤ n) {done : List (DNARead L)} (hDone : done.length ≤ full.length) (Y : DNARead L) (b : DNA) : sumL done b + readCount Y b < 2 ^ width n L',
    "sqL_read_fit":
        '{n L u : ℕ} (hF : GateFacts n L u) {full : List (DNARead L)} (hFullN : full.length ≤ n) {done : List (DNARead L)} (hDone : done.length ≤ full.length) (Y : DNARead L) (b : DNA) : sqL done b + (readCount Y b) ^ 2 < 2 ^ width n L',
    "readLoop_runs":
        '{n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (s : State (width n L)) (full : List (DNARead L)) (start cb sb qb nn : ℕ) (hstartB : start + full.length * L + L < 2 ^ width n L) (hcb4 : cb + 4 ≤ 2 ^ width n L) (hsb4 : sb + 4 ≤ 2 ^ width n L) (hqb4 : qb + 4 ≤ 2 ^ width n L) (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb) (hdisjRead : start + full.length * L ≤ cb ∨ cb + 4 ≤ start) (hrbStart : rbW n L u ≤ start) (hFullN : full.length ≤ n) (hsbR : sb + 4 ≤ rbW n L u) (hqbR : qb + 4 ≤ rbW n L u) (hLr : regVal s rL = L) (hNr : regVal s rN = nn) (hI : regVal s rI = full.length) (hPtr : regVal s rPtr = start) (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb) (hSqB : regVal s rSqBase = qb) (hOne : regVal s rOne = 1) (hCnt0 : CntMem s cb (fun _ => 0)) (hAcc0 : AccMem s sb qb (fun _ => 0) (fun _ => 0)) (hReads0 : ReadsMem s start full) : ∃ t, Runs (.loop rI outerBody) s t ((16 * L + 136) * full.length + 1) ∧ regVal t rI = 0 ∧ regVal t rPtr = start + full.length * L ∧ AccMem t sb qb (sumL full) (sqL full) ∧ CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧ regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧ regVal t rL = L ∧ regVal t rN = nn ∧ (∀ x : Word (width n L), (∀ b : DNA, x ≠ encode _ (cb + b.val)) → (∀ b : DNA, x ≠ encode _ (sb + b.val)) → (∀ b : DNA, x ≠ encode _ (qb + b.val)) → t.mem x = s.mem x)',
    "sum_readGroup":
        '{n G : ℕ} (f : Fin n → ℕ) {j : ℕ} (hj : j < G) : (∑ k : Fin (qStop n G j - qStart n G j), f ⟨qStart n G j + k.val, by have h := qStop_le (n := n) (G := G) (j := j) hj have hk := k.isLt omega⟩) = ∑ i ∈ qGroup n G j, f i',
    "sumL_groupReads":
        '{n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) (a : DNA) : sumL (groupReads rr j) a = groupLetterSum rr (qGroup n (GQ u) j.val) a',
    "sqL_groupReads":
        '{n L u : ℕ} (rr : Fin n → DNARead L) (j : Fin (GQ u)) (a : DNA) : sqL (groupReads rr j) a = groupLetterSqSum rr (qGroup n (GQ u) j.val) a',
    "qCardBlock_runs":
        '{n L u : ℕ} (hF : GateFacts n L u) (_hLa : LayoutW n L u) (s : State (width n L)) (j : ℕ) (hj : j < GQ u) (hG : regVal s rG = j) (hOne : regVal s rOne = 1) (hGt : regVal s rGt = GQ u) (hN : regVal s rN = n) : ∃ t, Runs (block qCardBlock) s t 15 ∧ regVal t rCard = (qGroup n (GQ u) j).card ∧ regVal t rTmp = qStart n (GQ u) j ∧ regVal t rTmp2 = qStop n (GQ u) j',
    "qCardBlock_length":
        ': qCardBlock.length = 7',
}

PROGS = {
    "b2Setup": "[.imm rOne 1, .bin .sub rKB rL rOne, .imm rC56 56, .imm rAccB 2]",
    "b2Body": "[.bin .mul rAccB rAccB rC56, .bin .sub rKB rKB rOne]",
    "b2Loop": ".loop rKB (block b2Body)",
    "b2Store": "[.imm rAdr 2, .store rAdr rAccB]",
    "b2Code": ".seq (block b2Setup) (.seq b2Loop (block b2Store))",
    "QTabMemAt":
        "s.mem (encode w (base + 9 * j.val)) = encode w ((qGroup n (GQ u) j.val).card) ∧ "
        "(∀ a : DNA, s.mem (encode w (base + 9 * j.val + 1 + a.val)) = "
        "encode w (groupLetterSum r (qGroup n (GQ u) j.val) a)) ∧ "
        "(∀ a : DNA, s.mem (encode w (base + 9 * j.val + 5 + a.val)) = "
        "encode w (groupLetterSqSum r (qGroup n (GQ u) j.val) a))",
    "groupReads":
        "List.ofFn (fun k : Fin (qStop n (GQ u) j.val - qStart n (GQ u) j.val) => "
        "rr ⟨qStart n (GQ u) j.val + k.val, by have h := qStop_le (n := n) "
        "(G := GQ u) (j := j.val) j.isLt have hk := k.isLt omega⟩)",
    "qCardBlock": "[.mov rTmp rG, .bin .add rTmp2 rTmp rOne, .bin .mul rTmp rTmp rN, .bin .mul rTmp2 rTmp2 rN, .bin .div rTmp rTmp rGt, .bin .div rTmp2 rTmp2 rGt, .bin .sub rCard rTmp2 rTmp]",
}

NAMES_41 = {
    "rKB", "rAccB", "rC56", "rOne", "rAdr", "b2Setup", "b2Body", "b2Loop", "b2Store",
    "b2Code", "b2Setup_length", "b2Body_length", "b2Store_length", "b2Body_runs",
    "b2Loop_runs", "b2Code_runs", "b2Code_runs_small",
}

NAMES_42 = {
    "rG", "rGptr", "rGr", "rGt", "rU2", "rCard", "QTabMemAt", "qTabMem_iff",
    "mem_of_memVal", "groupReads", "groupReads_length", "groupReads_get",
    "sum_readGroup", "sumL_groupReads", "sqL_groupReads", "sumL_read_fit",
    "sqL_read_fit", "readLoop_runs", "qCardBlock", "qCardBlock_length",
    "qCardBlock_runs",
}

REG_41 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM41.b2Body_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM41.b2Loop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM41.b2Code_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM41.b2Code_runs_small",
]

REG_42 = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.sum_readGroup",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.sumL_groupReads",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.sqL_groupReads",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.sumL_read_fit",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.sqL_read_fit",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.readLoop_runs",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.groupReads_length",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.groupReads_get",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM42.qCardBlock_runs",
]

FORBIDDEN = ["sorry", "admit", "axiom", "constant", "native_decide", "unsafe",
             "partial", "extern", "implemented_by", "opaque"]

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example"
    r"|macro|syntax|notation|elab|macro_rules|attribute|mutual)\b"
    r"(?:\s+([A-Za-z0-9_'.]+))?", re.M)


# ---------------------------------------------------------------------------
# verification
# ---------------------------------------------------------------------------

def verify(ram41: str, ram42: str, main: str, gap: str, note: str) -> None:
    r41 = strip_comments(ram41)
    r42 = strip_comments(ram42)

    for src, whole, names, tag in ((r41, WHOLE_41, NAMES_41, "RAM41"),
                                  (r42, WHOLE_42, NAMES_42, "RAM42")):
        for name, sig in whole.items():
            check(signature(src, name) == sig, f"declaration {name} changed")

        # every declaration of the module is pinned by name, whatever its
        # keyword, modifiers, attributes or indentation
        found = [name if name else f"<anonymous {kind}>"
                 for kind, name in DECL.findall(src)]
        check(len(found) == len(set(found)), f"duplicate declaration name in {tag}")
        check(set(found) == names, f"not every declaration of {tag} is pinned")

        # no forbidden constructs
        for tok in FORBIDDEN:
            check(not re.search(r"\b" + tok + r"\b", src), f"forbidden {tok} in {tag}")

    for name, body in PROGS.items():
        src = r41 if name.startswith("b2") else r42
        check(program(src, name) == body, f"the program {name} changed")

    # the exact cost argument of the Runs conclusion, parsed out of the statement
    for src, name, code, cost in (
            (r41, "b2Loop_runs", "b2Loop", "6 * k + 1"),
            (r41, "b2Code_runs", "b2Code", "6 * L + 11"),
            (r41, "b2Code_runs_small", "b2Code", "6 * L + 11"),
            (r42, "readLoop_runs", "(.loop rI outerBody)",
             "(16 * L + 136) * full.length + 1"),
            (r42, "qCardBlock_runs", "(block qCardBlock)", "15")):
        check(runs_cost(signature(src, name), code) == cost,
              f"the cost of {name} changed: {cost}")

    # registration
    for tag, block in (("Noisy5BLGuardRAM41", REG_41), ("Noisy5BLGuardRAM42", REG_42)):
        reg = [norm(ln) for ln in main.splitlines()
               if re.match(r"^#print( axioms)? AssemblyP1\." + tag + r"\b", ln)]
        check(reg == block, f"the {tag} registration list changed")
        check(any(norm(ln) == f"import AssemblyP1.{tag}" for ln in main.splitlines()),
              f"{tag} is not imported by the library root")

    # the gap-map entry and the note
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block43 = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        check(len(re.findall(r"^" + key + r":", block43, re.M)) == 1,
              f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block43, re.M)
    check(norm(mnote.group(1)) ==
          "[lean-506-guard-q47-506.md](lean-506-guard-q47-506.md) §3. E43",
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
        "| (1) The `(Q)` table in-program with `Runs` and `QTabMem` | **Partly done.**",
        "| (3) Drop `hAcc`/`hQTab` and close E43 | Not done",
        "| (4) What must remain a prepared input |",
        "The group register setup, the per-group zeroing, the group loop and the `QTabMem` assembly are not done.",
        "The `(Q)` group loop and the table assembly are not done",
    ]:
        check(marker in noted, "the note no longer marks as not done: " + marker)
    check("still prepared inputs and E43 stays OPEN" in noted,
          "the note's opening status no longer says E43 stays OPEN")
    for token, count in (("`6 k + 1`", 2), ("`6 L + 11`", 3),
                         ("`(16 * L + 136) * full.length + 1`", 1)):
        check(noted.count(token) == count,
              f"the note's occurrences of the cost {token} changed")


def run_mutations(ram41: str, ram42: str, main: str, gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new41, new42, newmain, newgap, newnote, label):
        global MUTATIONS, CHECKS
        # checks performed on a rejected mutant are not part of the accepted
        # verification, so they are not counted in the printed total
        saved = CHECKS
        try:
            verify(new41, new42, newmain, newgap, newnote)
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
    expect_fail(sub("Runs b2Loop s t (6 * k + 1)", "Runs b2Loop s t (6 * k + 2)", ram41),
                ram42, main, gap, note, "loop cost changed")
    expect_fail(sub("regVal t rAccB = a * 56 ^ k", "regVal t rAccB = a * 56 ^ (k + 1)", ram41),
                ram42, main, gap, note, "loop product changed")
    expect_fail(sub("Runs b2Code s t (6 * L + 11)", "Runs b2Code s t (6 * L + 10)", ram41),
                ram42, main, gap, note, "B2 cost changed")
    expect_fail(sub("(hL1 : 1 ≤ L)", "(hL1 : 0 ≤ L)", ram41),
                ram42, main, gap, note, "B2 length hypothesis weakened")
    expect_fail(sub("memVal t 2 = 2 * 56 ^ (L - 1)", "memVal t 3 = 2 * 56 ^ (L - 1)", ram41),
                ram42, main, gap, note, "B2 store address changed")
    expect_fail(ram41,
                sub("Runs (.loop rI outerBody) s t ((16 * L + 136) * full.length + 1)",
                    "Runs (.loop rI outerBody) s t ((16 * L + 135) * full.length + 1)",
                    ram42), main, gap, note, "read loop cost changed")
    expect_fail(ram41,
                sub("AccMem t sb qb (sumL full) (sqL full)",
                    "AccMem t sb qb (sqL full) (sumL full)", ram42),
                main, gap, note, "read loop accumulator swapped")
    expect_fail(ram41, sub("s t 15 ∧ regVal t rCard", "s t 14 ∧ regVal t rCard", ram42),
                main, gap, note, "card block cost changed")
    expect_fail(ram41,
                sub("regVal t rCard = (qGroup n (GQ u) j).card",
                    "regVal t rCard = (qGroup n (GQ u) (j + 1)).card", ram42),
                main, gap, note, "card block result changed")
    expect_fail(ram41,
                sub("(∑ k : Fin (qStop n G j - qStart n G j), f ⟨qStart n G j + k.val, by",
                    "(∑ k : Fin (qStop n G j - qStart n G j), f ⟨qStart n G j + k.val + 1, by",
                    ram42), main, gap, note, "group index shifted")
    expect_fail(ram41,
                sub("sumL (groupReads rr j) a = groupLetterSum rr (qGroup n (GQ u) j.val) a",
                    "sumL (groupReads rr j) a = groupLetterSqSum rr (qGroup n (GQ u) j.val) a",
                    ram42), main, gap, note, "sum identity uses the squared sums")
    expect_fail(ram41,
                sub("sumL done b + readCount Y b < 2 ^ width n L",
                    "sumL done b + readCount Y b ≤ 2 ^ width n L", ram42),
                main, gap, note, "word-fit bound weakened")
    expect_fail(ram41,
                sub("(groupReads rr j).length = qStop n (GQ u) j.val - qStart n (GQ u) j.val",
                    "(groupReads rr j).length = qStop n (GQ u) j.val", ram42),
                main, gap, note, "group read length changed")
    expect_fail(ram41,
                sub("rr ⟨qStart n (GQ u) j.val + k, by", "rr ⟨qStart n (GQ u) j.val, by",
                    ram42),
                main, gap, note, "group read index changed")
    expect_fail(ram41,
                sub("base + 9 * j.val + 5 + a.val", "base + 9 * j.val + 6 + a.val", ram42),
                main, gap, note, "QTabMemAt squared-sum offset changed")
    expect_fail(ram41,
                sub("List.ofFn (fun k : Fin (qStop n (GQ u) j.val - qStart n (GQ u) j.val) =>",
                    "List.ofFn (fun k : Fin (qStop n (GQ u) j.val) =>", ram42),
                main, gap, note, "groupReads length changed")
    expect_fail(ram41,
                sub("theorem qCardBlock_length : qCardBlock.length = 7",
                    "theorem qCardBlock_length : qCardBlock.length = 8", ram42),
                main, gap, note, "card block length changed")
    expect_fail(sub("theorem b2Body_length : b2Body.length = 2",
                    "theorem b2Body_length : b2Body.length = 3", ram41),
                ram42, main, gap, note, "body length changed")
    expect_fail(ram41,
                sub("QTabMem s base n L u r ↔ ∀ j : Fin (GQ u), QTabMemAt s base n L u r j",
                    "QTabMem s base n L u r ↔ ∃ j : Fin (GQ u), QTabMemAt s base n L u r j",
                    ram42),
                main, gap, note, "QTabMem iff weakened")
    # program-level mutations
    expect_fail(sub(".seq (block b2Setup) (.seq b2Loop (block b2Store))",
                    ".seq (block b2Setup) (.seq (block b2Store) b2Loop)", ram41),
                ram42, main, gap, note, "B2 program reordered")
    expect_fail(sub(".bin .mul rAccB rAccB rC56", ".bin .mul rAccB rAccB rOne", ram41),
                ram42, main, gap, note, "loop multiplies by the wrong register")
    expect_fail(sub(".imm rC56 56", ".imm rC56 55", ram41),
                ram42, main, gap, note, "loop base changed")
    expect_fail(sub("[.imm rOne 1, .bin .sub rKB rL rOne, .imm rC56 56, .imm rAccB 2]",
                    "[.imm rOne 1, .bin .sub rKB rL rOne, .imm rC56 56]", ram41),
                ram42, main, gap, note, "setup instruction dropped")
    expect_fail(ram41, sub(".bin .div rTmp rTmp rGt", ".bin .div rTmp rTmp rOne", ram42),
                main, gap, note, "card block divides by the wrong register")
    expect_fail(ram41, ram42 + "\nlemma sneaky : True := trivial\n", main, gap, note,
                "unpinned lemma added")
    expect_fail(ram41 + "\nconstant sneaky : False\n", ram42, main, gap, note,
                "unpinned constant added")
    # registration mutations
    expect_fail(ram41, ram42, main.replace(REG_41[0] + "\n", "", 1), gap, note,
                "RAM41 registration removed")
    expect_fail(ram41, ram42, main.replace(REG_42[0] + "\n", "", 1), gap, note,
                "RAM42 registration removed")
    expect_fail(ram41, ram42, main.replace(REG_41[0], REG_41[0] + "\n" + REG_41[0], 1),
                gap, note, "RAM41 registration duplicated")
    expect_fail(ram41, ram42, main.replace(REG_42[0] + "\n" + REG_42[1],
                                          REG_42[1] + "\n" + REG_42[0], 1),
                gap, note, "RAM42 registration reordered")
    expect_fail(ram41, ram42, main.replace(REG_41[0],
                                          REG_41[0] + "\n#print axioms AssemblyP1.Noisy5BLGuardRAM41",
                                          1), gap, note, "extra bare RAM41 registration")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram41, ram42, main, gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram41, ram42, main, gap.replace(
        "[lean-506-guard-q47-506.md](lean-506-guard-q47-506.md) §3. E43",
        "[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) §3. E43", 1),
        note, "NOTE cites the wrong note")
    expect_fail(ram41, ram42, main, gap.replace(e43, e43.replace(
        "LABEL: OPEN", "LABEL: PROVED-AUDITED", 1), 1), note, "E43 label upgraded")
    # note mutations
    expect_fail(ram41, ram42, main, gap, note.replace("## 3. E43", "## 5. E43", 1),
                "note section 3 renumbered")
    expect_fail(ram41, ram42, main, gap, note.replace("`6 L + 11`", "`6 L + 10`"),
                "note B2 cost changed")
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram41, ram42, main, gap, note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")
    expect_fail(ram41, ram42, main, gap, sub(
        "| (1) The `(Q)` table in-program with `Runs` and `QTabMem` | **Partly done.**",
        "| (1) The `(Q)` table in-program with `Runs` and `QTabMem` | **DONE.**", note),
        "note claims the (Q) table done")
    expect_fail(ram41, ram42, main, gap, sub(
        "| (3) Drop `hAcc`/`hQTab` and close E43 | Not done",
        "| (3) Drop `hAcc`/`hQTab` and close E43 | Done", note),
        "note claims E43 closed")
    expect_fail(ram41, ram42, main, gap, sub(
        "still prepared inputs and E43 stays OPEN",
        "now built in-program, so E43 is closed", note),
        "note opening status claims E43 closed")
    expect_fail(ram41, ram42, main, gap, sub(
        "The `(Q)` group loop and the table assembly are not done",
        "The `(Q)` group loop and the table assembly are done", note),
        "note claims the group loop done")
    # the import is required
    expect_fail(ram41, ram42, main.replace("import AssemblyP1.Noisy5BLGuardRAM41\n", "", 1),
                gap, note, "import removed")


def main_run() -> int:
    try:
        ram41 = RAM41.read_text()
        ram42 = RAM42.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram41, ram42, main, gap, note)
        run_mutations(ram41, ram42, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
