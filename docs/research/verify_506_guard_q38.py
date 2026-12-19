#!/usr/bin/env python3
"""Finite structural and statement-level checks for q38 (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source (comments stripped, whitespace normalised):

  * the exact declarations (binders and type) of the new endpoints
    ``memVal_scratch``, ``memVal_h16``, ``memVal_4``, ``reads_at``,
    ``qtab_at``, ``guardInW_at``, ``guardIn20W_at``, ``supIn_at`` and
    ``exists_guardIn20W``, compared whole-statement;
  * the scratch-cell inventory: the cells proved are exactly
    ``SBw n L + {0..5, 7..16}`` and ``{0..4}`` (a set equality on the parsed
    addresses) and each proved value is the ``scratchVal`` entry of
    ``Noisy5BLGuardRAM30`` (parsed from its ``if``-chain);
  * the record literals: the field names assigned in ``guardInW_at``,
    ``guardIn20W_at`` and ``supIn_at`` are exactly the fields of the
    structures, in order, each once;
  * the witnesses of ``exists_guardIn20W``: the state witness is
    ``guardState`` applied to the layout witnesses in the bundle's order,
    and the proof witnesses are ``guardIn20W_at`` and ``supIn_at``;
  * the data-region bases: ``reads_at`` at ``rbW``, ``genome_at`` at
    ``gbW``, ``gmem_at`` at ``gBaseW``, ``cnt_at`` at ``cbW``, ``acc_at`` at
    ``n * L + 4`` and ``n * L + 8``, ``qtab_at`` at ``qBaseW``;
  * that ``Noisy5BLGuardRAM30``'s ``guardMem``, ``GuardInW`` and
    ``GuardIn20W`` and ``Noisy5BLGuardRAM31``'s ``e43_runs`` are unchanged
    (the q37 golden statements are re-checked here);
  * the exact ordered registration list of the ``RAM32`` lines in
    ``AssemblyP1.lean``, and that the ``RAM30``/``RAM31`` block is unchanged;
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the E43 gap-map entry has exactly one ``AUDIT``, ``AUDIT-STATUS``,
    ``NOTE`` and ``STATUS`` line, the ``NOTE`` cites this packet's note, and
    the ``STATUS`` quote is the one in the note's §4;
  * a mutation suite (statement-level, witness, cell-address, region-base,
    field-list, registration and gap-map mutations) is rejected.

It checks no proof term; those are checked by ``lake build --wfail``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RAM15 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM15.lean"
RAM30 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM30.lean"
RAM31 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM31.lean"
RAM32 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM32.lean"
MAIN = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q38-506.md"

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


def proof_body(src: str, name: str, kind: str = "theorem") -> str:
    """The raw proof text of a declaration, up to the next top-level start."""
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
            body = rest[i + 2:]
            out = []
            for ln in body.splitlines():
                if out and re.match(
                        r"^(theorem|def |lemma|structure|abbrev|instance|end |"
                        r"namespace|set_option|open |section|/-!)", ln):
                    break
                out.append(ln)
            return "\n".join(out)
        i += 1
    raise Fail(f"{kind} {name} has no proof")


def definition(src: str, name: str) -> str:
    """The normalised body of ``def name ...`` up to the next declaration."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"def {name} not found")
    rest = src[m.end():]
    j = rest.find(":=")
    if j < 0:
        raise Fail(f"def {name} has no body")
    body = rest[j + 2:]
    lines = body.splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if ln.startswith(("theorem", "def ", "lemma", "structure", "abbrev",
                          "instance", "end ", "namespace", "set_option",
                          "open ", "section")):
            break
        if ln.strip() == "":
            break
        out.append(ln)
    return norm("\n".join(out))


def structure_header(src: str, name: str) -> str:
    m = re.search(r"^structure\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"structure {name} not found")
    rest = src[m.end():]
    j = rest.find("where")
    if j < 0:
        raise Fail(f"structure {name} has no body")
    return norm(rest[:j])


def structure_fields(src: str, name: str) -> list[str]:
    m = re.search(r"^structure\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"structure {name} not found")
    rest = src[m.end():]
    lines = rest.splitlines()
    out = []
    started = False
    for ln in lines:
        if not started:
            if "where" in ln:
                started = True
            continue
        if ln.strip() == "":
            break
        if ln.startswith("  ") and not ln.startswith("   "):
            out.append(norm(ln))
        else:
            break
    return out


def field_names(fields: list[str]) -> list[str]:
    return [f.split(":", 1)[0].strip() for f in fields]


# ---------------------------------------------------------------------------
# golden declarations
# ---------------------------------------------------------------------------

E43SIG = """{L n u B2 rb gb cb gBase qbase bndBase : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true) (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (hB2def : B2 = 2 * 56 ^ (L - 1)) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr) (hsup : SupIn st L n u B2 rb gb g rr) (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) : ∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)"""

GUARDMEM = """region rb (n * L) (readsVal rr) (region gb L (genomeVal g) (region cb 4 (cntVal g) (region (n * L + 4) 4 (sumVal rr) (region (n * L + 8) 4 (sqVal rr) (region qbase (9 * GQ u) (qOff u rr) (region gBase L (gVal g) (scratchVal n L u B2 rb gb cb gBase qbase bndBase))))))) x"""

LAYOUTS = {
    "bndBaseW": "SBw n L + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)",
    "rbW": "bndBaseW n L u + 2 * GB L",
    "gbW": "rbW n L u + n * L",
    "cbW": "17",
    "qBaseW": "n * L + 16",
    "gBaseW": "n * L + 16 + 9 * GQ u",
}

GUARDINW = [
    "hN : regVal st 0 = n",
    "hL : regVal st 1 = L",
    "hU : memVal st 1 = u",
    "hCb : memVal st (SBw n L + 0) = cb",
    "hGBase : memVal st (SBw n L + 1) = gBase",
    "hQBase : memVal st (SBw n L + 2) = qbase",
    "hNL4 : memVal st (SBw n L + 3) = n * L + 4",
    "hNL8 : memVal st (SBw n L + 4) = n * L + 8",
    "hU2 : memVal st (SBw n L + 5) = u + 2",
    "hOne : memVal st (SBw n L + 7) = 1",
    "hReads : ReadsFlat st rb rr",
    "hGenome : GenomeFlat st gb g",
    "hGMem : GMem st gBase g",
    "hCnt : CntMem st cb (fun a => readCount g a)",
    "hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)",
    "hQTab : QTabMem st qbase n L u rr",
    "hCb4 : cb + 4 ≤ 2 ^ width n L",
    "hQw : qbase + 9 * GQ u < 2 ^ width n L",
    "hGw : gBase + 2 * L < 2 ^ width n L",
]

GUARDIN20W = [
    "hMem0 : memVal st cellN = n",
    "hMemRb : memVal st cellRb = rb",
    "hMemGb : memVal st cellGb = gb",
    "hMemL : memVal st (SBw n L + 16) = L",
    "hBndBase : memVal st (SBw n L + 8) = bndBase",
    "hC0v : memVal st (SBw n L + 9) = 3481 * L",
    "hL59v : memVal st (SBw n L + 10) = 59 * L",
    "hBTv : memVal st (SBw n L + 11) = bT L u",
    "hBDenv : memVal st (SBw n L + 12) = bDen n L",
    "hGBv : memVal st (SBw n L + 13) = GB L",
    "hZero : memVal st (SBw n L + 14) = 0",
    "hOnev : memVal st (SBw n L + 15) = 1",
    "hBndDisjR : bndBase + 2 * GB L ≤ rb",
    "hDisjG : rb + n * L ≤ gb",
    "hBndW : bndBase + 2 * GB L < 2 ^ width n L",
    "hRbW : rb + n * L + L < 2 ^ width n L",
    "hGbW : gb + L ≤ 2 ^ width n L",
    "hLow : 17 ≤ bndBase",
    "hSB : SBw n L + 32 ≤ bndBase",
    "hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb",
    "hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4",
    "hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8",
    "hAccW : n * L + 12 < 2 ^ width n L",
    "hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase",
    "hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase",
]

SUPIN = [
    "hL : regVal st sL = L",
    "h8r : 8 ≤ rb",
    "h8g : 8 ≤ gb",
    "hReads : ReadsFlat st rb rr",
    "hGenome : GenomeFlat st gb g",
    "hN : memVal st 0 = n",
    "hU : memVal st 1 = u",
    "hB2 : memVal st 2 = B2",
    "hRb : memVal st 3 = rb",
    "hGb : memVal st 4 = gb",
]

# The high scratch cells: k -> the value in scratchVal (RAM30).
HIGH_CELLS = {0: "cb", 1: "gBase", 2: "qbase", 3: "n * L + 4", 4: "n * L + 8",
              5: "u + 2", 7: "1", 8: "bndBase", 9: "3481 * L", 10: "59 * L",
              11: "bT L u", 12: "bDen n L", 13: "GB L", 14: "0", 15: "1",
              16: "L"}
LOW_CELLS = {0: "n", 1: "u", 2: "B2", 3: "rb", 4: "gb"}

# the generic scratchVal names replaced by the concrete layout
CONCRETE = {"cb": "cbW", "gBase": "gBaseW n L u", "qbase": "qBaseW n L",
            "bndBase": "bndBaseW n L u", "rb": "rbW n L u",
            "gb": "gbW n L u"}


def concrete(entry: str) -> str:
    return norm(CONCRETE.get(entry, entry))

RAM32_ENDPOINTS = {
    "memVal_scratch": "{n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} {x v : ℕ} (hxW : x < 2 ^ width n L) (h1 : x < rb) (h2 : x < gb) (h3 : x < cb ∨ cb + 4 ≤ x) (h4 : x < n * L + 4 ∨ n * L + 12 ≤ x) (h5 : x < qbase ∨ qbase + 9 * GQ u ≤ x) (h6 : x < gBase ∨ gBase + L ≤ x) (hscr : scratchVal n L u B2 rb gb cb gBase qbase bndBase x = v) (hv : v < 2 ^ width n L) : memVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) x = v",
    "memVal_h16": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hLa : LayoutW n L u) (hW : 35 ≤ W n L) : memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 16) = L",
    "memVal_4": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hLa : LayoutW n L u) (hnL : 0 < n * L) : memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) 4 = gbW n L u",
    "reads_at": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hLa : LayoutW n L u) (hL0 : 0 < L) : ReadsFlat (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (rbW n L u) rr",
    "qtab_at": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L) : QTabMem (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) (qBaseW n L) n L u rr",
    "guardInW_at": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hF : GateFacts n L u) (hL2 : 2 ≤ L) : GuardInW (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) g rr",
    "guardIn20W_at": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hF : GateFacts n L u) (hL2 : 2 ≤ L) : GuardIn20W (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr",
    "supIn_at": "{n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hB2 : B2 < 2 ^ width n L) : SupIn (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) g rr",
    "exists_guardIn20W": "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (B2 : ℕ) (hB2 : B2 < 2 ^ width n L) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ), GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr ∧ SupIn st L n u B2 rb gb g rr",
    "exists_guardIn20W_small": "{n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) (h17 : L ≤ 17) (g : DNARead L) (rr : Fin n → DNARead L) : ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ), GuardIn20W st L n u (2 * 56 ^ (L - 1)) rb gb cb gBase qbase bndBase g rr ∧ SupIn st L n u (2 * 56 ^ (L - 1)) rb gb g rr",
}

RAM31_BLOCK = [
    "#print AssemblyP1.Noisy5BLGuardRAM31.e43Code",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM31.e43_runs",
]

RAM32_BLOCK = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.memVal_scratch",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.memVal_h0",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.memVal_0",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.reads_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.qtab_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.guardInW_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.guardIn20W_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.supIn_at",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.exists_guardIn20W",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM32.exists_guardIn20W_small",
]

FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque"]


# ---------------------------------------------------------------------------
# parsing of the scratch-cell inventory and the record literals
# ---------------------------------------------------------------------------

def scratchval_entries(r30: str) -> dict[tuple[str, int], str]:
    """The ``if x = A then V`` chain of ``scratchVal``, keyed by
    ``("h", k)`` for the high cell ``A = SBw n L + k`` and ``("l", a)`` for
    the low cell ``A = a``."""
    m = re.search(r"^def\s+scratchVal\b", r30, re.M)
    if not m:
        raise Fail("scratchVal not found")
    rest = r30[m.end():]
    j = rest.find(":=")
    body = rest[j:]
    entries: dict[tuple[str, int], str] = {}
    for mm in re.finditer(r"if x = (SBw n L \+ )?(\d+) then (.*?) else", body, re.S):
        prefix, num, val = mm.group(1), int(mm.group(2)), norm(mm.group(3))
        entries[("h" if prefix else "l", num)] = val
    return entries


def high_cell_of(sig: str) -> int | None:
    m = re.search(r"\(SBw n L \+ (\d+)\)", sig)
    return int(m.group(1)) if m else None


def low_cell_of(sig: str) -> int | None:
    m = re.search(r"\) (\d+) = ", sig)
    return int(m.group(1)) if m else None


def record_fields(body: str) -> list[str]:
    """The field names assigned at the start of the lines of a record literal."""
    return re.findall(r"^\s+(?:\{ )?([A-Za-z0-9_]+) := ", body, re.M)


def base_before(sig: str, tail: str) -> str:
    """The text of the last balanced parenthesised group before ``tail``."""
    if not sig.endswith(tail):
        raise Fail(f"signature does not end with {tail}")
    s = sig[:-len(tail)].rstrip()
    if not s.endswith(")"):
        raise Fail("no parenthesised base before the tail")
    depth = 0
    for i in range(len(s) - 1, -1, -1):
        c = s[i]
        if c == ")":
            depth += 1
        elif c == "(":
            depth -= 1
            if depth == 0:
                return norm(s[i + 1:len(s) - 1])
    raise Fail("unbalanced base group")


GAP_STATUS = None


def verify(ram15: str, ram30: str, ram31: str, ram32: str, main: str,
           gap: str, note: str) -> None:
    global GAP_STATUS
    r15 = strip_comments(ram15)
    r30 = strip_comments(ram30)
    r31 = strip_comments(ram31)
    r32 = strip_comments(ram32)

    # -- the predecessor statements are unchanged --
    check(signature(r31, "e43_runs") == E43SIG, "e43_runs statement changed")
    check(definition(r30, "guardMem") == GUARDMEM, "guardMem regions changed")
    for name, body in LAYOUTS.items():
        check(definition(r30, name) == body, f"layout {name} changed")
    check(structure_fields(r30, "GuardInW") == GUARDINW, "GuardInW fields changed")
    check(structure_fields(r30, "GuardIn20W") == GUARDIN20W,
          "GuardIn20W fields changed")
    check(structure_fields(r15, "SupIn") == SUPIN, "SupIn fields changed")

    # -- the new endpoints, whole-statement --
    for name, sig in RAM32_ENDPOINTS.items():
        check(signature(r32, name) == sig, f"RAM32 endpoint {name} changed")

    # -- the scratch-cell inventory --
    entries = scratchval_entries(r30)
    high: dict[int, str] = {}
    low: dict[int, str] = {}
    for name, sig in ((n, s) for n, s in
                      ((n, signature(r32, n)) for n in re.findall(
                          r"^theorem (memVal_h\d+)", r32, re.M))):
        k = high_cell_of(sig)
        check(k is not None, f"{name} is not a high-cell lemma")
        m = re.search(r"\) = (.*)$", sig)
        high[k] = norm(m.group(1))
    for name in re.findall(r"^theorem (memVal_\d+)\b", r32, re.M):
        sig = signature(r32, name)
        k = low_cell_of(sig)
        check(k is not None, f"{name} is not a low-cell lemma")
        m = re.search(r"\) \d+ = (.*)$", sig)
        check(m is not None, f"{name} has no value")
        low[k] = norm(m.group(1))
    check(set(high) == set(HIGH_CELLS), "the high-cell set is not {0..5, 7..16}")
    check(set(low) == set(LOW_CELLS), "the low-cell set is not {0..4}")
    for k, val in HIGH_CELLS.items():
        check(high[k] == concrete(entries[("h", k)]), f"high cell {k} value changed")
        check(entries[("h", k)] == val, f"scratchVal high cell {k} changed")
    for k, val in LOW_CELLS.items():
        check(low[k] == concrete(entries[("l", k)]), f"low cell {k} value changed")
        check(entries[("l", k)] == val, f"scratchVal low cell {k} changed")

    # -- the record literals cover exactly the structure fields, in order --
    gnames = field_names(GUARDINW)
    g20names = field_names(GUARDIN20W)
    snames = field_names(SUPIN)
    lit_w = record_fields(proof_body(r32, "guardInW_at"))
    lit_20 = record_fields(proof_body(r32, "guardIn20W_at"))
    lit_s = record_fields(proof_body(r32, "supIn_at"))
    check(lit_w == gnames, "the guardInW_at literal is not exactly GuardInW's fields")
    check(lit_20 == gnames + g20names,
          "the guardIn20W_at literal is not exactly the 44 fields in order")
    check(lit_s == snames, "the supIn_at literal is not exactly SupIn's fields")
    check(len(set(lit_20)) == len(lit_20), "a GuardIn20W field is assigned twice")

    # -- the witnesses of exists_guardIn20W --
    body = norm(proof_body(r32, "exists_guardIn20W"))
    check(body.startswith("⟨guardState n L u B2 (rbW n L u) (gbW n L u) cbW "
                          "(gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr, "
                          "rbW n L u, gbW n L u, cbW, gBaseW n L u, qBaseW n L, "
                          "bndBaseW n L u, guardIn20W_at hF hL2, supIn_at hF hL2 hB2⟩"),
          "the exists_guardIn20W witnesses changed")

    # -- the data-region bases --
    for name, base, tail in (("reads_at", "rbW n L u", " rr"),
                             ("genome_at", "gbW n L u", " g"),
                             ("gmem_at", "gBaseW n L u", " g"),
                             ("qtab_at", "qBaseW n L", " n L u rr")):
        got = base_before(signature(r32, name), tail)
        check(got == base, f"the base of {name} is {got}, not {base}")
    sig = signature(r32, "cnt_at")
    m = re.search(r"CntMem \(.*\) (\S+) \(fun a => readCount g a\)$", sig)
    check(m is not None and m.group(1) == "cbW", "the base of cnt_at is not cbW")
    sig = signature(r32, "acc_at")
    m = re.search(r"AccMem \(.*\) (\([^()]*\)) (\([^()]*\)) \(letterSum rr\) \(letterSqSum rr\)$", sig)
    check(m is not None and norm(m.group(1)) == "(n * L + 4)" and
          norm(m.group(2)) == "(n * L + 8)", "the AccMem bases changed")

    # -- registration --
    reg31 = [norm(ln) for ln in main.splitlines()
             if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM31\.", ln)]
    reg32 = [norm(ln) for ln in main.splitlines()
             if re.match(r"^#print( axioms)? AssemblyP1\.Noisy5BLGuardRAM32\.", ln)]
    check(reg31 == RAM31_BLOCK, "the RAM31 registration block changed")
    check(reg32 == RAM32_BLOCK, "the RAM32 registration list changed")
    check("import AssemblyP1.Noisy5BLGuardRAM32" in main,
          "RAM32 is not imported by the library root")

    # -- no forbidden constructs --
    for tok in FORBIDDEN:
        pat = re.compile(r"\b" + tok + r"\b")
        check(not pat.search(r32), f"forbidden {tok} in RAM32")

    # -- the gap map entry and the note --
    blocks = re.findall(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
    check(len(blocks) == 1, "the E43 entry is not unique")
    block = blocks[0]
    for key in ("AUDIT", "AUDIT-STATUS", "NOTE", "STATUS"):
        found = re.findall(r"^" + key + r":", block, re.M)
        check(len(found) == 1, f"the E43 entry does not have exactly one {key} line")
    mnote = re.search(r"^NOTE: (.*)$", block, re.M)
    check("lean-506-guard-q38-506.md" in mnote.group(1) and "§4" in mnote.group(1),
          "the E43 NOTE does not cite this packet's note §4")
    mstat = re.search(r"^STATUS: <<(.*)>>$", block, re.M)
    note_status = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    check(note_status is not None, "the note has no STATUS line")
    GAP_STATUS = norm(mstat.group(1)) if mstat else None
    check(GAP_STATUS is not None and GAP_STATUS == norm(note_status.group(1)),
          "the E43 STATUS is not the note's STATUS")
    check(re.search(r"^## Ledger$", note, re.M) is not None, "the note has no Ledger")


def run_mutations(ram15: str, ram30: str, ram31: str, ram32: str, main: str,
                  gap: str, note: str) -> None:
    global MUTATIONS

    def expect_fail(new15, new30, new31, new32, newmain, newgap, newnote, label):
        global MUTATIONS
        try:
            verify(new15, new30, new31, new32, newmain, newgap, newnote)
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation was not rejected: " + label)

    def sub(old, new, where):
        src = {"15": ram15, "30": ram30, "31": ram31, "32": ram32,
               "main": main, "gap": gap}[where]
        # whitespace-tolerant literal match: the mutation is a source edit,
        # not a substring search on the statement
        pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
        if not pat.search(src):
            raise Fail("mutation source not found: " + old)
        return pat.sub(lambda _m: new, src, count=1)

    def only(where, changed):
        return {"15": ram15, "30": ram30, "31": ram31, "32": ram32,
                "main": main, "gap": gap}[where] if where != changed else None

    # statement-level: B2 fit weakened
    expect_fail(ram15, ram30, ram31,
                sub("(hB2 : B2 < 2 ^ width n L) : SupIn", "(hB2 : B2 ≤ 2 ^ width n L) : SupIn", "32"),
                main, gap, note, "B2 fit weakened")
    # statement-level: L >= 1 instead of 2
    expect_fail(ram15, ram30, ram31,
                sub("(hL2 : 2 ≤ L) (B2 : ℕ)", "(hL2 : 1 ≤ L) (B2 : ℕ)", "32"),
                main, gap, note, "hL2 weakened")
    # statement-level: conclusion GuardIn20W -> GuardInW
    expect_fail(ram15, ram30, ram31,
                sub("GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr ∧ SupIn",
                    "GuardInW st L n u B2 rb gb cb gBase qbase g rr ∧ SupIn", "32"),
                main, gap, note, "conclusion weakened")
    # statement-level: high cell 16 -> 15
    expect_fail(ram15, ram30, ram31,
                sub("(SBw n L + 16) = L", "(SBw n L + 15) = L", "32"),
                main, gap, note, "high cell 16 -> 15")
    # statement-level: high cell value
    expect_fail(ram15, ram30, ram31,
                sub("(SBw n L + 16) = L", "(SBw n L + 16) = 1", "32"),
                main, gap, note, "high cell value changed")
    # statement-level: reads base
    expect_fail(ram15, ram30, ram31,
                sub("(bndBaseW n L u) g rr) (rbW n L u) rr", "(bndBaseW n L u) g rr) (gbW n L u) rr", "32"),
                main, gap, note, "reads base changed")
    # statement-level: qtab base
    expect_fail(ram15, ram30, ram31,
                sub("(qBaseW n L) n L u rr", "(gBaseW n L u) n L u rr", "32"),
                main, gap, note, "qtab base changed")
    # record: a field dropped
    expect_fail(ram15, ram30, ram31,
                sub("      hZero := memVal_h14 hLa hWd\n", "", "32"),
                main, gap, note, "GuardIn20W field dropped")
    # record: a field duplicated
    expect_fail(ram15, ram30, ram31,
                sub("      hZero := memVal_h14 hLa hWd\n",
                    "      hZero := memVal_h14 hLa hWd\n      hZero := memVal_h14 hLa hWd\n", "32"),
                main, gap, note, "GuardIn20W field duplicated")
    # statement-level: the small-B2 instance's L bound
    expect_fail(ram15, ram30, ram31,
                sub("(h17 : L ≤ 17) (g : DNARead L)", "(h17 : L ≤ 18) (g : DNARead L)", "32"),
                main, gap, note, "small-B2 L bound weakened")
    # witness: state witness changed
    expect_fail(ram15, ram30, ram31,
                sub("⟨guardState n L u B2 (rbW n L u)", "⟨guardState n L u B2 (gbW n L u)", "32"),
                main, gap, note, "state witness changed")
    # witness: proof witness changed
    expect_fail(ram15, ram30, ram31,
                sub("guardIn20W_at hF hL2, supIn_at hF hL2 hB2⟩",
                    "supIn_at hF hL2 hB2, guardIn20W_at hF hL2⟩", "32"),
                main, gap, note, "witness order changed")
    # registration mutations
    expect_fail(ram15, ram30, ram31, ram32,
                main.replace("#print axioms AssemblyP1.Noisy5BLGuardRAM32.supIn_at\n", "", 1),
                gap, note, "registration removed")
    expect_fail(ram15, ram30, ram31, ram32,
                main.replace("#print axioms AssemblyP1.Noisy5BLGuardRAM32.supIn_at",
                             "#print axioms AssemblyP1.Noisy5BLGuardRAM32.supIn_at\n#print axioms AssemblyP1.Noisy5BLGuardRAM32.supIn_at", 1),
                gap, note, "registration duplicated")
    expect_fail(ram15, ram30, ram31, ram32,
                main.replace("#print axioms AssemblyP1.Noisy5BLGuardRAM32.qtab_at",
                             "#print axioms AssemblyP1.Noisy5BLGuardRAM32.qtab_atX", 1),
                gap, note, "registration renamed")
    # gap-map mutations
    e43 = re.search(r"^ENTRY E43\n.*?(?=\nENTRY |\Z)", gap, re.M | re.S).group(0)
    mdup = re.search(r"^STATUS: .*$", e43, re.M).group(0)
    mstat = re.search(r"^STATUS: <<(.*)>>$", e43, re.M)
    expect_fail(ram15, ram30, ram31, ram32, main,
                gap.replace(mstat.group(1), "E43 stays OPEN.", 1), note,
                "E43 STATUS text changed")
    expect_fail(ram15, ram30, ram31, ram32, main,
                gap.replace(e43, e43.replace(mdup, mdup + "\n" + mdup), 1), note,
                "duplicate STATUS")
    expect_fail(ram15, ram30, ram31, ram32, main,
                gap.replace("[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) §4. E43",
                            "[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md) §4. E43", 1),
                note, "NOTE cites the wrong note")
    # note mutation: STATUS edited in the note only
    mstat2 = re.search(r"^STATUS: <<(.*)>>$", note, re.M)
    expect_fail(ram15, ram30, ram31, ram32, main, gap,
                note.replace(mstat2.group(1), "E43 stays OPEN.", 1),
                "note STATUS changed")


def main_run() -> int:
    try:
        ram15 = RAM15.read_text()
        ram30 = RAM30.read_text()
        ram31 = RAM31.read_text()
        ram32 = RAM32.read_text()
        main = MAIN.read_text()
        gap = MAP.read_text()
        note = NOTE.read_text()
        verify(ram15, ram30, ram31, ram32, main, gap, note)
        run_mutations(ram15, ram30, ram31, ram32, main, gap, note)
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK: {CHECKS} checks, {MUTATIONS} mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
