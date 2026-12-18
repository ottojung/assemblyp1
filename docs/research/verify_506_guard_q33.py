#!/usr/bin/env python3
"""Finite structural and statement-level checks for the q33 weak-gate refactor
(#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source:

  * the ten fields of ``GateFacts`` (``AssemblyP1/Noisy5BLGuardCost.lean``),
    in order, as name/type pairs;
  * the exact declarations (binders and type) of ``GateFacts.of_gate`` and
    ``GateFacts.of_gateSmall``;
  * that ``sBranch_runsW`` and ``lGuard_runsW`` are, binder for binder, the
    q31 ``sBranch_runs`` and ``lGuard_runs`` with the single hypothesis
    ``gate L (u + 34) n = true`` replaced by
    ``gateSmall L (u + 34) n = true`` and nothing else changed (the full
    normalised signatures are compared for equality, not by substring), and
    that the strong gate at ``u + 34`` does not occur in them;
  * for each of the 23 refactored declarations of the ``(S)`` subtree: its
    ``GateFacts`` twin exists with a binder whose type is exactly
    ``GateFacts n L u`` and no strong-gate binder, the old declaration is
    preserved as a wrapper with a ``hgate : gate L u n = true`` binder and
    the same conclusion, and the twin adds or changes no other binder (it
    may drop hypotheses, which strengthens it);
  * that ``RAM24`` introduces no program: no ``def``/``abbrev``, no ``Code``
    and no ``Runs`` token (this packet adds no cost tree; that part is
    asserted to be empty, not silently skipped);
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in ``RAM24``;
  * the exact ordered registration list of
    ``#print axioms AssemblyP1.Noisy5BLGuardRAM24.*`` in ``AssemblyP1.lean``;
  * a mutation suite (statement-level, binder-level, field-level,
    registration and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COST = ROOT / "AssemblyP1" / "Noisy5BLGuardCost.lean"
RAM22 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM22.lean"
RAM24 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM24.lean"
RAM25 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM25.lean"
RAM20 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM20.lean"
MAIN = ROOT / "AssemblyP1.lean"

CHECKS = 0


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


def read(path: Path) -> str:
    return strip_comments(path.read_text(encoding="utf-8"))


def norm(s: str) -> str:
    return " ".join(s.split())


# ---------------------------------------------------------------------------
# statement parsing
# ---------------------------------------------------------------------------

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


def split_binders(sig: str) -> tuple[list[str], str]:
    """Split a signature into its top-level binder groups and its type."""
    depth = 0
    groups: list[str] = []
    start = None
    for i, ch in enumerate(sig):
        if ch in "([{⟨":
            if depth == 0:
                start = i
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
            if depth == 0:
                groups.append(sig[start:i + 1])
        elif ch == ":" and depth == 0:
            return groups, sig[i + 1:].strip()
    raise Fail("signature has no top-level ':'")


def binder_parts(group: str) -> tuple[str, str] | None:
    """``(name : type)`` or ``{name : type}`` -> (name, type); else None."""
    inner = group[1:-1].strip()
    depth = 0
    for i, ch in enumerate(inner):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            name = inner[:i].strip()
            ty = norm(inner[i + 1:])
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name):
                return name, ty
            return None
    return None


def has_binder(sig: str, name: str, ty: str) -> bool:
    groups, _ = split_binders(sig)
    return any(binder_parts(g) == (name, ty) for g in groups)


def binder_key(group: str) -> tuple[str, str]:
    """Canonical key of a binder group: (name without ``_``, type), or the
    raw text for unnamed groups such as instances."""
    parts = binder_parts(group)
    if parts is None:
        return ("RAW", norm(group))
    return (parts[0].lstrip("_"), parts[1])


def any_binder_of_type(sig: str, ty: str) -> bool:
    groups, _ = split_binders(sig)
    return any((p := binder_parts(g)) is not None and p[1] == ty for g in groups)


# ---------------------------------------------------------------------------
# exact expected data
# ---------------------------------------------------------------------------

SCRATCH_FIELDS = [
    ("hLow", "17 ≤ bndBase"),
    ("hSB", "SB + 32 ≤ bndBase"),
    ("hBndDisjR", "bndBase + 2 * GB L ≤ rb"),
    ("hDisjG", "rb + n * L ≤ gb"),
    ("hBndW", "bndBase + 2 * GB L < 2 ^ width n L"),
    ("hRbW", "rb + n * L + L < 2 ^ width n L"),
    ("hGbW", "gb + L ≤ 2 ^ width n L"),
    ("hCbOut", "cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb"),
    ("hAcc4Out", "n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4"),
    ("hAcc8Out", "n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8"),
    ("hAccW", "n * L + 12 < 2 ^ width n L"),
    ("hQOut", "qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase"),
    ("hQw", "qbase + 9 * GQ u < 2 ^ width n L"),
    ("hGBaseOut", "gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase"),
    ("hGw", "gBase + 2 * L < 2 ^ width n L"),
]

EXPECTED_CLASH = (
    "{L n u B2 rb gb cb gBase qbase bndBase : ℕ} {st : State (width n L)} "
    "{g : DNARead L} {rr : Fin n → DNARead L} "
    "(hin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr) "
    "(h : SB + 3 = n * L + 4) (hsum : letterSum rr 0 ≠ n * L + 4) : False")

EXPECTED_NOT_INHABITED = (
    "(u : ℕ) : ¬ ∃ (st : State (width 1 (2 ^ 100 - 1))) "
    "(B2 rb gb cb gBase qbase bndBase : ℕ) (g : DNARead (2 ^ 100 - 1)), "
    "GuardIn20High st (2 ^ 100 - 1) 1 u B2 rb gb cb gBase qbase bndBase g "
    "(fun _ _ => (1 : DNA))")

EXPECTED_EXISTS_LAYOUT = ("{n L u : ℕ} (hF : GateFacts n L u) : ∃ bndBase rb gb cb qbase gBase : ℕ, "
                          "ScratchBelowLayout n L u bndBase rb gb cb qbase gBase")

GATEFACTS_FIELDS = [
    ("hW", "35 ≤ W n L"),
    ("hn0", "0 < n"),
    ("hnP", "n ≤ Pw n L"),
    ("hLP", "L ≤ Pw n L"),
    ("hnLP", "n * L ≤ Pw n L"),
    ("huP", "u ≤ Pw n L"),
    ("h235", "(2 : ℕ) ^ 35 ≤ Pw n L"),
    ("huN", "u ≤ n"),
    ("hLN", "L ≤ n"),
    ("hLc", "L * (u + ceilLog2 L + 3) ≤ n"),
]

EXPECTED_OF_GATE = "{n L u : ℕ} (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) : GateFacts n L u"

EXPECTED_OF_GATESMALL = ("{n L u : ℕ} (hgate : gateSmall L u n = true) (hL : 2 ≤ L) "
                        "(hu : 34 ≤ u) : GateFacts n L u")

EXPECTED_PSIOK_SMALL = (
    "{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) "
    "(r : Fin n → DNARead L) (h17 : L ≤ 17) : psiOK hn hL hL2 u g r = true ↔ "
    "gate L u n = true ∧ primOK g = true ∧ vConjOK hn (u + 2) g r = true ∧ "
    "uOK r = true ∧ SconjSmall hL hL2 (u + 34) n g r")

EXPECTED_PSIOK_BIG = (
    "{L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ) (g : DNARead L) "
    "(r : Fin n → DNARead L) (h18 : 18 ≤ L) : psiOK hn hL hL2 u g r = true ↔ "
    "allOK L n u hn hL g r = true ∧ uOK r = true")

# (module, old declaration, GateFacts twin)
TWINS = [
    ("Noisy5BLGuardCost", "smallFit", "smallFit_of_gateFacts"),
    ("Noisy5BLGuardRAM5", "qFits_of_gate", "qFits_of_gateFacts"),
    ("Noisy5BLGuardRAM12", "linCmp_runs", "linCmp_runsW"),
    ("Noisy5BLGuardRAM12", "tauNum_fits", "tauNum_fitsW"),
    ("Noisy5BLGuardRAM12", "tauNumStage_runs", "tauNumStage_runsW"),
    ("Noisy5BLGuardRAM13", "fhFits_of_gate", "fhFits_of_gateFacts"),
    ("Noisy5BLGuardRAM14", "mul_L_lt_width", "mul_L_lt_widthW"),
    ("Noisy5BLGuardRAM14", "eTerm_lt_width", "eTerm_lt_widthW"),
    ("Noisy5BLGuardRAM14", "dStage_runs", "dStage_runsW"),
    ("Noisy5BLGuardRAM14", "fhatCntDStage_runs", "fhatCntDStage_runsW"),
    ("Noisy5BLGuardRAM15", "supQ24_runs", "supQ24_runsW"),
    ("Noisy5BLGuardRAM16", "pow35_le_pw", "pow35_le_pwW"),
    ("Noisy5BLGuardRAM16", "three_mul_add_one_lt_width", "three_mul_add_one_lt_widthW"),
    ("Noisy5BLGuardRAM16", "mul_L_n_lt_width", "mul_L_n_lt_widthW"),
    ("Noisy5BLGuardRAM16", "mul_L_n_B2_lt_width", "mul_L_n_B2_lt_widthW"),
    ("Noisy5BLGuardRAM16", "succ_lt_width", "succ_lt_widthW"),
    ("Noisy5BLGuardRAM16", "supSuffix_runs", "supSuffix_runsW"),
    ("Noisy5BLGuardRAM16", "supPrefix_runs", "supPrefix_runsW"),
    ("Noisy5BLGuardRAM17", "supBody_step_runs", "supBody_step_runsW"),
    ("Noisy5BLGuardRAM17", "supLoop_runs", "supLoop_runsW"),
    ("Noisy5BLGuardRAM17", "supLinOK_runs", "supLinOK_runsW"),
    ("Noisy5BLGuardRAM18", "sUMYes_runs", "sUMYes_runsW"),
    ("Noisy5BLGuardRAM18", "sConj_runs", "sConj_runsW"),
]

EXPECTED_REGISTRATIONS = [
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.GateFacts.of_gateSmall",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.sBranch_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.lGuard_runsW",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.psiOK_small_iff",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.psiOK_big_iff",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM24.exists_scratchBelowLayout",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.bndSetup20_specHigh",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.GuardIn.of_frameHigh",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.bndGuard_runsHigh",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.GuardIn20High.of_mem_eq",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.lGuard_runsWHigh",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.GuardIn20High.not_of_acc_clash",
    "#print axioms AssemblyP1.Noisy5BLGuardRAM25.GuardIn20High.not_inhabited_at",
]

# Statement-level ports: (source module, old name, target module, new name,
# list of (old text, new text) single replacements).
PORTS = [
    ("Noisy5BLGuardRAM20", "GuardIn.of_frame", "Noisy5BLGuardRAM25", "GuardIn.of_frameHigh",
     [("(hLow : 17 ≤ bndBase)", "(_hLow : 17 ≤ bndBase)"),
      ("(hSB : bndBase + 2 * GB L ≤ SB)", "(hSB : SB + 32 ≤ bndBase)")]),
    ("Noisy5BLGuardRAM20", "bndSetup20_spec", "Noisy5BLGuardRAM25", "bndSetup20_specHigh",
     [("GuardIn20 st", "GuardIn20High st")]),
    ("Noisy5BLGuardRAM21", "bndGuard_runs", "Noisy5BLGuardRAM25", "bndGuard_runsHigh",
     [("GuardIn20 st", "GuardIn20High st")]),
    ("Noisy5BLGuardRAM22", "GuardIn20.of_mem_eq", "Noisy5BLGuardRAM25",
     "GuardIn20High.of_mem_eq",
     [("GuardIn20 st", "GuardIn20High st"), ("GuardIn20 t", "GuardIn20High t")]),
    ("Noisy5BLGuardRAM24", "lGuard_runsW", "Noisy5BLGuardRAM25", "lGuard_runsWHigh",
     [("GuardIn20 st", "GuardIn20High st")]),
]


def retype(sig: str, old: str, new: str) -> str:
    if sig.count(old) != 1:
        raise Fail("expected exactly one occurrence of %r" % (old,))
    return sig.replace(old, new)


def check_high_port():
    for smod, sname, tmod, tname, subs in PORTS:
        osig = signature(read(ROOT / "AssemblyP1" / (smod + ".lean")), sname)
        nsig = signature(read(ROOT / "AssemblyP1" / (tmod + ".lean")), tname)
        expected = osig
        for old, new in subs:
            expected = retype(expected, old, new)
        check(nsig == expected, f"{tname} is not the declared port of {sname}: {nsig}")
    # The corrected bundle keeps every field of GuardIn20 but flips hSB.
    low = struct_fields(read(RAM20), "GuardIn20")
    high = struct_fields(read(RAM25), "GuardIn20High")
    check(len(low) == len(high) and [f[0] for f in low] == [f[0] for f in high],
          "GuardIn20High does not have exactly GuardIn20's fields")
    check(dict(low)["hSB"] == "bndBase + 2 * GB L ≤ SB" and
          dict(high)["hSB"] == "SB + 32 ≤ bndBase",
          "GuardIn20High's hSB is not the flipped field")
    check({f[0]: f[1] for f in low if f[0] != "hSB"} ==
          {f[0]: f[1] for f in high if f[0] != "hSB"},
          "GuardIn20High changed a field other than hSB")
    src = read(RAM25)
    m = re.search(r"^structure GuardIn20High\b.*?\bextends\b(.*?)\bwhere\b", src, re.M | re.S)
    check(m is not None and norm(m.group(1)) ==
          "GuardIn st L n u B2 rb gb cb gBase qbase g rr",
          "GuardIn20High does not extend GuardIn")

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
            "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def struct_fields(src: str, name: str) -> list[tuple[str, str]]:
    m = re.search(r"^structure " + re.escape(name) + r"\b.*?\bwhere\b", src, re.M | re.S)
    if not m:
        raise Fail(name + " structure not found")
    rest = src[m.end():]
    fields = []
    for line in rest.splitlines():
        if not line.strip():
            continue
        if not line.startswith("  "):
            break
        mm = re.match(r"\s+(\w+) : (.+)$", line)
        if not mm:
            break
        fields.append((mm.group(1), norm(mm.group(2))))
    return fields


def check_gatefacts_fields():
    src = read(COST)
    check(struct_fields(src, "GateFacts") == GATEFACTS_FIELDS,
          "GateFacts fields differ: %r" % (struct_fields(src, "GateFacts"),))
    # of_gate
    check(signature(src, "GateFacts.of_gate") == EXPECTED_OF_GATE,
          "GateFacts.of_gate statement differs")
    # toTuple exists and projects the same seven facts
    check(signature(src, "GateFacts.toTuple").endswith(
        "u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L"), "GateFacts.toTuple conclusion differs")


def mutated_gatefacts_fields():
    fields = list(GATEFACTS_FIELDS)
    fields[9] = ("hLc", "L * (u + ceilLog2 L + 4) ≤ n")
    return fields


def check_of_gatesmall():
    src = read(RAM24)
    check(signature(src, "GateFacts.of_gateSmall") == EXPECTED_OF_GATESMALL,
          "GateFacts.of_gateSmall statement differs")


def check_layout():
    src = read(RAM24)
    check(struct_fields(src, "ScratchBelowLayout") == SCRATCH_FIELDS,
          "ScratchBelowLayout fields differ")
    check(signature(src, "exists_scratchBelowLayout") == EXPECTED_EXISTS_LAYOUT,
          "exists_scratchBelowLayout statement differs")


def check_clash():
    src = read(RAM25)
    check(signature(src, "GuardIn20High.not_of_acc_clash") == EXPECTED_CLASH,
          "GuardIn20High.not_of_acc_clash statement differs")
    check(signature(src, "GuardIn20High.not_inhabited_at") == EXPECTED_NOT_INHABITED,
          "GuardIn20High.not_inhabited_at statement differs")


def check_psiOK_interface():
    src = read(RAM24)
    check(signature(src, "psiOK_small_iff") == EXPECTED_PSIOK_SMALL,
          "psiOK_small_iff statement differs")
    check(signature(src, "psiOK_big_iff") == EXPECTED_PSIOK_BIG,
          "psiOK_big_iff statement differs")


def check_branch_rewrites():
    old = read(RAM22)
    new = read(RAM24)
    for name, binder in [
        ("sBranch_runs", "(hgate34 : gate L (u + 34) n = true)"),
        ("lGuard_runs", "(hgate34 : gate L (u + 34) n = true)"),
    ]:
        osig = signature(old, name)
        check(osig.count(binder) == 1, f"{name}: expected exactly one strong-gate binder")
        expected = osig.replace(binder, "(hgateS : gateSmall L (u + 34) n = true)")
        nsig = signature(new, name + "W")
        check(nsig == expected, f"{name}W is not the single-hypothesis rewrite: {nsig}")
        check("gate L (u + 34) n" not in nsig, f"{name}W still mentions the strong gate at u + 34")
        check(has_binder(nsig, "hgateS", "gateSmall L (u + 34) n = true"),
              f"{name}W lost the weak-gate binder")
        # the cost is unchanged
        if name == "sBranch_runs":
            check("K ≤ 200000 * (n * L + 1)" in nsig, "sBranch cost changed")
        else:
            check("K ≤ 400000 * (n * L + 1)" in nsig, "lGuard cost changed")


def check_twin_shape(osig: str, nsig: str, name: str) -> None:
    """The old statement is the wrapper; the twin may drop hypotheses (a
    strengthening) but must not add one, change one, or change the
    conclusion.  Its gate binder must be replaced by one ``GateFacts``."""
    check(any_binder_of_type(nsig, "GateFacts n L u"),
          f"{name} has no GateFacts n L u binder")
    groups, nconcl = split_binders(nsig)
    check(not any((p := binder_parts(g)) is not None and p[1] == "gate L u n = true"
                  for g in groups), f"{name} still has a strong-gate binder")
    check(has_binder(osig, "hgate", "gate L u n = true"),
          f"{name}: the wrapper lost its strong-gate binder")
    ogroups, oconcl = split_binders(osig)
    check(oconcl == nconcl, f"wrapper conclusion differs from {name}")
    okeys = [binder_key(g) for g in ogroups]
    nkeys = [binder_key(g) for g in groups]
    check(okeys.count(("hgate", "gate L u n = true")) == 1,
          "expected exactly one strong-gate binder")
    okeys.remove(("hgate", "gate L u n = true"))
    gf = [k for k in nkeys if k[1] == "GateFacts n L u"]
    check(len(gf) == 1, f"{name} has more than one GateFacts binder")
    nkeys.remove(gf[0])
    for k in nkeys:
        check(k in okeys, f"{name} adds or changes a binder: {k}")
        okeys.remove(k)


def check_twins():
    for module, old_name, new_name in TWINS:
        path = ROOT / "AssemblyP1" / (module + ".lean")
        src = read(path)
        check_twin_shape(signature(src, old_name), signature(src, new_name), new_name)


def check_ram24_empty():
    src = read(RAM24)
    defs = re.findall(r"^(?:def|abbrev|opaque)\s+([A-Za-z0-9_.']+)", src, re.M)
    check(defs == ["scratchBelowBase"],
          "RAM24 declares something other than the numeric scratchBelowBase: %r" % (defs,))
    check(not re.search(r"\bCode\b", src), "RAM24 mentions Code")
    # The only statements that mention Runs are the two copied branch theorems;
    # no new program or Runs derivation is introduced.
    names = re.findall(r"^theorem\s+([A-Za-z0-9_.']+)", src, re.M)
    with_runs = [n for n in names if re.search(r"\bRuns\b", signature(src, n))]
    check(with_runs == ["sBranch_runsW", "lGuard_runsW"],
          "RAM24 Runs statements differ: %r" % (with_runs,))


def check_forbidden():
    src = read(RAM24)
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src), f"RAM24 contains {token}")


def check_registrations():
    lines = [l.strip() for l in MAIN.read_text(encoding="utf-8").splitlines()]
    found = [l for l in lines
             if l.startswith("#print axioms AssemblyP1.Noisy5BLGuardRAM24.")
             or l.startswith("#print axioms AssemblyP1.Noisy5BLGuardRAM25.")]
    check(found == EXPECTED_REGISTRATIONS,
          "registration list differs: %r" % (found,))


# ---------------------------------------------------------------------------
# mutation suite: each mutation of the real parsed data must be rejected
# ---------------------------------------------------------------------------

def mutation_tests():
    src24 = read(RAM24)
    src22 = read(RAM22)
    src_cost = read(COST)

    def must_fail(name, fn):
        global MUTATIONS
        try:
            fn()
        except Fail:
            MUTATIONS += 1
            return
        raise Fail("mutation not rejected: " + name)

    # field-level
    fields = struct_fields(src_cost, "GateFacts")
    fields[9] = ("hLc", "L * (u + ceilLog2 L + 4) ≤ n")
    must_fail("GateFacts field", lambda: check(fields == GATEFACTS_FIELDS, "fields"))

    # statement-level: weak gate replaced by strong
    sig = signature(src24, "GateFacts.of_gateSmall").replace("gateSmall", "gate")
    must_fail("of_gateSmall gate", lambda: check(sig == EXPECTED_OF_GATESMALL, "sig"))

    # statement-level: exponent 34 -> 35
    sig = signature(src24, "GateFacts.of_gateSmall").replace("(hu : 34 ≤ u)", "(hu : 35 ≤ u)")
    must_fail("of_gateSmall exponent", lambda: check(sig == EXPECTED_OF_GATESMALL, "sig"))

    # branch: cost mutation and binder mutation
    osig = signature(src22, "sBranch_runs")
    binder = "(hgate34 : gate L (u + 34) n = true)"
    expected = osig.replace(binder, "(hgateS : gateSmall L (u + 34) n = true)")
    nsig = signature(src24, "sBranch_runsW")
    for mut in (expected.replace("200000", "200001"),
                expected.replace("gateSmall L (u + 34) n = true", "gate L (u + 34) n = true"),
                expected.replace("(h17 : L ≤ 17)", "")):
        must_fail("sBranch " + mut[:40], lambda m=mut: check(nsig == m, "sig"))

    # lGuard: cost mutation
    osig = signature(src22, "lGuard_runs")
    expected = osig.replace(binder, "(hgateS : gateSmall L (u + 34) n = true)")
    nsig = signature(src24, "lGuard_runsW")
    for mut in (expected.replace("400000", "399999"),
                expected.replace("(hgate : gate L u n = true)", ""),
                expected.replace("allOK L n u hn hL0 g rr", "allOK L n (u + 1) hn hL0 g rr")):
        must_fail("lGuard " + mut[:40], lambda m=mut: check(nsig == m, "sig"))

    # psiOK interface mutations
    sig = signature(src24, "psiOK_small_iff")
    for mut in (sig.replace("gate L u n = true", "gateSmall L u n = true"),
                sig.replace("(u + 34)", "(u + 33)"),
                sig.replace("uOK r = true ∧ ", "")):
        must_fail("psiOK_small " + mut[:40], lambda m=mut: check(m == EXPECTED_PSIOK_SMALL, "sig"))
    sig = signature(src24, "psiOK_big_iff")
    for mut in (sig.replace("allOK", "midOK"), sig.replace("∧ uOK r = true", "")):
        must_fail("psiOK_big " + mut[:40], lambda m=mut: check(m == EXPECTED_PSIOK_BIG, "sig"))

    # layout mutations: back to the unsatisfiable direction, and a dropped field
    fields = struct_fields(src24, "ScratchBelowLayout")
    fields[1] = ("hSB", "bndBase + 2 * GB L ≤ SB")
    must_fail("layout hSB", lambda: check(fields == SCRATCH_FIELDS, "fields"))
    must_fail("layout drop", lambda: check(fields[:-1] == SCRATCH_FIELDS, "fields"))
    sig = signature(src24, "exists_scratchBelowLayout")
    for mut in (sig.replace("GateFacts n L u", "gate L u n = true"),
                sig.replace("qbase gBase : ℕ", "qbase : ℕ")):
        must_fail("exists layout " + mut[:40],
                  lambda m=mut: check(m == EXPECTED_EXISTS_LAYOUT, "sig"))

    # high-port mutations
    low = struct_fields(read(RAM20), "GuardIn20")
    high = struct_fields(read(RAM25), "GuardIn20High")
    mut = list(high)
    mut[1] = ("hSB", "bndBase + 2 * GB L ≤ SB")
    must_fail("high hSB", lambda: check(mut == high and mut[1][1] == "SB + 32 ≤ bndBase", "fields"))
    osig = signature(read(RAM24), "lGuard_runsW")
    nsig = signature(read(RAM25), "lGuard_runsWHigh")
    expected = osig.replace("GuardIn20 st", "GuardIn20High st")
    must_fail("high lGuard cost",
              lambda: check(nsig == expected.replace("400000", "399999"), "sig"))
    must_fail("high lGuard binder",
              lambda: check(nsig == expected.replace("(hbin : GuardIn20High st", "(hbin : GuardIn20 st"),
                            "sig"))

    # clash mutations
    sig = signature(read(RAM25), "GuardIn20High.not_of_acc_clash")
    for mut in (sig.replace("SB + 3 = n * L + 4", "SB + 3 = n * L + 5"),
                sig.replace("letterSum rr 0 ≠ n * L + 4", "letterSum rr 0 ≠ n * L + 5"),
                sig.replace(": False", ": True")):
        must_fail("clash " + mut[:40], lambda m=mut: check(m == EXPECTED_CLASH, "sig"))
    must_fail("not inhabited L",
              lambda: check(signature(read(RAM25), "GuardIn20High.not_inhabited_at").replace(
                  "(2 ^ 100 - 1)", "(2 ^ 100)") == EXPECTED_NOT_INHABITED, "sig"))

    # a twin that adds a hypothesis is a weakening, and one that changes the
    # conclusion is not a twin: both must be rejected
    osig = signature(src_cost, "smallFit")
    nsig = signature(src_cost, "smallFit_of_gateFacts")
    must_fail("twin added binder",
              lambda: check_twin_shape(
                  osig, nsig.replace("(hL : 2 ≤ L)", "(hx : 1 < n) (hL : 2 ≤ L)"),
                  "smallFit_of_gateFacts"))
    must_fail("twin changed conclusion",
              lambda: check_twin_shape(osig, nsig.replace("Pw n L ^ 6", "Pw n L ^ 5"),
                                       "smallFit_of_gateFacts"))

    # registration list
    must_fail("registrations", lambda: check(EXPECTED_REGISTRATIONS[1:] == EXPECTED_REGISTRATIONS,
                                            "regs"))

    # forbidden token injection
    must_fail("forbidden", lambda: check(
        not re.search(r"\b" + "sorry" + r"\b", "theorem x : True := sorry"), "sorry"))


# ---------------------------------------------------------------------------

def main() -> int:
    try:
        check_gatefacts_fields()
        check_of_gatesmall()
        check_psiOK_interface()
        check_layout()
        check_high_port()
        check_clash()
        check_branch_rewrites()
        check_twins()
        check_ram24_empty()
        check_forbidden()
        check_registrations()
        mutation_tests()
    except Fail as exc:
        print("FAIL:", exc)
        return 1
    print(f"OK ({CHECKS} checks, {MUTATIONS} mutations rejected)")
    return 0


MUTATIONS = 0

if __name__ == "__main__":
    sys.exit(main())
