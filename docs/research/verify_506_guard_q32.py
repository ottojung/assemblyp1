#!/usr/bin/env python3
"""Finite structural and statement-level checks for the q32 width facts
(#506 milestone 3, exactly epsilon = 1/20, E43).

Standard library only, exact integer arithmetic, no randomness.

The script does not restate the Lean declarations by substring search.  It
*parses* them out of the source:

  * the exact declarations (binders and type) of the five theorems of
    ``AssemblyP1/Noisy5BLGuardRAM23.lean``, compared verbatim after
    whitespace normalisation -- not by substring;
  * that the conclusion of ``gateSmall_facts`` is character-for-character
    the conclusion of ``gate_facts`` (parsed from
    ``AssemblyP1/Noisy5BLGuardCost.lean``), while its gate hypothesis is
    ``gateSmall`` and not ``gate``;
  * that the module introduces no program: no ``def``/``abbrev``, no
    ``Code`` and no ``Runs`` token (this packet adds no cost tree; that
    part is asserted to be empty, not silently skipped);
  * no ``sorry``/``admit``/``axiom``/``native_decide``/``unsafe``/
    ``partial``/``extern``/``implemented_by``/``opaque`` in the module;
  * the exact ordered registration list in ``AssemblyP1.lean``, and that
    every theorem of the module is registered;
  * a mutation suite (statement-level, registration and forbidden-token
    mutations) is rejected.

It checks no proof term; those are checked by ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MODULE23 = ROOT / "AssemblyP1" / "Noisy5BLGuardRAM23.lean"
COST = ROOT / "AssemblyP1" / "Noisy5BLGuardCost.lean"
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
# statements
# ---------------------------------------------------------------------------

def theorem_signature(src: str, name: str) -> str:
    m = re.search(r"^theorem\s+" + re.escape(name) + r"\b", src, re.M)
    if not m:
        raise Fail(f"theorem {name} not found")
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


def conclusion(sig: str) -> str:
    """The part of a signature after the last top-level ':'."""
    depth = 0
    cut = None
    for i, ch in enumerate(sig):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == ":" and depth == 0:
            cut = i
    if cut is None:
        raise Fail(f"no top-level colon in {sig!r}")
    return norm(sig[cut + 1:])


EXPECTED = {
    "gateSmall_of_gate":
        '{L u n : ℕ} (h : gate L u n = true) : gateSmall L u n = true',
    "gateSmall_facts":
        '{n L u : ℕ} (hgate : gateSmall L u n = true) (hL : 2 ≤ L) (hu : 34 ≤ u) : '
        '35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧ '
        'u ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L',
    "gateSmall_facts_at_u34":
        '{n L u : ℕ} (hgate : gateSmall L (u + 34) n = true) (hL : 2 ≤ L) '
        '(hu : 6 ≤ u) : '
        '35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧ '
        'u + 34 ≤ Pw n L ∧ (2 : ℕ) ^ 35 ≤ Pw n L',
    "vumFits_of_gateSmall":
        '{n L u : ℕ} (hgate : gateSmall L u n = true) (hL : 2 ≤ L) (hu : 34 ≤ u) '
        '(r : Fin n → DNARead L) (g : DNARead L) : VumFits n L u r g',
    "vumFits_at_u34_of_gateSmall":
        '{n L u : ℕ} (hgate : gateSmall L (u + 34) n = true) (hL : 2 ≤ L) '
        '(hu : 6 ≤ u) (r : Fin n → DNARead L) (g : DNARead L) : '
        'VumFits n L (u + 34) r g',
}

REGISTERED = [
    "gateSmall_of_gate",
    "gateSmall_facts",
    "gateSmall_facts_at_u34",
    "vumFits_of_gateSmall",
    "vumFits_at_u34_of_gateSmall",
]

FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "partial",
             "extern", "implemented_by", "opaque")


# ---------------------------------------------------------------------------
# checks
# ---------------------------------------------------------------------------

def verify_text(src23: str, src_cost: str, src_main: str) -> None:
    for token in FORBIDDEN:
        check(not re.search(r"\b" + token + r"\b", src23),
              f"forbidden token {token!r} in module 23")

    check('import AssemblyP1.Noisy5BLGuardRAM22' in src23.splitlines(),
          "module 23 must import exactly Noisy5BLGuardRAM22")
    check(re.search(r"^namespace AssemblyP1\.Noisy5BLGuardRAM23$", src23, re.M) is not None,
          "module 23 namespace changed")
    check(re.search(r"^end AssemblyP1\.Noisy5BLGuardRAM23$", src23, re.M) is not None,
          "module 23 end changed")

    # This packet adds no program and no cost.
    check(re.search(r"^(def|abbrev)\s", src23, re.M) is None,
          "module 23 unexpectedly introduces a definition")
    check(not re.search(r"\bCode\b", src23),
          "module 23 unexpectedly mentions Code")
    check(not re.search(r"\bRuns\b", src23),
          "module 23 unexpectedly mentions Runs")

    for name, sig in EXPECTED.items():
        got = theorem_signature(src23, name)
        check(got == sig, f"statement of {name} changed:\n  got {got}")

    # The whole point: the weak gate replaces the strong one, and the
    # conclusion is unchanged.
    gf = theorem_signature(src_cost, "gate_facts")
    gsf = theorem_signature(src23, "gateSmall_facts")
    check(conclusion(gf) == conclusion(gsf),
          "gateSmall_facts conclusion differs from gate_facts")
    check("(hgate : gateSmall L u n = true)" in gsf,
          "gateSmall_facts no longer takes gateSmall")
    check("gate L u n = true" not in gsf,
          "gateSmall_facts still takes the strong gate")

    theorems = re.findall(r"^theorem\s+(\w+)", src23, re.M)
    check(theorems == REGISTERED,
          f"module theorems {theorems} != registered {REGISTERED}")

    found = re.findall(
        r"^#print axioms AssemblyP1\.Noisy5BLGuardRAM23\.(\w+(?:\.\w+)?)$",
        src_main, re.M)
    check(found == REGISTERED, f"registration list changed: {found}")


def verify() -> None:
    verify_text(read(MODULE23), read(COST), read(MAIN))


def apply_mutation(base: str, old: str, new: str):
    """Apply a mutation, tolerating whitespace reflow of the source."""
    if old in base:
        return base.replace(old, new, 1)
    pattern = re.compile(r"\s+".join(re.escape(part) for part in old.split()))
    m = pattern.search(base)
    if not m:
        return None
    return base[:m.start()] + new + base[m.end():]


def mutations() -> int:
    src23 = read(MODULE23)
    src_cost = read(COST)
    src_main = read(MAIN)
    cases = []

    def case(name, old, new, main=False):
        cases.append((name, old, new, main))

    case("statement weak gate hypothesis",
         "(hgate : gateSmall L u n = true)", "(hgate : gate L u n = true)")
    case("statement exponent bound", "(hu : 34 ≤ u)", "(hu : 33 ≤ u)")
    case("statement word bound", "35 ≤ W n L", "34 ≤ W n L")
    case("statement u fits", "u ≤ Pw n L", "u + 1 ≤ Pw n L")
    case("statement bumped exponent", "u + 34 ≤ Pw n L", "u + 35 ≤ Pw n L")
    case("statement at-u34 gate", "(hgate : gateSmall L (u + 34) n = true)",
         "(hgate : gateSmall L (u + 35) n = true)")
    case("statement at-u34 condition", "(hu : 6 ≤ u)", "(hu : 5 ≤ u)")
    case("statement vumFits conclusion", "VumFits n L u r g",
         "VumFits n L (u + 1) r g")
    case("statement vumFits at u34", "VumFits n L (u + 34) r g",
         "VumFits n L (u + 35) r g")
    case("statement gate direction", ": gateSmall L u n = true",
         ": gate L u n = true")
    case("statement binder", "{n L u : ℕ} (hgate : gateSmall L u n = true)",
         "{n L u v : ℕ} (hgate : gateSmall L u n = true)")
    case("registration order",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_of_gate\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_facts",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_facts\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_of_gate",
         main=True)
    case("registration dropped",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.vumFits_at_u34_of_gateSmall\n",
         "", main=True)
    case("registration extra",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_of_gate",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_of_gate\n"
         "#print axioms AssemblyP1.Noisy5BLGuardRAM23.gateSmall_facts",
         main=True)
    case("forbidden token", "theorem gateSmall_facts", "axiom gateSmall_facts")

    rejected = 0
    for name, old, new, main in cases:
        base = src_main if main else src23
        mutated = apply_mutation(base, old, new)
        check(mutated is not None, f"mutation {name!r} does not apply")
        try:
            if main:
                verify_text(src23, src_cost, mutated)
            else:
                verify_text(mutated, src_cost, src_main)
        except Fail:
            rejected += 1
        else:
            raise Fail(f"mutation {name!r} was not rejected")
    check(rejected == len(cases), "not all mutations were rejected")
    return rejected


def main() -> int:
    try:
        verify()
        n = mutations()
    except Fail as exc:
        print(f"FAIL: {exc}")
        return 1
    print(f"OK ({CHECKS} checks, {n} mutations rejected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
