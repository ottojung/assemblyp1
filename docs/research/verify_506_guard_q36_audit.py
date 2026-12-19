#!/usr/bin/env python3
"""External mutation probe of verify_506_guard_q36.py (#506, E43 review).

Imports the q36 verifier and feeds it 16 single-edit mutations of the real
sources, beyond the 15 in its own suite: five program mutations, seven
statement mutations, two registration mutations, an import redirect and an
appended `axiom`.  Every mutation must be rejected.

Standard library only, exact string edits, no randomness.
"""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_506_guard_q36 as V  # noqa: E402

RAM = V.strip_comments(V.RAM29.read_text(encoding="utf-8"))
MAIN = V.strip_comments(V.MAIN.read_text(encoding="utf-8"))

MUTATIONS = [
    # program mutations
    ("smallCode drops the (V) stage",
     "def smallCode : Code := gThenCode (vThenCode (restoreCode.seq uSPrimCode))",
     "def smallCode : Code := gThenCode (restoreCode.seq uSPrimCode)"),
    ("uSPrim order swapped",
     "def uSPrimCode : Code := .seq uThenSCode primTailCode",
     "def uSPrimCode : Code := .seq primTailCode uThenSCode"),
    ("primTail branches on gOK",
     ".branch outOK\n    (.seq (block (ldList primSetup)) (.seq primCode (.branch pOK succCode failCode)))\n    failCode",
     ".branch gOK\n    (.seq (block (ldList primSetup)) (.seq primCode (.branch pOK succCode failCode)))\n    failCode"),
    ("vThen branches on uOK",
     "(.seq vumCode (.branch vOK k failCode))",
     "(.seq vumCode (.branch uOK k failCode))"),
    ("restore reads SB+2",
     "[(0, cellN), (2, cellU), (17, SB + 0)]",
     "[(0, cellN), (2, cellU), (17, SB + 2)]"),
    # statement mutations
    ("uSPrim cost off by one",
     "K ≤ 200300 * (n * L + 1)",
     "K ≤ 200301 * (n * L + 1)"),
    ("uThenS extra conjunct",
     "regVal t 1 = L ∧ memVal t (SB + 1) = gBase ∧ GMem t gBase g",
     "regVal t 1 = L ∧ memVal t (SB + 1) = gBase ∧ GMem t gBase g ∧ True"),
    ("hn weakened",
     "(hn : 0 < n)", "(hn : 0 ≤ n)"),
    ("hUw widened",
     "(hUw : u + 34 < 2 ^ width n L)",
     "(hUw : u + 34 < 2 ^ width n (L + 1))"),
    ("hAccW replaced",
     "(hAccW : n * L + 12 < 2 ^ width n L)", "(hAccW : 0 < 2 ^ width n L)"),
    ("smallCode conclusion strengthened",
     "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)",
     "regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) ∧ True"),
    ("h17 renamed in smallCode",
     "(h17 : L ≤ 17)", "(h17' : L ≤ 17)"),
    # registration / import mutations
    ("registration renamed",
     "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_spec",
     "#print axioms AssemblyP1.Noisy5BLGuardRAM29.restore_spec'"),
    ("registration duplicated",
     "#print axioms AssemblyP1.Noisy5BLGuardRAM29.uThenS_runs",
     "#print axioms AssemblyP1.Noisy5BLGuardRAM29.uThenS_runs\n"
     "#print axioms AssemblyP1.Noisy5BLGuardRAM29.uThenS_runs"),
    ("import redirected",
     "import AssemblyP1.Noisy5BLGuardRAM29\n",
     "import AssemblyP1.Noisy5BLGuardRAM28\n"),
    # forbidden token
    ("axiom appended", None, "axiom hidden : True"),
]


def main() -> int:
    rejected = 0
    for label, old, new in MUTATIONS:
        if old is None:
            mram, mmain = RAM + "\n" + new, MAIN
        elif old in RAM:
            mram, mmain = RAM.replace(old, new, 1), MAIN
        elif old in MAIN:
            mram, mmain = RAM, MAIN.replace(old, new, 1)
        else:
            print(f"MUTATION SOURCE NOT FOUND: {label}")
            return 1
        try:
            V.run_on(mram, mmain)
        except V.Fail:
            rejected += 1
        else:
            print(f"NOT REJECTED: {label}")
            return 1
    print(f"OK: {rejected}/{len(MUTATIONS)} external mutations rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
