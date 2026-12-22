#!/usr/bin/env python3
"""Independent extra mutation suite for the q61 review (#506 milestone 3,
exactly epsilon = 1/20, E43).

This harness reuses the packet verifier's parsers and pins
(``verify_506_guard_q61``) but none of its mutation list: every mutation here
is new.  It is evidence that the pins reject statement-level changes of the
three q61 modules (costs, bounds, dropped hypotheses, output registers,
exponents), of the registration, of the E43 entry and of the note.

Two classes of mutation survived the review's first run and led to the
review repairs R-Q61-2 (``private``/``local``/attributed/indented declarations
escaped the declaration scan) and R-Q61-3 (the small-stage cost ``519`` was
only checked as a bare number); both are repaired in the packet verifier,
which now also carries those mutations.

Standard library only, no randomness.
"""

from __future__ import annotations

import sys
from functools import partial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_506_guard_q61 as v  # noqa: E402


def main() -> int:
    vum = (v.ROOT / "AssemblyP1/Noisy5BLGuardVUM.lean").read_text()
    chain = (v.ROOT / "AssemblyP1/Noisy5BLGuardVUMChain.lean").read_text()
    chain21 = (v.ROOT / "AssemblyP1/Noisy5BLGuardVUMChain21.lean").read_text()
    main_file = (v.ROOT / "AssemblyP1.lean").read_text()
    gap = v.MAP.read_text()
    note = v.NOTE.read_text()

    extras = [
        # stage module: statement-level
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "s t 519 ∧", "s t 518 ∧"),
         "small-stage cost"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "(hu : 3 ≤ u)", "(hu : 2 ≤ u)"),
         "small-stage exponent"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "Runs vumBody s t 115",
                                   "Runs vumBody s t 114"), "inv cost"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "525 ≤ 256 * (n * L) + 64",
                                   "525 ≤ 256 * (n * L) + 63"), "side bound"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "n * L ≤ Pw n L ∧\n      u ≤ Pw n L ∧",
                                   "n * L ≤ Pw n L ∧\n      u + 1 ≤ Pw n L ∧"),
         "gate_facts exponent"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUM.lean"), v.mutated(vum, "regVal t rA2 = 0 ∧",
                                   "regVal t rA2 = 1 ∧"), "loop output"),
        # chain modules: statement-level
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean"), v.mutated(chain, "(hL2 : 2 ≤ L) (hu : 3 ≤ u)",
                                   "(hL2 : 2 ≤ L)"), "afterQ hypothesis dropped"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean"), v.mutated(chain, "K ≤ 4000 * (n * L + 1)",
                                   "K ≤ 4000 * (n * L + 2)"), "guardMid bound"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUMChain.lean"), v.mutated(chain, "K ≤ 3400 * (n * L) + 4000",
                                   "K ≤ 3401 * (n * L) + 4000"), "afterQ bound"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean"), v.mutated(chain21, "K ≤ 4006 * (n * L + 1)",
                                   "K ≤ 4005 * (n * L + 1)"), "tail bound"),
        (partial(v.verify_module, "AssemblyP1/Noisy5BLGuardVUMChain21.lean"), v.mutated(chain21, "(hu : 3 ≤ u)", "(hu : 4 ≤ u)"),
         "bndGuard exponent"),
        # registrations
        (v.verify_main, main_file.replace(
            "#print axioms AssemblyP1.Noisy5BLGuardVUMChain21.tail_runs_any",
            "#print axioms AssemblyP1.Noisy5BLGuardVUMChain21.tail_runs"),
         "registration renamed"),
        (v.verify_main,
         main_file.replace("import AssemblyP1.Noisy5BLGuardVUMChain\n", ""),
         "chain import removed"),
        # gap map
        (v.verify_map, v.mutated(gap, "59 binder sites", "58 binder sites"),
         "remaining-site count"),
        (v.verify_map, v.mutated(
            gap, "NODE: Psi_U worst-case O(nL) runtime in a cost model\nLABEL: OPEN",
            "NODE: Psi_U worst-case O(nL) runtime in a cost model\n"
            "LABEL: PROVED-AUDITED"), "label closed"),
        (v.verify_map, v.mutated(
            gap, "**PASS with repairs R-Q61-1..3, E43 stays OPEN**",
            "**PASS, E43 stays OPEN**"), "audit-status verdict"),
        # note
        (v.verify_note, v.mutated(note, "| `vumPre_runs_any` | 53 |",
                                  "| `vumPre_runs_any` | 54 |"), "note cost row"),
        (v.verify_note, note.replace("E43 stays OPEN", "E43 remains open"),
         "note status wording"),
    ]

    rejected = 0
    survived = []
    for verify, text, msg in extras:
        saved = v.CHECKS
        try:
            verify(text)
        except v.Fail:
            rejected += 1
        else:
            survived.append(msg)
        finally:
            v.CHECKS = saved

    print("OK: %d/%d extra mutations rejected" % (rejected, len(extras)))
    if survived:
        print("SURVIVED: " + repr(survived))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
