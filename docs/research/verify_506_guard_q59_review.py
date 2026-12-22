#!/usr/bin/env python3
"""Independent extra mutation suite for the q59 review (#506 milestone 3,
exactly epsilon = 1/20, E43).

This harness reuses the packet verifier's parsers and pins
(``verify_506_guard_q59``) but none of its mutation list: every mutation here
is new.  It is evidence that the pins reject changes of the module
statements, the definition bodies, the source statements, the registration
order and multiplicity, the E43 entry structure and the note/entry
consistency, including statement-level changes that keep the name.

Standard library only, no randomness.
"""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_506_guard_q59 as v  # noqa: E402

from fractions import Fraction
import math


def arithmetic() -> None:
    """Exact recounts of the constants used by the note (no Lean needed)."""
    # the least-shift margin of gate_of_sample_bound_shift
    lhs = Fraction(2 ** 53) / 10 ** 8
    assert lhs >= 8 * 10 ** 7, lhs
    assert Fraction(2 ** 52) / 10 ** 8 < 8 * 10 ** 7
    # 2^205 is a 25 * 2^200 budget
    assert 25 * 2 ** 200 <= 2 ** 205
    # ceil(14000 X) <= 15000 X at X = 6 (the worst case of ceil_14000_le)
    assert math.ceil(14000 * 6) <= 15000 * 6
    # the design at L = 2, u = 6: sample size, n, word width
    sample = math.ceil(14000 * 2 * (6 + math.log(2)))
    n = 2 ** 200 * sample
    W = int(math.log2(n * 2 + 2 + 2)) + 8
    width = 16 * W
    assert sample == 187409, sample
    assert n < 2 ** W and 2 * 2 < 2 ** W and 6 < 2 ** W
    assert n.bit_length() <= width
    # the general capstone's exponent u = ceil(log2(1/delta)) + 2
    for delta, expected in ((1 / 8, 5), (1 / 16, 6), (1 / 32, 7), (0.124, 6)):
        t = math.log2(1 / delta)
        u = math.ceil(t) + 2
        assert u == expected, (delta, u)
    # and the design's u = 3,4,5 are delta = 1/8, 1/16, 1/32
    assert [(u, 2 ** -u) for u in (3, 4, 5)] == [(3, 1 / 8), (4, 1 / 16), (5, 1 / 32)]
    # 15000 * 10^8 is the competitiveness constant on top of 2^200
    assert 15000 * 10 ** 8 == 1500000000000


def main() -> int:
    arithmetic()
    module = v.MODULE.read_text()
    main_lean = v.MAIN.read_text()
    gap = v.MAP.read_text()
    note = v.NOTE.read_text()
    decoder = v.DECODER.read_text()
    gate = v.GATE.read_text()

    start = v.MUTATIONS

    # --- statement-level mutations of the new module -----------------------
    v.reject(v.verify_module, v.mutated(module,
        "(hδ : δ ≤ 1 / 8) :\n    Feasible5 L L (sampleSize L δ) δ",
        "(hδ : δ < 1 / 8) :\n    Feasible5 L L (sampleSize L δ) δ"),
        "feasible5_sampleSize error bound made strict")
    v.reject(v.verify_module, v.mutated(module,
        "15000 * (L : ℝ) *",
        "14000 * (L : ℝ) *"),
        "rounding constant")
    v.reject(v.verify_module, v.mutated(module,
        "gate L u (guardSample L u) = true", "gate L u (guardSample u L) = true"),
        "guardSample arguments swapped")
    v.reject(v.verify_module, v.mutated(module,
        "K ≤ 803843 * (guardSample L u * L + 1)",
        "K ≤ 803843 * (guardSample L u + L + 1)"),
        "design cost shape")
    v.reject(v.verify_module, v.mutated(module,
        "2 * 56 ^ (L - 1)", "2 * 55 ^ (L - 1)"),
        "initial memory bound")

    # --- definition bodies -------------------------------------------------
    v.reject(v.verify_module, v.mutated(module,
        "Nat.ceil (14000 * (L : ℝ) *", "Nat.floor (14000 * (L : ℝ) *"),
        "sampleSize ceiling")
    v.reject(v.verify_module, v.mutated(module,
        "2 ^ 200 * sampleSize L ((1 / 2 : ℝ) ^ u)",
        "2 ^ 199 * sampleSize L ((1 / 2 : ℝ) ^ u)"),
        "guardSample exponent")

    # --- banned construct ---------------------------------------------------
    v.reject(v.verify_module, module + "\n\naxiom cheat : False\n",
              "axiom appended")

    # --- registrations ------------------------------------------------------
    v.reject(v.verify_main, v.mutated(main_lean,
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.sampleSize_le_upper\n"
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.gate_guardSample\n",
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.gate_guardSample\n"
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.sampleSize_le_upper\n"),
        "registration order")
    v.reject(v.verify_main, v.mutated(main_lean,
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.e43_global_runsW_all_general\n",
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.e43_global_runsW_all_general\n"
        "#print axioms AssemblyP1.Noisy5BLGuardSampleSize.sampleSize_lower\n"),
        "unregistered endpoint added")

    # --- gap map ------------------------------------------------------------
    v.reject(v.verify_map, v.mutated(gap,
        "STATUS: <<E43 stays OPEN.",
        "STATUS: <<E43 stays OPEN.\nSTATUS: <<E43 stays OPEN."),
        "duplicate STATUS line")
    v.reject(v.verify_map, v.mutated(gap, "2^53 N", "2^52 N"),
              "STATUS number changed")
    v.reject(v.verify_map, v.mutated(gap, "LABEL: OPEN\n", "LABEL: CLOSED\n"),
              "label closed")

    # --- note / entry consistency ------------------------------------------
    v.reject(v.verify_map, v.mutated(note, "2^205 N", "2^204 N"),
              "note STATUS diverges from entry")
    v.reject(v.verify_note, v.mutated(note, "Failed approaches.", "Failed attempt."),
              "ledger field renamed")
    v.reject(v.verify_note, v.mutated(note, "2^53 N", "2^54 N"),
              "note least shift")

    # --- source statements --------------------------------------------------
    v.reject(v.verify_decoder, v.mutated(decoder,
        ") :\n    Feasible5 L L n δ :=", ") :\n    Feasible5 L L (n + 1) δ :="),
        "decoder conclusion")
    v.reject(v.verify_gate, v.mutated(gate,
        "gate L u n = true", "gate L u n = false"),
        "gate conclusion")

    print("OK: arithmetic recounted, %d extra mutations rejected" % (v.MUTATIONS - start))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
