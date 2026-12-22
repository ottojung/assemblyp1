#!/usr/bin/env python3
"""Independent extra mutation suite for the q60 review (#506 milestone 3,
exactly epsilon = 1/20, E43).

This harness reuses the packet verifier's parsers and pins
(``verify_506_guard_q60``) but none of its mutation list: every mutation here
is new.  It is evidence that the pins reject statement-level changes of the
module (output register, cost shape, exponents, dropped hypotheses, swapped
parameters, appended declarations), of the source statements, of the
registration, of the E43 entry and of the note.

Two mutations survived the first run and led to the review repairs R-Q60-2
(renamed ledger heading) and R-Q60-3 (appended ``instance``/``structure``/
``abbrev``/``inductive``/``example``); both are repaired in the packet
verifier, which now also carries these two mutations.

Standard library only, no randomness.
"""

from __future__ import annotations

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_506_guard_q60 as v  # noqa: E402


def main() -> int:
    module = v.MODULE.read_text()
    sample = v.SAMPLE.read_text()
    main_file = v.MAIN.read_text()
    gap = v.MAP.read_text()
    note = v.NOTE.read_text()

    extras = [
        # module: statement-level
        (v.verify_module, v.mutated(module, "K ≤ 803843 * (n * L + 1)",
                                   "K ≤ 803843 * (n * L)"), "cost shape"),
        (v.verify_module, v.mutated(module, "regVal t outOK", "regVal t wOK"),
         "output register"),
        (v.verify_module, v.mutated(module, "2 ^ 205 * sampleSize L δ ≤ n",
                                   "2 ^ 206 * sampleSize L δ ≤ n"), "2^206"),
        (v.verify_module,
         v.mutated(module, "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2",
                   "Nat.ceil (Real.log (1 / δ) / Real.log 2) + 3"),
         "exponent +3"),
        (v.verify_module, v.mutated(module, "(hδ8 : δ < 1 / 8)\n    (hn :",
                                   "(hn :"), "delta bound dropped"),
        (v.verify_module, v.mutated(module, "guardState n L", "guardState L n"),
         "n/L swapped in guardState"),
        (v.verify_module, v.mutated(module, "rr : Fin n → DNARead L",
                                   "rr : Fin L → DNARead L"),
         "read family arity"),
        (v.verify_module, v.mutated(module, "g : DNARead L) (rr :",
                                   "g : DNARead n) (rr :"), "genome length"),
        (v.verify_module,
         v.mutated(module, "e43_global_runsW_all_general hL2 le_rfl hδ0 hδ8",
                   "e43_global_runsW_all_general hL2 (le_refl L) hδ0 hδ8"),
         "proof no longer uses le_rfl"),
        (v.verify_module, module.replace(
            "end AssemblyP1.Noisy5BLGuardCapstone",
            "theorem e43_guardSampleSize_general_dup {n L : ℕ} "
            "{δ : ℝ} (hL2 : 2 ≤ L) : True := trivial\n\n"
            "end AssemblyP1.Noisy5BLGuardCapstone"), "extra theorem appended"),
        # source statements
        (v.verify_source, v.mutated(sample, "Feasible5 L L (sampleSize L δ) δ",
                                    "Feasible5 L (L + 1) (sampleSize L δ) δ"),
         "feasible B changed"),
        (v.verify_source, v.mutated(sample, "K ≤ 803843 * (n * L + 1)",
                                    "K ≤ 803844 * (n * L + 1)"),
         "source cost constant"),
        (v.verify_source, v.mutated(sample, "2 ^ 205 * N ≤ n",
                                    "2 ^ 205 * N < n"), "source sample inequality"),
        (v.verify_source, v.mutated(sample, "(hN : Feasible5 B L N δ)",
                                    "(hN : Feasible5 B L n δ)"), "source N changed"),
        (v.verify_source, v.mutated(sample, "14000 * (L : ℝ)",
                                    "13999 * (L : ℝ)"), "sampleSize constant"),
        # registrations
        (v.verify_main, main_file.replace(
            "#print axioms AssemblyP1.Noisy5BLGuardCapstone.e43_guardSampleSize_general",
            "#print axioms AssemblyP1.Noisy5BLGuardCapstone.e43_guardSampleSize_general "),
         "registration trailing space"),
        (v.verify_main, v.mutated(
            main_file, "import AssemblyP1.Noisy5BLGuardCapstone\n",
            "import AssemblyP1.Noisy5BLGuardCapstone\n"
            "import AssemblyP1.Noisy5BLGuardCapstone\n"), "import duplicated"),
        # gap map
        (v.verify_map, v.mutated(gap, "LABEL: OPEN", "LABEL: PROVED"),
         "label closed"),
        (v.verify_map, v.mutated(
            gap,
            "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
            "**PASS with repairs R-Q60-1..3, E43 stays OPEN**>>",
            "AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
            "**PASS, E43 stays OPEN**>>"), "audit-status verdict"),
        (v.verify_map, gap.replace(
            "STATUS: <<E43 stays OPEN.",
            "STATUS: <<E43 is CLOSED.\nSTATUS: <<E43 stays OPEN."),
         "duplicate STATUS line"),
        # note
        (v.verify_note, v.mutated(note, "u - 3", "u - 2"), "obstruction exponent"),
        (v.verify_note, v.mutated(note, "umSmallStage_runs", "anotherStage"),
         "obstruction stage"),
        (v.verify_note, v.mutated(note, "Epistemic class.", "Class."),
         "ledger field"),
        (v.verify_note, v.mutated(note, "vumLoop_runs", "vumLoop"),
         "stage theorem"),
        (v.verify_note, v.mutated(note, "## Ledger", "## Ledger notes"),
         "ledger heading renamed"),
        (v.verify_note, v.mutated(note, "2^205", "2^204"), "note sample exponent"),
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
