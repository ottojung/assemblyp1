#!/usr/bin/env python3
"""Extended mutation suite for the q38 review (#506 milestone 3, E43).

The q38 verifier ``verify_506_guard_q38.py`` already rejects 19 mutations.
This review companion reuses its exact parser and checks and rejects a further
set, chosen so that each mutation is a defect the verifier's documented
claims cover: statement-level changes of the new endpoints, record-literal
witness changes, region-base changes, and changes of the pinned predecessor
statements.

Standard library only; exact integer arithmetic; no randomness.
"""

from __future__ import annotations

import importlib.util
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q38 = HERE / "verify_506_guard_q38.py"

spec = importlib.util.spec_from_file_location("q38verify", Q38)
q38 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(q38)


def read_all() -> dict[str, str]:
    return {
        "15": q38.RAM15.read_text(),
        "30": q38.RAM30.read_text(),
        "31": q38.RAM31.read_text(),
        "32": q38.RAM32.read_text(),
        "main": q38.MAIN.read_text(),
        "gap": q38.MAP.read_text(),
        "note": q38.NOTE.read_text(),
    }


def sub(src: str, old: str, new: str) -> str:
    """Whitespace-tolerant literal replacement, exactly one occurrence."""
    pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
    hits = pat.findall(src)
    if len(hits) != 1:
        raise SystemExit(
            f"mutation source occurs {len(hits)} times, not once: {old[:70]!r}")
    return pat.sub(lambda _m: new, src, count=1)


def main_run() -> int:
    files = read_all()
    # (where, old, new, label, statement-level?)
    MUTATIONS = [
        ("32", "(hB2 : B2 < 2 ^ width n L) : SupIn",
         "(hB2 : B2 ≤ 2 ^ width n L) : SupIn",
         "supIn_at B2 fit weakened", True),
        ("32", "GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr ∧ SupIn",
         "GuardInW st L n u B2 rb gb cb gBase qbase g rr ∧ SupIn",
         "exists conclusion 44 -> 19 fields", True),
        ("32", "(B2 : ℕ) (hB2 : B2 < 2 ^ width n L) (g : DNARead L)",
         "(B2 : ℕ) (hB2 : B2 ≤ 2 ^ width n L) (g : DNARead L)",
         "exists B2 fit weakened", True),
        ("32", "(h1 : x < rb)", "(h1 : x ≤ rb)",
         "memVal_scratch reads exclusion weakened", True),
        ("32", "(bndBaseW n L u) g rr) 0 = n",
         "(bndBaseW n L u) g rr) 1 = n",
         "memVal_0 address 0 -> 1", True),
        ("32", "(SBw n L + 0) = cbW", "(SBw n L + 1) = cbW",
         "memVal_h0 cell 0 -> 1", True),
        ("32", ") 4 = gbW n L u", ") 4 = rbW n L u",
         "memVal_4 value changed", True),
        ("32", "(bndBaseW n L u) g rr) (gbW n L u) g",
         "(bndBaseW n L u) g rr) (rbW n L u) g",
         "genome_at base gbW -> rbW", True),
        ("32", "(bndBaseW n L u) g rr) (gBaseW n L u) g",
         "(bndBaseW n L u) g rr) (qBaseW n L) g",
         "gmem_at base gBaseW -> qBaseW", True),
        ("32", "(n * L + 8) (letterSum rr) (letterSqSum rr)",
         "(n * L + 4) (letterSum rr) (letterSqSum rr)",
         "acc_at second base changed", True),
        ("32", "(SBw n L + 16) = L", "(SBw n L + 16) = L + 1",
         "memVal_h16 value L -> L+1", True),
        ("32", "GuardInW (guardState n L u B2",
         "GuardIn20W (guardState n L u B2",
         "guardInW_at conclusion strengthened to 20W", True),
        ("32", "(hL2 : 2 ≤ L) : GuardIn20W (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u)",
         "(hL2 : 2 ≤ L) : GuardIn20W (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (SBw n L) g rr) L n u B2 (rbW n L u)",
         "guardIn20W_at bndBase witness changed", True),
        ("30", "hMemL : memVal st (SBw n L + 16) = L",
         "hMemL : memVal st (SBw n L + 15) = L",
         "GuardIn20W field hMemL weakened", True),
        ("15", "hU : memVal st 1 = u hB2 : memVal st 2 = B2",
         "hU : memVal st 1 = u hB2 : memVal st 2 = B2 + 1",
         "SupIn field changed", True),
        ("30", "region rb (n * L) (readsVal rr)",
         "region gb (n * L) (readsVal rr)",
         "guardMem reads region moved", False),
        ("30", "if x = SBw n L + 9 then 3481 * L",
         "if x = SBw n L + 9 then 3480 * L",
         "scratchVal high-9 value changed", False),
        ("31", "K ≤ 800008 * (n * L + 1)", "K ≤ 800009 * (n * L + 1)",
         "e43_runs constant changed", True),
        ("main", "import AssemblyP1.Noisy5BLGuardRAM32",
         "import AssemblyP1.Noisy5BLGuardRAM31",
         "RAM32 import removed", False),
        ("main", "#print axioms AssemblyP1.Noisy5BLGuardRAM32.qtab_at\n#print axioms AssemblyP1.Noisy5BLGuardRAM32.guardInW_at",
         "#print axioms AssemblyP1.Noisy5BLGuardRAM32.guardInW_at\n#print axioms AssemblyP1.Noisy5BLGuardRAM32.qtab_at",
         "registration order swapped", False),
        ("gap", "[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) §4",
         "[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) §3",
         "gap-map NOTE section changed", False),
        ("note", "## Ledger", "## Ledger (removed)",
         "note Ledger heading removed", False),
    ]

    rejected = 0
    statement_level = 0
    for where, old, new, label, is_stmt in MUTATIONS:
        changed = dict(files)
        changed[where] = sub(files[where], old, new)
        try:
            q38.verify(changed["15"], changed["30"], changed["31"],
                       changed["32"], changed["main"], changed["gap"],
                       changed["note"])
        except q38.Fail:
            rejected += 1
            statement_level += int(is_stmt)
            continue
        print("FAIL: mutation was not rejected:", label)
        return 1
    print(f"OK: {rejected} extra mutations rejected "
          f"({statement_level} statement-level)")
    return 0


if __name__ == "__main__":
    sys.exit(main_run())
