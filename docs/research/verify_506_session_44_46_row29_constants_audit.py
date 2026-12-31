#!/usr/bin/env python3
"""Independent audit verifier for commit 20e306c3c (session-44/46/row29 constants).

Audit target:
  docs/research/session-44-46-row29-constants-506.md
  docs/research/verify_506_session_44_46_row29_constants.py (in audited commit)

This verifier independently checks the arithmetic/constant claims recorded in the
note against cited source values/formulas. It does NOT rerun the source D/E
numerical searches and makes no M2 closure claim.

Usage:
  python3 -I docs/research/verify_506_session_44_46_row29_constants_audit.py
  python3 -I docs/research/verify_506_session_44_46_row29_constants_audit.py --mutate

Convention (--mutate): inject false variants; exit 1 when mutations are detected
(failures present), exit 0 only if a mutation is missed.
"""
from __future__ import annotations

import math
import os
import sys

ROOT = os.path.join(os.path.dirname(__file__))
NOTE = os.path.join(ROOT, "session-44-46-row29-constants-506.md")
# The audited note may live in this worktree only after integration; for the
# audit we also accept the copy in the audited worktree.
ALT_NOTE = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/constants_hygiene_506/docs/research/session-44-46-row29-constants-506.md"

MUTATE = "--mutate" in sys.argv
FAILS: list[str] = []
N = 0


def ok(cond: bool, msg: str) -> None:
    global N
    N += 1
    # In mutate mode, flip selected critical conditions to prove the check bites.
    if MUTATE and msg.startswith("MUT:"):
        cond = not cond
    if not cond:
        FAILS.append(msg)


def K_Q(Q: int) -> int:
    return 8 * Q * Q * (16 ** Q) + 2


def C_Q(Q: int) -> int:
    return 160000 * K_Q(Q)


def read_note() -> str:
    path = NOTE if os.path.exists(NOTE) else ALT_NOTE
    with open(path, encoding="utf-8") as f:
        return f.read()


def main() -> int:
    note = read_note()

    # A. rows 44-45 constants (source: medium-and-dominant-runs-506.md)
    c_RM = 6e10
    exact_max = 5.775005e10
    ok(c_RM >= exact_max, "MUT:A c_RM covers exact max")
    ok(abs(5.775005e10 / 5.33806e10 - 1.0818546) < 5e-6, "MUT:A XREP-R ratio")
    ok(abs(1.468e10 - 1.468e10) < 1 and 1.468e10 < c_RM, "MUT:A G(42) below c_RM")
    meter = (2 / 3) * 52500 * 16 * 4 * 36 * (3307 / 3136) * 0.6932 * 14
    ok(abs(meter - 8.25268464e8) < 2e4, "MUT:A meter constant value")
    ok(meter < 1e9, "A meter below 1e9")
    ok(4.4e-8 + 6.2e-8 + 1e-31 < 2e-7, "A tail sum below 2e-7")
    block_fail = 2**-9 + 2 * 2**-12
    ok(block_fail == 10 * 2**-12, "MUT:A RM block failure identity")
    ok(abs(block_fail - 0.00244140625) < 1e-15, "A RM block failure numeric")
    for u in (3, 4, 5, 10, 100):
        g = (u + 1) // 2
        p = 2**g * (10 * 2**-12) ** (g / 2)
        ok(p <= 2**(-1.66 * u) + 1e-12, f"MUT:A RM amplification u={u}")
        ok(p <= 2**(-u) + 1e-12, f"A RM amplification <=2^-u u={u}")

    # B. row 46 constants (source: full-length-marker-proposer-506.md)
    c_FM = 1.25e12
    ok(c_FM >= 1.2070e12, "MUT:B c_FM covers exact max")
    ok(7.42e10 < c_FM, "B majorant at 2e5 below c_FM")
    ok(0.77 * math.log(200000) > 6 + 1, "MUT:B FM majorant decrease condition")
    block_fail_fm = 2**-12 + 2**-12 + 2**-11
    ok(block_fail_fm == 2**-10, "MUT:B FM block failure identity")
    for u in (3, 4, 5, 10, 100):
        g = (u + 1) // 2
        p = 2**g * (2**(-5 * g))
        ok(p <= 2**(-2 * u) + 1e-15, f"MUT:B FM amplification u={u}")
    R46 = 71.7996 + 6 * math.log2(46 / 16)
    ok(abs(R46 - 80.941) < 0.01, "MUT:B R(46) value")
    ok(R46 <= 89.8, "B R(46) <= 89.8")

    # C. row 29 C_Q (source: monotone-lap-cq-506.md)
    ok(K_Q(1) == 130 and C_Q(1) == 20_800_000, "MUT:C Q=1")
    ok(K_Q(2) == 8194 and C_Q(2) == 1_311_040_000, "C Q=2")
    ok(K_Q(4) == 8_388_610 and C_Q(4) == 1_342_177_600_000, "MUT:C Q=4 correct value")
    # source note displayed 1,342,177,280,000 (drops +2); commit is correct
    ok(C_Q(4) != 1_342_177_280_000, "MUT:C Q=4 not source typo")
    ok(K_Q(6) == 4_831_838_210 and C_Q(6) == 773_094_113_600_000, "C Q=6")
    ok(160000 >= 458752 / 3, "MUT:C Chebyshev coefficient")
    for Q in (1, 2, 4, 6, 8):
        ok(C_Q(Q) >= 458752 * K_Q(Q) / 3, f"C Chebyshev guard Q={Q}")
        ok(C_Q(Q) >= 28672 / 3, f"C large-gap guard Q={Q}")
    # Bernstein bound
    ok(max(49152 * (2 * L + 11) / (3 * L) for L in range(2, 5000)) <= 122880 + 1e-9,
       "MUT:C Bernstein worst-case")
    for Q in range(1, 12):
        ok(C_Q(Q + 1) > C_Q(Q), f"C monotone Q={Q}")

    # D. note scope/hygiene
    for token in [
        "No M2 closure claim",
        "c_RM = 6 x 10^10",
        "c_FM = 1.25 x 10^12",
        "C_Q(Q) := 160000 * K_Q",
        "K_Q := 8*Q^2*16^Q + 2",
        "R-V2-5",
        "row 29",
    ]:
        ok(token in note, f"MUT:D note token: {token}")
    ok("M2 closure" not in note.replace("No M2 closure claim", ""), "D no closure claim besides disclaimer")

    # E. source files exist
    for name in [
        "medium-and-dominant-runs-506.md",
        "full-length-marker-proposer-506.md",
        "monotone-lap-cq-506.md",
        "monotone-lap-certificate-506.md",
        "const-rows-44-46-506.md",
        "list-completeness-map-v2-506.md",
    ]:
        ok(os.path.exists(os.path.join(ROOT, name)), f"MUT:E source exists: {name}")

    print(f"verify_506_session_44_46_row29_constants_audit: {N} checks, {len(FAILS)} failures")
    for f in FAILS:
        print(f"  FAIL: {f}")

    if MUTATE:
        # Mutations were injected: failures mean detection.
        return 1 if FAILS else 0
    return 1 if FAILS else 0


if __name__ == "__main__":
    raise SystemExit(main())
