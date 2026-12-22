#!/usr/bin/env python3
"""Review-side extra mutations for the packet verifier verify_506_guard_q55.py.

Loads the packet verifier as a module and applies further statement-level,
bound, registration, gap-map and note mutations that the packet suite does not
contain.  Every mutation must be rejected by the packet verifier's own
``verify`` function.  Standard library only; no file is modified.
"""
import importlib.util
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("q55v", HERE / "verify_506_guard_q55.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

ram51 = v.RAM51.read_text()
main = v.MAIN.read_text()
gap = v.MAP.read_text()
note = v.NOTE.read_text()

accepted = 0
rejected = 0
failures = []


def sub(old, new, src):
    pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
    if not pat.search(src):
        raise SystemExit("mutation source not found: " + old)
    return pat.sub(lambda _m: new, src, count=1)


def expect_fail(label, new51=None, newmain=None, newgap=None, newnote=None):
    global accepted, rejected
    try:
        v.verify(new51 if new51 is not None else ram51,
                 newmain if newmain is not None else main,
                 newgap if newgap is not None else gap,
                 newnote if newnote is not None else note)
    except v.Fail:
        rejected += 1
        return
    accepted += 1
    failures.append(label)


# 1. width-branch hypothesis weakened
expect_fail("b2_lt_width97: 35 -> 34",
            new51=sub("(hW : 35 ≤ W n L)", "(hW : 34 ≤ W n L)", ram51))
# 2. width-branch conclusion changed (statement-level)
expect_fail("b2_lt_width97: conclusion B2Fits n (L+1)",
            new51=sub("(h97 : L ≤ 97) : B2Fits n L", "(h97 : L ≤ 97) : B2Fits n (L + 1)", ram51))
# 3. gate branch loses a hypothesis (statement-level)
expect_fail("b2_lt_width_gate135: drop (hL : 2 ≤ L)",
            new51=sub("(hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u)",
                      "(hgate : gate L u n = true) (hu : 3 ≤ u)", ram51))
# 4. gate witness uses u = 4 instead of 3
expect_fail("gate135_sharp: u 3 -> 4",
            new51=sub("gate 136 3 19040000000 = true", "gate 136 4 19040000000 = true", ram51))
# 5. denominator hypothesis changed in the intrinsic step
expect_fail("den_lt_width_implies_b2Fits: 56^(L-1) -> 56^L",
            new51=sub("(h : L * n * (2 * 56 ^ (L - 1)) < 2 ^ width n L)",
                      "(h : L * n * (2 * 56 ^ L) < 2 ^ width n L)", ram51))
# 6. semantically equal but textually different denominator identity
expect_fail("diffSmall_den_eq: L * n -> n * L",
            new51=sub("= L * n * (2 * 56 ^ (L - 1))", "= n * L * (2 * 56 ^ (L - 1))", ram51))
# 7. conditional theorem: argument swap
expect_fail("e43_global_runsW_cond: B2Fits n L -> B2Fits L n",
            new51=sub("(hfit : B2Fits n L)", "(hfit : B2Fits L n)", ram51))
# 8. conditional theorem: +1 -> +2 in the bound
expect_fail("e43_global_runsW_cond: n*L+1 -> n*L+2",
            new51=sub("K ≤ 803542 * (n * L + 1)", "K ≤ 803542 * (n * L + 2)", ram51))
# 9. small97 branch: <= 97 -> < 97
expect_fail("e43_global_runsW_small97: L ≤ 97 -> L < 97",
            new51=sub("(hL97 : L ≤ 97)", "(hL97 : L < 97)", ram51))
# 10. gate135 branch: 135 -> 130
expect_fail("e43_global_runsW_gate135: L ≤ 135 -> L ≤ 130",
            new51=sub("(hL135 : L ≤ 135)", "(hL135 : L ≤ 130)", ram51))
# 11. numeric bound changed
expect_fail("b2_130_lt: 56^129 -> 56^128",
            new51=sub("2 * 56 ^ 129 < 2 ^ 752", "2 * 56 ^ 128 < 2 ^ 752", ram51))
# 12. monotonicity hypothesis reversed
expect_fail("b2Fits_mono_n: n ≤ n' reversed",
            new51=sub("(h : n ≤ n')", "(h : n' ≤ n)", ram51))
# 13. numeric lemma changed
expect_fail("b2_97_lt: 56^96 -> 56^97",
            new51=sub("2 * 56 ^ 96 < 2 ^ 560", "2 * 56 ^ 97 < 2 ^ 560", ram51))
# 14. iff -> implication in b2Fits_iff
expect_fail("b2Fits_iff: ↔ -> →",
            new51=sub("B2Fits n L ↔ 2 * 56 ^ (L - 1) <", "B2Fits n L → 2 * 56 ^ (L - 1) <", ram51))
# 15. registration theorem name changed
expect_fail("registration: b2_lt_width97 -> b2_lt_width98",
            newmain=sub("#print axioms AssemblyP1.Noisy5BLGuardRAM51.b2_lt_width97",
                        "#print axioms AssemblyP1.Noisy5BLGuardRAM51.b2_lt_width98", main))
# 16. gap-map label OPEN -> CONDITIONAL
gap_block = re.search(r"^ENTRY E43\n(.*?)(?=\nENTRY |\Z)", gap, re.M | re.S)
expect_fail("gap map: LABEL OPEN -> CONDITIONAL",
            newgap=gap[:gap_block.start()] + gap_block.group(0).replace("LABEL: OPEN", "LABEL: CONDITIONAL", 1) + gap[gap_block.end():])
# 17. note prose weakened (pinned after review R-Q55-1)
expect_fail("note: sharp at L = 98 -> sharp at L = 97",
            newnote=note.replace("sharp at `L = 98`", "sharp at `L = 97`", 1))

print(f"OK: {rejected} extra mutations rejected, {accepted} wrongly accepted")
if failures:
    raise SystemExit("FAILED: " + ", ".join(failures))
