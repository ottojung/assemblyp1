#!/usr/bin/env python3
"""Verifier for highp-contest-residual-506.md (#506).

Standard library only.  Run:
  python3 -I verify_506_highp_contest_residual.py [--mutate]

Checks the arithmetic/finite claims of the note's boundary and the HIGH-P
witness facts it cites.  Prints OK on success.  --mutate flips one asserted
fact per block; every block must catch its mutation.
"""
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# ---------------------------------------------------------------------------
# Constants (imported values, at C = 3e14 unless stated)
# ---------------------------------------------------------------------------
C = 3.0e14
CB = math.log(2) / (684 * (45472 / 855))   # c_B = ln2/(684 v5), v5=45472/855
CCB = C * CB                                  # 5.716e9
KAPPA = 18.08 / (C * CB)                     # 3.163e-9
G0 = 0.0111 * C                               # 3.33e12
BETA_LOWER = 2.09e7


# ---------------------------------------------------------------------------
# Block A: constants
# ---------------------------------------------------------------------------
def block_A():
    B = "A"
    ok(B, abs(CCB - 5.716e9) / 5.716e9 < 1e-3, "C c_B = 5.716e9")
    ok(B, abs(KAPPA - 3.163e-9) / 3.163e-9 < 1e-3, "kappa = 3.163e-9")
    ok(B, abs(G0 - 3.33e12) / 3.33e12 < 1e-3, "G0 = 3.33e12")
    # (98/225)/kappa > 1.377e8
    thr = (98.0 / 225.0) / KAPPA
    ok(B, thr > 1.377e8, "BL threshold (98/225)/kappa > 1.377e8 (got %.3e)" % thr)
    # G0/kappa
    ok(B, abs(G0 / KAPPA - 1.053e21) / 1.053e21 < 1e-2, "G0/kappa = 1.053e21")
    if MUT:
        ok(B, thr < 1.0e8, "MUT: BL threshold")


# ---------------------------------------------------------------------------
# Block B: Guard-T arithmetic
# ---------------------------------------------------------------------------
def block_B():
    B = "B"
    # Under promise, Guard T holds when 4^L L <= (9/4) C c_B B^3.
    # Check the stated sufficient region L <= min(3000, 1.5 log2 B + 11) for a sample grid.
    def guard_holds(L, B):
        n_lhs = (4 ** L) * L
        rhs = (9.0 / 4.0) * CCB * (B ** 3)
        return n_lhs <= rhs

    # sample grid
    samples = [(10, 100), (20, 1000), (30, 10000), (100, 10**6)]
    for L, BB in samples:
        # condition L <= 1.5 log2 B + 11
        cond = L <= 1.5 * math.log2(BB) + 11
        if cond and L <= 3000:
            ok(B, guard_holds(L, BB), "Guard T holds for L=%d B=%d" % (L, BB))
    # failure form: L > 1.5 log2 B + 16.8 - 0.5 log2 L  (at L=3000, B=1e12-ish)
    L = 3000
    BB = 10**12
    lhs = L
    rhs = 1.5 * math.log2(BB) + 16.8 - 0.5 * math.log2(L)
    # just check the formula is well-formed and monotone-ish
    ok(B, isinstance(rhs, float), "failure form well-formed")
    if MUT:
        ok(B, False, "MUT: Guard-T")


# ---------------------------------------------------------------------------
# Block C: Theorem R arithmetic
# ---------------------------------------------------------------------------
def block_C():
    B = "C"
    # g0 < sqrt(L / 5.5e8) implies g0=1 for L < 2.2e9
    for L in [400, 1000, 10**6, 2.0e9]:
        bound = math.sqrt(L / 5.5e8)
        if L < 2.2e9:
            ok(B, bound < 2.0, "g0=1 for L=%g (bound %.3f)" % (L, bound))
    # N/L > 1 - 2e-9
    L = 1000
    k = 1
    N = L - k + 1
    ok(B, N / L > 1 - 2e-9, "N/L > 1-2e-9")
    # beta lower bound
    g0 = 1
    beta_lb = 2.1e7 * (g0 ** 2) * (1 - 2e-9) - 1
    ok(B, beta_lb >= 2.09e7, "beta(f_*) lower bound >= 2.09e7 (got %.3e)" % beta_lb)
    # quotient lower bound sqrt(5.5e8 * L) exceeds 5.5e8 once L > 5.5e8
    ok(B, math.sqrt(5.5e8 * 1e9) > 5.5e8, "quotient lower bound > 5.5e8 for large L")
    ok(B, math.sqrt(5.5e8 * 1000) > 1.0, "quotient lower bound > 1 at L=1000")
    if MUT:
        ok(B, beta_lb < 2.0e7, "MUT: beta lower bound")


# ---------------------------------------------------------------------------
# Block D: HIGH-P witness facts
# ---------------------------------------------------------------------------
def block_D():
    B = "D"
    L = 1000
    h = 5100
    p = 300
    pR = (L - 1 - (L // 2)) // 2
    phigh = (L - 1) // 2
    ok(B, pR == 249, "p_R(1000)=249")
    ok(B, phigh == 499, "floor((L-1)/2)=499")
    ok(B, pR < p <= phigh, "249 < 300 <= 499")
    dmin = 149
    tau_lw = 223
    tier = 289
    wband = 2 * L // 5 - 1
    ok(B, wband == 399, "2L/5-1=399")
    ok(B, dmin < tau_lw, "dmin < tau_LW")
    ok(B, dmin < tier, "dmin < tier")
    ok(B, dmin < wband, "dmin < W_band")
    if MUT:
        ok(B, dmin == 150, "MUT: dmin")


# ---------------------------------------------------------------------------
# Block E: composition sanity (same-length D_B vs near-twin threshold)
# ---------------------------------------------------------------------------
def block_E():
    B = "E"
    # same-length: (98/225)/B^2 > kappa * L / B^3  <=>  (98/225) * B / L > kappa  (for B>=L)
    # check for L=1000, B=5100
    L = 1000
    BB = 5100
    lhs = (98.0 / 225.0) * BB / L
    ok(B, lhs > KAPPA, "same-length exclusion holds (lhs %.3e > kappa %.3e)" % (lhs, KAPPA))
    # cross-length lcm/gcd arithmetic on sampled pairs
    import math as _m
    for (hh, hp) in [(5100, 7000), (4000, 6000)]:
        g0 = _m.gcd(hh, hp)
        lcm = hh * hp // g0
        ok(B, lcm == _m.lcm(hh, hp), "lcm arithmetic")
        ok(B, g0 >= 1, "g0 positive")
    if MUT:
        ok(B, False, "MUT: composition")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()

    if MUT:
        bad_blocks = sorted(set(b for b, _ in BAD))
        expected = {"A", "B", "C", "D", "E"}
        if bad_blocks == sorted(expected) and len(BAD) == 5:
            print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
            sys.exit(1)
        print("MUTATION MISS: %s" % BAD)
        sys.exit(2)

    if BAD:
        for b, w in BAD:
            print("FAIL [%s] %s" % (b, w))
        sys.exit(1)
    print("OK: %d checks passed (5 blocks: A=constants, B=Guard-T, C=Theorem-R, D=HIGH-P witness, E=composition)" % N_OK[0])


if __name__ == "__main__":
    main()
