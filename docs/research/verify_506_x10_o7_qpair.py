#!/usr/bin/env python3
"""Verifier for x10-o7-qpair-506.md.

At the two-run pair and n = n_L, with Z = sum_j (-1)^j 59^{-j} N_j the scalar
statistic at w = A^L, v = n Var_g(Z), V' = n Var_S(Z), D = n |E_g Z - E_S Z|,
the mean-shift / Chebyshev chain

    E[Psi_Z(|Z - Z'|)]  >=  P(|Z-Z'| >= D/2) Psi_Z(D/2)
                        >=  (1 - 16 (v + V')/D^2) (1 - 16 v/D^2)

holds for every coupling, and the right side is >= 3/8 for every
L in [4,600] except the fourteen pinned EXCEPTIONS.  Hence (M1) fails there.
The per-read means and variances use exact probability-generating-function
identities.

Every decision is exact: integers and Fractions only, no randomness, no
floating point, no substring tests.  Standard library only; no code shared
with any other 506 verifier.
"""
from fractions import Fraction as Fr
from math import comb
import sys

sys.set_int_max_str_digits(200000)
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


# ---------------------------------------------------------------- the pair
L = 4
W = "A" * L
S = "A" * (L + 5) + "C"                          # h = L+6
G = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"   # m = 2L+12
K = L // 25                                     # 0


def nL(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def profiles(L):
    """Exact start-distance profiles at w = A^L for every L >= 2."""
    return {"S": {0: 6, 1: L}, "g": {0: 13, 1: 2 * L - 2, 2: 1}}


def P_d(L, d, k):
    """P_d(k) = [z^k] (19+z)^(L-d)(1+59z)^d / (20^(L-d) 60^d)."""
    num = 0
    for a in range(0, min(d, k) + 1):
        b = k - a
        if 0 <= b <= L - d:
            num += comb(d, a) * 59 ** a * comb(L - d, b) * 19 ** (L - d - b)
    return Fr(num, 20 ** (L - d) * 60 ** d)


def z_mean_var(L, x):
    """Exact (E[z_x], Var[z_x]) of one read at w = A^L, z = (-1/59)^(k-K-1)
    on k > K and 0 otherwise, from the PGF identities
      E[z]   = -59^{K+1}(-1)^{K+1}[p(0)(56/59)^L - sum_{k<=K}(-1/59)^k p(k)]
      E[z^2] = 59^{2K+2}[sum_d p(d) A^(L-d) B^d - sum_{k<=K} 59^{-2k} p(k)]
    with A = 19/20 + 1/(20*59^2), B = 1/59."""
    Kx = L // 25
    prof = profiles(L)[x]
    Aq = Fr(19, 20) + Fr(1, 20 * 59 ** 2)
    Bq = Fr(1, 59)
    z0 = Fr(-1, 59)
    h = L + 6 if x == "S" else 2 * L + 12
    tail = Fr(prof.get(0, 0), h) * Fr(56, 59) ** L
    e2 = sum(Fr(prof[d], h) * Aq ** (L - d) * Bq ** d for d in prof)
    for k in range(Kx + 1):
        pk = sum(Fr(prof[d], h) * P_d(L, d, k) for d in prof)
        tail -= z0 ** k * pk
        e2 -= Fr(1, 59 ** (2 * k)) * pk
    mu = (-59) ** (Kx + 1) * tail
    e2 *= 59 ** (2 * Kx + 2)
    return mu, e2 - mu ** 2


def barrier(Lx):
    """(D^2, v, V', bound) at n = n_L."""
    n = nL(Lx)
    muS, varS = z_mean_var(Lx, "S")
    mug, varg = z_mean_var(Lx, "g")
    v = n * varg
    Vp = n * varS
    D = n * abs(muS - mug)
    if D == 0:
        return Fr(0), v, Vp, Fr(0)
    f1 = max(1 - 16 * (v + Vp) / D ** 2, Fr(0))
    f2 = max(1 - 16 * v / D ** 2, Fr(0))
    return D ** 2, v, Vp, f1 * f2


# ---------------------------------------------------------------- blocks
def block_A():
    check(nL(L) == 14720000, "[A] n_L = 4*20^4*23 = 14720000")
    check(len(S) == L + 6 and len(G) == 2 * L + 12,
          "[A] truth lengths h = L+6, m = 2L+12")
    check(K == 0, "[A] K_L = floor(L/25) = 0")
    prof = profiles(L)
    check(prof == {"S": {0: 6, 1: L}, "g": {0: 13, 1: 2 * L - 2, 2: 1}},
          "[A] exact profiles at A^L")
    for name, truth in (("S", S), ("g", G)):
        direct = {}
        m = len(truth)
        for i in range(m):
            d = sum(1 for j in range(L) if truth[(i + j) % m] != W[j])
            direct[d] = direct.get(d, 0) + 1
        check(direct == prof[name], f"[A] profile of {name} by direct window count")


def block_B():
    # P_d against an independent expansion: at an aligned site
    # Pr[Y_i != w_i] = 1/20, at an unaligned one 59/60, so
    # P_d = conv(Bin(L-d,1/20), Bin(d,59/60))
    for d in range(3):
        brute = [Fr(0)] * (L + 1)
        for a in range(L - d + 1):
            for f in range(d + 1):
                brute[a + f] += (comb(L - d, a) * Fr(1, 20) ** a * Fr(19, 20) ** (L - d - a)
                                 * comb(d, f) * Fr(59, 60) ** f * Fr(1, 60) ** (d - f))
        check(sum(brute) == 1, f"[B] the d = {d} convolution normalises")
        for k in range(L + 1):
            check(brute[k] == P_d(L, d, k),
                  f"[B] P_{d}({k}) equals the independent convolution expansion")
    lawS = {k: sum(Fr(profiles(L)["S"].get(d, 0), L + 6) * P_d(L, d, k)
                   for d in range(3)) for k in range(L + 1)}
    lawg = {k: sum(Fr(profiles(L)["g"].get(d, 0), 2 * L + 12) * P_d(L, d, k)
                   for d in range(3)) for k in range(L + 1)}
    check(sum(lawS.values()) == 1 and sum(lawg.values()) == 1,
          "[B] both per-read laws normalise")
    check(lawS == {0: Fr(1186607, 2400000), 1: Fr(264613, 600000),
                   2: Fr(24567, 400000), 3: Fr(1853, 600000),
                   4: Fr(127, 2400000)}, "[B] p_S pinned (every value)")
    check(lawg == {0: Fr(768569, 1440000), 1: Fr(8797, 24000),
                   2: Fr(66643, 720000), 3: Fr(841, 120000),
                   4: Fr(233, 1440000)}, "[B] p_g pinned (every value)")
    qS = lawS[K + 1] / sum(lawS[k] for k in range(K + 2))
    qg = lawg[K + 1] / sum(lawg[k] for k in range(K + 2))
    check(qS == Fr(2932, 6219) and qS <= Fr(1, 2), "[B] q_S pinned and <= 1/2")
    check(qg == Fr(27780, 68231) and qg <= Fr(1, 2), "[B] q_g pinned and <= 1/2")
    return lawS, lawg


def block_C(lawS, lawg):
    muS, varS = z_mean_var(L, "S")
    mug, varg = z_mean_var(L, "g")
    check(muS == Fr(216871144127, 492909600000), "[C] E_S z pinned")
    check(mug == Fr(107939770409, 295745760000), "[C] E_g z pinned")
    check(varS == Fr(60121762066880760607871, 242959873772160000000000),
          "[C] Var_S z pinned")
    check(varg == Fr(20411101865638313412719, 87465554557977600000000),
          "[C] Var_g z pinned")
    for name, law, mu in (("S", lawS, muS), ("g", lawg, mug)):
        direct = sum((Fr((-1) ** (k - K - 1), 59 ** (k - K - 1)) if k > K else Fr(0)) * p
                     for k, p in law.items())
        check(direct == mu, f"[C] PGF mean identity for {name} equals the atom sum")
    return muS, varS, mug, varg


def block_D(muS, varS, mug, varg):
    n = nL(L)
    D = n * abs(muS - mug)
    check(D == Fr(10204141390912, 9242055), "[D] mean shift D pinned")
    check(D > 0, "[D] the shift is nonzero")
    ratio2 = D ** 2 / (n * varg)
    check(ratio2 == Fr(7243443584398155547561164800, 20411101865638313412719),
          "[D] D^2/(n Var_g) pinned")
    check(ratio2 > 300000, "[D] D^2/(n Var_g) > 300000, so D/sigma_g > 547")


EXCEPTIONS = (398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576)


def block_E():
    D2, v, Vp, bound = barrier(L)
    check(D2 == Fr(104124501525723485996191744, 85415580623025),
          "[E] D^2 pinned at L = 4")
    check(v == Fr(469455342909681208492537, 136664928996840000),
          "[E] v = n Var_g pinned at L = 4")
    check(Vp == Fr(1382800527538257493981033, 379624802769000000),
          "[E] V' = n Var_S pinned at L = 4")
    check(bound == Fr(111371084562971693988165573657179952042928606241951871,
                      111386453295598674314262864886861025316570136576000000),
          "[E] the barrier bound is pinned")
    check(bound >= Fr(3, 8), "[E] E[Psi] >= 3/8 at L = 4")


def block_F():
    below = []
    for Lx in range(4, 601):
        _, _, _, b = barrier(Lx)
        if b < Fr(3, 8):
            below.append(Lx)
    check(tuple(below) == EXCEPTIONS,
          "[F] the L < 601 with bound < 3/8 are exactly the pinned fourteen")
    check(397 not in below and 398 in below and 399 not in below,
          "[F] the first exception is L = 398")
    check(419 not in below and 420 in below and 421 in below and 422 not in below,
          "[F] the exception block [420,421]")
    check(464 not in below and 465 in below and 466 not in below,
          "[F] L = 465 is an exception (it is outside the positive range)")
    check(508 not in below and 509 in below and 510 in below and 511 not in below,
          "[F] the exception block [509,510]")
    _, _, _, b600 = barrier(600)
    check(b600 >= Fr(3, 8), "[F] L = 600 is certified")
    # every exception except 465 lies in the audited (6.1)-positive range
    # [4,464] u [466,600] (anti2/anti3/anti6, imported audited); 465 is the
    # audited failure of (6.1)
    for Lx in EXCEPTIONS:
        if Lx == 465:
            continue
        check(Lx <= 464 or (466 <= Lx <= 600),
              f"[F] exception {Lx} lies in the audited positive range")


def block_G():
    D2, v, Vp, bound = barrier(L)
    check((1 - 16 * (v + Vp) / D2) * (1 - 16 * v / D2) == bound,
          "[G] base formula reproduces the bound")
    mut1 = (1 - 16 * v / D2) * (1 - 16 * v / D2)
    mut2 = (1 - 8 * (v + Vp) / D2) * (1 - 8 * v / D2)
    mut3 = (1 - 16 * (v + Vp) / D2) * (1 - 16 * v / D2) * (1 - 16 * v / D2)
    check(mut1 != bound and mut2 != bound and mut3 != bound,
          "[G] three formula mutations change the bound")
    check(mut2 > bound, "[G] the 8-instead-of-16 mutation is the optimistic one")
    # mutation of the scan: dropping one exception from the pin must fail
    check(tuple(EXCEPTIONS[:-1]) != tuple(x for x in range(4, 601)
                                         if barrier(x)[3] < Fr(3, 8)),
          "[G] the exception pin is not prefix-closed")
    # the clamped factors: at L = 4 both factors are positive
    D2, v, Vp, bound = barrier(L)
    check(1 - 16 * (v + Vp) / D2 > 0 and 1 - 16 * v / D2 > 0,
          "[G] both Chebyshev factors are positive at L = 4")
    # scan-level mutations, killed at the pinned exception L = 465:
    # dropping the clamp makes the bound cross 3/8 there.
    D2x, vx, Vpx, bx = barrier(465)
    check(bx < Fr(3, 8), "[G] L = 465 is below 3/8 in the true formula")
    unclamped = (1 - 16 * (vx + Vpx) / D2x) * (1 - 16 * vx / D2x)
    check(unclamped >= Fr(3, 8),
          "[G] mutation 'drop the clamp' crosses 3/8 at L = 465")


def block_H():
    # the mean-shift lemma on a toy: P uniform on {0,2}, P' uniform on {1,3}
    # D = |E P - E P'| = 1, v = V' = 1
    P = {0: Fr(1, 2), 2: Fr(1, 2)}
    Pp = {1: Fr(1, 2), 3: Fr(1, 2)}
    mu = sum(x * p for x, p in P.items())
    mup = sum(x * p for x, p in Pp.items())
    v = sum((x - mu) ** 2 * p for x, p in P.items())
    vp = sum((x - mup) ** 2 * p for x, p in Pp.items())
    check(abs(mu - mup) == 1 and v == 1 and vp == 1, "[H] toy moments")
    # every pair (z,z') of the coupled product has |z-z'| in {1,3} >= D/2
    pairs = [(z, z2) for z in P for z2 in Pp]
    check(all(abs(z - z2) >= Fr(1, 2) for z, z2 in pairs),
          "[H] toy distance >= D/2 on every pair")
    # the unclamped product is positive here (two negative factors), which is
    # exactly why each factor is clamped at 0 before multiplying
    check((1 - 16 * (v + vp)) * (1 - 16 * v) > 0,
          "[H] the unclamped toy product is positive but meaningless")
    check(max(1 - 16 * (v + vp), 0) * max(1 - 16 * v, 0) == 0,
          "[H] the clamped toy bound is 0 (vacuous, as it must be)")


def main():
    block_A()
    lawS, lawg = block_B()
    muS, varS, mug, varg = block_C(lawS, lawg)
    block_D(muS, varS, mug, varg)
    block_E()
    block_F()
    block_G()
    block_H()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
