#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-qpair-506.md.

Written from scratch for the o7pairaudit packet; no code is shared with
verify_506_x10_o7_qpair.py or any other 506 verifier.  Standard library
only; integers and Fractions only; no randomness; no floating point in any
decision.

Blocks:
  [A] the pair structure of S_L = A^{L+5}C and g_L = A^{L+12} C A^{L-2} C,
      by direct circular window counting for L = 2..40;
  [B] the quantile definitions at atoms and the maximal-witness logic,
      including an exact counterexample to Lemma 3.1's joint conclusion
      and the K = 20 toy of the tq note;
  [C] the per-read moments of z by a full read-law route (coefficient
      recurrence from the ODE of (19+z)^(L-d)(1+59z)^d), cross-checked
      against the PGF identities of Lemma 4.2;
  [D] the mean-shift barrier at pinned L;
  [E] the exact scan L = 4..600 and its exception tuple;
  [F] the failed-approach pins (mean shift, exact barrier at L = 4);
  [G] a spot check of the surviving Theorem M0-6 certificate.

Usage: python3 verify_506_x10_o7_qpair_audit.py [--long]
"""
import sys
from fractions import Fraction as Fr
from math import comb

sys.set_int_max_str_digits(2_000_000)

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL (%d checks so far): %s" % (CHECKS - 1, msg))


# ------------------------------------------------------------------ the pair
def truth(name, L):
    if name == "S":
        return "A" * (L + 5) + "C"
    return "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def window_counts(t, L):
    """Circular width-L window multiplicities of a truth t."""
    m = len(t)
    cnt = {}
    for i in range(m):
        w = "".join(t[(i + j) % m] for j in range(L))
        cnt[w] = cnt.get(w, 0) + 1
    return cnt


def distance_profile(t, w):
    """Start-distance profile: how many starts of t give a window at
    Hamming distance d from w."""
    m, L = len(t), len(w)
    prof = {}
    for i in range(m):
        d = sum(1 for j in range(L) if t[(i + j) % m] != w[j])
        prof[d] = prof.get(d, 0) + 1
    return prof


def nL(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def block_A():
    for L in range(2, 41):
        S, G = truth("S", L), truth("g", L)
        h, m = len(S), len(G)
        check(m == 2 * h, f"[A] m = 2h at L = {L}")
        cS, cG = window_counts(S, L), window_counts(G, L)
        check(sum(cS.values()) == h and sum(cG.values()) == m,
              f"[A] the window counts sum to the truth length at L = {L}")
        single = {"A" * j + "C" + "A" * (L - 1 - j) for j in range(L)}
        check(set(cS) == single | {"A" * L},
              f"[A] T(S) = A^L plus the L single-C windows at L = {L}")
        check(set(cG) == set(cS) | {"C" + "A" * (L - 2) + "C"},
              f"[A] T(g) = T(S) plus exactly C A^(L-2) C at L = {L}")
        check(cS["A" * L] == 6, f"[A] D_A^L(S) = 6 at L = {L}")
        for j in range(L):
            check(cS["A" * j + "C" + "A" * (L - 1 - j)] == 1,
                  f"[A] D_wj(S) = 1 at L = {L}, j = {j}")
        check(cG["A" * L] == 13, f"[A] D_A^L(g) = 13 at L = {L}")
        for j in range(1, L - 1):
            check(cG["A" * j + "C" + "A" * (L - 1 - j)] == 2,
                  f"[A] D_wj(g) = 2 at L = {L}, j = {j}")
        check(cG["C" + "A" * (L - 1)] == 1 and cG["A" * (L - 1) + "C"] == 1,
              f"[A] the two end windows have D = 1 under g at L = {L}")
        check(cG["C" + "A" * (L - 2) + "C"] == 1,
              f"[A] D_CA^(L-2)C(g) = 1 at L = {L}")
        check(distance_profile(S, "A" * L) == {0: 6, 1: L},
              f"[A] S profile at A^L is (6,L) at L = {L}")
        check(distance_profile(G, "A" * L) == {0: 13, 1: 2 * L - 2, 2: 1},
              f"[A] g profile at A^L is (13,2L-2,1) at L = {L}")
        pS = {w: Fr(c, h) for w, c in cS.items()}
        pG = {w: Fr(c, m) for w, c in cG.items()}
        check(pG["A" * L] - pS["A" * L] == Fr(1, m),
              f"[A] p_g - p_S = +1/m at A^L, L = {L}")
        for j in range(1, L - 1):
            w = "A" * j + "C" + "A" * (L - 1 - j)
            check(pG[w] - pS[w] == 0, f"[A] p_g - p_S = 0 at w_{j}, L = {L}")
        for w in ("C" + "A" * (L - 1), "A" * (L - 1) + "C"):
            check(pG[w] - pS[w] == -Fr(1, m),
                  f"[A] p_g - p_S = -1/m at the end window, L = {L}")
        check(pS.get("C" + "A" * (L - 2) + "C", Fr(0)) == 0
              and pG["C" + "A" * (L - 2) + "C"] == Fr(1, m),
              f"[A] the extra window has p_S = 0, p_g = 1/m, L = {L}")


# ------------------------------------------------- quantiles and the reduction
def tail_scalar(law, ell):
    return sum((p for x, p in law.items() if x >= ell), Fr(0))


def quantile_scalar(law, b):
    """max{ell : Pr[X >= ell] >= b}; attained at an atom when it exists."""
    best = None
    for a in sorted(law):
        if tail_scalar(law, a) >= b:
            best = a
    return best


def tail_joint(law, ell):
    return sum((p for xs, p in law.items()
                if all(x >= e for x, e in zip(xs, ell))), Fr(0))


def marginals(law, dim):
    out = [dict() for _ in range(dim)]
    for xs, p in law.items():
        for i, x in enumerate(xs):
            out[i][x] = out[i].get(x, Fr(0)) + p
    return out


def block_B():
    # a scalar law with an atom exactly at the 7/8 threshold: u = 0, not 1
    X = {0: Fr(7, 8), -1: Fr(1, 8)}
    check(quantile_scalar(X, Fr(7, 8)) == 0, "[B] quantile at an atom: u = 0")
    check(tail_scalar(X, 0) == Fr(7, 8) and tail_scalar(X, 1) < Fr(7, 8),
          "[B] the maximum is attained and has tail >= 7/8")
    check(quantile_scalar({-2: Fr(1, 2), 5: Fr(1, 2)}, Fr(3, 4)) == -2,
          "[B] quantile at an atom for a two-point law")
    # Lemma 3.1's joint conclusion is false for a general law: a coordinatewise
    # down-set need not contain its coordinatewise supremum
    P = {(0, 0): Fr(3, 4), (1, -1): Fr(1, 8), (-1, 1): Fr(1, 8)}
    marg = marginals(P, 2)
    ellstar = tuple(quantile_scalar(marg[i], Fr(7, 8)) for i in range(2))
    check(ellstar == (0, 0), "[B] counterexample: ell* = (0,0)")
    check(tail_joint(P, (-1, -1)) == 1, "[B] counterexample: ell = (-1,-1) in U")
    check(tail_joint(P, ellstar) == Fr(3, 4),
          "[B] counterexample: Pr_g[A >= ell*] = 3/4 < 7/8")
    check(all(e >= l for e, l in zip(ellstar, (-1, -1))),
          "[B] counterexample: ell* >= ell still holds")
    # the K = 20 toy of the tq note
    Xt = {i: Fr(7, 80) for i in range(1, 11)}
    Xt[Fr(-77, 2)] = Fr(1, 8)
    check(sum(Xt.values()) == 1, "[B] toy: normalised")
    check(sum(x * p for x, p in Xt.items()) == 0, "[B] toy: mean 0")
    check(max(Xt.values()) == Fr(1, 8), "[B] toy: max atom 1/8")
    K = 20
    g_law = {(x,) * K: p for x, p in Xt.items()}
    s_law = {}
    for x, p in Xt.items():
        xs = tuple(x + w for w in range(K))
        s_law[xs] = s_law.get(xs, Fr(0)) + p
    ellstar = tuple(quantile_scalar(marginals(g_law, K)[i], Fr(7, 8))
                    for i in range(K))
    check(all(e == 1 for e in ellstar), "[B] toy: ell* = 1 at every coordinate")
    joint_s = tail_joint(s_law, ellstar)
    check(joint_s == Fr(7, 8),
          "[B] toy: Pr_S[A >= ell*] = 7/8, so (MW)'s antecedent is FALSE")
    check(joint_s > Fr(1, 8),
          "[B] toy: at ell* it does NOT violate (MW) (contrary to the note)")
    marg_s = [tail_scalar(marginals(s_law, K)[i], ellstar[i]) for i in range(K)]
    check(min(marg_s) == Fr(7, 8), "[B] toy: every S-marginal at ell* is 7/8")
    # at the box's own lower side ell_w = p_g(w) - tau_w = -10 the toy does
    # show the negative dependence: all marginals 7/8 but the box has mass 0
    ell_box = (-10,) * K
    check(min(tail_scalar(marginals(s_law, K)[i], ell_box[i])
              for i in range(K)) == Fr(7, 8),
          "[B] toy: every S-marginal at the box side is 7/8")
    box_s = sum((p for xs, p in s_law.items()
                 if all(-10 <= x <= 10 for x in xs)), Fr(0))
    check(box_s == 0, "[B] toy: the box itself has S-mass 0")


# ------------------------------------------------------------ read-law moments
def qcoeff(L, d):
    """Exact coefficients of (19+z)^(L-d) (1+59z)^d, from
    (19+z)(1+59z) Q' = [(L+1120d) + 59L z] Q:
    19(k+1) q_{k+1} = (L+1120d-1122k) q_k + 59(L-k+1) q_{k-1}."""
    q = [0] * (L + 1)
    q[0] = 19 ** (L - d)
    if L >= 1:
        if L == d:
            q[1] = 59 * L
        else:
            q[1] = (L + 1120 * d) * 19 ** (L - d - 1)
    for k in range(1, L):
        num = (L + 1120 * d - 1122 * k) * q[k] + 59 * (L - k + 1) * q[k - 1]
        check(num % (19 * (k + 1)) == 0,
              f"[C] the recurrence divides exactly at L = {L}, d = {d}, k = {k}")
        q[k + 1] = num // (19 * (k + 1))
    return q


def qcoeff_direct(L, d):
    q = [0] * (L + 1)
    for a in range(L - d + 1):
        for f in range(d + 1):
            q[a + f] += comb(L - d, a) * 19 ** (L - d - a) * comb(d, f) * 59 ** f
    return q


def profile(name, L):
    if name == "S":
        return {0: 6, 1: L}, L + 6
    return {0: 13, 1: 2 * L - 2, 2: 1}, 2 * L + 12


def moments_full_law(L, name):
    """(E[z], Var[z]) for one read at w = A^L, from the complete read law."""
    prof, h = profile(name, L)
    K = L // 25
    mu = Fr(0)
    e2 = Fr(0)
    for d, c in prof.items():
        q = qcoeff(L, d)
        den = 20 ** (L - d) * 60 ** d
        s1 = 0
        s2 = 0
        for k in range(K + 1, L + 1):
            sgn = -1 if (k - K - 1) % 2 else 1
            s1 += sgn * q[k] * 59 ** (L - k)
            s2 += q[k] * 59 ** (2 * (L - k))
        mu += Fr(c, h) * Fr(s1, den * 59 ** (L - K - 1))
        e2 += Fr(c, h) * Fr(s2, den * 59 ** (2 * (L - K - 1)))
    return mu, e2 - mu * mu


def P_d(L, d, k):
    num = 0
    for f in range(0, min(d, k) + 1):
        a = k - f
        if 0 <= a <= L - d:
            num += comb(d, f) * 59 ** f * comb(L - d, a) * 19 ** (L - d - a)
    return Fr(num, 20 ** (L - d) * 60 ** d)


def pgf_moments(L, name):
    """Lemma 4.2's closed forms, implemented independently."""
    prof, h = profile(name, L)
    K = L // 25
    A = Fr(19, 20) + Fr(1, 20 * 59 ** 2)
    B = Fr(1, 59)
    mu = Fr(-59) ** (K + 1) * (
        Fr(prof.get(0, 0), h) * Fr(56, 59) ** L
        - sum(Fr(-1, 59) ** k * sum(Fr(prof[d], h) * P_d(L, d, k)
                                   for d in prof) for k in range(K + 1)))
    e2 = 59 ** (2 * K + 2) * (
        sum(Fr(prof[d], h) * A ** (L - d) * B ** d for d in prof)
        - sum(Fr(1, 59) ** (2 * k) * sum(Fr(prof[d], h) * P_d(L, d, k)
                                       for d in prof)
              for k in range(K + 1)))
    return mu, e2 - mu ** 2


def block_C():
    for L in range(2, 9):
        for d in range(0, min(3, L) + 1):
            check(qcoeff(L, d) == qcoeff_direct(L, d),
                  f"[C] the recurrence equals the direct expansion, L = {L}, d = {d}")
    for L in range(2, 13):
        for name in ("S", "g"):
            prof, h = profile(name, L)
            law = {}
            for d, c in prof.items():
                q = qcoeff(L, d)
                for k in range(L + 1):
                    law[k] = law.get(k, Fr(0)) + Fr(c, h) * Fr(q[k], 20 ** (L - d) * 60 ** d)
            check(sum(law.values()) == 1,
                  f"[C] the read law normalises at L = {L}, {name}")
    for L in (2, 3, 4, 5, 10, 100, 398, 600):
        for name in ("S", "g"):
            mu, var = moments_full_law(L, name)
            mu2, var2 = pgf_moments(L, name)
            check(mu == mu2 and var == var2,
                  f"[C] the PGF identities equal the full-law moments at L = {L}, {name}")
            check(var >= 0, f"[C] the variance is nonnegative at L = {L}, {name}")


# ----------------------------------------------------------------- the barrier
def barrier(L):
    """(D^2, v, V', bound) at n = n_L, with D = n|E_g z - E_S z|,
    v = n Var_g z, V' = n Var_S z."""
    n = nL(L)
    muS, varS = moments_full_law(L, "S")
    mug, varg = moments_full_law(L, "g")
    v = n * varg
    Vp = n * varS
    D = n * abs(muS - mug)
    if D == 0:
        return Fr(0), v, Vp, Fr(0)
    f1 = max(1 - 16 * (v + Vp) / D ** 2, Fr(0))
    f2 = max(1 - 16 * v / D ** 2, Fr(0))
    return D ** 2, v, Vp, f1 * f2


EXCEPTIONS = (398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576)


def block_D():
    D2, v, Vp, bound = barrier(4)
    check(D2 == Fr(104124501525723485996191744, 85415580623025),
          "[D] D^2 pinned at L = 4")
    check(v == Fr(469455342909681208492537, 136664928996840000),
          "[D] v = n Var_g pinned at L = 4")
    check(Vp == Fr(1382800527538257493981033, 379624802769000000),
          "[D] V' = n Var_S pinned at L = 4")
    check(bound == Fr(111371084562971693988165573657179952042928606241951871,
                      111386453295598674314262864886861025316570136576000000),
          "[D] the barrier bound pinned at L = 4")
    check(bound >= Fr(3, 8), "[D] the bound is >= 3/8 at L = 4")
    check(barrier(398)[3] == 0, "[D] L = 398 is an exception (bound 0)")
    check(barrier(420)[3] < Fr(3, 8) and barrier(421)[3] < Fr(3, 8)
          and barrier(419)[3] >= Fr(3, 8) and barrier(422)[3] >= Fr(3, 8),
          "[D] the exception block [420,421] is exact")
    check(barrier(465)[3] < Fr(3, 8),
          "[D] L = 465 is an exception")
    check(barrier(600)[3] >= Fr(3, 8), "[D] L = 600 is certified")


def block_E():
    below = tuple(L for L in range(4, 601) if barrier(L)[3] < Fr(3, 8))
    check(below == EXCEPTIONS,
          "[E] the L in [4,600] with bound < 3/8 are exactly the fourteen")
    check(len(below) == 14, "[E] exactly fourteen exceptions")
    check(601 - 4 - len(below) == 583, "[E] 583 non-exceptions")
    for L in EXCEPTIONS:
        check(barrier(L)[3] < Fr(3, 8), f"[E] exception {L} is < 3/8")
    for L in (4, 100, 300, 397, 399, 465 - 1, 466, 600):
        if L not in EXCEPTIONS:
            check(barrier(L)[3] >= Fr(3, 8), f"[E] non-exception {L} is >= 3/8")
    pos = [L for L in EXCEPTIONS if L <= 464 or (466 <= L <= 600)]
    check(len(pos) == 13, "[E] thirteen exceptions lie in the positive range")


def block_F():
    n = nL(4)
    muS, varS = moments_full_law(4, "S")
    mug, varg = moments_full_law(4, "g")
    D = n * abs(muS - mug)
    ratio = D ** 2 / (n * varg)
    check(ratio == Fr(7243443584398155547561164800, 20411101865638313412719),
          "[F] D^2/(n Var_g) pinned")
    check(ratio > 547 ** 2, "[F] D/sigma_g > 547")
    check(ratio > 595 ** 2, "[F] D/sigma_g > 595")
    check(ratio < 596 ** 2, "[F] D/sigma_g < 596 (so 'about 596' is a rounding)")
    bound = barrier(4)[3]
    check(bound >= Fr(999, 1000), "[F] the exact L = 4 barrier is 0.9998...")
    check(Fr(44, 1000) < Fr(3, 8) and Fr(3, 8) < bound,
          "[F] the spurious 0.044 bound is contradicted by the exact one")
    # the clamp is active at L = 465: the unclamped product crosses 3/8
    D2, v, Vp, b = barrier(465)
    check(b < Fr(3, 8), "[F] L = 465 is below 3/8 with the clamp")
    check((1 - 16 * (v + Vp) / D2) * (1 - 16 * v / D2) >= Fr(3, 8),
          "[F] the unclamped product crosses 3/8 at L = 465")


# ------------------------------------ spot check of the Theorem M0-6 certificate
def m0_certificate(L):
    K = L // 25
    j = K + 1
    T = P_d(L, 0, j)
    G = []
    for d in range(3):
        if d == 0:
            R = Fr(1)
        elif d == 1:
            R = Fr(L - j, 19 * L) + Fr(59 * j, L)
        else:
            R = (Fr((L - j) * (L - j - 1), 361 * L * (L - 1))
                 + Fr(2 * 59 * j * (L - j), 19 * L * (L - 1))
                 + Fr(59 ** 2 * j * (j - 1), L * (L - 1)))
        check(R / 3 ** d == P_d(L, d, j) / T,
              f"[G] G_{d} = R_{d}/3^{d} at L = {L}")
        G.append(R / 3 ** d)
    Gmin = min(G)
    n = nL(L)
    found = None
    for i in range(1, 500):
        s = Fr(i, 1000)
        if 333 * s * s * n * T * Gmin >= 212:
            found = i
            break
    check(found is not None, f"[G] a grid s exists at L = {L}")
    s = Fr(found, 1000)
    check(s < Fr(1, 2), f"[G] s < 1/2 at L = {L}")
    check((1 + Fr(120, L) * Fr(103, 100) * n * T)
          * (Fr(102, 100) * s + Fr(1, 1000)) < Fr(3, 8),
          f"[G] the repaired certificate holds at L = {L}")
    return s


def block_G(long):
    values = [40000, 46000] + ([40025, 40026, 41000, 44500] if long else [])
    for L in values:
        m0_certificate(L)
    if long:
        # the certificate fails at 39000 and 47000 even at the smallest grid s
        # above the optimal real s (the final expression increases in s)
        for L in (39000, 47000):
            K = L // 25
            j = K + 1
            T = P_d(L, 0, j)
            G = []
            for d in range(3):
                if d == 0:
                    R = Fr(1)
                elif d == 1:
                    R = Fr(L - j, 19 * L) + Fr(59 * j, L)
                else:
                    R = (Fr((L - j) * (L - j - 1), 361 * L * (L - 1))
                         + Fr(2 * 59 * j * (L - j), 19 * L * (L - 1))
                         + Fr(59 ** 2 * j * (j - 1), L * (L - 1)))
                G.append(R / 3 ** d)
            Gmin = min(G)
            n = nL(L)
            i = 1
            while 333 * Fr(i, 1000) ** 2 * n * T * Gmin < 212:
                i += 1
            check((1 + Fr(120, L) * Fr(103, 100) * n * T)
                  * (Fr(102, 100) * Fr(i, 1000) + Fr(1, 1000)) >= Fr(3, 8),
                  f"[G] the certificate fails at L = {L}")


def main():
    long = "--long" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G(long)
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
