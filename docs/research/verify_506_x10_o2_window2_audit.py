#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o2-window2-506.md
(#506 milestone 2, O2/E13, exactly epsilon = 1/20).

Written for the audit; it shares no code with the packet verifier
verify_506_x10_o2_window2.py.  Standard library only, exact int/Fraction
arithmetic, certified rational intervals with explicit remainder bounds for
every irrational constant, no floating point in any decision, no randomness,
every block failure fatal, the total count pinned.

Blocks:
  A  the certified constants (alpha, phi*, mu0, ln 2, c*) and the window;
  B  the sharp maximum at instances of the audit's own;
  C  the codebook model: R_x/sum R is the posterior (brute force), the note's
     displayed P(T | x*) factorization is false, and Lemma 2.3 (success =
     E[R_{x*}/sum R]) is false;
  D  the Chebyshev factor 4/(h beta) and the one-hit mass at the sharp scale;
  E  the separated-set limit constant (0.117, 0.119) and the product formula;
  F  the cluster count (exact value of the displayed formula), the exact
     hypergeometric expectation at a small instance, and the near-cluster size;
  G  a black-box mutation matrix over the packet verifier (it is executed,
     never imported or edited in place).
"""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

CHECKS = 0


def check(cond, what):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + what)
    CHECKS += 1


def expect_fail(fn, what):
    try:
        fn()
    except AssertionError:
        check(True, "expected failure: " + what)
        return
    raise AssertionError("expected failure did not happen: " + what)


# ------------------------------------------------------------------ intervals
# A certified interval is a pair (lo, hi) of Fractions, lo <= hi.

def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def mul(a, b):
    cand = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(cand), max(cand))


def div(a, b):
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("interval contains zero")
    cand = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    return (min(cand), max(cand))


def power(a, k):
    r = (F(1), F(1))
    base = a
    while k:
        if k & 1:
            r = mul(r, base)
        base = mul(base, base)
        k >>= 1
    return r


def ceil_fr(x):
    return -((-x.numerator) // x.denominator)


def atanh_series(t, terms):
    """Partial sum of atanh(t) and a rigorous remainder bound, 0 < t <= 1/3."""
    s = F(0)
    for k in range(terms):
        s += t ** (2 * k + 1) / (2 * k + 1)
    rem = t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return s, rem


def ln2_bounds(terms=90):
    # ln 2 = ln(3/2) + ln(4/3) = 2 atanh(1/5) + 2 atanh(1/7)
    s5, r5 = atanh_series(F(1, 5), terms)
    s7, r7 = atanh_series(F(1, 7), terms)
    return (2 * (s5 + s7), 2 * (s5 + r5 + s7 + r7))


def exp_pos(x, terms):
    """Taylor partial sum and rigorous tail bound for e^x, x >= 0.

    The tail is bounded by t_N / (1 - x/(N+1)) when x < N+1.
    """
    assert x >= 0
    s = F(0)
    t = F(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    assert x < terms + 1
    return s, s + t / (1 - x / (terms + 1))


def exp_lo(x, terms=80):
    if x >= 0:
        return exp_pos(x, terms)[0]
    return 1 / exp_pos(-x, terms)[1]


def exp_hi(x, terms=80):
    if x >= 0:
        return exp_pos(x, terms)[1]
    return 1 / exp_pos(-x, terms)[0]


def ln_one_plus_ratio(u, terms=90):
    """Certified ln(u) for u > 0 by scaling into [1,2) and atanh."""
    assert u > 0
    k = 0
    v = u
    while v >= 2:
        v /= 2
        k += 1
    while v < 1:
        v *= 2
        k -= 1
    t = (v - 1) / (v + 1)
    s, r = atanh_series(t, terms)
    lo2, hi2 = ln2_bounds()
    lo_v, hi_v = 2 * s, 2 * (s + r)
    if k >= 0:
        return (lo_v + k * lo2, hi_v + k * hi2)
    return (lo_v + k * hi2, hi_v + k * lo2)


def ln_iv(a):
    a = (F((a[0].numerator * 10 ** 9) // a[0].denominator, 10 ** 9),
         F(-((-a[1].numerator * 10 ** 9) // a[1].denominator), 10 ** 9))
    return (ln_one_plus_ratio(a[0])[0], ln_one_plus_ratio(a[1])[1])


def exp_iv(a):
    a = (F((a[0].numerator * 10 ** 9) // a[0].denominator, 10 ** 9),
         F(-((-a[1].numerator * 10 ** 9) // a[1].denominator), 10 ** 9))
    return (exp_lo(a[0]), exp_hi(a[1]))


# ------------------------------------------------------------------ constants
LN2 = ln2_bounds()
LN4 = (2 * LN2[0], 2 * LN2[1])
ALPHA = div(ln_iv((F(20, 19), F(20, 19))), LN4)


def phi_iv(alpha):
    one_m = (1 - alpha[1], 1 - alpha[0])
    g = add(mul(alpha, ln_iv(alpha)), mul(one_m, ln_iv(one_m)))
    return exp_iv(g)


PHI = phi_iv(ALPHA)
MU_LO, MU_HI = F(83917, 50000), F(83918, 50000)


def one_plus_mu_times_exp_minus(mu):
    return mul((1 + mu, 1 + mu), exp_iv((-mu, -mu)))


def cstar_base(alpha):
    return div(alpha, (1 - alpha[1], 1 - alpha[0]))


def main():
    # ================================================ A: certified constants
    check(20 ** 1000 > 4 ** 37 * 19 ** 1000, "alpha > 37/1000")
    check(20 ** 27 < 4 * 19 ** 27, "alpha < 1/27")
    check(20 ** 28 > 4 * 19 ** 28, "alpha > 1/28")
    check(F(37, 1000) < ALPHA[0] and ALPHA[1] < F(1, 27), "alpha in (37/1000, 1/27)")
    check(F(853, 1000) < PHI[0] and PHI[1] < F(854, 1000), "0.853 < phi* < 0.854")
    check(one_plus_mu_times_exp_minus(MU_LO)[0] > F(1, 2),
          "mu0 lower pin: (1+mu)e^{-mu} > 1/2 at 1.67834")
    check(one_plus_mu_times_exp_minus(MU_HI)[1] < F(1, 2),
          "mu0 upper pin: (1+mu)e^{-mu} < 1/2 at 1.67836")
    check(F(693, 1000) < LN2[0] and LN2[1] < F(694, 1000), "0.693 < ln 2 < 0.694")
    base = cstar_base(ALPHA)
    check(base[0] > F(1, 27) and base[1] < F(1, 26), "4^{-c*} = alpha/(1-alpha) in (1/27, 1/26)")
    check(4 ** 47 < 26 ** 20, "4^{47/20} < 26")
    check(27 ** 5 < 4 ** 12, "27 < 4^{12/5}")
    cstar = div(ln_iv(base), LN4)  # c* = log_4((1-alpha)/alpha) = -log_4(base)
    check(F(47, 20) < -cstar[1] and -cstar[0] < F(12, 5), "47/20 < c* < 12/5")
    check(div(PHI, (MU_LO, MU_HI))[0] > F(508, 1000), "phi*/mu0 > 0.508")
    check(div(PHI, (MU_LO, MU_HI))[1] < F(509, 1000), "phi*/mu0 < 0.509")
    check(div(PHI, LN2)[1] < F(1233, 1000), "phi*/ln 2 < 1.233")
    check(div(PHI, LN2)[0] > F(1229, 1000), "phi*/ln 2 > 1.229")
    check(div((MU_LO, MU_HI), LN2)[1] < F(2422, 1000), "mu0/ln 2 < 2.422")
    # separated-set limit (phi*/mu0) e^{mu0} (4^{-c*})^{1-alpha}
    expo = (1 - ALPHA[1], 1 - ALPHA[0])
    powr = exp_iv(mul(expo, ln_iv(base)))
    sep = mul(mul(div(PHI, (MU_LO, MU_HI)), exp_iv((MU_LO, MU_HI))), powr)
    check(F(117, 1000) < sep[0] and sep[1] < F(119, 1000),
          "separated-set constant in (0.117, 0.119)")

    # ============================================== B: the sharp maximum
    for s in (18, 27, 40, 64):
        vals = {x: F(19, 20) ** x / (s + x + F(4) ** (-x)) for x in range(-s, s + 2)}
        best = max(vals, key=lambda x: vals[x])
        sa = exp_iv(mul(ALPHA, ln_iv((F(s), F(s)))))
        # M(4^s) = h^{-alpha} s^{alpha-1} max_x vals[x]; the theorem's error is
        # O(log s/s), so the max is pinned within 3/s.
        check(vals[best] <= PHI[1] * sa[1] / s * (1 + F(3, s)),
              f"maximum <= phi* s^(alpha-1) (1+3/s) at s={s}")
        check(vals[best] >= PHI[0] * sa[0] / s * (1 - F(3, s)),
              f"maximum >= phi* s^(alpha-1) (1-3/s) at s={s}")
        k = 0
        while 4 ** (k + 1) <= s:
            k += 1
        check(-k + 1 <= best <= -k + 4,
              f"integer maximizer near -log_4 s + c* at s={s} (got x={best})")

    # ============================================== C: the codebook model
    SIG = 4

    def K(a, b):
        return F(19, 20) if a == b else F(1, 60)

    def enumerate_cb(h, d, m, queries):
        """Return (P(A|x*) per transcript, R_x per transcript, success, rxs).

        Exact enumeration of Definition 2.1 with x* uniform.
        """
        blocks = list(product(range(SIG), repeat=d))
        post = {}
        for z in blocks:
            pr = F(1)
            for p in range(d):
                pr *= K(m[p], z[p])
            post[z] = pr
        unif = F(1, SIG ** d)
        pt = [dict() for _ in range(h)]
        wsum = {}
        for xstar in range(h):
            for zs in product(blocks, repeat=h):
                pr = post[zs[xstar]]
                for y in range(h):
                    if y != xstar:
                        pr *= unif
                if pr == 0:
                    continue
                A = []
                for (P, w) in queries:
                    A.append(tuple(y for y in range(h)
                                   if all(zs[y][P[j]] == w[j] for j in range(len(P)))))
                A = tuple(A)
                pt[xstar][A] = pt[xstar].get(A, F(0)) + pr
                if A not in wsum:
                    R = {}
                    for x in range(h):
                        r = F(1)
                        for idx, (P, w) in enumerate(queries):
                            beta = F(1, SIG ** len(P))
                            lam = F(1)
                            for j in range(len(P)):
                                lam *= K(m[P[j]], w[j])
                            rho = lam * (1 - beta) / ((1 - lam) * beta)
                            if x in A[idx]:
                                r *= rho
                        R[x] = r
                    wsum[A] = R
        success = F(0)
        rxs = F(0)
        for A, R in wsum.items():
            tot = sum(R.values())
            pa = F(0)
            for x in range(h):
                pa += F(1, h) * pt[x].get(A, F(0))
            success += pa * max(R.values()) / tot
            rxs += pa * sum((R[x] / tot) ** 2 for x in range(h))
        return pt, wsum, success, rxs

    # posterior R_x/sum R against brute force, at an instance of the audit's own
    pt, wsum, success, rxs = enumerate_cb(4, 2, (0, 1), [((0,), (0,))])
    for A, R in wsum.items():
        tot = sum(R.values())
        pa = sum(F(1, 4) * pt[x].get(A, F(0)) for x in range(4))
        check(all(pt[x].get(A, F(0)) * F(1, 4) == pa * R[x] / tot for x in range(4)),
              f"posterior identity at transcript {A}")
    # the note's displayed factorization P(T|x*) = P(m) Xi R_x is false:
    # h=2, d=1, m=(0,), P={0}, w=(0,), A={0}
    pt2, wsum2, _, _ = enumerate_cb(2, 1, (0,), [((0,), (0,))])
    A0 = ((0,),)
    R0 = wsum2[A0]
    xi = (F(1, 4) * F(3, 4))
    check(pt2[0][A0] == F(57, 80), "exact P(A={0} | x*=0) = 57/80")
    check(pt2[0][A0] != xi * R0[0], "the displayed P(T|x*) factorization fails at x*=0")
    check(pt2[1][A0] != xi * R0[1], "the displayed P(T|x*) factorization fails at x*=1")
    # Lemma 2.3 is false: success (argmax) != E[R_{x*}/sum R]
    check(success == F(419, 640), "exact success 419/640 at (h,d)=(4,2)")
    check(rxs == F(157459, 249400), "exact E[R_x*/sum R] 157459/249400 at (h,d)=(4,2)")
    check(success != rxs, "Lemma 2.3 (success = E[R_x*/sum R]) is false")
    pt3, wsum3, success3, rxs3 = enumerate_cb(2, 1, (0,), [((0,), (0,))])
    check(success3 == F(17, 20) and rxs3 == F(243, 290),
          "Lemma 2.3 counterexample at h=2, d=1: 17/20 against 243/290")
    check(success3 != rxs3, "Lemma 2.3 is false at h=2, d=1")

    # ============================================== D: the Chebyshev factor
    for h, beta in ((1200, F(1, 300)), (4000, F(1, 1000)), (10 ** 6, F(1, 10 ** 5))):
        check(h * beta >= 4, "grid point has h beta >= 4")
        check((h - 1) * beta * (1 - beta) * h <= 4 * (F(h, 2) - 1) ** 2,
              f"Chebyshev ratio <= 4/(h beta) at h={h}")
    hh = 1200
    ratio = (hh - 1) * (1 - F(1, hh)) / ((F(hh, 2) - 1) ** 2 * F(1, hh))
    check(ratio == 4 * F(hh - 1, hh - 2) ** 2 and ratio > 4,
          "at h=1200, beta=1/1200 the exact ratio exceeds 4/(h beta)")
    # at the sharp normalization h beta = s 4^{-c*}, 4^{c*} in (26,27)
    check(6 * 27 / 262 < F(500, 559),
          "6/(h beta) < 0.894 at s=262 (against Theorem 4.2's 0.894)")

    # ============================================== E: product formula
    # overlapping query positions: the exact expectation is not the product
    # P_1 = {0}, P_2 = {0,1}: y in A_1 iff z_y[0] = 0, y in A_2 iff z_y = (0,0)
    r1 = F(57)
    q2, b2 = F(19, 20) ** 2, F(1, 16)
    r2 = q2 * (1 - b2) / ((1 - q2) * b2)
    exact = F(1, 16) * r1 * r2 + F(3, 16) * r1 + F(12, 16)
    formula = (1 + (r1 - 1) * F(1, 4)) * (1 + (r2 - 1) * b2)
    check(exact != formula,
          "the product formula for E[prod rho_i] needs disjoint positions")

    # ============================================== F: cluster and overlap counts
    L = 400
    cluster = sum((F(1) - F(3 * j, 2 * (L - 2))) ** 6 for j in range(1, L - 1))
    check(cluster == F(48204694267564097, 1278278045691904),
          "the displayed cluster formula has the pinned exact value")
    check(cluster > 37, "cluster formula value exceeds 37")
    d, p, E = 4, 2, 2
    from math import comb
    hyper = sum(F(comb(E, k) * comb(d - E, p - k), comb(d, p)) * F(1, 4) ** k
                for k in range(0, p + 1))
    check(hyper == F(11, 32), "exact hypergeometric expectation 11/32 at d=4, p=2, j=1")
    check((1 - F(3, 4) * F(E, d)) ** p == F(25, 64),
          "the with-replacement formula gives 25/64 at the same instance")
    check(hyper != (1 - F(3, 4) * F(E, d)) ** p,
          "the random-P identity is not exact for a uniform subset")
    near = 2 * (L - 3) + 1
    check(near == 795, "indices at distance < L-2 number 2L-5 = 795")
    check(2 * (L - 2) == 796, "the note's 2(L-2) is 796 (an off-by-one)")
    check(near != 2 * (L - 2), "Near(x*) is not 2(L-2)")

    # ============================================== G: mutation matrix
    packet = Path(__file__).resolve().parent / "verify_506_x10_o2_window2.py"
    src = packet.read_text()
    mutations = [
        ("PINNED", "PINNED = 217", "PINNED = 216", "killed"),
        ("phi_floor", "PHI_LO / MU0_HI > F(508, 1000)", "PHI_LO / MU0_HI > F(509, 1000)", "killed"),
        ("window_hi", "PHI_HI / LN2_LO < F(1232, 1000)", "PHI_HI / LN2_LO < F(1231, 1000)", "killed"),
        ("mu_swap", "MU0_LO, MU0_HI = F(167834, 100000), F(167835, 100000)",
         "MU0_LO, MU0_HI = F(167835, 100000), F(167834, 100000)", "killed"),
        ("ln2_pin", "F(693, 1000) < LN2_LO", "F(694, 1000) < LN2_LO", "killed"),
        ("alpha_power", "4 ** 1000 * 19 ** 27027 < 20 ** 27027",
         "4 ** 1000 * 19 ** 27027 > 20 ** 27027", "killed"),
        ("cluster_pin", "F(48204694267564097, 1278278045691904)",
         "F(48204694267564097, 1278278045691905)", "killed"),
        ("cluster_gt", "cluster > 37", "cluster > 38", "killed"),
        ("separated_count", "((h - 2 * L) // L == 1", "((h - 2 * L) // L == 2", "killed"),
        ("block_count", "h // L == 3", "h // L == 2", "killed"),
        ("rho_statement", "rho = lam * (1 - beta) / ((1 - lam) * beta)", "rho = lam / beta", "killed"),
        ("kernel_statement", "return F(19, 20) if a == b else F(1, 60)",
         "return F(19, 21) if a == b else F(1, 60)", "killed"),
        ("count_assertion", "assert CHECKS == PINNED", "assert True", "survived"),
        ("window_slack", "PHI_LO / MU0_HI > F(508, 1000)", "PHI_LO / MU0_HI > F(500, 1000)", "survived"),
        ("chebyshev_slack", "check(hb > 4", "check(hb > 3", "survived"),
        ("efficiency_slack", "check(vals[x] <= PHI_HI * SA[1] / s",
         "check(vals[x] <= 2 * PHI_HI * SA[1] / s", "survived"),
    ]
    with tempfile.TemporaryDirectory() as td:
        baseline = subprocess.run([sys.executable, str(packet)], capture_output=True,
                                  text=True, cwd=td)
        check(baseline.returncode == 0, "the packet verifier passes as a black box")
        for name, old, new, expected in mutations:
            check(src.count(old) == 1, "mutation pattern occurs once: " + name)
            path = os.path.join(td, "m_" + name + ".py")
            with open(path, "w") as fh:
                fh.write(src.replace(old, new))
            run = subprocess.run([sys.executable, path], capture_output=True,
                                 text=True, cwd=td)
            outcome = "killed" if run.returncode != 0 else "survived"
            check(outcome == expected, f"mutation {name}: expected {expected}, got {outcome}")

    print(f"OK: {CHECKS} exact audit checks passed")


PINNED = 104

if __name__ == "__main__":
    main()
    assert CHECKS == PINNED, f"check count {CHECKS} != pinned {PINNED}"
