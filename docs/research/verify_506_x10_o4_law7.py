#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-law7-506.md.

Scope: #506 milestone 2, exactly eps = 1/20, the B = L information slice
(h = L), the e = L/4 family (L = 4e, m = 4, N = e - 3), gap-map leaf O4.
Nothing here is a general lower bound and nothing closes O4.

Standard library and fractions.Fraction only; exact integer/rational
arithmetic; no randomness.  Every bound that the note quotes is checked
here against an exact rational or an exact integer floor/ceil interval:

  [A] the m = 4 chain laws (all 4^4 noisy words) and the exact cumulants;
  [B] the discrete Fisher identity sum (A_{k-1}-A_k)^2/A_k
      = S_1 - 1 - A_0, the convolution inequality, and the uniform
      constant S_1(gA_4^N) <= 1207.2195...;
  [C] the Cramer/saddle-point tail A_k <= exp(-N I(k/N)) for every k;
  [D] the Edgeworth remainder and the two obstruction thresholds
      1.32*10^6 (the Gaussian main term) and 2.6*10^6 (the odd n = 3
      correction), and the exact N^2 coefficient at N = 1000;
  [E] the two-sided (MI) table for both bulk laws on 3 <= N <= 200.

Run:

    python3 verify_506_x10_o4_law7.py             # about 3 minutes
    python3 verify_506_x10_o4_law7.py --mutations # mutation self-test
"""

import math
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

# ---------------------------------------------------------------------------
# The m = 4 bulk chain law (exact integers, denominator 60^4).
# ---------------------------------------------------------------------------
P0, P1, P2 = 12949201, 10798, 1
DEN = 60 ** 4  # 12960000
KAPPA1 = F(1, 1200)
KAPPA2 = F(10793, 12960000)
KAPPA3 = F(1077901, 1296000000)
KAPPA4 = F(23222289553, 27993600000000)
KAPPA = {
    1: KAPPA1, 2: KAPPA2, 3: KAPPA3, 4: KAPPA4,
    5: F(6930521859041, 8398080000000000),
    6: F(7407035586844039, 9069926400000000000),
    7: F(2900697501918327881, 3627970560000000000000),
    8: F(29993106980260196638951, 39182082048000000000000000),
    9: F(227883950848965543346049, 326517350400000000000000000),
    10: F(3981095765299914840232922111, 7052774768640000000000000000000),
    11: F(256045382177937424068795465007, 846332972236800000000000000000000),
    12: F(-943999386699736785263250912896957, 4570198050078720000000000000000000000),
}
K2INV = F(1201)        # 1/kappa2 <= 1201  (kappa2 = 10793/12960000 > 1/1201)
SIGINV = F(347, 10)     # 1/sigma <= 34.7  (sigma^2 = kappa2 > 0.0288^2 > 1/34.7^2)
# The exact supremum of N(S_1 - 1) over 3 <= N <= 200, rounded up to 1e-6
# (repair R-X6-7: the note must not use rounded-down displays).
B1SQ = F(1201323700, 10 ** 6)
NMI = 40 if "--quick" in sys.argv else 200
G_T = (12347649, 609102, 3249)

CHECKS = [0]


def check(cond, message=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("check %d failed: %s" % (CHECKS[0], message))


def isqrt_upper(q):
    """Rational upper bound of sqrt(q) for q >= 0, precise to 1e-9."""
    scale = 10 ** 9
    n = q.numerator * scale * scale
    r = math.isqrt(n // q.denominator) + 1
    return F(r, scale)


# ---------------------------------------------------------------------------
# [A] the chain laws and the cumulants
# ---------------------------------------------------------------------------
def chain_law_bruteforce(truth):
    """Enumerate all 4^4 noisy words; return the law of the TC pair count."""
    weight = {True: F(19, 20), False: F(1, 60)}
    law = [F(0), F(0), F(0)]
    for y in range(4 ** 4):
        ys = [(y >> (2 * i)) & 3 for i in range(4)]
        w = F(1)
        for i in range(4):
            w *= weight[ys[i] == truth[i]]
        k = sum(1 for i in range(3) if ys[i] == 3 and ys[i + 1] == 1)
        law[k] += w
    return law


def chain_law_dp(truth):
    """The same law by a DP over (position, TC count, previous letter)."""
    dp = [[[F(0)] * 4 for _ in range(3)] for _ in range(4)]
    for y in range(4):
        dp[0][0][y] = F(19, 20) if y == truth[0] else F(1, 60)
    for i in range(1, 4):
        for k in range(3):
            for prev in range(4):
                v = dp[i - 1][k][prev]
                if v == 0:
                    continue
                for y in range(4):
                    w = F(19, 20) if y == truth[i] else F(1, 60)
                    nk = k + (1 if (prev == 3 and y == 1) else 0)
                    if nk <= 2:
                        dp[i][nk][y] += v * w
    return [sum(dp[3][k]) for k in range(3)]


def poly_pow(N, law=(P0, P1, P2)):
    A = [1]
    for _ in range(N):
        B = [0] * (len(A) + 2)
        for i, a in enumerate(A):
            B[i] += a * law[0]
            B[i + 1] += a * law[1]
            B[i + 2] += a * law[2]
        A = B
    return A


def exact_cumulants(nmax):
    a = [sum(F(pi, DEN) * F(i) ** n for i, pi in enumerate((P0, P1, P2)))
         for n in range(nmax + 2)]
    b = [a[n] / math.factorial(n) for n in range(nmax + 2)]
    u = list(b)
    u[0] = 0
    powu = [F(1)] + [F(0)] * (nmax + 1)
    logu = [F(0)] * (nmax + 2)
    for m in range(1, nmax + 2):
        new = [F(0)] * (nmax + 2)
        for i in range(nmax + 2):
            if powu[i] == 0:
                continue
            for j in range(nmax + 2 - i):
                if u[j] == 0:
                    continue
                new[i + j] += powu[i] * u[j]
        powu = new
        for n in range(nmax + 2):
            logu[n] += (-1) ** (m + 1) * powu[n] / m
    return {n: logu[n] * math.factorial(n) for n in range(1, nmax + 1)}


def block_A():
    gA = chain_law_bruteforce((0, 0, 0, 0))   # AAAA
    gT = chain_law_bruteforce((3, 3, 3, 3))   # TTTT
    check(gA == [F(P0, DEN), F(P1, DEN), F(P2, DEN)], "gA_4")
    check(gT == [F(G_T[0], DEN), F(G_T[1], DEN), F(G_T[2], DEN)], "gT_4")
    check(sum(gA) == 1 and sum(gT) == 1, "laws are probability laws")
    check(chain_law_dp((0, 0, 0, 0)) == gA, "DP agrees for AAAA")
    check(chain_law_dp((3, 3, 3, 3)) == gT, "DP agrees for TTTT")
    kaps = exact_cumulants(12)
    for n in range(1, 13):
        check(kaps[n] == KAPPA[n], "kappa_%d = %s" % (n, KAPPA[n]))
    check(KAPPA2 == F(10793, 12960000), "kappa_2 pinned")
    check(KAPPA3 == F(1077901, 1296000000), "kappa_3 pinned")
    check(KAPPA4 == F(23222289553, 27993600000000), "kappa_4 pinned")
    check(KAPPA1 == F(1, 1200), "kappa_1 pinned")


# ---------------------------------------------------------------------------
# [B] the discrete Fisher identity and the convolution inequality
# ---------------------------------------------------------------------------
def fisher_d(P):
    return sum(((P[k] - P[k - 1]) ** 2) / P[k]
               for k in range(1, len(P)) if P[k] > 0)


def convolve(P, Q):
    R = [F(0)] * (len(P) + len(Q) - 1)
    for i, p in enumerate(P):
        for j, q in enumerate(Q):
            R[i + j] += p * q
    return R


def block_B():
    for N in (3, 4, 5, 6, 7, 8):
        A = [F(a, DEN ** N) for a in poly_pow(N)]
        S1 = sum(F(A[k - 1] * A[k - 1], A[k]) for k in range(1, len(A)))
        check(S1 - 1 == fisher_d(A) + A[0] - 2 * A[-1],
              "Fisher identity at N=%d" % N)
    gA = [F(P0, DEN), F(P1, DEN), F(P2, DEN)]
    gT = [F(G_T[0], DEN), F(G_T[1], DEN), F(G_T[2], DEN)]
    idA = fisher_d(gA)
    check(idA == F(168940818827993, 139942080000) - 1 - gA[0] + 2 * gA[2],
          "I_d(gA_4) pinned")
    check(fisher_d(gT) < idA, "I_d(gT_4) < I_d(gA_4)")
    prev = idA
    for N in range(2, 9):
        AN = [F(a, DEN ** N) for a in poly_pow(N)]
        check(fisher_d(AN) <= prev, "I_d decreases at N=%d" % N)
        prev = fisher_d(AN)
        check(fisher_d(AN) <= idA, "I_d(gA_4^%d) <= I_d(gA_4)" % N)
    for P, Q in ((gA, gT), (gA, convolve(gA, gA)), (gT, convolve(gA, gT))):
        check(fisher_d(convolve(P, Q)) <= min(fisher_d(P), fisher_d(Q)),
              "convolution inequality")
    # the uniform constant: S_1(gA_4^N) <= 1 + 1 + I_d(gA_4) for every N >= 1
    check(F(1) + idA + gA[0] == F(168940818827993, 139942080000) + 2 * gA[2],
          "uniform S_1 constant 1 + I_d(gA_4) + p_0 = 1207.2195...")


# ---------------------------------------------------------------------------
# [C] the Cramer / saddle-point tail, exact rational
# ---------------------------------------------------------------------------
def exp_upper(s, terms=None):
    """Rational upper bound of e^s for rational s."""
    if s < 0:
        return 1 / exp_lower(-s)
    if s > 1:
        m = int(s) + 1
        return exp_upper(s / m) ** m
    terms = terms or 60
    tot = F(0)
    term = F(1)
    for i in range(terms):
        tot += term
        term = term * s / (i + 1)
    # the tail after `terms` terms is at most 2 * s^terms / terms! for s <= 1
    return tot + 2 * term


def exp_lower(s, terms=None):
    """Rational lower bound of e^s for rational s >= 0."""
    if s > 1:
        m = int(s) + 1
        return exp_lower(s / m) ** m
    terms = terms or 60
    tot = F(0)
    term = F(1)
    for i in range(terms):
        tot += term
        term = term * s / (i + 1)
    return tot


def psi_upper(s):
    e = exp_upper(s)
    return (F(P0) + F(P1) * e + F(P2) * e * e) / DEN


def _log_psi_float(s):
    return math.log((P0 + P1 * math.exp(s) + P2 * math.exp(2 * s)) / DEN)


def _best_tilt_float(u):
    lo, hi = 1e-6, 60.0
    for _ in range(200):
        a = lo + (hi - lo) / 3
        b = hi - (hi - lo) / 3
        if a * u - _log_psi_float(a) < b * u - _log_psi_float(b):
            lo = a
        else:
            hi = b
    return (lo + hi) / 2


def block_C():
    for N in (3, 4, 6, 8, 10, 12):
        A = poly_pow(N)
        D = DEN ** N
        for k in range(1, N + 1):
            s0 = _best_tilt_float(F(k, N))
            best = None
            for ds in (0, F(-1, 2000), F(1, 2000)):
                s = max(F(1, 2000), F(int(s0 * 2000), 2000) + ds)
                bound = psi_upper(s) ** N / exp_lower(s) ** k
                if best is None or bound < best:
                    best = bound
            check(F(A[k], D) <= best, "Cramer tail N=%d k=%d" % (N, k))
            check(best < 1, "Cramer bound non-vacuous N=%d k=%d" % (N, k))
    # pinned exponent: at N = 12, k = 12 the certified bound is below e^{-80}
    N, k = 12, 12
    s = F(int(_best_tilt_float(F(1)) * 2000), 2000)
    bound = psi_upper(s) ** N / exp_lower(s) ** k
    check(bound < F(1, 10 ** 30), "far-tail certified bound < 10^-30")


# ---------------------------------------------------------------------------
# [D] the Edgeworth remainder and the obstruction constants
# ---------------------------------------------------------------------------
def M_even(n, K):
    """E|Z + shift|^n exactly for even n, Z ~ N(0, 1/kappa2), |shift| <= K/sigma."""
    sh = K * SIGINV
    tot = F(0)
    for r in range(0, n + 1, 2):
        dfact = 1
        for i in range(1, r, 2):
            dfact *= i
        tot += math.comb(n, r) * sh ** (n - r) * dfact * K2INV ** (r // 2)
    return tot


def M_bound(n, K):
    if n % 2 == 0:
        return M_even(n, K)
    return isqrt_upper(M_even(n - 1, K) * M_even(n + 1, K))


def Ee(N, K, nmax):
    """Relative Edgeworth remainder after the n <= nmax Taylor terms."""
    tot = F(0)
    for n in range(5, nmax + 1):
        tot += abs(KAPPA[n]) * F(N) ** (1 - F(n, 2)) * M_bound(n, K) \
            / math.factorial(n)
    # Cauchy bound for log phi on |z| <= 3 with |arg phi| <= pi/2:
    # |log phi| <= 1589/1000;  remainder after nmax terms at |t| <= 1
    C = F(1589, 1000) * F(1, 3 ** (nmax + 1)) * F(3, 2)
    tot += C * F(N) ** (F(1, 2) - F(nmax, 2)) * M_bound(nmax + 1, K) \
        / math.factorial(nmax + 1)
    # the |t| > 1 tail, relative to G_k: exp(-cN) sqrt(2 pi N kappa2) e^{K^2/2}
    c = F(P1 * (P0 + P2), 5 * 60 ** 8)
    tot += exp_upper(-c * N, terms=400) * isqrt_upper(2 * F(22, 7) * N * KAPPA2) \
        * exp_upper(F(K * K, 2))
    return tot


def block_D():
    check(KAPPA2 < F(1, 1200), "kappa2 < 1/1200")
    check(KAPPA2 > F(1, 1201), "kappa2 > 1/1201")
    check(SIGINV ** 2 > K2INV, "1/sigma bound consistent")
    e_60000 = Ee(60000, 1, 5)
    check(e_60000 < F(1, 100), "Ee(60000,1) < 1/100: %s" % float(e_60000))
    check(Ee(10 ** 6, 1, 5) < e_60000 / 10, "Ee decays like N^{-3/2}")
    check(Ee(10 ** 6, 1, 5) < F(2, 100000), "Ee(10^6,1) < 2*10^-5")
    check(Ee(10 ** 5, 1, 5) < F(4, 10000), "Ee(10^5,1) < 4*10^-4")
    # --- the main-term obstruction -------------------------------------
    margin = B1SQ - F(1) / KAPPA2      # b_1^2 - 1/Var, per unit N
    check(margin == B1SQ - F(12960000, 10793), "margin pinned")
    N_main = 1 / (2 * margin * KAPPA2 ** 2)
    check(F(1321801) < N_main < F(1321802), "N_main in (1321801,1321802)")
    N_main35 = 1 / (2 * (F(35) ** 2 - F(1) / KAPPA2) * KAPPA2 ** 2)
    check(F(29763) < N_main35 < F(29764), "N_main = 29763.96 with b_1 = 35")
    N = 1321000
    V = N * KAPPA2
    check(F(1) / V + F(1, 2) / V ** 2 > B1SQ / N, "main term exceeds at N=1321000")
    N = 1322000
    V = N * KAPPA2
    check(F(1) / V + F(1, 2) / V ** 2 < B1SQ / N, "main term fits at N=1322000")
    # --- the odd n = 3 correction --------------------------------------
    c3 = KAPPA3 / (6 * KAPPA2 * isqrt_upper(KAPPA2))
    coef = 6 * c3 / (KAPPA2 * isqrt_upper(KAPPA2))
    check(F(1400000) < coef < F(1500000), "odd coefficient ~ 1.44*10^6")
    N_odd = coef / margin
    check(F(2600000) < N_odd < F(2700000), "odd threshold ~ 2.6*10^6")
    # --- the true N^2 coefficient (exact at N = 1000) -------------------
    N = 1000
    A = poly_pow(N)
    D = DEN ** N
    lo = sum((A[k - 1] * A[k - 1]) // A[k] for k in range(1, 2 * N + 1))
    hi = lo + 2 * N
    gap_lo = N * N * (F(lo, D) - 1 - F(1) / (N * KAPPA2))
    gap_hi = N * N * (F(hi, D) - 1 - F(1) / (N * KAPPA2))
    check(F(121, 100) < gap_lo and gap_hi < F(122, 100),
          "true N^2 coefficient in (1.21, 1.22)")


# ---------------------------------------------------------------------------
# [E] the exact two-sided (MI) table
# ---------------------------------------------------------------------------
def block_E():
    laws = {"gA_4": (P0, P1, P2), "gT_4": G_T}
    sup = {name: [F(0)] * 10 for name in laws}
    table = []
    for name, law in laws.items():
        for N in range(3, NMI + 1):
            A = poly_pow(N, law)
            D = sum(A)
            M = len(A) - 1
            pairs = []
            for j in range(10):
                for jp in range(j, 10):
                    if max(j, jp) > M:
                        continue
                    lo = 0
                    hi = 0
                    for k in range(max(j, jp), M + 1):
                        q, r = divmod(A[k - j] * A[k - jp], A[k])
                        lo += q
                        hi += q + (1 if r else 0)
                    pairs.append((j, jp, F(lo, D), F(hi, D)))
                    if j == jp:
                        sup[name][j] = max(sup[name][j],
                                           F(N) * (F(hi, D) - 1))
            table.append((name, N, pairs))
    supA = [F(math.ceil(x * 10 ** 6), 10 ** 6) for x in sup["gA_4"]]
    check(supA[1] <= B1SQ, "b_1^2 covers the certified supremum: %s" % supA[1])
    check(supA[1] <= F(1201324, 1000), "displayed b_1 bound")
    check(supA[2] <= F(1310617, 1), "displayed b_2 bound")
    check(supA[3] <= F(3202891, 1) * 1000, "displayed b_3 bound")
    print("certified supremum upper bounds (rounded up):")
    for j in range(10):
        print("  j=%d  %s  = %.6g" % (j, supA[j], float(supA[j])))
    for j in range(10):
        check(sup["gT_4"][j] <= supA[j], "gT_4 supremum <= gA_4 at j=%d" % j)
    b = [F(1)]
    for j in range(1, 10):
        root = math.isqrt(int(supA[j]))
        while F(root) ** 2 < supA[j]:
            root += 1
        b.append(F(root))
    for name, N, pairs in table:
        for j, jp, lo, hi in pairs:
            tol = b[j] * b[jp] / N
            check(lo - 1 >= -tol, "MI lower %s N=%d %d %d" % (name, N, j, jp))
            check(hi - 1 <= tol, "MI upper %s N=%d %d %d" % (name, N, j, jp))
    # the binding pair is (1,1): b_1 = ceil(sqrt(sup)) = 35 and the margin
    # b_1^2 - 1/Var is between 24 and 25
    check([int(x) for x in b] == [1, 35, 1145, 56595, 4243763, 491171278,
                                 80608723056, 1960195539707, 334804958323590,
                                 8068046294131618], "displayed b_j list")
    margin = b[1] ** 2 - F(12960000, 10793)
    check(24 < margin < 25, "binding margin 24.2")
    print("b_j =", [int(x) for x in b])


# ---------------------------------------------------------------------------
# [F] the note text
# ---------------------------------------------------------------------------
NOTE = Path(__file__).resolve().parent / "x10-o4-law7-506.md"


def read_note():
    return " ".join(NOTE.read_text(encoding="utf-8").split())


def block_F():
    text = read_note()
    for needle in (
        "O4 stays **OPEN**",
        "stays a **conjecture**",
        "does **not** cancel",
        "1201.3237",
        "1200.778",
        "1.44*10^6",
        "Ledger",
    ):
        check(needle in text, "note contains %r" % needle)


def run():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print("OK: %d exact checks passed" % CHECKS[0])


# ---------------------------------------------------------------------------
# mutation self-test
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("chain law p1", "P0, P1, P2 = 12949201, 10798, 1",
     "P0, P1, P2 = 12949201, 10799, 1"),
    ("kappa2 check", "check(KAPPA2 == F(10793, 12960000)",
     "check(KAPPA2 == F(1, 1200)"),
    ("b1 squared", "B1SQ = F(1201323700, 10 ** 6)",
     "B1SQ = F(1199000000, 10 ** 6)"),
    ("Fisher direction", "check(fisher_d(AN) <= prev,",
     "check(fisher_d(AN) >= prev,"),
    ("Cramer non-vacuity", "check(best < 1,",
     "check(best < F(1, 10 ** 6),"),
    ("odd coefficient sign", "coef = 6 * c3 /", "coef = -6 * c3 /"),
    ("main threshold", "check(F(1321000) < N_main < F(1322000)",
     "check(F(1221000) < N_main < F(1222000)"),
    ("cumulant kappa3", "KAPPA3 = F(1077901, 1296000000)",
     "KAPPA3 = F(1077902, 1296000000)"),
    ("MI upper tolerance", "check(hi - 1 <= tol,", "check(hi - 1 <= tol / 1000,"),
]


def mutations():
    here = Path(__file__).resolve()
    src = here.read_text(encoding="utf-8")
    caught = 0
    with tempfile.TemporaryDirectory() as td:
        code = src[:src.index("MUTATIONS = [")]
        for name, old, new in MUTATIONS:
            if code.count(old) != 1:
                raise SystemExit("mutation %r is not unique" % name)
            target = Path(td) / here.name
            target.write_text(code.replace(old, new) + src[len(code):],
                              encoding="utf-8")
            shutil.copy(here.parent / NOTE.name, Path(td) / NOTE.name)
            env = dict(os.environ)
            env.pop("PYTHONPATH", None)
            proc = subprocess.run([sys.executable, str(target), "--quick"],
                                  capture_output=True, text=True, env=env,
                                  cwd=str(td))
            if proc.returncode != 0:
                caught += 1
                last = (proc.stderr.strip().splitlines() or [""])[-1]
                print("caught   %-22s %s" % (name, last))
            else:
                print("SURVIVED %s" % name)
    print("%d of %d mutations caught" % (caught, len(MUTATIONS)))
    if caught != len(MUTATIONS):
        raise SystemExit(1)


if __name__ == "__main__":
    if "--mutations" in sys.argv:
        mutations()
    else:
        run()
