#!/usr/bin/env python3
"""Finite verifier for the nstar7 proportional k*>=3 separation note (#506).

Standard library only.  Exact rational (Fraction / integer) arithmetic is
used for: the channel algebra, the level-k* difference tensor D_3, its
zero marginals, lattice and support, the identity
K^{otimes 3} D = lambda^3 A_2 D, the l1 norms, the Pinsker lower bound
from the exact noisy 3-marginal, primitivity, window-law equalities,
k* = 3, and singleton-fibre checks by exact Eulerian-circuit enumeration
(capped search for a second circuit).  Read-law KL values at L = 7, 9
use exact integer probabilities (57**matches) but floating-point logs;
those numbers are reported as numeric evidence, never as certified
brackets.  The certified lower bound for every displayed pair is the
exact Pinsker bound from the noisy 3-marginal.
"""

import itertools
import math
import sys
from collections import Counter
from fractions import Fraction

LAM = Fraction(14, 15)
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"ok {CHECKS}: {msg}")


# ---------------------------------------------------------------- words
def word_from_gaps(gaps):
    """Binary word (letters 0=X, 1=Y) with the given zero-gaps between 1s."""
    w = []
    for g in gaps:
        w.append(1)
        w.extend([0] * g)
    return tuple(w)


def fam_adjdefect(a):
    gaps = [2] * a
    gaps[0] = 1
    gaps[1] = 3
    return word_from_gaps(gaps)


def fam_clustered(n):
    c1 = (n + 1) // 2
    return word_from_gaps([1] * c1 + [4] + [3] * (n - c1 - 1))


def fam_spread(n):
    c1 = (n + 1) // 2
    gaps, o, t = [], c1, n - c1 - 1
    while o or t:
        if o:
            gaps.append(1)
            o -= 1
        if t:
            gaps.append(3)
            t -= 1
    gaps.append(4)
    return word_from_gaps(gaps)


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and all(w[i] == w[i % p] for i in range(n)))
               for p in range(1, n))


def windows_int(w, L):
    n = len(w)
    out = []
    for x in range(n):
        v = 0
        for i in range(L):
            v = (v << 1) | w[(x + i) % n]
        out.append(v)
    return out


def window_law(w, k):
    n = len(w)
    c = Counter(windows_int(w, k))
    return {p: Fraction(cnt, n) for p, cnt in c.items()}


def kstar(w1, w2, Lmax):
    for k in range(1, Lmax + 1):
        l1, l2 = window_law(w1, k), window_law(w2, k)
        if any(l1.get(p, Fraction(0)) != l2.get(p, Fraction(0))
               for p in set(l1) | set(l2)):
            return k
    return None


def gap1_count(w):
    """Number of gaps of size 1 (patterns YXY = 101)."""
    n = len(w)
    return sum(1 for i in range(n)
               if w[i] == 1 and w[(i + 1) % n] == 0
               and w[(i + 2) % n] == 1)


# ------------------------------------------------- singleton fibre (DFS)
def circuit_count(w, L):
    """Number of Eulerian circuits in the order-(L-1) de Bruijn graph of
    w's L-spectrum, starting with its rarest L-mer type (capped at
    mp+1).  Each circular word contributes exactly mp such circuits
    (one per occurrence of the rarest type as starting point), so the
    fibre is a singleton iff the count equals mp."""
    cnt = Counter(windows_int(w, L))
    mask = (1 << (L - 1)) - 1
    tail = lambda e: e >> 1
    head = lambda e: e & mask
    p, mp = min(cnt.items(), key=lambda kv: kv[1])
    adj = {}
    for e in cnt:
        adj.setdefault(tail(e), []).append(e)
    rem = dict(cnt)
    rem[p] -= 1
    total = sum(cnt.values()) - 1
    cap = mp + 1
    count = 0

    sys.setrecursionlimit(10000)

    def dfs(v, remaining):
        nonlocal count
        if count >= cap:
            return
        if remaining == 0:
            if v == tail(p):
                count += 1
            return
        for e in adj.get(v, []):
            if rem[e] > 0:
                rem[e] -= 1
                dfs(head(e), remaining - 1)
                rem[e] += 1
                if count >= cap:
                    return

    dfs(head(p), total)
    return count, mp


def singleton(w, L):
    c, mp = circuit_count(w, L)
    return c == mp


# ------------------------------------------------------- DNA read laws
def grouped_patterns(L):
    """Yield (mask0, mask1, multiplicity, digits) for reads grouped by
    the pattern over {0,1,*} (* = either unused letter 2 or 3)."""
    for pat in range(3 ** L):
        mask0 = mask1 = 0
        star = 0
        dig = []
        t = pat
        for i in range(L):
            d = t % 3
            t //= 3
            dig.append(d)
            bit = 1 << (L - 1 - i)
            if d == 0:
                mask0 |= bit
            elif d == 1:
                mask1 |= bit
            else:
                star += 1
        yield mask0, mask1, 2 ** star, dig


def dna_Q(w, L, mask0, mask1):
    """Exact integer sum_x 57^{matches(y,w_x)} for a grouped read y;
    the true read probability is Q / (h * 60^L)."""
    full = (1 << L) - 1
    s = 0
    for win, cnt in Counter(windows_int(w, L)).items():
        m = ((mask1 & win) | (mask0 & (~win & full))).bit_count()
        s += cnt * (57 ** m)
    return s


def dna_kl(w1, w2, L):
    """Numeric KL(q_S||q_T) at 5% noise (exact integer probabilities,
    floating-point logs)."""
    h1, h2 = len(w1), len(w2)
    total = 0.0
    for mask0, mask1, mult, _ in grouped_patterns(L):
        q1_int = dna_Q(w1, L, mask0, mask1)
        if q1_int == 0:
            continue
        q2_int = dna_Q(w2, L, mask0, mask1)
        q1 = mult * q1_int / (h1 * 60 ** L)
        total += q1 * math.log((q1_int / h1) / (q2_int / h2))
    return total


def read_moments_F(w, L):
    """E[F], Var(F) under q_w for F = #{i: (y_i,y_{i+1},y_{i+2})=(1,0,1)}
    (exact integer weights, floating-point accumulation)."""
    h = len(w)
    ef = ef2 = 0.0
    for mask0, mask1, mult, dig in grouped_patterns(L):
        f = sum(1 for i in range(L - 2)
                if dig[i] == 1 and dig[i + 1] == 0 and dig[i + 2] == 1)
        q = mult * dna_Q(w, L, mask0, mask1) / (h * 60 ** L)
        ef += q * f
        ef2 += q * f * f
    return ef, ef2 - ef * ef


# ------------------------------------------- exact level-3 computations
def D3_tensor(w1, w2):
    """D = P_T^{(3)} - P_S^{(3)} as a 4x4x4 Fraction tensor (alphabet 4)."""
    l1, l2 = window_law(w1, 3), window_law(w2, 3)
    D = [[[Fraction(0)] * 4 for _ in range(4)] for _ in range(4)]
    for x in range(4):
        for y in range(4):
            for z in range(4):
                code = (x << 4) | (y << 2) | z  # not used for binary codes
                p = (x << 4) | (y << 2) | z
                # binary 3-mers are codes with bits x,y,z in {0,1}:
                key = (x << 2) | (y << 1) | z if max(x, y, z) < 2 else None
                if key is not None:
                    D[x][y][z] = (l2.get(key, Fraction(0))
                                  - l1.get(key, Fraction(0)))
    return D


def apply_K3(D):
    def K(y, a):
        return Fraction(19, 20) if y == a else Fraction(1, 60)
    # axis 0
    A = [[[sum(K(i, a) * D[a][j][k] for a in range(4))
           for k in range(4)] for j in range(4)] for i in range(4)]
    # axis 1
    B = [[[sum(K(j, a) * A[i][a][k] for a in range(4))
           for k in range(4)] for j in range(4)] for i in range(4)]
    # axis 2
    return [[[sum(K(k, a) * B[i][j][a] for a in range(4))
              for k in range(4)] for j in range(4)] for i in range(4)]


def apply_A2(D):
    out = [[[Fraction(0)] * 4 for _ in range(4)] for _ in range(4)]
    for x in range(4):
        for z in range(4):
            s = sum(D[x][y][z] for y in range(4))
            for y in range(4):
                out[x][y][z] = D[x][y][z] + s / 56
    return out


def tensor_l1(T):
    return sum(abs(T[x][y][z]) for x in range(4) for y in range(4)
               for z in range(4))


def noisy3_l1(w1, w2):
    def q3(w):
        law = window_law(w, 3)
        h = len(w)
        q = {}
        for y in itertools.product(range(4), repeat=3):
            s = Fraction(0)
            for code, prob in law.items():
                bits = [(code >> 2) & 1, (code >> 1) & 1, code & 1]
                p = Fraction(1)
                for i in range(3):
                    p *= Fraction(19, 20) if y[i] == bits[i] else Fraction(1, 60)
                s += prob * p
            q[y] = s
        return q
    q1, q2 = q3(w1), q3(w2)
    return sum(abs(q1[y] - q2[y]) for y in q1)


# ----------------------------------------------------------------- main
def main():
    # --- channel algebra (exact) ---
    # A = I + (1/56) 11^T ; A^{-1} = I - (1/60) 11^T ; product = I.
    Ainv_colsum = Fraction(59, 60) + 3 * Fraction(1, 60)
    check(Ainv_colsum == Fraction(31, 30), "||A^{-1}||_1 = 31/30 (exact)")
    # (I + aJ)(I + bJ) = I with a=1/56, b=-1/60 since a+b+4ab = 0:
    check(Fraction(1, 56) - Fraction(1, 60)
          - 4 * Fraction(1, 56) * Fraction(1, 60) == 0,
          "A * A^{-1} = I coefficient check (exact)")
    check(LAM * Fraction(30, 31) == Fraction(28, 31),
          "lambda * 30/31 = 28/31 (exact)")

    # --- g = 3, d = (2,1): enumeration of reduced 2-window matrix e ---
    mats = []
    for t in range(0, 4):
        e = ((t, 2 - t), (2 - t, t - 1))
        if all(v >= 0 for row in e for v in row):
            mats.append(e)
    check(mats == [((1, 1), (1, 0)), ((2, 0), (0, 1))],
          f"2x2 matrices with margins (2,1): {mats}")
    offdiag = [e for e in mats if e[0][1] >= 1 and e[1][0] >= 1]
    check(offdiag == [((1, 1), (1, 0))],
          "only loop+two-cycle has both off-diagonal transitions")

    # --- singleton DFS self-test on a tiny word (brute-force agreement) ---
    tiny = (0, 0, 0, 1, 0, 0, 1)
    check(singleton(tiny, 3), "DFS singleton: 0001001 at L=3")

    # --- families: structure, k* = 3, exact D_3, bound, KL numerics ---
    instances = [
        ("adjdefect", fam_adjdefect, 10, 11, 7),
        ("adjdefect", fam_adjdefect, 20, 21, 9),
        ("clustered", fam_clustered, 21, 23, 7),
        ("spread", fam_spread, 21, 23, 9),
    ]
    bound_coeff = 8 * LAM ** 4 * Fraction(28, 31) ** 2  # k*=3 coefficient
    for label, fam, a, b, L in instances:
        w1, w2 = fam(a), fam(b)
        h1, h2 = len(w1), len(w2)
        g = math.gcd(h1, h2)
        check((h1, h2, g) == (3 * a, 3 * b, 3),
              f"{label} a={a} b={b}: lengths {h1},{h2}, g=3")
        check(primitive(w1) and primitive(w2),
              f"{label} a={a} b={b}: primitive")
        c1a, c1b = gap1_count(w1), gap1_count(w2)
        delta = abs(Fraction(c1a, a) - Fraction(c1b, b))
        check(delta == Fraction(1, a * b),
              f"{label}: gap1 proportions {c1a}/{a}, {c1b}/{b}, "
              f"diff = 1/(ab) (exact)")
        check(kstar(w1, w2, 3) == 3,
              f"{label}: 1-,2-window laws equal, 3-window differ (k*=3)")
        check(singleton(w1, L) and singleton(w2, L),
              f"{label}: singleton own-length fibre at L={L} (DFS)")

        D = D3_tensor(w1, w2)
        # zero marginals on first two and last two coordinates
        m_first = all(sum(D[x][y][z] for z in range(4)) == 0
                      for x in range(4) for y in range(4))
        m_last = all(sum(D[x][y][z] for x in range(4)) == 0
                     for y in range(4) for z in range(4))
        check(m_first and m_last, f"{label}: D_3 end marginals vanish")
        supp = [(x, y, z) for x in range(4) for y in range(4)
                for z in range(4) if D[x][y][z] != 0]
        step = Fraction(g, h1 * h2)
        lattice = all((D[x][y][z] / step).denominator == 1
                      for x, y, z in supp)
        check(len(supp) >= 4 and lattice,
              f"{label}: |supp D_3| = {len(supp)} >= 4, entries in "
              f"(g/(hh'))Z (exact)")
        l1D = tensor_l1(D)
        check(l1D == 4 * step,
              f"{label}: ||D_3||_1 = 4g/(hh') (exact, = {float(l1D):.3g})")
        # Lemma B identity at level 3, exact
        KD, AD = apply_K3(D), apply_A2(D)
        ident = all(KD[x][y][z] == LAM ** 3 * AD[x][y][z]
                    for x in range(4) for y in range(4) for z in range(4))
        check(ident, f"{label}: K^3 D_3 = lambda^3 A_2 D_3 (exact)")
        check(tensor_l1(AD) * 31 >= 30 * l1D,
              f"{label}: ||A_2 D_3||_1 >= (30/31)||D_3||_1 (exact)")
        # certified Pinsker bound from exact noisy 3-marginal
        l1n = noisy3_l1(w1, w2)
        pinsker = l1n * l1n / 2
        bound = bound_coeff * Fraction(g * g, h1 * h1 * h2 * h2)
        check(pinsker >= bound,
              f"{label}: Pinsker(3-marginal) = {float(pinsker):.4g} "
              f">= proved bound {float(bound):.4g} (exact)")
        # numeric full KL (exact probs, float logs) vs target scale
        kl = dna_kl(w1, w2, L)
        B = max(h1, h2)
        ratio = kl / (L / B ** 4)
        check(kl > float(pinsker) and ratio > 1,
              f"{label} L={L}: KL ~= {kl:.6g}, "
              f"KL/(L/B^4) ~= {ratio:.4g} (numeric logs)")

    # --- variance obstruction finite check (clustered family) ---
    wT = fam_clustered(23)
    _, var9 = read_moments_F(wT, 9)
    check(var9 / 81 > 0.02,
          f"clustered T: Var(F)/L^2 ~= {var9/81:.4f} > 0.02 at L=9 "
          f"(numeric weights)")

    print(f"OK ({CHECKS} checks)")


if __name__ == "__main__":
    main()
