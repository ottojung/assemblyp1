#!/usr/bin/env python3
"""Independent finite verifier for the audit of the nstar7 note (#506).

Standard library only.  This code was written by the auditor and imports
neither the shipped verifier nor any research-branch file.  It checks in
exact rational/integer arithmetic: the channel algebra, the support and
l1 statements of Lemma 3.1 on explicit k* = 3 pairs, the exact level-3
identity K^3 D = lambda^3 A D, the inverse norm ||A^{-1}||_1 = 31/30, the
certified Pinsker bound from the exact noisy 3-marginal, the g = 3
d = (2,1) structure (including the repaired divisibility step), the
variance obstruction of the clustered family, and the numeric KL table.
Singleton own-length fibres are recounted with an independent memoised
Eulerian-circuit search (different algorithm from the shipped DFS).
Numeric KL values use exact integer read weights but floating-point logs;
they are reported as numeric evidence, never as certified brackets.
"""

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

LAM = Fraction(14, 15)
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"ok {CHECKS}: {msg}")


# ------------------------------------------------------------------ words
def word_from_gaps(gaps):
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


def windows(w, k):
    n = len(w)
    return [tuple(w[(x + i) % n] for i in range(k)) for x in range(n)]


def window_law(w, k):
    n = len(w)
    c = Counter(windows(w, k))
    return {p: Fraction(v, n) for p, v in c.items()}


def kstar(w1, w2, kmax):
    for k in range(1, kmax + 1):
        if window_law(w1, k) != window_law(w2, k):
            return k
    return None


def gap1(w):
    n = len(w)
    return sum(1 for i in range(n)
               if w[i] == 1 and w[(i + 1) % n] == 0 and w[(i + 2) % n] == 1)


# ------------------------------------- independent singleton-fibre check
def windows_int(w, L):
    n = len(w)
    out = []
    for x in range(n):
        v = 0
        for i in range(L):
            v = (v << 1) | w[(x + i) % n]
        out.append(v)
    return out


def fibre_singleton(w, L):
    """Memoised state search over remaining edge multiplicities.

    Counts Eulerian circuits of the order-(L-1) de Bruijn multigraph that
    start with one fixed rarest L-mer p, capped at mp+1.  Every rotation
    class of words with the spectrum contributes exactly mp such circuits,
    so the fibre is a singleton (up to rotation) iff the count is mp.
    """
    cnt = Counter(windows_int(w, L))
    mask = (1 << (L - 1)) - 1
    p, mp = min(cnt.items(), key=lambda kv: kv[1])
    edges = sorted(cnt)
    index = {e: i for i, e in enumerate(edges)}
    rem0 = [cnt[e] for e in edges]
    rem0[index[p]] -= 1
    adj = {}
    for e in edges:
        adj.setdefault(e >> 1, []).append(e)
    cap = mp + 1
    memo = {}

    def rec(v, rem):
        if not any(rem):
            return 1 if v == (p >> 1) else 0
        key = (v, rem)
        if key in memo:
            return memo[key]
        total = 0
        for e in adj.get(v, []):
            i = index[e]
            if rem[i] > 0:
                nr = list(rem)
                nr[i] -= 1
                total += rec(e & mask, tuple(nr))
                if total >= cap:
                    break
        total = min(total, cap)
        memo[key] = total
        return total

    sys.setrecursionlimit(100000)
    c = rec(p & mask, tuple(rem0))
    return c == mp, c, mp


# ------------------------------------------------------ exact level-3
def D3_tensor(w1, w2):
    l1, l2 = window_law(w1, 3), window_law(w2, 3)
    D = [[[Fraction(0)] * 4 for _ in range(4)] for _ in range(4)]
    for x in range(2):
        for y in range(2):
            for z in range(2):
                key = (x, y, z)
                D[x][y][z] = l2.get(key, Fraction(0)) - l1.get(key, Fraction(0))
    return D


def apply_K3(D):
    def K(y, a):
        return Fraction(19, 20) if y == a else Fraction(1, 60)
    A = [[[sum(K(i, a) * D[a][j][k] for a in range(4))
           for k in range(4)] for j in range(4)] for i in range(4)]
    B = [[[sum(K(j, a) * A[i][a][k] for a in range(4))
           for k in range(4)] for j in range(4)] for i in range(4)]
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
        q = {}
        for y in product(range(4), repeat=3):
            s = Fraction(0)
            for code, prob in law.items():
                p = Fraction(1)
                for i in range(3):
                    p *= Fraction(19, 20) if y[i] == code[i] else Fraction(1, 60)
                s += prob * p
            q[y] = s
        return q
    q1, q2 = q3(w1), q3(w2)
    return sum(abs(q1[y] - q2[y]) for y in q1)


# --------------------------------------------------- numeric KL (audit)
def grouped_patterns(L):
    for pat in range(3 ** L):
        mask0 = mask1 = 0
        star = 0
        t = pat
        for i in range(L):
            d = t % 3
            t //= 3
            bit = 1 << (L - 1 - i)
            if d == 0:
                mask0 |= bit
            elif d == 1:
                mask1 |= bit
            else:
                star += 1
        yield mask0, mask1, 2 ** star


def read_Q(w, L, mask0, mask1):
    full = (1 << L) - 1
    s = 0
    for win, cnt in Counter(windows_int(w, L)).items():
        m = ((mask1 & win) | (mask0 & (~win & full))).bit_count()
        s += cnt * (57 ** m)
    return s


def numeric_kl(w1, w2, L):
    h1, h2 = len(w1), len(w2)
    total = 0.0
    for mask0, mask1, mult in grouped_patterns(L):
        q1 = read_Q(w1, L, mask0, mask1)
        if q1 == 0:
            continue
        q2 = read_Q(w2, L, mask0, mask1)
        p1 = mult * q1 / (h1 * 60 ** L)
        total += p1 * math.log((q1 / h1) / (q2 / h2))
    return total


# ------------------------------------------------ clustered-family data
def prob_noisy_YXY(clean):
    p = Fraction(1)
    for c, t in zip(clean, (1, 0, 1)):
        p *= Fraction(19, 20) if c == t else Fraction(1, 60)
    return p


def cond_mean_F(w, x, L):
    n = len(w)
    return sum(prob_noisy_YXY(tuple(w[(x + i + j) % n] for j in range(3)))
               for i in range(L - 2))


# ------------------------------------------------------------------ main
def main():
    # --- channel algebra, exact ---
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    Pi = [[Fraction(1, 4)] * 4 for _ in range(4)]
    check(all(K[a][b] == LAM * (1 if a == b else 0)
              + (1 - LAM) * Pi[a][b] for a in range(4) for b in range(4)),
          "K = lambda I + (1-lambda) Pi with lambda = 14/15 (exact)")
    J = [[1] * 4 for _ in range(4)]
    A = [[(1 if i == j else 0) + Fraction(1, 56) * J[i][j]
          for j in range(4)] for i in range(4)]
    Ainv = [[(1 if i == j else 0) - Fraction(1, 60) * J[i][j]
             for j in range(4)] for i in range(4)]
    prod = [[sum(A[i][k] * Ainv[k][j] for k in range(4)) for j in range(4)]
            for i in range(4)]
    check(all(prod[i][j] == (1 if i == j else 0) for i in range(4)
              for j in range(4)), "A * A^{-1} = I, A = I + (1/56) 11^T (exact)")
    colsum = sum(abs(Ainv[i][0]) for i in range(4))
    check(colsum == Fraction(31, 30), "||A^{-1}||_1 = 59/60 + 3/60 = 31/30")
    check(LAM * Fraction(30, 31) == Fraction(28, 31), "lambda * 30/31 = 28/31")
    check(8 * LAM ** 4 == Fraction(307328, 50625),
          "8 lambda^4 = 307328/50625 = 6.0711...")
    check(32 * LAM ** 4 == Fraction(1229312, 50625),
          "32 lambda^4 = 1229312/50625 = 24.284...")
    ratio = 4 * LAM ** 4 * (Fraction(31, 28)) ** 4
    check(Fraction(456, 100) <= ratio <= Fraction(457, 100),
          "4 lambda^4 (28/31)^-4 ~= 4.56 (exact bracket)")
    thr3 = 32 * LAM ** 4 * Fraction(28, 31) ** 2
    check(Fraction(1981, 100) <= thr3 <= Fraction(1982, 100),
          "32 lambda^4 (28/31)^2 ~= 19.81 (exact bracket)")
    thrg = 72 * LAM ** 4 * Fraction(28, 31) ** 2
    check(Fraction(4457, 100) <= thrg <= Fraction(4458, 100),
          "72 lambda^4 (28/31)^2 ~= 44.57 (exact bracket)")
    k3const = 8 * LAM ** 4 * Fraction(28, 31) ** 2 / 9
    check(Fraction(550, 1000) <= k3const <= Fraction(551, 1000),
          "Theorem 2 constant 8 lambda^4 (28/31)^2/9 ~= 0.550")

    # --- g = 3, d = (2,1): the reduced 2-window matrix e ---
    mats = []
    for t in range(0, 4):
        e = ((t, 2 - t), (2 - t, t - 1))
        if all(v >= 0 for row in e for v in row):
            mats.append(e)
    check(mats == [((1, 1), (1, 0)), ((2, 0), (0, 1))],
          "2x2 matrices with margins (2,1): loop+two-cycle and two loops")
    offdiag = [e for e in mats if e[0][1] >= 1 and e[1][0] >= 1]
    check(offdiag == [((1, 1), (1, 0))],
          "only the loop+two-cycle has both off-diagonal transitions")

    # --- Theorem 2 divisibility: the note's step is b | c1(S) ---
    bad = None
    for a in range(1, 12):
        for b in range(a + 1, 13):
            if math.gcd(a, b) != 1:
                continue
            for c1s in range(0, a + 1):
                for c1t in range(0, b + 1):
                    if b * c1s == a * c1t:
                        if c1s % a != 0:
                            bad = ("a|c1(S) fails", a, b, c1s, c1t)
                        if c1t % b != 0:
                            bad = ("b|c1(T) fails", a, b, c1s, c1t)
    check(bad is None,
          "b c1(S) = a c1(T), gcd(a,b)=1, implies a | c1(S) and b | c1(T) "
          "(small exhaustive)")
    check(4 * 3 == 3 * 4 and 3 % 4 != 0,
          "counterexample to the note's b | c1(S): a=3, b=4, "
          "c1(S)=3, c1(T)=4")
    check(all(sum([1] * a) != 2 * a for a in range(1, 6)),
          "c1(S) = a would force all a gaps to 1, summing to a != 2a")

    # --- why both end marginals matter (contrast with the nstar5 tensor) ---
    D2 = {(0, 0, 0): Fraction(1), (1, 0, 0): Fraction(-1)}
    first2 = {(x, y): sum(D2.get((x, y, z), 0) for z in range(4))
              for x in range(4) for y in range(4)}
    last2 = {(y, z): sum(D2.get((x, y, z), 0) for x in range(4))
             for y in range(4) for z in range(4)}
    check(any(v != 0 for v in first2.values()) and
          all(v == 0 for v in last2.values()),
          "support-2 tensor e_000 - e_100: last 2-marginal vanishes but the "
          "first does not, so Lemma 3.1's hypothesis is genuinely stronger "
          "than zero 1-marginals")

    # --- L = 2 equal-2-spectrum example is not a singleton pair ---
    S2, T2 = (1, 0, 0), (1, 0, 1, 0, 0, 0)
    check(primitive(S2) and primitive(T2) and
          window_law(S2, 2) == window_law(T2, 2),
          "L=2: S=100, T=101000 are primitive with equal 2-window laws")
    okT, cT, mpT = fibre_singleton(T2, 2)
    check(not okT,
          f"L=2: T=101000 is not singleton-fibre (count {cT} > mp {mpT})")

    # --- families: support, lattice, identity, Pinsker, numeric KL ---
    bound_coeff = 8 * LAM ** 4 * Fraction(28, 31) ** 2
    instances = [
        ("adjdefect", fam_adjdefect, 10, 11, 7, 0.00140740985, 238.44),
        ("adjdefect", fam_adjdefect, 20, 21, 9, 0.000206305267, 361.10),
        ("clustered", fam_clustered, 21, 23, 7, 0.000499905804, 1618.78),
        ("spread", fam_spread, 21, 23, 9, 0.000654076107, 1647.34),
    ]
    for label, fam, a, b, L, kl_ref, ratio_ref in instances:
        w1, w2 = fam(a), fam(b)
        h1, h2 = len(w1), len(w2)
        g = math.gcd(h1, h2)
        check((h1, h2, g) == (3 * a, 3 * b, 3),
              f"{label} a={a} b={b}: lengths {h1},{h2}, g=3")
        check(primitive(w1) and primitive(w2),
              f"{label}: both words primitive")
        ok1, c1, mp1 = fibre_singleton(w1, L)
        ok2, c2, mp2 = fibre_singleton(w2, L)
        check(ok1 and ok2,
              f"{label}: singleton own-length fibre at L={L} "
              f"(memo counts {c1}/{mp1}, {c2}/{mp2})")
        delta = abs(Fraction(gap1(w1), a) - Fraction(gap1(w2), b))
        check(delta == Fraction(1, a * b),
              f"{label}: Delta = |c1(S)/a - c1(T)/b| = 1/(ab) (exact)")
        check(kstar(w1, w2, 3) == 3,
              f"{label}: 1-,2-window laws equal, 3-window differ (k*=3)")

        D = D3_tensor(w1, w2)
        m_first = all(sum(D[x][y][z] for z in range(4)) == 0
                      for x in range(4) for y in range(4))
        m_last = all(sum(D[x][y][z] for x in range(4)) == 0
                     for y in range(4) for z in range(4))
        check(m_first and m_last, f"{label}: both end marginals of D_3 vanish")
        supp = [(x, y, z) for x in range(4) for y in range(4)
                for z in range(4) if D[x][y][z] != 0]
        step = Fraction(g, h1 * h2)
        lattice = all((D[x][y][z] / step).denominator == 1 for x, y, z in supp)
        check(len(supp) >= 4 and lattice,
              f"{label}: |supp D_3| = {len(supp)} >= 4, entries in "
              f"(g/(hh'))Z (exact)")
        l1D = tensor_l1(D)
        check(l1D == 4 * step == Fraction(4, 3) * delta,
              f"{label}: ||D_3||_1 = 4g/(hh') = (4/3)Delta (exact)")
        KD, AD = apply_K3(D), apply_A2(D)
        check(all(KD[x][y][z] == LAM ** 3 * AD[x][y][z]
                  for x in range(4) for y in range(4) for z in range(4)),
              f"{label}: K^3 D_3 = lambda^3 A_2 D_3 (exact)")
        check(tensor_l1(AD) * 31 >= 30 * l1D,
              f"{label}: ||A_2 D_3||_1 >= (30/31)||D_3||_1 (exact)")
        l1n = noisy3_l1(w1, w2)
        pinsker = l1n * l1n / 2
        bound = bound_coeff * Fraction(g * g, h1 * h1 * h2 * h2)
        check(pinsker >= bound,
              f"{label}: Pinsker(3-marginal) = {float(pinsker):.4g} >= "
              f"Theorem-1 bound {float(bound):.4g} (exact)")
        kl = numeric_kl(w1, w2, L)
        B = max(h1, h2)
        ratio = kl / (L / B ** 4)
        check(abs(kl / kl_ref - 1) < 1e-6 and abs(ratio / ratio_ref - 1) < 1e-4,
              f"{label} L={L}: KL ~= {kl:.6g}, KL/(L/B^4) ~= {ratio:.5g} "
              f"(recomputed, matches note table)")

    # --- Theorem 2 on small explicit g = 3 pairs with equal 2-spectra ---
    def gap_words(a):
        def rec(rem, parts, acc):
            if parts == 1:
                if rem >= 1:
                    yield acc + [rem]
                return
            for g in range(1, rem - (parts - 1) + 1):
                yield from rec(rem - g, parts - 1, acc + [g])
        return [word_from_gaps(gs) for gs in rec(2 * a, a, [])]

    pairs = 0
    worst = None
    for a in range(1, 5):
        for b in range(a + 1, a + 3):
            if math.gcd(a, b) != 1:
                continue
            for S in gap_words(a):
                for T in gap_words(b):
                    if not (primitive(S) and primitive(T)):
                        continue
                    if window_law(S, 2) != window_law(T, 2):
                        continue
                    pairs += 1
                    ks = kstar(S, T, 3)
                    delta = abs(Fraction(gap1(S), a) - Fraction(gap1(T), b))
                    l1 = tensor_l1(D3_tensor(S, T))
                    if ks != 3 or delta < Fraction(1, a * b) or \
                            l1 != Fraction(4, 3) * delta:
                        worst = (a, b, S, T, ks, delta, l1)
    check(worst is None and pairs > 0,
          f"{pairs} small primitive g=3 equal-2-spectra pairs: k*=3, "
          f"Delta >= 1/(ab), ||D_3||_1 = (4/3)Delta")

    # --- L = 2: no cross-length equal-2-law singleton pair (finite) ---
    by_law = {}
    for h in range(2, 13):
        groups = {}
        for w in product((0, 1), repeat=h):
            cnt = tuple(sorted(Counter(windows(w, 2)).items()))
            rots = {min(tuple(w[i:] + w[:i]) for i in range(h))}
            groups.setdefault(cnt, set()).update(rots)
        for w in product((0, 1), repeat=h):
            if not primitive(w):
                continue
            cnt = tuple(sorted(Counter(windows(w, 2)).items()))
            if len(groups[cnt]) == 1:
                law = tuple(sorted((k, Fraction(v, h)) for k, v in cnt))
                by_law.setdefault(law, set()).add(h)
    cross = [law for law, hs in by_law.items() if len(hs) > 1]
    check(not cross,
          "L=2: no cross-length equal-2-law pair of primitive singleton-fibre "
          "binary words with h <= 12 (finite check; supports L >= 3 in "
          "Theorem 2)")

    # --- variance obstruction, clustered family a=81, b=83, L=9 ---
    a, b, L = 81, 83, 9
    T = fam_clustered(b)
    check(abs(Fraction(gap1(T), b) - Fraction((b + 1) // 2, b)) == 0,
          "clustered T: c1(T)/b = ((b+1)/2)/b")
    c1T = (b + 1) // 2
    delta = abs(Fraction((a + 1) // 2, a) - Fraction(c1T, b))
    check(delta == Fraction(1, a * b), "clustered: Delta = 1/(ab) (exact)")
    vals = [cond_mean_F(T, x, L) for x in range(len(T))]
    mean = sum(vals) / len(vals)
    var = sum((v - mean) ** 2 for v in vals) / len(vals)
    alt_end = 2 * c1T
    alt = [x for x in range(len(T)) if x + L <= alt_end]
    sparse = [x for x in range(alt_end + 5, len(T) - L)]
    check(min(cond_mean_F(T, x, L) for x in alt) >=
          Fraction(19, 20) ** 3 * Fraction(L - 3, 2),
          "alternating starts: E[F|X] >= (19/20)^3 (L-3)/2")
    check(max(cond_mean_F(T, x, L) for x in sparse) <=
          Fraction(16, 1000) * (L - 2),
          "sparse starts: E[F|X] <= 0.016 (L-2)")
    gap = (min(cond_mean_F(T, x, L) for x in alt)
           - max(cond_mean_F(T, x, L) for x in sparse))
    check(gap >= Fraction(L, 4),
          f"conditional means differ by {float(gap):.3g} >= L/4 = {L/4}")
    check(var >= Fraction(L * L, 256),
          f"Var(E[F|X]) = {float(var):.4g} >= L^2/256 = {L*L/256}")
    check(len(alt) >= len(T) // 4 and len(sparse) >= len(T) // 4,
          "both start classes have probability >= 1/4")
    sparse_max = max(prob_noisy_YXY(t) for t in
                     [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)])
    check(sparse_max == Fraction(1, 60) * Fraction(19, 20) ** 2
          and sparse_max < Fraction(16, 1000),
          "max sparse noisy YXY probability = (1/60)(19/20)^2 = 361/24000 "
          "< 0.016")

    print(f"OK ({CHECKS} checks)")


if __name__ == "__main__":
    main()
