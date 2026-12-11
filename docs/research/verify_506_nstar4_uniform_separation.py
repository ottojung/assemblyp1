#!/usr/bin/env python3
"""Finite checks for nstar4-uniform-separation-506.md.

Standard library only.  Exact rational arithmetic where the object is small,
floating-point logs for the divergence table (labelled in the output).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import math

LAM = Fraction(14, 15)
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
FAILS = []


def check(name, cond):
    print(("[ok] " if cond else "[FAIL] ") + name)
    if not cond:
        FAILS.append(name)


def rotations(w):
    h = len(w)
    return [tuple(w[(i + j) % h] for j in range(h)) for i in range(h)]


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def spectrum(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return tuple(sorted(c.items()))


def family(L):
    # S = A^L C A^(L-3) C C,  T = A^L C C A^(L-3) C
    S = [0] * L + [1] + [0] * (L - 3) + [1, 1]
    T = [0] * L + [1, 1] + [0] * (L - 3) + [1]
    return S, T


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def read_law(w, L):
    """Exact read law as a dict over 4^L reads."""
    h = len(w)
    q = {}
    for y in product(range(4), repeat=L):
        p = Fraction(0)
        for x in range(h):
            pr = Fraction(1)
            for i in range(L):
                pr *= CH[w[(x + i) % h]][y[i]]
            p += pr
        q[y] = p / h
    return q


def kl_float(p, q):
    return sum(float(pv) * math.log(float(pv) / float(q[y])) for y, pv in p.items() if pv > 0)


def check_channel():
    # K = lambda I + (1-lambda) Pi, Pi = 11^T/4
    ok = True
    for a in range(4):
        for b in range(4):
            rhs = LAM * (1 if a == b else 0) + (1 - LAM) * Fraction(1, 4)
            ok = ok and CH[a][b] == rhs
    check("K = lambda I + (1-lambda) 11^T/4 exactly", ok)
    check("K symmetric", all(CH[a][b] == CH[b][a] for a in range(4) for b in range(4)))
    # A = I + (1/56) 11^T has eigenvalues 15/14 and 1
    check("1/56 = (1-lambda)/(4 lambda)", Fraction(1, 56) == (1 - LAM) / (4 * LAM))


def check_lemma_A_pairs():
    """Theorem A on small same-length pairs: KL >= lambda^2/h^2."""
    pairs = [
        ([0, 0, 1, 0, 1], [0, 0, 0, 1, 1], 2),
        ([0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 1], 3),
        ([0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], 4),
    ]
    for S, T, L in pairs:
        h = len(S)
        assert h == len(T)
        qS, qT = read_law(S, L), read_law(T, L)
        v = kl_float(qS, qT)
        bound = float(LAM ** 2) / h ** 2
        check(f"Theorem A: KL={v:.6g} >= lambda^2/h^2={bound:.6g} (L={L},h={h})", v >= bound)


def check_family_structure():
    for L in range(4, 10):
        S, T = family(L)
        h = 2 * L
        cS, cT = window_counts(S, L), window_counts(T, L)
        D = {k: cS.get(k, 0) - cT.get(k, 0) for k in set(cS) | set(cT)}
        D = {k: v for k, v in D.items() if v}
        ok = (primitive(S) and primitive(T)
              and spectrum(S, L - 1) == spectrum(T, L - 1)
              and spectrum(S, L) != spectrum(T, L)
              and Counter(S) == Counter(T)
              and len(D) == 8
              and all(abs(v) == 1 for v in D.values()))
        check(f"family L={L}: primitive, equal composition, equal (L-1)-spectrum, "
              f"different L-spectrum, |supp D|=8, entries +-1", ok)
        # exact displayed form of D
        u1 = tuple([0] * (L - 2) + [1])
        u2 = tuple([1] + [0] * (L - 3) + [1])
        u3 = tuple([0, 1] + [0] * (L - 3))
        u4 = tuple([1, 1] + [0] * (L - 3))
        want = {}
        for u, s in ((u1, 1), (u2, -1), (u3, -1), (u4, 1)):
            want[u + (0,)] = want.get(u + (0,), 0) + s
            want[u + (1,)] = want.get(u + (1,), 0) - s
        want = {w: Fraction(v, 2 * L) for w, v in want.items() if v}
        check(f"family L={L}: D has the displayed eight-window form",
              {w: Fraction(v, 2 * L) for w, v in D.items()} == want)
        if L <= 8:
            # singleton own-length fibre, exhaustive over binary words of length h
            words = [w for w in product((0, 1), repeat=h) if tuple(w) == min(rotations(w))]
            by = defaultdict(list)
            for w in words:
                by[spectrum(w, L)].append(w)
            single = len(by[spectrum(S, L)]) == 1 and len(by[spectrum(T, L)]) == 1
            check(f"family L={L}: singleton own-length L-spectrum fibre", single)


def apply_A_tensor(D, L):
    """A^{tensor (L-2)} D on the middle coordinates 1..L-2 (0-based), exact.

    D is a dict from L-tuples of letters to Fractions.
    A = I + (1/56) 11^T.
    """
    cur = dict(D)
    for i in range(1, L - 1):
        nxt = defaultdict(Fraction)
        for w, v in cur.items():
            nxt[w] += v
            for b in range(4):
                w2 = w[:i] + (b,) + w[i + 1:]
                nxt[w2] += v * Fraction(1, 56)
        cur = {w: v for w, v in nxt.items() if v}
    return cur


def check_identity():
    """q_S - q_T = lambda^L A^{tensor (L-2)} D exactly, for family L=4."""
    L = 4
    S, T = family(L)
    qS, qT = read_law(S, L), read_law(T, L)
    cS, cT = window_counts(S, L), window_counts(T, L)
    D = {k: Fraction(cS.get(k, 0) - cT.get(k, 0), 2 * L) for k in set(cS) | set(cT)}
    D = {k: v for k, v in D.items() if v}
    rhs = apply_A_tensor(D, L)
    rhs = {w: v * LAM ** L for w, v in rhs.items()}
    diff = {y: (qS[y] - qT[y]) - rhs.get(y, Fraction(0)) for y in product(range(4), repeat=L)}
    check("Lemma B identity q_S - q_T = lambda^L A^{tensor(L-2)} D (L=4)",
          all(v == 0 for v in diff.values()))


def check_decomposition():
    """The conditional-mixture identity used in the proof of Theorem A.

    For S = 0000101, T = 0001001, L = 3 (k* = 3, so k = 2):
    KL(q_S||q_T) = sum_v q_V(v) KL(m_S(v)||m_T(v)).
    """
    S = [0, 0, 0, 0, 1, 0, 1]
    T = [0, 0, 0, 1, 0, 0, 1]
    L = 3
    k = 2
    h = len(S)
    cS, cT = window_counts(S, L), window_counts(T, L)
    nS, nT = defaultdict(int), defaultdict(int)
    for w, c in cS.items():
        nS[w[:k + 1]] += c
    for w, c in cT.items():
        nT[w[:k + 1]] += c
    assert all(sum(nS[u + (a,)] for a in range(4))
               == sum(nT[u + (a,)] for a in range(4)) for u in product(range(4), repeat=k))
    qS, qT = read_law(S, L), read_law(T, L)
    lhs = kl_float(qS, qT)
    rhs = 0.0
    for v in product(range(4), repeat=k):
        M = {u: math.prod(float(CH[v[i]][u[i]]) for i in range(k))
             for u in product(range(4), repeat=k)}
        C = sum(M[u] * sum(nS[u + (a,)] for a in range(4)) for u in M)
        if C == 0:
            continue
        mS = [(1 - float(LAM)) / 4 + float(LAM) * sum(M[u] * nS[u + (a,)] for u in M) / C
              for a in range(4)]
        mT = [(1 - float(LAM)) / 4 + float(LAM) * sum(M[u] * nT[u + (a,)] for u in M) / C
              for a in range(4)]
        kv = sum(mS[a] * math.log(mS[a] / mT[a]) for a in range(4) if mS[a] > 0)
        rhs += (C / h) * kv
    check(f"conditional-mixture identity (S=0000101, T=0001001, L=3): "
          f"{lhs:.9f} = {rhs:.9f}", abs(lhs - rhs) < 1e-9)


def check_kstar_marginal_failure():
    """nstar3's pair: k*=3=L but K^{tensor L} D != lambda^L D; the A form holds."""
    S = [0, 0, 0, 0, 1, 0, 1]
    T = [0, 0, 0, 1, 0, 0, 1]
    L = 3
    cS, cT = window_counts(S, L), window_counts(T, L)
    h = len(S)
    D = {k: Fraction(cS.get(k, 0) - cT.get(k, 0), h) for k in set(cS) | set(cT)}
    D = {k: v for k, v in D.items() if v}
    qS, qT = read_law(S, L), read_law(T, L)
    plain = {y: LAM ** L * D.get(y, Fraction(0)) for y in product(range(4), repeat=L)}
    check("K^{tensor L} D != lambda^L D for nstar3's pair",
          any(qS[y] - qT[y] != plain[y] for y in product(range(4), repeat=L)))
    rhs = apply_A_tensor(D, L)
    check("K^{tensor L} D = lambda^L A^{tensor(L-2)} D for nstar3's pair",
          all(qS[y] - qT[y] == LAM ** L * rhs.get(y, Fraction(0))
              for y in product(range(4), repeat=L)))


def kappa_total(L):
    S, T = family(L)
    cS, cT = window_counts(S, L), window_counts(T, L)
    D = {k: cS.get(k, 0) - cT.get(k, 0) for k in set(cS) | set(cT)}
    prefs = sorted({w[:L - 1] for w, v in D.items() if v})
    total = 0.0
    for u in prefs:
        nS = [cS.get(u + (c,), 0) for c in range(4)]
        nT = [cT.get(u + (c,), 0) for c in range(4)]
        n = sum(nS)
        assert n == sum(nT) and n > 0
        p = [x / n for x in nS]
        q = [x / n for x in nT]
        kap = 0.0
        for a in range(4):
            x = float(1 - LAM) / 4 + float(LAM) * p[a]
            y = float(1 - LAM) / 4 + float(LAM) * q[a]
            if x > 0:
                kap += x * math.log(x / y)
        total += n * kap
    return total


def check_kappa():
    target = float(56 / 15) * math.log(57)
    vals = [kappa_total(L) for L in range(8, 15)]
    check(f"kappa_total = (56/15) log 57 = {target:.6f} for L=8..14",
          all(abs(v - target) < 1e-9 for v in vals))


def kl_family(L):
    """Exact probabilities via the 0/1/other category grouping, float logs."""
    K0 = {0: 19 / 20, 1: 1 / 60, 2: 1 / 60}
    K1 = {0: 1 / 60, 1: 19 / 20, 2: 1 / 60}
    mult = {0: 1, 1: 1, 2: 2}
    S, T = family(L)
    hS = Counter()
    hT = Counter()
    for W, hh in ((S, hS), (T, hT)):
        for x in range(2 * L):
            hh[tuple(i for i in range(L) if W[(x + i) % (2 * L)] == 1)] += 1
    mS = list(hS.items())
    mT = list(hT.items())
    kl = 0.0
    for v in product((0, 1, 2), repeat=L - 1):
        q0 = 1.0
        for x in v:
            q0 *= K0[x]
        for c in (0, 1, 2):
            w = q0 * K0[c]
            for x in v:
                w *= mult[x]
            w *= mult[c]
            HS = sum(k * math.prod(K1[c if i == L - 1 else v[i]] / K0[c if i == L - 1 else v[i]]
                                   for i in m) for m, k in mS)
            HT = sum(k * math.prod(K1[c if i == L - 1 else v[i]] / K0[c if i == L - 1 else v[i]]
                                   for i in m) for m, k in mT)
            qS = w * HS / (2 * L)
            qT = w * HT / (2 * L)
            if qS > 0:
                kl += qS * math.log(qS / qT)
    return kl


def check_kl_table():
    expected = {4: 1.21203, 5: 0.957926, 6: 0.794586, 7: 0.677907, 8: 0.59045,
                9: 0.522471, 10: 0.468126, 11: 0.423696, 12: 0.386702}
    for L, want in expected.items():
        got = kl_family(L)
        check(f"family KL at L={L}: {got:.6f} (recorded {want})", abs(got - want) < 5e-4)
        # rigorous bracket
        low = float(LAM ** 2) / (2 * L) ** 2
        high = float(56 / 15) * math.log(57) / (2 * L)
        check(f"family L={L}: bracket {low:.3g} <= KL <= {high:.3g}", low <= got <= high)


def main():
    check_channel()
    check_lemma_A_pairs()
    check_family_structure()
    check_identity()
    check_decomposition()
    check_kstar_marginal_failure()
    check_kappa()
    check_kl_table()
    if FAILS:
        raise SystemExit(f"{len(FAILS)} checks failed")
    print("all checks passed")


if __name__ == "__main__":
    main()
