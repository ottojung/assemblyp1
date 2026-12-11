#!/usr/bin/env python3
"""Independent audit checks for nstar4-uniform-separation-506.md (#506).

Independent code: imports neither the shipped verifier nor any research-branch
file.  Exact rational arithmetic where the object is small; floating-point
logs only for KL values (labelled in the output).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import math

LAM = Fraction(14, 15)
LAMF = 14 / 15
CH = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
      for a in range(4)]
CHF = [[19 / 20 if a == b else 1 / 60 for b in range(4)] for a in range(4)]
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


def window_counts(w, k):
    h = len(w)
    c = Counter()
    for x in range(h):
        c[tuple(w[(x + i) % h] for i in range(k))] += 1
    return c


def read_law_exact(w, L):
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
    return sum(float(pv) * math.log(float(pv) / float(q[y]))
               for y, pv in p.items() if pv > 0)


def family(L):
    return [0] * L + [1] + [0] * (L - 3) + [1, 1], \
        [0] * L + [1, 1] + [0] * (L - 3) + [1]


def test_channel():
    ok = all(CH[a][b] == LAM * (a == b) + (1 - LAM) * Fraction(1, 4)
             for a in range(4) for b in range(4))
    check("K = lambda I + (1-lambda) 11^T/4 exactly", ok)
    check("K symmetric",
          all(CH[a][b] == CH[b][a] for a in range(4) for b in range(4)))
    check("1/56 = (1-lambda)/(4 lambda)",
          Fraction(1, 56) == (1 - LAM) / (4 * LAM))
    # A = I + (1/56) 11^T eigenvalues: 15/14 on constants, 1 on sum-zero
    one = [1, 1, 1, 1]
    a_one = [1 + Fraction(4, 56)] * 4
    check("A 1 = (15/14) 1",
          all(x == Fraction(15, 14) for x in a_one) and one == one)
    v = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    av = [v[i] + sum(v) * Fraction(1, 56) for i in range(4)]
    check("A fixes sum-zero vectors", av == v)
    check("lambda (15/14) = 1", LAM * Fraction(15, 14) == 1)
    check("2 lambda^4 = 76832/50625",
          2 * LAM ** 4 == Fraction(76832, 50625))
    check("lambda^2 = 196/225", LAM ** 2 == Fraction(196, 225))


def test_hellinger_identities():
    # Unnormalized convention Ht = sum (sqrt p - sqrt q)^2 = 2(1 - rho).
    import random
    rng = random.Random(7)
    ok_id = True
    ok_lb = True
    for _ in range(3000):
        a = [rng.random() + 1e-6 for _ in range(4)]
        b = [rng.random() + 1e-6 for _ in range(4)]
        sa, sb = sum(a), sum(b)
        P = [x / sa for x in a]
        Q = [x / sb for x in b]
        r = sum(math.sqrt(P[i] * Q[i]) for i in range(4))
        ht = sum((math.sqrt(P[i]) - math.sqrt(Q[i])) ** 2
                 for i in range(4))
        l1 = sum(abs(P[i] - Q[i]) for i in range(4))
        ok_id = ok_id and abs((1 - r) - ht / 2) < 1e-12
        ok_lb = ok_lb and ht + 1e-12 >= l1 ** 2 / 4
    check("1 - rho = Ht/2 (unnormalized Hellinger)", ok_id)
    check("Ht >= ||.||_1^2/4", ok_lb)


def test_bridge_refutation():
    # The step "KL(mix) >= sum w 2(1-rho^u)" is false in general.
    # Swap mixture: P1 = Q2 = d0, P2 = Q1 = d1, w = (1/2, 1/2).
    d0 = [1.0, 0.0, 0.0, 0.0]
    d1 = [0.0, 1.0, 0.0, 0.0]
    pm = [0.5, 0.5, 0.0, 0.0]
    lhs = sum(pm[a] * math.log(pm[a] / pm[a]) for a in range(4)
              if pm[a] > 0)
    r = math.sqrt(d0[0] * d1[0])  # rho(d0, d1) = 0
    rhs = 2 * (1 - r)
    check("bridge step refuted abstractly (0 >= 2 is false)",
          not lhs >= rhs)
    # Joint convexity goes the other way: KL(mix) <= sum w KL.
    P1 = [0.9, 0.1, 0.0, 0.0]
    P2 = [0.1, 0.9, 0.0, 0.0]
    Q = [0.5, 0.5, 0.0, 0.0]
    m = [0.5, 0.5, 0.0, 0.0]
    klm = sum(m[a] * math.log(m[a] / Q[a]) for a in range(4)
              if m[a] > 0)
    avg = 0.5 * (sum(P1[a] * math.log(P1[a] / Q[a]) for a in range(4)
                     if P1[a] > 0)
                 + sum(P2[a] * math.log(P2[a] / Q[a]) for a in range(4)
                       if P2[a] > 0))
    check("convexity gives KL(mix) <= average (upper, not lower)",
          klm <= avg + 1e-12)


def test_kstar1_repair():
    # k* = 1: single-component chain rule; KL >= lambda^2/h^2 exactly.
    for h, L in [(5, 2), (5, 3), (6, 2)]:
        S = [0] * (h - 1) + [1]
        T = [0] * (h - 1) + [2]
        qS, qT = read_law_exact(S, L), read_law_exact(T, L)
        v = kl_float(qS, qT)
        bound = float(LAM ** 2) / h ** 2
        check(f"k*=1 repair: KL={v:.6g} >= lam^2/h^2={bound:.6g} "
              f"(h={h},L={L})", v >= bound)


def test_kstar2_repair():
    # First-2-read marginal collapses: (r_S - r_T) = (lam^2/h) delta.
    S = [0, 0, 0, 0, 1, 2]
    T = [0, 0, 0, 0, 2, 1]
    h = 6
    cS, cT = window_counts(S, 2), window_counts(T, 2)
    delta = {(u, c): cS.get(u + (c,), 0) - cT.get(u + (c,), 0)
             for u in product(range(4), repeat=1) for c in range(4)}
    check("k*=2: ||delta||_1 >= 4 (integer zero row/col sums)",
          sum(abs(v) for v in delta.values()) >= 4)

    def rmarg(w):
        r = {}
        for y in product(range(4), repeat=2):
            p = Fraction(0)
            for x in range(h):
                p += CH[w[x]][y[0]] * CH[w[(x + 1) % h]][y[1]]
            r[y] = p / h
        return r

    rS, rT = rmarg(S), rmarg(T)
    ok = all(rS[(v, c)] - rT[(v, c)] == LAM ** 2 * delta[((v,), c)] / h
             for v in range(4) for c in range(4))
    check("k*=2: (r_S - r_T) = (lam^2/h) delta exactly", ok)
    qS, qT = read_law_exact(S, 2), read_law_exact(T, 2)
    v = kl_float(qS, qT)
    bound = 8 * float(LAM ** 4) / h ** 2
    check(f"k*=2 repair: KL={v:.6g} >= 8 lam^4/h^2={bound:.6g}",
          v >= bound)
    check("8 lam^4/h^2 >= lam^2/h^2", 8 * float(LAM ** 2) >= 1)
    # Multiple-length k* = 2 pair: h = 4, h' = 8.
    S2 = [0, 0, 1, 1]
    T2 = [0, 0, 0, 0, 1, 1, 1, 1]
    qS2, qT2 = read_law_exact(S2, 2), read_law_exact(T2, 2)
    v2 = kl_float(qS2, qT2)
    b2 = 8 * float(LAM ** 4) / 8 ** 2
    check(f"k*=2 cross-length (4|8): KL={v2:.6g} >= 8 lam^4/h'^2={b2:.6g}",
          v2 >= b2)
    # Non-multiple k* = 2 pair: h = 4, h' = 6.
    S3 = [0, 0, 1, 1]
    T3 = [0, 0, 0, 1, 1, 1]
    qS3, qT3 = read_law_exact(S3, 2), read_law_exact(T3, 2)
    v3 = kl_float(qS3, qT3)
    b3 = 2 * float(LAM ** 4) / (4 ** 2 * 6 ** 2)
    check(f"k*=2 non-multiple (4,6): KL={v3:.6g} >= 2 lam^4/(h^2 h'^2)="
          f"{b3:.6g}", v3 >= b3)


def apply_A_tensor(D, L):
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


def test_lemma_B():
    for L, S, T in [(4, *family(4)),
                    (3, [0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0, 1])]:
        h = len(S)
        cS, cT = window_counts(S, L), window_counts(T, L)
        D = {k: Fraction(cS.get(k, 0) - cT.get(k, 0), h)
             for k in set(cS) | set(cT)}
        D = {k: v for k, v in D.items() if v}
        qS, qT = read_law_exact(S, L), read_law_exact(T, L)
        rhs = apply_A_tensor(D, L)
        rhs = {w: v * LAM ** L for w, v in rhs.items()}
        ok = all(qS[y] - qT[y] == rhs.get(y, Fraction(0))
                 for y in product(range(4), repeat=L))
        check(f"Lemma B identity at L={L}", ok)
    # A can shrink the l1 norm of a signed measure
    mu = [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(4)]
    amu = [mu[i] + sum(mu) * Fraction(1, 56) for i in range(4)]
    check("A can shrink l1 (example)",
          sum(abs(x) for x in amu) < sum(abs(x) for x in mu))


def test_family_structure():
    for L in range(4, 13):
        S, T = family(L)
        h = 2 * L
        cS, cT = window_counts(S, L), window_counts(T, L)
        D = {k: cS.get(k, 0) - cT.get(k, 0) for k in set(cS) | set(cT)}
        D = {k: v for k, v in D.items() if v}
        ok = (primitive(S) and primitive(T)
              and window_counts(S, L - 1) == window_counts(T, L - 1)
              and cS != cT
              and Counter(S) == Counter(T)
              and len(D) == 8
              and all(abs(v) == 1 for v in D.values()))
        check(f"family L={L}: primitive, equal comp, equal (L-1)-spec, "
              f"different L-spec, |supp D|=8 entries +-1", ok)
        u1 = tuple([0] * (L - 2) + [1])
        u2 = tuple([1] + [0] * (L - 3) + [1])
        u3 = tuple([0, 1] + [0] * (L - 3))
        u4 = tuple([1, 1] + [0] * (L - 3))
        want = {}
        for u, s in ((u1, 1), (u2, -1), (u3, -1), (u4, 1)):
            want[u + (0,)] = want.get(u + (0,), 0) + s
            want[u + (1,)] = want.get(u + (1,), 0) - s
        check(f"family L={L}: D has the displayed eight-window form",
              {w: Fraction(v, 2 * L) for w, v in D.items()} ==
              {w: Fraction(v, 2 * L) for w, v in want.items()})
        # each differing prefix occurs once, successors (1,0) vs (0,1)
        prefs = sorted({w[:L - 1] for w, v in D.items() if v})
        okp = True
        for u in prefs:
            nS = [cS.get(u + (c,), 0) for c in range(4)]
            nT = [cT.get(u + (c,), 0) for c in range(4)]
            okp = okp and sum(nS) == 1 and sum(nT) == 1
            # successors are (1,0) vs (0,1) on letters {A,C} = {0,1}
            okp = okp and {tuple(nS), tuple(nT)} == \
                {(1, 0, 0, 0), (0, 1, 0, 0)}
        check(f"family L={L}: four differing prefixes occur once, "
              f"successors (1,0)/(0,1)", okp)
    # singleton own-length fibre, exhaustive over binary words
    for L in range(4, 9):
        S, T = family(L)
        h = 2 * L
        words = [w for w in product((0, 1), repeat=h)
                 if tuple(w) == min(rotations(w))]
        by = defaultdict(list)
        for w in words:
            key = tuple(sorted(window_counts(w, L).items()))
            by[key].append(w)
        skey = tuple(sorted(window_counts(S, L).items()))
        tkey = tuple(sorted(window_counts(T, L).items()))
        single = len(by[skey]) == 1 and len(by[tkey]) == 1
        check(f"family L={L}: singleton own-length L-spectrum fibre",
              single)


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
            x = (1 - LAMF) / 4 + LAMF * p[a]
            y = (1 - LAMF) / 4 + LAMF * q[a]
            if x > 0:
                kap += x * math.log(x / y)
        total += n * kap
    return total


def kl_chi2_grouped(L):
    K0 = {0: 19 / 20, 1: 1 / 60, 2: 1 / 60}
    K1 = {0: 1 / 60, 1: 19 / 20, 2: 1 / 60}
    S, T = family(L)
    hS = Counter()
    hT = Counter()
    for W, hh in ((S, hS), (T, hT)):
        for x in range(2 * L):
            hh[tuple(i for i in range(L) if W[(x + i) % (2 * L)] == 1)] += 1
    mS = list(hS.items())
    mT = list(hT.items())
    kl = 0.0
    chi2 = 0.0
    for v in product((0, 1, 2), repeat=L):
        mult = 2 ** sum(1 for x in v if x == 2)
        q0 = 1.0
        for x in v:
            q0 *= K0[x]
        hsw = sum(k * math.prod(K1[v[i]] / K0[v[i]] for i in m)
                  for m, k in mS)
        htw = sum(k * math.prod(K1[v[i]] / K0[v[i]] for i in m)
                  for m, k in mT)
        qS = q0 * hsw / (2 * L)
        qT = q0 * htw / (2 * L)
        if qS > 0:
            kl += mult * qS * math.log(qS / qT)
        if qT > 0:
            chi2 += mult * (qS - qT) ** 2 / qT
    return kl, chi2


def test_theorem_D():
    target = float(56 / 15) * math.log(57)
    vals = [kappa_total(L) for L in range(4, 11)]
    check(f"sum n kappa = (56/15) log 57 = {target:.6f} for L=4..10",
          all(abs(v - target) < 1e-9 for v in vals))
    one = (14 / 15) * math.log(57)
    check(f"single-coordinate kappa = (14/15) log 57 = {one:.6f}",
          abs(kappa_total(4) / 4 - one) < 1e-12)
    expected = {4: 1.21203, 5: 0.957926, 6: 0.794586, 7: 0.677907,
                8: 0.59045, 9: 0.522471, 10: 0.468126, 11: 0.423696,
                12: 0.386702}
    for L, want in expected.items():
        got, c2 = kl_chi2_grouped(L)
        check(f"family KL at L={L}: {got:.6f} (recorded {want})",
              abs(got - want) < 5e-4)
        low = float(LAM ** 2) / (2 * L) ** 2
        high = float(56 / 15) * math.log(57) / (2 * L)
        check(f"family L={L}: bracket {low:.3g} <= KL <= {high:.3g}",
              low <= got <= high)
        check(f"family L={L}: chi2*L in [30,33] ({c2 * L:.2f})",
              30 <= c2 * L <= 33)


def test_bridge_on_words():
    # Consistency only (not proof): LHS >= RHS* on the note's examples.
    lam = LAMF
    pairs = [
        ([0, 0, 1, 0, 1], [0, 0, 0, 1, 1], 2),
        ([0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 1], 3),
        ([0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], 4),
        ([0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0, 1], 3),
        ([0] * 4 + [1] + [0] + [1, 1], [0] * 4 + [1, 1] + [0] + [1], 4),
    ]
    for S, T, L in pairs:
        h = len(S)
        k = 0
        while k < L and window_counts(S, k + 1) == window_counts(T, k + 1):
            k += 1
        cS, cT = window_counts(S, L), window_counts(T, L)
        nS = defaultdict(lambda: [0] * 4)
        nT = defaultdict(lambda: [0] * 4)
        for w, c in cS.items():
            nS[w[:k]][w[k]] += c
        for w, c in cT.items():
            nT[w[:k]][w[k]] += c
        rhs = 0.0
        for u in set(nS) | set(nT):
            n = sum(nS[u])
            if n == 0 or list(nS[u]) == list(nT[u]):
                continue
            P = [(1 - lam) / 4 + lam * nS[u][c] / n for c in range(4)]
            Q = [(1 - lam) / 4 + lam * nT[u][c] / n for c in range(4)]
            r = sum(math.sqrt(P[a] * Q[a]) for a in range(4))
            rhs += 2 * (n / h) * (1 - r)
        qS, qT = read_law_exact(S, L), read_law_exact(T, L)
        lhs = kl_float(qS, qT)
        check(f"bridge consistent (L={L},h={h}): KL={lhs:.6g} >= "
              f"RHS*={rhs:.6g}", lhs >= rhs - 1e-9)
        check(f"conclusion holds (L={L},h={h}): KL >= lam^2/h^2",
              lhs >= float(LAM ** 2) / h ** 2 - 1e-12)


def test_same_length_census():
    # Binary same-length pairs, h <= 5: conclusion KL >= lam^2/h^2.
    worst = 1e9
    n = 0
    for h in range(2, 6):
        words = list(product((0, 1), repeat=h))
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                S, T = words[i], words[j]
                for L in range(2, h + 1):
                    if window_counts(S, L) == window_counts(T, L):
                        continue
                    n += 1
                    qS, qT = read_law_exact(S, L), read_law_exact(T, L)
                    v = kl_float(qS, qT)
                    r = v / (float(LAM ** 2) / h ** 2)
                    worst = min(worst, r)
    check(f"same-length binary census h<=5 ({n} pairs): min "
          f"KL/(lam^2/h^2) = {worst:.4f} >= 1", worst >= 1)


def test_cross_length_spots():
    # Finite evidence only: survivor-like cross-length pairs above target.
    pairs = [
        ([0, 0, 1, 1], [0, 0, 0, 1, 1, 1], 2),
        ([0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1], 2),
        ([0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1], 2),
    ]
    for S, T, L in pairs:
        h, hp = len(S), len(T)
        B = max(h, hp)
        qS, qT = read_law_exact(S, L), read_law_exact(T, L)
        v = kl_float(qS, qT)
        check(f"cross-length spot h={h},h'={hp},L={L}: "
              f"KL/(L/B^4) = {v / (L / B ** 4):.2f} >= 1",
              v >= L / B ** 4)


def main():
    test_channel()
    test_hellinger_identities()
    test_bridge_refutation()
    test_kstar1_repair()
    test_kstar2_repair()
    test_lemma_B()
    test_family_structure()
    test_theorem_D()
    test_bridge_on_words()
    test_same_length_census()
    test_cross_length_spots()
    if FAILS:
        raise SystemExit(f"{len(FAILS)} checks failed")
    print("all checks passed")


if __name__ == "__main__":
    main()
