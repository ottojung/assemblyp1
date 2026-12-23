#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-orient-506.md.

Standard library only.  Integers and ``Fraction`` only: no floating point in
any decision, no randomness, no substring tests (all words are tuples of
letters and all comparisons are structural).  Own code, shared with no other
506 verifier.

It checks the finite and exact instances of the note:

  [A] antipodal pair symmetry: for even h and d = h/2, every circular word x
      of length h has n_ab = n_ba at distance d, its endpoint marginal at
      read length L = d+1 is symmetric, and the ordered endpoint-pair
      multiset of x equals that of reverse(x) (exhaustive at h = 4, 6, 8);
      a nonzero off-diagonal count pair is pinned so the symmetry is not
      0 == 0; the closed form P(a,b)*h = h*c^2 + c*dm*(cnt_a+cnt_b) + dm^2*n_ab
      (c = 1/60, dm = 14/15) is checked exactly;
  [B] in-class instances: at (h, L) = (6,4) and (8,5), by exhaustive
      grouping of all length-h words by their L-window multiset, the word
      x = A^{h-2} C G has a singleton fibre of size h, is primitive,
      reverse(x) is not a rotation of x, and the endpoint marginals agree
      while the full read laws differ;
  [C] ZC pair at L = 2..5: the exact read-law difference D = q_S - q_g is
      invariant under read reversal, every antisymmetric feature has
      sum D*phi = 0, the ordered endpoint marginals of q_g and q_S are
      symmetric, and sum D = 0;
  [D] read-read interactions: at small L and several x, the pairwise
      collision kernel has equal mean under x and reverse(x), an
      antisymmetric kernel flips sign, and the exact formula
      E_x[f]-E_{x'}[f] = 2*sum q(y)q(z) f_a(y,z) holds; at ZC an
      endpoint-based antisymmetric kernel has zero mean difference;
  [F] ZC pins: the exact collision second-moment gaps P2(S)-P2(g) at
      L = 2..5 (all negative) and the ordered endpoint chain at
      L = 19362 (a > p > 0, z >= 102/100, n*p*(z-1)^2/(2z) >= 10^14);
  [E] mutations (--mutate only): the checks of [A]-[D] are shown to fail on
      deliberately wrong variants (wrong distance, wrong kernel symmetry,
      wrong difference vector), so the primary checks are not vacuous.

Peak memory is a few tens of MB; the default run is a few seconds.
"""

import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

SIG = "ACGT"
LETTERS = tuple(SIG)
P_MATCH = Fraction(19, 20)
P_MISS = Fraction(1, 60)
C_MISS = Fraction(1, 60)
D_MATCH = Fraction(14, 15)

CHECKS = 0
FAILS = []


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(label)


def K(a, b):
    return P_MATCH if a == b else P_MISS


def rev(w):
    return w[::-1]


def words(length):
    return product(LETTERS, repeat=length)


def spectrum(w, L):
    """Length-L cyclic window multiset of the circular word w (tuple)."""
    h = len(w)
    return Counter(tuple(w[(i + k) % h] for k in range(L)) for i in range(h))


def key(counter):
    """Hashable form of a Counter."""
    return tuple(sorted(counter.items()))


def read_law(w, L):
    """q_w on every read, exactly (Fraction)."""
    h = len(w)
    p = spectrum(w, L)
    q = {}
    for y in words(L):
        s = Fraction(0)
        for v, cnt in p.items():
            pr = Fraction(cnt, h)
            for k in range(L):
                pr *= K(y[k], v[k])
            s += pr
        q[y] = s
    return q


def endpoint_marginal(w, L):
    """P(a,b) = Pr[Y_0 = a, Y_{L-1} = b] under q_w, times |w| (exact)."""
    h = len(w)
    P = defaultdict(Fraction)
    for i in range(h):
        for a in LETTERS:
            ka = K(a, w[i])
            for b in LETTERS:
                P[(a, b)] += ka * K(b, w[(i + L - 1) % h])
    return P


def primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return False
    return True


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


# --------------------------------------------------------------------------
# [A] antipodal pair symmetry
# --------------------------------------------------------------------------

def block_A():
    for h in (4, 6, 8):
        d = h // 2
        L = d + 1
        for x in words(h):
            x = tuple(x)
            nab = Counter((x[i], x[(i + d) % h]) for i in range(h))
            check(all(nab[(a, b)] == nab[(b, a)] for a in SIG for b in SIG),
                  f"A n_ab symmetric h={h} x={x}")
            M = Counter((x[i], x[(i + d) % h]) for i in range(h))
            Mr = Counter((rev(x)[i], rev(x)[(i + d) % h]) for i in range(h))
            check(M == Mr, f"A endpoint multiset h={h} x={x}")
        # a nonzero off-diagonal pin: the symmetry is not 0 == 0
        w = tuple("A" * (h - 2) + "CG")
        pairs = Counter((w[i], w[(i + d) % h]) for i in range(h))
        check(pairs[("A", "C")] == pairs[("C", "A")] == 1,
              f"A nonzero off-diagonal pin h={h}")
        # exact marginal symmetry and closed form (all words at h = 4, 6;
        # a deterministic sample at h = 8 keeps the run fast)
        step = 1 if h <= 6 else 97
        for idx, x in enumerate(words(h)):
            if idx % step:
                continue
            x = tuple(x)
            P = endpoint_marginal(x, L)
            nab = Counter((x[i], x[(i + d) % h]) for i in range(h))
            check(all(P[(a, b)] == P[(b, a)] for a in SIG for b in SIG),
                  f"A marginal symmetric h={h} x={x}")
            cnt = Counter(x)
            ok = True
            for a in SIG:
                for b in SIG:
                    formula = (h * C_MISS * C_MISS
                               + C_MISS * D_MATCH * (cnt[a] + cnt[b])
                               + D_MATCH * D_MATCH * nab[(a, b)])
                    ok = ok and P[(a, b)] == formula
            check(ok, f"A marginal closed form h={h} x={x}")
    # the condition is specific to d = h/2: h/2+1 fails at h = 6
    x = tuple("AAACCG")
    nab = Counter((x[i], x[(i + 4) % 6]) for i in range(6))
    check(nab[("A", "C")] != nab[("C", "A")],
          "A sensitivity: d = h/2+1 breaks n_ab symmetry")


# --------------------------------------------------------------------------
# [B] in-class instances
# --------------------------------------------------------------------------

def block_B():
    for h, L in ((6, 4), (8, 5)):
        groups = defaultdict(list)
        for x in words(h):
            groups[key(spectrum(tuple(x), L))].append(x)
        x = tuple("A" * (h - 2) + "CG")
        grp = groups[key(spectrum(x, L))]
        check(len(grp) == h, f"B singleton fibre h={h} L={L}")
        check(all(tuple(w) in rotations(x) for w in grp),
              f"B fibre is the rotation class h={h}")
        check(primitive(x), f"B primitive h={h}")
        check(tuple(rev(x)) not in rotations(x), f"B reverse not a rotation h={h}")
        # the endpoint marginal is exactly symmetric for this pair
        P = endpoint_marginal(x, L)
        Pr = endpoint_marginal(tuple(rev(x)), L)
        check(all(P[(a, b)] == P[(b, a)] == Pr[(a, b)]
                  for a in SIG for b in SIG), f"B pair marginals h={h}")
        # Theorem 3 is an endpoint statement: the endpoint marginals agree
        # but the full read laws differ (interior coordinates still separate)
        check(read_law(x, L) != read_law(tuple(rev(x)), L),
              f"B full read laws differ h={h}")


# --------------------------------------------------------------------------
# [C] ZC pair: reversal invariance of D and antisymmetric mean blindness
# --------------------------------------------------------------------------

def zc_pair(L):
    S = tuple("A" * (L + 5) + "C")
    g = tuple("A" * (L + 12) + "C" + "A" * (L - 2) + "C")
    return S, g


def antisymmetrize(psi):
    return lambda y: psi(y) - psi(rev(y))


def block_C():
    for L in (2, 3, 4, 5):
        S, g = zc_pair(L)
        qS = read_law(S, L)
        qg = read_law(g, L)
        D = {y: qS[y] - qg[y] for y in qS}
        check(sum(D.values()) == 0, f"C sum D = 0 L={L}")
        check(all(D[y] == D[rev(y)] for y in D), f"C D reversal invariant L={L}")
        psis = [
            lambda y: Fraction(1 if y[0] == "A" else 0),
            lambda y: Fraction(1 if (y[0] == "A" and y[-1] == "C") else 0),
            lambda y: Fraction(y.count("C")),
            lambda y: Fraction(1 if y[0] == "G" else 0),
            lambda y: Fraction(1 if (y[0] == "A" and y[1 % L] == "C") else 0),
        ]
        for j, psi in enumerate(psis):
            phi = antisymmetrize(psi)
            check(all(phi(rev(y)) == -phi(y) for y in D),
                  f"C antisymmetric feature L={L} j={j}")
            check(sum(D[y] * phi(y) for y in D) == 0,
                  f"C antisymmetric mean zero L={L} j={j}")
        Pg = defaultdict(Fraction)
        PS = defaultdict(Fraction)
        for y in qg:
            Pg[(y[0], y[-1])] += qg[y]
            PS[(y[0], y[-1])] += qS[y]
        check(all(Pg[(a, b)] == Pg[(b, a)] for a in SIG for b in SIG),
              f"C P_g symmetric L={L}")
        check(all(PS[(a, b)] == PS[(b, a)] for a in SIG for b in SIG),
              f"C P_S symmetric L={L}")


# --------------------------------------------------------------------------
# [D] read-read interactions
# --------------------------------------------------------------------------

def pair_mean(q, f):
    ys = list(q)
    return sum(q[y] * q[z] * f(y, z) for y in ys for z in ys)


def block_D():
    collision = lambda y, z: Fraction(1 if y == z else 0)
    gk = lambda y, z: Fraction((1 if y[0] == "A" else 0) * (1 if z[-1] == "C" else 0))
    fa = lambda y, z: (gk(y, z) - gk(rev(y), rev(z))) / 2
    for L in (2, 3):
        for xstr in ("AC", "ACG", "AACG", "ACAG", "AACC"):
            x = tuple(xstr)
            if len(x) < L:
                continue
            q = read_law(x, L)
            qr = read_law(tuple(rev(x)), L)
            check(pair_mean(q, collision) == pair_mean(qr, collision),
                  f"D collision blind L={L} x={xstr}")
            check(all(fa(rev(y), rev(z)) == -fa(y, z)
                      for y in q for z in q),
                  f"D antisymmetric kernel L={L} x={xstr}")
            check(pair_mean(qr, fa) == -pair_mean(q, fa),
                  f"D antisymmetric flips L={L} x={xstr}")
            formula = 2 * pair_mean(q, fa)
            check(pair_mean(q, fa) - pair_mean(qr, fa) == formula,
                  f"D mean-difference formula L={L} x={xstr}")
    # at ZC an endpoint-based antisymmetric kernel has zero mean difference
    Fep = lambda y, z: (Fraction((1 if y[0] == "A" else 0) * (1 if z[-1] == "C" else 0))
                        - Fraction((1 if y[-1] == "A" else 0) * (1 if z[0] == "C" else 0)))
    for L in (2, 3, 4):
        S, g = zc_pair(L)
        qS = read_law(S, L)
        qg = read_law(g, L)
        check(all(Fep(rev(y), rev(z)) == -Fep(y, z)
                  for y in qS for z in qS), f"D endpoint kernel antisymmetric L={L}")
        diff = pair_mean(qS, Fep) - pair_mean(qg, Fep)
        check(diff == 0, f"D ZC endpoint antisymmetric mean blind L={L}")


# --------------------------------------------------------------------------
# [E] mutations
# --------------------------------------------------------------------------

def block_E():
    # (1) the wrong distance h/2+1 breaks the pair symmetry at h = 6
    x = tuple("AAACCG")
    nab = Counter((x[i], x[(i + 4) % 6]) for i in range(6))
    check(nab[("A", "C")] != nab[("C", "A")],
          "E mutation: wrong distance detected")
    # (2) and the endpoint marginal is then asymmetric
    P = endpoint_marginal(x, 5)  # L = d+1 with d = 4
    check(any(P[(a, b)] != P[(b, a)] for a in SIG for b in SIG),
          "E mutation: marginal asymmetry detected")
    # (3) a kernel that is not jointly reversal invariant is not blind:
    #     f(y,z) = 1{y_0=A, y_1=C} 1{z_{L-1}=G} at L = 3, x = ACG
    f_bad = lambda y, z: Fraction((1 if (y[0] == "A" and y[1] == "C") else 0)
                                 * (1 if z[-1] == "G" else 0))
    L = 3
    x = tuple("ACG")
    q = read_law(x, L)
    qr = read_law(tuple(rev(x)), L)
    check(pair_mean(q, f_bad) != pair_mean(qr, f_bad),
          "E mutation: non-invariant kernel detected")
    # (4) a non-antisymmetric kernel does not flip: the collision kernel is
    #     positive with equal mean under x and reverse(x) at L = 2, x = AC
    f_sym = lambda y, z: Fraction(1 if y == z else 0)
    L = 2
    x = tuple("AC")
    q = read_law(x, L)
    qr = read_law(tuple(rev(x)), L)
    check(pair_mean(q, f_sym) > 0
          and pair_mean(qr, f_sym) == pair_mean(q, f_sym)
          and pair_mean(qr, f_sym) != -pair_mean(q, f_sym),
          "E mutation: non-antisymmetric kernel detected")
    # (5) a wrong difference vector fails the reversal-invariance check
    L = 3
    S, g = zc_pair(L)
    qS = read_law(S, L)
    qg = read_law(g, L)
    D = {y: qS[y] - qg[y] for y in qS}
    y0 = tuple("A" * L)
    y1 = tuple("C" + "A" * (L - 1))
    Dbad = dict(D)
    Dbad[y0] += 1
    Dbad[y1] -= 1
    check(any(Dbad[y] != Dbad[rev(y)] for y in Dbad),
          "E mutation: wrong difference detected")


# --------------------------------------------------------------------------
# [F] ZC pins: collision second-moment gap and the ordered endpoint chain
# --------------------------------------------------------------------------

def block_F():
    pinned = {
        2: Fraction(-2401, 40500),
        3: Fraction(-39318776, 922640625),
        4: Fraction(-2682716533, 85429687500),
        5: Fraction(-61010816986, 2584248046875),
    }
    for L in (2, 3, 4, 5):
        S, g = zc_pair(L)
        qS = read_law(S, L)
        qg = read_law(g, L)
        P2S = sum(v * v for v in qS.values())
        P2g = sum(v * v for v in qg.values())
        check(P2S - P2g == pinned[L], f"F P2 gap pinned L={L}")
        check(P2S < P2g, f"F P2(S) < P2(g) L={L}")
    # ordered endpoint chain at the pinned instance (o7agg Theorem 2 chain)
    L = 19362
    h = L + 6
    m = 2 * L + 12
    alphaC = P_MISS
    gammaC = P_MATCH
    PgCC = (Fraction(m - 3, m) * alphaC * alphaC
            + Fraction(2, m) * alphaC * gammaC
            + Fraction(1, m) * gammaC * gammaC)
    p = PgCC - Fraction(98, 225 * h)
    a = P_MATCH * PgCC
    check(a > p, "F a > p")
    check(p > 0, "F p > 0")
    z = a / p
    check(z >= Fraction(102, 100), "F z >= 102/100")
    n = 4 * m ** 4 * (m + 3)
    exponent = n * p * (z - 1) ** 2 / (2 * z)
    check(exponent >= 10 ** 14, "F exponent >= 10^14")
    check(Fraction(10 ** 14) >= 95, "F 10^14 >= 95 >= 95 ln 2 (ln 2 < 1)")
    check(4 * m ** 4 * (m + 3) >= 128 * L ** 5, "F n >= 128 L^5")
    check(L ** 5 >= 2287500, "F L^5/22875 >= 100")
    check(32 * Fraction(1, 2 ** 100) == Fraction(1, 2 ** 95),
          "F 32*2^-100 = 2^-95")


def main(argv):
    mutate = "--mutate" in argv
    block_A()
    block_B()
    block_C()
    block_D()
    block_F()
    if mutate:
        block_E()
    if FAILS:
        print("FAIL (x10-o7-orient-506):")
        for f in FAILS[:20]:
            print("  " + f)
        return 1
    tag = ", mutations included" if mutate else ""
    print(f"OK (x10-o7-orient-506, {CHECKS} checks{tag})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
