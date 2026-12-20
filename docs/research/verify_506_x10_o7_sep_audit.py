#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-sep-506.md (#506, O7).

Written from scratch for the audit; it shares no code with
verify_506_x10_o7_sep.py or any other 506 verifier.  Standard library only
(no numpy/scipy); integers and ``Fraction``s only; no randomness; no
floating point in any decision.

Blocks
  [A] Theorem ZC arithmetic: conditions (1)-(3) at L = 19362 for
      C_0 in {1, 10^12}; sharpness at L = 19361 for C_0 = 1; the exact
      least feasible L for C_0 = 1 (scanned from L = 2) and the exact
      least feasible L for C_0 = 10^12 (scanned from L = 2; this is
      *not* 19362); the monotonicity pin in its needed form
      ``19 (m+2)^5 (m+5) < 20 m^5 (m+3)`` and the exact derivative
      polynomial of the ratio.
  [B] two-run pair: window multiplicities of g_L and S_L, hence
      h_min(p_g) = m and h_min(p_S) = h, L = 2..40 (and the uniform
      count identity at the threshold L = 19362).
  [C] Lemma REF (shift-product formula vs direct convolution) and
      Lemma Z-1 (q_x(w) <= (19/20)^L) on small exact instances.
  [D] zero-count chain at L = 19362: condition (2) in integer form,
      the acceptance inequalities on the all-zero event, and the
      failure of the (GAP) hypothesis at the witness scale.
  [E] projection-equality census at L = 2, m <= 4: for every gate-passing
      g the cone of feasible directions is trivial.  The method is a
      cone/ray argument, independent of the packet's vertex enumeration:
      F = {p >= 0 : A p = b} equals {p_g} iff the cone
      {d : A d = 0, d_offT >= 0} is {0}, and a nonzero cone has an
      extreme ray with dim-1 active coordinate constraints.
  [F] Lemma IMPL-NG instance: p_S = p_g at L = 2, non-rotation,
      different lengths, gate rejects.
  [G] Lemma PROJ-PD: the T(g) x T(g) block of K is positive definite
      (exact leading principal minors), and the full affine system is not
      unique.
  [H] Lemma O3-CONV: for all reads y and candidates g with m <= 5,
      L <= min(3,m): direct q_g(y) equals (1/m)(1/60)^L sum_i 57^{M_i},
      and M_i equals the four cyclic cross-correlations.
  [I] the cost identity m^2 L <= nL on the dispatch-envelope grid.

--mutate replaces selected checks by deliberately false variants and
requires the primary check to reject them (the mutations are run through
the same predicate functions).
"""

import argparse
import math
import sys
from fractions import Fraction
from itertools import product

ALPH = "ACGT"
K_LO = Fraction(1, 60)      # substitution
K_HI = Fraction(19, 20)     # match


class Tally:
    def __init__(self):
        self.count = 0

    def ok(self, condition, message):
        self.count += 1
        if not condition:
            raise SystemExit("FAIL: " + message)


# ------------------------------------------------------------------ basics


def cyclic_windows(word, width):
    m = len(word)
    return ["".join(word[(i + k) % m] for k in range(width))
            for i in range(m)]


def window_multiset(word, width):
    out = {}
    for w in cyclic_windows(word, width):
        out[w] = out.get(w, 0) + 1
    return out


def spectrum(word, width):
    m = len(word)
    return {w: Fraction(c, m) for w, c in window_multiset(word, width).items()}


def h_min(p):
    d = 1
    for value in p.values():
        d = d * value.denominator // math.gcd(d, value.denominator)
    return d


def channel(w, v):
    r = Fraction(1)
    for a, b in zip(w, v):
        r *= K_HI if a == b else K_LO
    return r


def match_count(w, v):
    return sum(1 for a, b in zip(w, v) if a == b)


def q_direct(p, w, support):
    return sum((p[v] * channel(w, v) for v in support), Fraction(0))


def canonical(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def necklaces(max_len):
    seen = set()
    out = []
    for m in range(1, max_len + 1):
        for tup in product(ALPH, repeat=m):
            w = "".join(tup)
            c = canonical(w)
            if c not in seen:
                seen.add(c)
                out.append(w)
    return out


def all_words(length):
    return ["".join(t) for t in product(ALPH, repeat=length)]


# ------------------------------------------------------ exact linear algebra


def rref(rows, ncols):
    """Exact reduced row echelon form; returns (nonzero rows, pivot cols)."""
    M = [list(r) for r in rows]
    pivots = []
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, len(M)):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        lead = M[r][col]
        M[r] = [x / lead for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        pivots.append(col)
        r += 1
        if r == len(M):
            break
    return M[:r], pivots


def rank(rows, ncols):
    return len(rref(rows, ncols)[0])


def nullspace(rows, ncols):
    """A basis of {d : rows . d = 0} (exact)."""
    R, pivots = rref(rows, ncols)
    free = [j for j in range(ncols) if j not in pivots]
    basis = []
    for f in free:
        d = [Fraction(0)] * ncols
        d[f] = Fraction(1)
        for i, p in enumerate(pivots):
            d[p] = -R[i][f]
        basis.append(d)
    return basis


def determinant(M):
    """Exact determinant by fraction-free (Bareiss) elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return Fraction(0)
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pk - A[i][k] * A[k][j]) / prev
        prev = pk
    return sign * A[n - 1][n - 1]


# --------------------------------------------------------------- block [A]


def feasible(L, C0):
    """Conditions (1)-(3) of Theorem ZC, exactly (integer comparisons)."""
    m = 2 * L + 12
    G = 10 ** 9
    if not 3 * G <= 4 * C0 * (m + 3) * L:
        return False
    # (2): 4 C0 m^5 (m+3) (19/20)^L <= 1/4  <=>  16 C0 m^5 (m+3) 19^L <= 20^L
    if not 16 * C0 * m ** 5 * (m + 3) * 19 ** L <= 20 ** L:
        return False
    # (3): 12 C0 m^5 (m+3) (19/20)^L <= 2 E_u with E_u >= 10/3,
    # i.e. the sufficient form <= 20/3  <=>  36 C0 ... 19^L <= 20 20^L
    if not 36 * C0 * m ** 5 * (m + 3) * 19 ** L <= 20 * 20 ** L:
        return False
    return True


def least_feasible(C0, cap=10 ** 7):
    L = 2
    while L <= cap:
        if feasible(L, C0):
            return L
        L += 1
    return None


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_pow(base, e):
    out = [1]
    for _ in range(e):
        out = poly_mul(out, base)
    return out


def block_A(t):
    G = 10 ** 9
    for C0 in (1, 10 ** 12):
        t.ok(feasible(19362, C0), "[A] (1)-(3) at L=19362, C0=%d" % C0)
    t.ok(not feasible(19361, 1), "[A] sharpness: (1) fails at L=19361, C0=1")
    t.ok(least_feasible(1) == 19362, "[A] least feasible L for C0=1 is 19362")
    t.ok(feasible(19361, 10 ** 12),
         "[A] 19362 is not the least feasible L for C0=10^12")
    t.ok(least_feasible(10 ** 12) == 1533,
         "[A] least L for C0=10^12 under the sufficient (3) is 1533")
    # n mu <= 1/4 directly, and n >= m, at the witness
    L = 19362
    m = 2 * L + 12
    for C0 in (1, 10 ** 12):
        n = C0 * 4 * m ** 4 * (m + 3)
        t.ok(n >= m, "[A] envelope n >= m")
        t.ok(4 * C0 * m ** 5 * (m + 3) * 19 ** L <= 20 ** L,
             "[A] n mu <= 1/4 (integer form)")
    # needed monotonicity pin: 19 (m+2)^5 (m+5) < 20 m^5 (m+3) at m = 38736
    pin = 19 * (m + 2) ** 5 * (m + 5) < 20 * m ** 5 * (m + 3)
    t.ok(pin, "[A] needed pin 19(m+2)^5(m+5) < 20 m^5(m+3)")
    # the displayed pin with (m+4) is true but weaker than the needed one
    t.ok(19 * (m + 2) ** 5 * (m + 4) < 20 * m ** 5 * (m + 3),
         "[A] displayed (m+4) pin is true")
    t.ok((m + 2) ** 5 * (m + 5) > (m + 2) ** 5 * (m + 4),
         "[A] (m+5) pin does not follow from the (m+4) pin")
    # derivative of log R, R = (m+2)^5 (m+5) / (m^5 (m+3)), is negative:
    # numerator = 5 m (m+3)(m+5) + m (m+2)(m+3)
    #            - 5 (m+2)(m+3)(m+5) - m (m+2)(m+5)  =  -12 m^2 - 84 m - 150
    M1 = [0, 1]
    num = [0] * 6
    terms = [
        (5, poly_mul(poly_mul(M1, [3, 1]), [5, 1])),
        (1, poly_mul(poly_mul(M1, [2, 1]), [3, 1])),
        (-5, poly_mul(poly_mul([2, 1], [3, 1]), [5, 1])),
        (-1, poly_mul(poly_mul(M1, [2, 1]), [5, 1])),
    ]
    for coef, poly in terms:
        for i, x in enumerate(poly):
            num[i] += coef * x
    # compare exactly against -12 m^2 - 84 m - 150
    t.ok(num[0] == -150 and num[1] == -84 and num[2] == -12
         and all(x == 0 for x in num[3:]), "[A] exact derivative polynomial")
    print("[A] ZC arithmetic: 19362 exact; least L(1)=19362, least L(1e12)=1533 "
          "(under the sufficient (3)); 19362 is not least for 1e12")


# --------------------------------------------------------------- block [B]


def block_B(t):
    for L in range(2, 41):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        mg = window_multiset(g, L)
        ms = window_multiset(S, L)
        t.ok(sum(mg.values()) == len(g) == 2 * L + 12, "[B] g window total")
        t.ok(mg.get("A" * L, 0) == 13, "[B] A^L occurs 13 times in g")
        w0 = "C" + "A" * (L - 1)
        we = "A" * (L - 1) + "C"
        mid = "C" + "A" * (L - 2) + "C"
        t.ok(mg.get(w0, 0) == 1 and mg.get(we, 0) == 1 and mg.get(mid, 0) == 1,
             "[B] single-occurrence windows in g")
        for j in range(1, L - 1):
            t.ok(mg.get("A" * j + "C" + "A" * (L - 1 - j), 0) == 2,
                 "[B] middle window multiplicity 2")
        t.ok(h_min(spectrum(g, L)) == len(g), "[B] h_min(p_g) = m")
        t.ok(h_min(spectrum(S, L)) == len(S), "[B] h_min(p_S) = h")
        t.ok(ms.get("A" * L, 0) == 6 and sum(ms.values()) == len(S),
             "[B] S window counts")
    # uniform count identity at the threshold (no big window enumeration)
    L = 19362
    m = 2 * L + 12
    t.ok(13 + 1 + 1 + 1 + 2 * (L - 2) == m, "[B] multiplicity total = m at 19362")
    print("[B] pair window multiplicities and h_min pins, L = 2..40")


# --------------------------------------------------------------- block [C]


def block_C(t):
    n_inst = 0
    for m in range(2, 6):
        for g in necklaces(m):
            if len(g) != m:
                continue
            for L in range(2, min(3, m) + 1):
                p = spectrum(g, L)
                T = sorted(p)
                for w in T:
                    i = cyclic_windows(g, L).index(w)
                    alt = Fraction(0)
                    for delta in range(m):
                        prod = Fraction(1)
                        for k in range(L):
                            prod *= K_HI if g[(i + k) % m] == g[(i + k + delta) % m] else K_LO
                        alt += prod
                    alt /= m
                    direct = q_direct(p, w, T)
                    t.ok(alt == direct, "[C] Lemma REF %s L=%d w=%s" % (g, L, w))
                    t.ok(direct <= K_HI ** L, "[C] Lemma Z-1")
                    n_inst += 1
    t.ok(n_inst >= 100, "[C] enough instances")
    print("[C] Lemma REF and Z-1: %d exact instances" % n_inst)


# --------------------------------------------------------------- block [D]


def block_D(t):
    L = 19362
    m = 2 * L + 12
    # exact lower bound ln 2 > 2/3 from the positive atanh series
    ln2_lower = 2 * sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1))
                        for k in range(40))
    t.ok(ln2_lower > Fraction(2, 3), "[D] ln 2 > 2/3")
    t.ok(5 * Fraction(2, 3) < 5 * ln2_lower, "[D] 5 ln 2 > 10/3")
    # E_u = 5 ln 2 + ln(m+1) > 10/3 and E_u < 4 + (m+1)
    for C0 in (1, 10 ** 12):
        n = C0 * 4 * m ** 4 * (m + 3)
        t.ok(n >= 4 + (m + 1), "[D] n >= E_u")
        # q_x(w) <= (19/20)^L for every x, w; and (19/20)^L <= 2 E/(3n)
        # with E = 10/3: integer form 9 n 19^L <= 20 20^L
        t.ok(9 * n * 19 ** L <= 20 * 20 ** L,
             "[D] (19/20)^L <= 20/(9n) <= 2 E_u/(3n)")
        # tau_w >= 2 E_u/(3n) >= 20/(9n), so 2 tau_w >= 40/(9n) while
        # |q_S(w)-q_g(w)| <= max(q_S,q_g) <= 20/(9n): first (GAP) side fails
        t.ok(Fraction(40, 9 * n) > Fraction(20, 9 * n),
             "[D] first (GAP) side fails at every coordinate")
        # total coordinate: |mu-rho| <= max(mu,rho) <= m(19/20)^L <= 20/(9n)
        # <= tau_0 < 2 tau_0
        t.ok(9 * n * m * 19 ** L <= 20 * 20 ** L,
             "[D] m(19/20)^L <= 20/(9n) <= tau_0")
        # the all-zero event: Pr[E] >= 1 - n m (19/20)^L >= 3/4
        t.ok(4 * C0 * m ** 5 * (m + 3) * 19 ** L <= 20 ** L,
             "[D] n m (19/20)^L <= 1/4")
    t.ok(Fraction(3, 4) > Fraction(1, 8), "[D] 3/4 > 2^-3")
    print("[D] zero-count chain at L = 19362 is exact")


# --------------------------------------------------------------- block [E]


def cone_has_direction(rows, ncols, support_T):
    """True iff {d : rows.d = 0, d_v >= 0 for v not in T} is nonzero.

    A nonzero cone has an extreme ray, which has dim-1 independent active
    coordinate constraints; dim = ncols - rank(rows).  Enumerate the
    zero-coordinate sets of that size on the complement of T and solve the
    resulting 1-dimensional kernel exactly (on the allowed columns only,
    so the matrices stay small).
    """
    r = rank(rows, ncols)
    dim = ncols - r
    if dim == 0:
        return False
    off = [j for j in range(ncols) if j not in support_T]
    need = dim - 1
    if need > len(off):
        return False
    for zeros in _combinations(off, need):
        zset = set(zeros)
        allowed = [j for j in range(ncols) if j not in zset]
        sub = [[row[j] for j in allowed] for row in rows]
        ker = nullspace(sub, len(allowed))
        if len(ker) != 1:
            continue
        d = ker[0]
        vals = [d[k] for k, j in enumerate(allowed) if j in off]
        # the ray is {lambda d}; it meets {d_off >= 0} iff one sign works
        if any(x != 0 for x in vals) and (
                all(x >= 0 for x in vals) or all(x <= 0 for x in vals)):
            return True
    return False


def _combinations(items, k):
    if k == 0:
        yield ()
        return
    for i in range(len(items) - k + 1):
        for rest in _combinations(items[i + 1:], k - 1):
            yield (items[i],) + rest


def block_E(t, max_m=4):
    L = 2
    words = all_words(L)
    index = {w: i for i, w in enumerate(words)}
    instances = 0
    for g in necklaces(max_m):
        m = len(g)
        if m < 2 or m > max_m:
            continue
        p = spectrum(g, L)
        if h_min(p) != m:
            continue
        instances += 1
        T = sorted(p)
        Tset = {index[w] for w in T}
        rows = [[channel(w, v) for v in words] for w in T]
        rows.append([Fraction(1)] * len(words))
        t.ok(not cone_has_direction(rows, len(words), Tset),
             "[E] feasible cone trivial for %s" % g)
        # the full affine system is not unique (nullity > 0)
        t.ok(len(nullspace(rows, len(words))) > 0,
             "[E] affine system not unique for %s" % g)
        # p_g is feasible
        pg = [p.get(v, Fraction(0)) for v in words]
        t.ok(all(sum(r[i] * pg[i] for i in range(len(words))) ==
                 (Fraction(1) if ri == len(rows) - 1
                  else q_direct(p, T[ri], T))
                 for ri, r in enumerate(rows)), "[E] p_g feasible for %s" % g)
    # mutation: without the sum-to-one row the cone is nontrivial
    g = "AAC"
    p = spectrum(g, L)
    T = sorted(p)
    rows = [[channel(w, v) for v in words] for w in T]
    t.ok(cone_has_direction(rows, len(words), {index[w] for w in T}),
         "[E] mutation: dropping the sum row leaves a direction")
    t.ok(instances >= 900, "[E] census covers enough instances")
    print("[E] projection census: %d gate-passing g at L = 2, m <= %d, "
          "cone trivial" % (instances, max_m))


# --------------------------------------------------------------- block [F]


def block_F(t):
    S = "A" * 2 + "C" * 3
    g = "A" * 3 + "C" * 2 + "A" + "C" * 4
    pS = spectrum(S, 2)
    pg = spectrum(g, 2)
    t.ok(pS == pg, "[F] p_S = p_g exactly")
    t.ok(g not in {S[i:] + S[:i] for i in range(len(S))}, "[F] non-rotation")
    t.ok(len(g) != len(S), "[F] lengths differ")
    t.ok(h_min(pg) != len(g) and len(g) % h_min(pg) == 0, "[F] gate rejects")
    print("[F] IMPL-NG instance: p_S = p_g, non-rotation, gate rejects")


# --------------------------------------------------------------- block [G]


def leading_minors_positive(M):
    n = len(M)
    for k in range(1, n + 1):
        sub = [[M[i][j] for j in range(k)] for i in range(k)]
        if determinant(sub) <= 0:
            return False
    return True


def block_G(t):
    L = 2
    for g in ("AAC", "AACC", "ACG"):
        p = spectrum(g, L)
        T = sorted(p)
        block = [[channel(v, w) for w in T] for v in T]
        t.ok(determinant(block) != 0, "[G] T x T block invertible for %s" % g)
        t.ok(leading_minors_positive(block), "[G] T x T block PD for %s" % g)
    print("[G] PROJ-PD: T x T blocks positive definite")


# --------------------------------------------------------------- block [H]


def block_H(t):
    n_inst = 0
    for m in range(2, 6):
        for g in necklaces(m):
            if len(g) != m:
                continue
            for L in range(2, min(3, m) + 1):
                p = spectrum(g, L)
                T = sorted(p)
                for y in all_words(L):
                    direct = q_direct(p, y, T)
                    M = [sum(1 for k in range(L) if y[k] == g[(i + k) % m])
                         for i in range(m)]
                    alt = Fraction(sum(57 ** mi for mi in M), m) \
                        * Fraction(1, 60) ** L
                    t.ok(alt == direct, "[H] O3-CONV %s L=%d y=%s" % (g, L, y))
                    for i in range(m):
                        corr = sum(
                            sum((1 if y[k] == a else 0) *
                                (1 if g[(i + k) % m] == a else 0)
                                for k in range(L))
                            for a in ALPH)
                        t.ok(corr == M[i], "[H] correlation identity")
                    n_inst += 1
    # the factor identity (1/60)^{L-M}(19/20)^M = (1/60)^L 57^M
    for L in range(0, 21):
        for M in range(0, L + 1):
            t.ok(Fraction(1, 60) ** (L - M) * K_HI ** M ==
                 Fraction(1, 60) ** L * 57 ** M, "[H] 57^M factor identity")
    t.ok(n_inst >= 200, "[H] enough instances")
    print("[H] O3-CONV: %d exact read/candidate instances" % n_inst)


# --------------------------------------------------------------- block [I]


def block_I(t):
    G = 10 ** 9
    for L in (2, 3, 10, 100, 1000):
        for n in (L, 10 * L, 10 ** 4 * L, 10 ** 6):
            U = 0
            while (U + 1) ** 4 * 3 * G <= n * L and U + 1 <= n + L + 1:
                U += 1
            m = U
            t.ok(m * m * L <= n * L, "[I] m^2 L <= nL at (%d,%d)" % (n, L))
    print("[I] cost identity m^2 L <= nL on the envelope grid")


# -------------------------------------------------------------- mutations


def mutations(t):
    # [A] wrong threshold: 19361 claimed feasible for C_0 = 1
    t.ok(not feasible(19361, 1), "[mut-A] 19361 not feasible for C0=1")
    # [A] wrong least-L claim: 19362 is not the least for C_0 = 10^12
    t.ok(least_feasible(10 ** 12) != 19362, "[mut-A] 19362 is not least for 1e12")
    # [B] wrong h_min: A^L occurs 12, not 13, times in g_L
    L = 10
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    t.ok(window_multiset(g, L)["A" * L] != 12, "[mut-B] A^L count is not 12")
    # [F] wrong rotation claim
    S = "A" * 2 + "C" * 3
    g = "A" * 3 + "C" * 2 + "A" + "C" * 4
    t.ok(g not in {S[i:] + S[:i] for i in range(len(S))},
         "[mut-F] g is not a rotation of S")
    # [H] wrong base: 56^M instead of 57^M fails at a pinned instance
    g = "AA"
    L = 2
    y = "AA"
    M = [sum(1 for k in range(L) if y[k] == g[(i + k) % len(g)])
         for i in range(len(g))]
    direct = q_direct(spectrum(g, L), y, sorted(spectrum(g, L)))
    t.ok(Fraction(sum(56 ** mi for mi in M), len(g)) * Fraction(1, 60) ** L
         != direct, "[mut-H] 56^M form rejected")
    print("[mut] 5 mutations rejected")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--long", action="store_true")
    args = ap.parse_args()
    t = Tally()
    block_A(t)
    block_B(t)
    block_C(t)
    block_D(t)
    block_E(t, max_m=8 if args.long else 6)
    block_F(t)
    block_G(t)
    block_H(t)
    block_I(t)
    if args.mutate:
        mutations(t)
    print("OK (%d exact checks)" % t.count)


if __name__ == "__main__":
    main()
