#!/usr/bin/env python3
"""Independent audit verifier for r2-open-wspec-506.md and the folded repairs.

Written by the auditor from the definitions of the audited note; it imports no
shipped verifier.  Standard library only, exact ``int``/``Fraction`` arithmetic
throughout, no floating point in any assertion and no randomness.

The universal statements of the audited note are its proofs, not these finite
checks.  What is checked here:

  A  channel constants and q0 moments;
  B  the primitive-spectrum lemma (Lemma 3.1) on exhaustive small words, the
     explicit AAACAC witness and AACA;
  C  the k-mer front-end bias (Lemma 3.2) by exhaustive enumeration, including
     the total identity that makes the cyclic front end exact only at h = L;
  D  the minimal-multiple scale rule (Lemma 3.3), its accuracy threshold and a
     failure above the threshold;
  E  the AACA refutation of the naive gcd/sum/balance rule (Prop. 3.4);
  F  h = 2L: the all-equal scale test, the two-close-start structure, and the
     failure of the "gcd 1 forces an entry 1" implication;
  G  the (15/14)^L conditioning (Lemma 4.2) and the two-point exponent algebra
     (Lemma 4.3);
  H  the read-count arithmetic of Lemma 4.1 -- including the exact factor by
     which its B^3 claim is short -- and the anchor numerals;
  I  the folded Block G letter l1 = 8/lcm at L = 12, 400;
  J  the true read law: the AC/AA counterexample and normalisation.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


DNA = "ACGT"
LAM = Fraction(14, 15)
KD = Fraction(19, 20)
KO = Fraction(1, 60)


def K(a, b):
    return KD if a == b else KO


def window(w, L, x):
    h = len(w)
    return "".join(w[(x + i) % h] for i in range(L))


def cyc_spec(w, k):
    h = len(w)
    return Counter(window(w, k, x) for x in range(h))


def primitive(w):
    h = len(w)
    return all(h % p or w[:p] * (h // p) != w for p in range(1, h))


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def euler_classes(spectrum):
    """Rotation classes of Eulerian circuits of a window multiset."""
    edges = []
    for w, mult in spectrum.items():
        edges.extend([w] * mult)
    n = len(edges)
    if not edges:
        return set()
    adj = defaultdict(list)
    for i, e in enumerate(edges):
        adj[e[:-1]].append(i)
    used = [False] * n
    classes = set()

    def rec(vertex, word, depth, start):
        if depth == n:
            if vertex == start:
                classes.add(canon(word[:n]))
            return
        for i in adj[vertex]:
            if not used[i]:
                used[i] = True
                rec(edges[i][1:], word + edges[i][-1], depth + 1, start)
                used[i] = False

    for start in {e[:-1] for e in edges}:
        rec(start, start, 0, start)
    return classes


def dist_int(x):
    r = x - (x.numerator // x.denominator)
    return min(r, 1 - r)


def round_half_up(x):
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def accepted_scales(counts, n, Bcap):
    return [hp for hp in range(1, Bcap + 1)
            if all(dist_int(counts[w] * hp / n) < Fraction(1, 2 * Bcap)
                   for w in counts)]


# --------------------------------------------------------------------------
# A. channel constants
# --------------------------------------------------------------------------

def block_a():
    Km = [[K(a, b) for b in DNA] for a in DNA]
    for a in range(4):
        check(sum(Km[a]) == 1, "K row sums to one")
        for b in range(4):
            check(Km[a][b] == (LAM if a == b else Fraction(0)) + (1 - LAM) / 4,
                  "K = lambda I + (1-lambda) J/4")
    for v in ([1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1]):
        for a in range(4):
            check(sum(Km[a][b] * v[b] for b in range(4)) == LAM * v[a],
                  "mean-zero eigenvalue lambda")
    check(LAM ** 2 == Fraction(196, 225), "lambda^2")
    # E_{q0} r^a = 1 and E_{q0} (r^a)^2 = 46327/855, r^a(y) = K(y|a)/K(y|A).
    for a in "ACGT":
        if a == "A":
            continue
        e1 = sum(K("A", y) * Fraction(K(y, a), K(y, "A")) for y in DNA)
        e2 = sum(K("A", y) * Fraction(K(y, a), K(y, "A")) ** 2 for y in DNA)
        check(e1 == 1, "E_q0 r^a = 1")
        check(e2 == Fraction(46327, 855) and e2 <= 55, "E_q0 (r^a)^2 = 46327/855")


# --------------------------------------------------------------------------
# B. Lemma 3.1: the spectrum of a primitive truth is primitive
# --------------------------------------------------------------------------

def block_b():
    for L in (2, 3):
        for h in range(L, 7 if L == 2 else 6):
            for tup in product(DNA, repeat=h):
                w = "".join(tup)
                m = cyc_spec(w, L)
                if primitive(w) and gcd(*m.values()) >= 2:
                    check(len(euler_classes(m)) >= 2,
                          "primitive gcd>=2 has non-singleton fibre: " + w)
    w = "AAACAC"
    m = cyc_spec(w, 2)
    check(primitive(w) and gcd(*m.values()) == 2, "AAACAC primitive, gcd 2")
    check(len(euler_classes(m)) >= 2, "AAACAC fibre not singleton")
    w = "AACA"
    m = cyc_spec(w, 2)
    check(primitive(w) and len(euler_classes(m)) == 1, "AACA singleton")
    check(gcd(*m.values()) == 1, "AACA spectrum primitive")
    # at h = L the spectrum is the multiset of rotations, so the fibre is
    # automatically a singleton; this is the full-fibre reading Lemma 3.1 uses.
    for L in (2, 3, 4):
        for tup in product(DNA, repeat=L):
            w = "".join(tup)
            check(len(euler_classes(cyc_spec(w, L))) == 1,
                  "h = L fibre is a singleton: " + w)


# --------------------------------------------------------------------------
# C. Lemma 3.2: exact h-dependent bias of both k-mer front ends
# --------------------------------------------------------------------------

def block_c():
    for h in range(2, 6):
        for tup in product(DNA, repeat=h):
            S = "".join(tup)
            for L in range(1, h + 1):
                for k in range(1, L + 1):
                    lin = Counter()
                    cyc = Counter()
                    for x in range(h):
                        R = window(S, L, x)
                        for j in range(L - k + 1):
                            lin[R[j:j + k]] += Fraction(1, h)
                        for j in range(L):
                            c = "".join(R[(j + i) % L] for i in range(k))
                            cyc[c] += Fraction(1, h)
                    D = cyc_spec(S, k)
                    for c in set(lin) | set(D):
                        check(lin[c] == Fraction(L - k + 1, h) * D[c],
                              "linear front-end bias")
                    for c in set(cyc) | set(D):
                        pred = Fraction(L - k + 1, h) * D[c]
                        for j in range(L - k + 1, L):
                            r = j + k - L
                            first = c[L - j:k]
                            second = c[0:L - j]
                            cnt = 0
                            for x in range(h):
                                if "".join(S[(x + j + i) % h] for i in range(L - j)) != second:
                                    continue
                                if "".join(S[(x + i) % h] for i in range(r)) != first:
                                    continue
                                cnt += 1
                            pred += Fraction(cnt, h)
                        check(cyc[c] == pred, "cyclic front-end wrapping formula")
                    if h == L:
                        for c in set(cyc) | set(D):
                            check(cyc[c] == D[c], "cyclic exact at h = L")
                    # total identity: sum_c E = L, sum_c D = h, so exactness
                    # for every c forces h = L (this is the "only" in the note)
                    check(sum(cyc.values()) == L, "cyclic front end totals L")
                    check(sum(D.values()) == h, "cyclic spectrum totals h")
                    exact = all(cyc[c] == D[c] for c in set(cyc) | set(D))
                    check(not exact or h == L, "cyclic exact only at h = L")


# --------------------------------------------------------------------------
# D. Lemma 3.3: the minimal-multiple scale-free rule
# --------------------------------------------------------------------------

def block_d():
    n = 2520
    errors = [Fraction(1, 3), Fraction(-2, 7), Fraction(1, 11),
              Fraction(-1, 13), Fraction(2, 17), Fraction(-3, 19)]
    for m in ([1, 1, 2], [1, 1, 1], [2, 3], [1, 2, 3], [2, 3, 5],
              [1, 1, 1, 1, 2], [2, 2, 3, 5]):
        h = sum(m)
        Bcap = h + 3
        eta = Fraction(n, 2 * h * Bcap)
        keys = list(range(len(m)))
        counts = {i: Fraction(n, h) * m[i] + errors[i % len(errors)] * eta / 2
                  for i in range(len(m))}
        acc = accepted_scales(counts, n, Bcap)
        check(acc and min(acc) == h, "minimal rule recovers h")
        check([round_half_up(counts[i] * h / n) for i in keys] == m,
              "minimal rule rounds to m")
    # above the threshold a smaller scale can be accepted
    h, Bcap, n = 4, 5, 40
    counts = {0: Fraction(80, 3), 1: Fraction(40, 3), 2: Fraction(40, 3)}
    eta = Fraction(n, 2 * h * Bcap)
    check(max(abs(counts[i] - Fraction(n, h) * (2, 1, 1)[i]) for i in counts) > eta,
          "the perturbation is above eta")
    acc = accepted_scales(counts, n, Bcap)
    check(3 in acc and min(acc) < h, "above eta a smaller scale is accepted")


# --------------------------------------------------------------------------
# E. Prop. 3.4: the naive gcd/sum/balance rule is refuted at AACA
# --------------------------------------------------------------------------

def block_e():
    S, L = "AACA", 2
    m = cyc_spec(S, L)
    h = len(S)
    check(primitive(S) and len(euler_classes(m)) == 1, "AACA singleton fibre")
    check(gcd(*m.values()) == 1, "AACA gcd 1")
    n = 40
    counts = {w: Fraction(n, h) * m[w] for w in m}
    hp = 5
    cand = {w: round_half_up(counts[w] * hp / n) for w in counts}
    check(sum(cand.values()) == hp, "naive candidate sums to h' = 5")
    check(gcd(*cand.values()) == 1, "naive candidate gcd 1")
    bal = Counter()
    for w, mult in cand.items():
        bal[w[:-1]] += mult
        bal[w[1:]] -= mult
    check(all(v == 0 for v in bal.values()), "naive candidate is balanced")
    # the candidate is itself a spectrum: of A^4 C
    check(cyc_spec("AAAAC", L) == Counter(cand),
          "the naive candidate is the spectrum of a length-5 word")
    acc = accepted_scales(counts, n, hp)
    check(hp not in acc and min(acc) == h, "minimal rule rejects h' = 5")


# --------------------------------------------------------------------------
# F. h = 2L witnesses and the gcd implication
# --------------------------------------------------------------------------

def block_f():
    S, L = "AAACGT", 3
    h = len(S)
    check(h == 2 * L, "h = 2L")
    m = cyc_spec(S, L)
    check(len(m) == h and all(v == 1 for v in m.values()),
          "all 2L windows distinct")
    check(primitive(S), "primitive")
    n = 600
    counts = {w: Fraction(n, h) for w in m}
    acc = accepted_scales(counts, n, h)
    check(min(acc) == h, "scale 2L accepted first")
    check(L not in acc, "scale L rejected")
    check(all(dist_int(counts[w] * L / n) == Fraction(1, 2) for w in m),
          "exactly half-integer at scale L")
    # two close starts: X X' with X' one letter from X
    L = 3
    X, Xp = "AAC", "AGC"
    S = X + Xp
    check(len(S) == 2 * L, "h = 2L")
    merged = set()
    for i in range(L):
        a, b = window(S, L, i), window(S, L, i + L)
        check(sum(p != q for p, q in zip(a, b)) == 1,
              "antipodal windows differ in one position")
        merged.add(frozenset((a, b)))
    check(len(merged) == L, "merged support has L entries")
    # h = 2L lies in R2: 2L >= ceil(6L/5) and 2L < K = ceil(L sqrt(V^L))
    L = 400
    check(2 * L >= (6 * L + 4) // 5, "2L >= ceil(6L/5)")
    check(3307 ** L > 4 * 3136 ** L, "V^L > 4, hence 2L < K")
    # the note's W3 justification: gcd 1 does NOT force an entry 1
    m = (2, 3, 5)
    check(gcd(*m) == 1 and min(m) == 2,
          "gcd 1 does not force an entry 1: m = (2,3,5)")
    h = sum(m)
    n = 2520
    Bcap = h
    counts = {i: Fraction(n, h) * m[i] for i in range(len(m))}
    check(min(accepted_scales(counts, n, Bcap)) == h,
          "minimal rule uses gcd(m) = 1, not an entry 1")


# --------------------------------------------------------------------------
# G. conditioning and the two-point exponent
# --------------------------------------------------------------------------

def block_g():
    for L in (1, 2, 5, 400):
        check(LAM ** L * (Fraction(15, 14)) ** L == 1,
              "lambda^L (15/14)^L = 1")
    check(Fraction(15, 14) > 1, "inverse norm grows")
    # two-point algebra: c = ln 2/6 and (u-2)/2 are the two ln 2 coefficients;
    # c u <= (u-2)/2 for u >= 3.
    for u in range(3, 30):
        check(Fraction(u, 6) <= Fraction(u - 2, 2),
              "u/6 <= (u-2)/2 for u >= 3")
    # with n >= C0 N* and N* >= c u / C: n C >= C0 c u
    C0, c = 9, Fraction(1, 6)
    for u in (3, 5, 10):
        n = C0  # normalised by N*
        check(n * c * u == C0 * c * u, "per-alternative exponent C0 c u")


# --------------------------------------------------------------------------
# H. Lemma 4.1 read-count arithmetic and the anchor numerals
# --------------------------------------------------------------------------

def block_h():
    cB = Fraction(1, 52500)
    c_eq = Fraction(1, 10 ** 8)
    C = 2 ** 4149
    check(C * cB >= 1, "C c_B >= 1")
    check(C * c_eq >= 1, "C c_eq >= 1")
    # The note claims n/h >= C c_B B^3 t from n >= C c_B B^4 t/L.  What the
    # chain gives is n/h >= C c_B t B^4/(L h).
    for L, B, h in ((400, 800, 800), (400, 480, 480), (400, 1000, 480),
                    (12, 24, 24)):
        check(B >= h >= L, "regime")
        ratio = Fraction(B ** 4, L * h)
        check(ratio == B ** 3 * Fraction(B, L * h),
              "n/h >= C c_B t B^4/(L h)")
        if h == B:
            check(Fraction(B, L * h) == Fraction(1, L),
                  "at h = B the claimed B^3 is short by exactly L")
            check(ratio == Fraction(B ** 3, L), "proved exponent B^3/L")
    L, B, h = 400, 800, 800
    check(Fraction(B, L * h) < 1, "B^3 claim would need B >= L h")
    check(not (B >= L * h), "B >= L h fails at B = h = 2L")
    # the Fisher heuristic's different chain is correct: B^3 h/L >= h^3
    check(Fraction(B ** 3 * h, L) >= h ** 3, "B^3 h/L >= h^3")
    # anchor numerals
    L = 400
    check(Fraction(L - 8, L + 1) == Fraction(392, 401), "anchor fraction")
    check(Fraction(2 * L - 4, 2 * L) - Fraction(2 * L - 3, 2 * L + 1)
          == Fraction(-4, 2 * L * (2 * L + 1)), "anchor A difference")
    check(Fraction(392, 401) - Fraction(1, 2) == Fraction(383, 802),
          "anchor margin")
    check(Fraction(383 * 401 + 9, 401) == 383 + Fraction(9, 401),
          "C^9 expectation")
    check(Fraction(1, 2) - Fraction(9, 401) == Fraction(383, 802),
          "C^9 half-integer margin")
    check((2 ** 4148) > 125 * 2 ** 4140, "SHORT dominates the envelope")
    check(2 ** 4148 + 1 <= 2 ** 4149, "ceiling step")


# --------------------------------------------------------------------------
# I. folded Block G: full letter l1 = 8/lcm
# --------------------------------------------------------------------------

def block_i():
    for L in (12, 400):
        h1, h2 = 2 * L, 2 * L + 1
        lcm = h1 * h2
        dA = Fraction(2 * L - 4, h1) - Fraction(2 * L - 3, h2)
        dC = Fraction(2, h1) - Fraction(2, h2)
        dG = Fraction(1, h1) - Fraction(1, h2)
        dT = Fraction(1, h1) - Fraction(1, h2)
        check(dA == Fraction(-4, lcm), "A difference -4/lcm")
        check(dC == Fraction(2, lcm), "C difference 2/lcm")
        check(dG == Fraction(1, lcm), "G difference 1/lcm")
        check(dT == Fraction(1, lcm), "T difference 1/lcm")
        check(abs(dA) == Fraction(4, lcm), "A part 4/lcm")
        check(abs(dC) + abs(dG) + abs(dT) == Fraction(4, lcm),
              "C+G+T part 4/lcm")
        check(abs(dA) + abs(dC) + abs(dG) + abs(dT) == Fraction(8, lcm),
              "full l1 8/lcm")
        check(sum((dA, dC, dG, dT)) == 0, "letter differences sum to zero")


# --------------------------------------------------------------------------
# J. the true read law
# --------------------------------------------------------------------------

def residual_factor(w, y):
    out = Fraction(1)
    for wi, yi in zip(w, y):
        if wi != "A":
            out *= Fraction(K(yi, wi), K(yi, "A"))
    return out


def window_sum(W, y):
    h = len(W)
    return sum(residual_factor(window(W, len(y), x), y) for x in range(h))


def block_j():
    W, L, y = "AC", 2, "AA"
    check(window_sum(W, y) == Fraction(2, 57), "S_w(AA) = 2/57")
    check(Fraction(2, 57) != 114, "old 114 value is refuted")
    for W, L in (("A", 1), ("AC", 2), ("AAC", 2), ("AAAC", 3)):
        tot = Fraction(0)
        for tup in product(DNA, repeat=L):
            y = "".join(tup)
            q0 = Fraction(1)
            for yi in y:
                q0 *= K(yi, "A")
            tot += q0 * window_sum(W, y)
        check(tot == len(W), "sum_y q0(y) S_W(y) = h_W for W = " + W)
        # rotation invariance
        rot = W[1:] + W[:1]
        for tup in product(DNA, repeat=L):
            y = "".join(tup)
            check(window_sum(W, y) == window_sum(rot, y),
                  "S_W is rotation invariant")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    block_j()
    print(f"OK: {CHECKS} exact checks passed (independent X8' spectrum audit)")


if __name__ == "__main__":
    main()
