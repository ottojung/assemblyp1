#!/usr/bin/env python3
"""Finite verifier for full-read-blocks-abstain-506.md (#506).

Checks the exact arithmetic of the counterexample family to the claimed
branch-specific abstention of the balanced four-block (ACAG) branch on
longer truths.  Standard library only; exact integers and Fractions.
The one floating-point block is marked NUMERIC.
"""

from fractions import Fraction
from math import floor, log

L = 1600
H = L + 1                       # a truth of length h = L + 1
W = L // 16                     # grid spacing of the branch
ELL8 = (L + 7) // 8              # balanced lower bound
P_TRUE, R_TRUE = 975, 203        # true C-run and G-run of the truth
A_SUM = 423                     # a1 + a2
M2, M4, SA = 974, 203, 423       # parsed candidate parameters
E_SHIFT = H - L                 # h - L = 1


def ok(condition, message):
    if not condition:
        raise SystemExit("[FAIL] " + message)
    print("[ok] " + message)


def round_half_up(x):
    """Nearest integer to a nonnegative Fraction, halves upward."""
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def dist_to_half(x):
    """Distance from Fraction x to the nearest half-integer."""
    f = x - floor(x)
    return abs(f - Fraction(1, 2))


def spectrum(word):
    h = len(word)
    counts = {}
    for i in range(h):
        w = "".join(word[(i + j) % h] for j in range(9))
        counts[w] = counts.get(w, 0) + 1
    return counts


def acag_support():
    req = {"A" * 9, "C" * 9, "G" * 9}
    for j in range(1, 9):
        for x, y in (("A", "C"), ("C", "A"), ("A", "G"), ("G", "A")):
            req.add(x * j + y * (9 - j))
    return req


def parse(word, length):
    """The branch's spectrum parse, exact.  Returns None or (m2,m4,SA)."""
    if length < 1600:
        return None
    counts = spectrum(word)
    lam = Fraction(length, len(word))
    rounded = {w: round_half_up(lam * c) for w, c in counts.items()}
    rounded = {w: v for w, v in rounded.items() if v > 0}
    if set(rounded) != acag_support():
        return None
    if any(rounded[w] != 1 for w in acag_support() if len(set(w)) > 1):
        return None
    m2 = rounded["C" * 9] + 8
    m4 = rounded["G" * 9] + 8
    sa = rounded["A" * 9] + 16
    ell8 = (length + 7) // 8
    if m2 < ell8 or m4 < ell8 or sa < 2 * ell8:
        return None
    if sa + m2 + m4 != length:
        return None
    return m2, m4, sa


def q_gc(a1, p, a2, r, d):
    """Q_d(G,C) = #{y in Z_h : S_y = G, S_{y+d} = C}, cyclic, h=a1+p+a2+r."""
    h = a1 + p + a2 + r
    g0 = p + a2
    start = (-d) % h

    def inter(u, v):
        return max(0, min(v, g0 + r) - max(u, g0))

    if start + p <= h:
        return inter(start, start + p)
    return inter(start, h) + inter(0, (start + p) % h)


def pair_expectation(a1, p, a2, r, d, shift):
    """E Qhat_d = ((L-d) Q_d(G,C) + d Q_{L-d}(C,G)) / h, h = L + shift.

    For h = L + shift, Q_{L-d}(C,G) = Q_{d+shift}(G,C).
    """
    h = a1 + p + a2 + r
    return Fraction((L - d) * q_gc(a1, p, a2, r, d)
                    + d * q_gc(a1, p, a2, r, d + shift), h)


def overlap(s, m2, m4, x):
    return max(0, min(x + m4, s + m2) - max(x, s))


def primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[:d] * (n // d):
            return False
    return True


def main():
    # ---------- [A] the representative instance and its exact spectrum -------
    a1 = 221
    a2 = A_SUM - a1
    S = "A" * a1 + "C" * P_TRUE + "A" * a2 + "G" * R_TRUE
    ok(len(S) == H, "representative truth has length h = L + 1 = %d" % H)
    ok(primitive(S), "representative truth is primitive (one C-run, one G-run)")
    counts = spectrum(S)
    ok(set(counts) == acag_support(),
       "9-mer support of the truth is exactly the ACAG support (35 windows)")
    ok(all(counts[w] == 1 for w in acag_support() if len(set(w)) > 1),
       "all 32 ACAG boundary windows occur exactly once")
    ok((counts["A" * 9], counts["C" * 9], counts["G" * 9]) == (407, 967, 195),
       "constant 9-mer counts (A^9,C^9,G^9) = (407,967,195)")

    lam = Fraction(L, H)
    ok(lam == Fraction(1600, 1601), "window spectrum scale lambda = L/h = 1600/1601")
    rounded = {w: round_half_up(lam * c) for w, c in counts.items()}
    ok((rounded["A" * 9], rounded["C" * 9], rounded["G" * 9]) == (407, 966, 195),
       "rounded constants (407,966,195) give the parsed (SA,m2,m4) = (423,974,203)")
    ok(SA + M2 + M4 == L, "parsed parameters satisfy SA + m2 + m4 = L = 1600")
    ok(all(rounded[w] == 1 for w in acag_support() if len(set(w)) > 1),
       "rounded boundary windows are all 1")

    margins = [dist_to_half(lam * counts[w]) for w in ("A" * 9, "C" * 9, "G" * 9)]
    margins.append(dist_to_half(lam))
    ok(min(margins) > Fraction(1, 10),
       "every spectrum population value is > 1/10 from a half-integer "
       "(min %s = %.4f)" % (min(margins), float(min(margins))))

    # ---------- [B] pair-vector population values -----------------------------
    lags = [j * W for j in range(1, 40) if j * W < L - M4]
    ok(len(lags) == 13 and lags[0] == 100 and lags[-1] == 1300,
       "13 grid lags x = 100,200,...,1300 (< L - m4 = 1397)")
    expected = [pair_expectation(a1, P_TRUE, a2, R_TRUE, M4 + x, E_SHIFT)
                for x in lags]
    pair_margins = [dist_to_half(v) for v in expected if v > 0]
    ok(min(pair_margins) > Fraction(1, 4),
       "every positive pair population value is > 1/4 from a half-integer "
       "(min %.4f)" % float(min(pair_margins)))
    rounded_pairs = [round_half_up(v) for v in expected]
    matches = [s for s in range(ELL8, SA - ELL8 + 1)
               if all(overlap(s, M2, M4, x) == q
                      for x, q in zip(lags, rounded_pairs))]
    ok(matches == [a1],
       "exhaustive search s in [200,223]: the unique overlap match is s = 221")

    # ---------- [C] the candidate passes every verifier check ----------------
    g = "A" * a1 + "C" * M2 + "A" * (SA - a1) + "G" * M4
    ok(len(g) == L, "candidate g has length L = 1600")
    ok(spectrum(g) == rounded,
       "candidate's exact 9-mer spectrum equals the rounded estimated spectrum")
    ok(all(overlap(a1, M2, M4, x) == q for x, q in zip(lags, rounded_pairs)),
       "candidate's exact pair vector equals the rounded estimated pair vector")
    ok(ELL8 <= a1 <= SA - ELL8 and M2 >= ELL8 and M4 >= ELL8,
       "candidate is balanced (s,m2,m4 >= ceil(L/8) = 200)")
    ok(len(g) != len(S), "g is not a rotation of the truth (different lengths)")

    # ---------- [D] the whole 63-member family ---------------------------------
    family = 0
    for a in range(200, 224):
        b = A_SUM - a
        Sa = "A" * a + "C" * P_TRUE + "A" * b + "G" * R_TRUE
        ca = spectrum(Sa)
        if set(ca) != acag_support():
            raise SystemExit("[FAIL] family support at a = %d" % a)
        da = {w: round_half_up(lam * c) for w, c in ca.items()}
        if (da["A" * 9], da["C" * 9], da["G" * 9]) != (407, 966, 195):
            raise SystemExit("[FAIL] family parse at a = %d" % a)
        ev = [pair_expectation(a, P_TRUE, b, R_TRUE, M4 + x, E_SHIFT)
              for x in lags]
        qr = [round_half_up(v) for v in ev]
        ms = [s for s in range(ELL8, SA - ELL8 + 1)
              if all(overlap(s, M2, M4, x) == q for x, q in zip(lags, qr))]
        if ms != [a]:
            raise SystemExit("[FAIL] family pair match at a = %d: %r" % (a, ms))
        family += 1
    ok(family == 24,
       "all 24 truths A^a C^975 A^(423-a) G^203, 200 <= a <= 223, parse to "
       "(974,203,423) and uniquely match the wrong candidate at s = a")

    # ---------- [E] the singleton own-length L-spectrum fibre ----------------
    # For h = L+1 the L-spectrum is the multiset of the h windows of length L.
    # Its fibre is the set of Euler circuits of the order-(L-1) de Bruijn graph.
    # All (L-1)-mers distinct => every vertex has out-degree 1 => one circuit.
    for a in (200, 221, 223):
        b = A_SUM - a
        Sa = "A" * a + "C" * P_TRUE + "A" * b + "G" * R_TRUE
        verts = {"".join(Sa[(i + j) % H] for j in range(L - 1)) for i in range(H)}
        wins = {"".join(Sa[(i + j) % H] for j in range(L)) for i in range(H)}
        ok(len(verts) == H and len(wins) == H,
           "a = %d: all %d (L-1)-mers and all %d L-windows distinct "
           "(unique Euler circuit, singleton fibre)" % (a, H, H))

    # ---------- [F] the three families named in the packet -------------------
    # (i) A^L C versus A^(L-1) C.
    ok(parse("A" * L + "C", L) is None,
       "long truth A^L C (h = L+1): spectrum parse fails")
    # (ii) the doubled family A^(2L-2-b) C A^b C.
    ok(parse("A" * (2 * L - 2 - 8) + "C" + "A" * 8 + "C", L) is None,
       "doubled truth A^(2L-10) C A^8 C (h = 2L): spectrum parse fails")
    # (iii) the blocks witness A^400 C^400 A^400 G^400.
    witness = "A" * 400 + "C" * 400 + "A" * 400 + "G" * 400
    ok(parse(witness, L) == (400, 400, 800),
       "blocks witness at L = 1600 is a home-class truth (h = L), parse (400,400,800)")
    scaled = "A" * 408 + "C" * 408 + "A" * 408 + "G" * 408
    ok(parse(scaled, L) == (400, 400, 800),
       "scaled blocks witness A^408 C^408 A^408 G^408 (h = 1632) parses to (400,400,800)")
    ev = [pair_expectation(408, 408, 408, 408, 400 + x, 32) for x in lags]
    qr = [round_half_up(v) for v in ev]
    ms = [s for s in range(ELL8, 800 - ELL8 + 1)
          if all(overlap(s, 400, 400, x) == q for x, q in zip(lags, qr))]
    ok(ms == [],
       "scaled blocks witness: the pair vector matches no split (branch abstains)")
    ok(parse(witness, 800) is None,
       "blocks witness at L = 800 < 1600: branch abstains by its length gate")

    # ---------- [G] NUMERIC concentration margin ----------------------------
    # Pair Bernstein exponent at deviation eps = 1/8 and n = 10^6 L(u+lnL):
    # n eps^2 / (2 (3 L alpha^4 + (2 L alpha^2) eps / 3)), alpha = 59/56.
    alpha = Fraction(59, 56)
    eps = Fraction(1, 8)
    exponent = (Fraction(10 ** 6) * eps * eps
                / (2 * (3 * alpha ** 4 + 2 * alpha ** 2 * eps / 3)))
    u = 3
    ok(exponent * (u + 0) >= Fraction(3) and
       float(exponent) * (u + log(L)) >= (u + 2) * log(2),
       "NUMERIC: at n = 10^6 L(u+lnL) the pair Bernstein exponent (%.1f per "
       "u+lnL) exceeds (u+2)ln2 for u = 3 (float, evidence only)"
       % float(exponent))

    print("OK: all full-read blocks abstention checks passed")


if __name__ == "__main__":
    main()
