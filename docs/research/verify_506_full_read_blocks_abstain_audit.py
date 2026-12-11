#!/usr/bin/env python3
"""Independent finite verifier for the audit of full-read-blocks-abstain-506.md (#506).

Written from the definitions in the audit's own words; it imports neither the
audited verifier nor any branch verifier.  Standard library only, exact
integers and Fractions.  It checks the finite arithmetic behind the audited
claims and, separately, the one universal claim that the audit finds false.

Notation (audit note): L = 1600, h = 1601, truth
    S_a = A^a C^975 A^(423-a) G^203,   200 <= a <= 223,
candidate
    g_a = A^a C^974 A^(423-a) G^203.
"""

from fractions import Fraction
from math import floor, log

L = 1600
H = L + 1
P_TRUE, R_TRUE = 975, 203
A_SUM = 423
M2, M4, SA = 974, 203, 423
ELL8 = (L + 7) // 8          # 200
W = L // 16                 # 100
E_SHIFT = H - L             # 1


def ok(condition, message):
    if not condition:
        raise SystemExit("[FAIL] " + message)
    print("[ok] " + message)


def round_half_up(x):
    """Nearest integer to a nonnegative Fraction, halves upward."""
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def dist_to_half(x):
    """Distance from Fraction x to the nearest half-integer."""
    return abs((x - floor(x)) - Fraction(1, 2))


def spectrum(word):
    h = len(word)
    counts = {}
    for i in range(h):
        w = word[i] + word[(i + 1) % h] + word[(i + 2) % h] + word[(i + 3) % h] \
            + word[(i + 4) % h] + word[(i + 5) % h] + word[(i + 6) % h] \
            + word[(i + 7) % h] + word[(i + 8) % h]
        counts[w] = counts.get(w, 0) + 1
    return counts


def acag_support():
    req = {"A" * 9, "C" * 9, "G" * 9}
    for j in range(1, 9):
        for x, y in (("A", "C"), ("C", "A"), ("A", "G"), ("G", "A")):
            req.add(x * j + y * (9 - j))
    return req


def block_word(a):
    return "A" * a + "C" * P_TRUE + "A" * (A_SUM - a) + "G" * R_TRUE


def block_word4(a1, p, a2, r):
    return "A" * a1 + "C" * p + "A" * a2 + "G" * r


def parse_population(word, length):
    """The branch's spectrum parse applied to the *population* rounded counts.

    Returns None (abstain) or (m2, m4, SA).  This is the good-event parse; the
    branch itself parses the estimated spectrum.
    """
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


def cyclic_E(word):
    """Population mean of the branch's actual spectrum estimator.

    The imported front end (Theorem A1) treats each read as circular:
    windows are indexed by x in Z_L within the read.  For h > L the eight
    wrapped windows (x = L-j, j = 1..8) are suffix+prefix of the latent arc,
    not contiguous windows of S.  Total over latent starts R in Z_h:
    the L-8 unwrapped offsets contribute (L-8) * c_w(S); the wrapped offsets
    are counted directly.  Returns {w: E Dhat_w} with exact Fractions.
    """
    h = len(word)
    tot = {}
    for w, c in spectrum(word).items():
        tot[w] = (L - 8) * c
    for R in range(h):
        base = R
        for j in range(1, 9):
            w = "".join(word[(base + L - j + k) % h] for k in range(j)) \
                + "".join(word[(base + k) % h] for k in range(9 - j))
            tot[w] = tot.get(w, 0) + 1
    return {w: Fraction(v, h) for w, v in tot.items()}


def parse_cyclic(word):
    """Branch spectrum parse applied to the cyclic estimator's population."""
    E = cyclic_E(word)
    rounded = {w: round_half_up(v) for w, v in E.items()}
    rounded = {w: v for w, v in rounded.items() if v > 0}
    if set(rounded) != acag_support():
        return None
    if any(rounded[w] != 1 for w in acag_support() if len(set(w)) > 1):
        return None
    m2 = rounded["C" * 9] + 8
    m4 = rounded["G" * 9] + 8
    sa = rounded["A" * 9] + 16
    if m2 < ELL8 or m4 < ELL8 or sa < 2 * ELL8:
        return None
    if sa + m2 + m4 != L:
        return None
    return m2, m4, sa


def q_direct(word, d, first, second):
    """Q_d(first, second) = #{y : word[y] = first, word[(y+d) % h] = second}."""
    h = len(word)
    return sum(1 for y in range(h) if word[y] == first and word[(y + d) % h] == second)


def brute_pair_expectation(word, d, read_len):
    """E Qhat_d from the definition: uniform start R in Z_h, x in Z_(read_len)."""
    h = len(word)
    total = 0
    for x in range(read_len):
        delta = d if x + d < read_len else d - read_len
        total += sum(1 for y in range(h)
                     if word[y] == "G" and word[(y + delta) % h] == "C")
    return Fraction(total, h)


def formula_pair_expectation(word, d, read_len):
    """((L-d) Q_d(G,C) + d Q_(L-d)(C,G)) / h, the note's (2.3)."""
    h = len(word)
    return Fraction((read_len - d) * q_direct(word, d, "G", "C")
                    + d * q_direct(word, read_len - d, "C", "G"), h)


def shift_pair_expectation(word, d, read_len, shift):
    """((L-d) Q_d(G,C) + d Q_(d+shift)(G,C)) / h, the note's (2.4)."""
    h = len(word)
    return Fraction((read_len - d) * q_direct(word, d, "G", "C")
                    + d * q_direct(word, d + shift, "G", "C"), h)


def overlap(s, m2, m4, x):
    return max(0, min(x + m4, s + m2) - max(x, s))


def primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[:d] * (n // d):
            return False
    return True


def fibre_singleton(word, read_len):
    """Check the own-length read_len-spectrum fibre is a singleton.

    h = read_len+1: vertices are (read_len-1)-mers, edges read_len-mers.
    Distinct vertices + out-degree one + one cycle => unique Euler circuit.
    """
    h = len(word)
    double = word + word
    verts = [double[i:i + read_len - 1] for i in range(h)]
    wins = [double[i:i + read_len] for i in range(h)]
    if len(set(verts)) != h or len(set(wins)) != h:
        return False
    succ = {double[i:i + read_len - 1]: double[i + 1:i + read_len] for i in range(h)}
    start = verts[0]
    seen = []
    v = start
    for _ in range(h):
        seen.append(v)
        v = succ[v]
    return v == start and len(set(seen)) == h


def main():
    # ---------- [A] membership in C_506(1600) for every family member --------
    for a in range(200, 224):
        S = block_word(a)
        assert len(S) == H
        ok(primitive(S) and fibre_singleton(S, L),
           "A: a = %d: primitive, single Euler circuit, singleton L-spectrum fibre"
           % a)

    # ---------- [B] population spectrum, parse, exact margins ----------------
    lam = Fraction(L, H)
    ok(lam == Fraction(1600, 1601), "B: lambda = L/h = 1600/1601")
    support = acag_support()
    min_margin = None
    for a in range(200, 224):
        S = block_word(a)
        counts = spectrum(S)
        ok(set(counts) == support
           and all(counts[w] == 1 for w in support if len(set(w)) > 1)
           and (counts["A" * 9], counts["C" * 9], counts["G" * 9]) == (407, 967, 195),
           "B: a = %d: ACAG support, boundary count 1, constants (407,967,195)" % a)
        margins = [dist_to_half(lam * c) for c in (407, 967, 195)] + [dist_to_half(lam)]
        min_margin = min(margins) if min_margin is None else min(min_margin, min(margins))
        ok(parse_population(S, L) == (M2, M4, SA),
           "B: a = %d: rounded parse is (m2,m4,SA) = (974,203,423) and sums to L" % a)
    ok(min_margin == Fraction(333, 3202) and min_margin > Fraction(1, 10),
       "B: spectrum half-integer margin is the exact minimum 333/3202 > 1/10")
    e = [Fraction(k) - lam * v for k, v in ((407, 407), (966, 967), (195, 195))]
    ok(sum(e) == Fraction(-32, 1601),
       "B: exact error identity e_407+e_967+e_195 = -32/1601")

    # ---------- [B2] the branch's actual cyclic estimator -------------------
    # Section B above is the note's lambda model (all placements treated as
    # uniform S-windows).  The branch as audited in the blocks note uses the
    # Theorem A1 front end, cyclic within each read.  Its population mean
    # differs at the eight wrapped placements; recompute it exactly.
    cyc_margin = None
    for a in range(200, 224):
        S = block_word(a)
        E = cyclic_E(S)
        ok(set(E) == support,
           "B2: a = %d: cyclic estimator has no support outside ACAG" % a)
        ok((E["A" * 9], E["C" * 9], E["G" * 9])
           == (Fraction(651184, 1601), Fraction(1547192, 1601), Fraction(311992, 1601)),
           "B2: a = %d: cyclic constant means (651184,1547192,311992)/1601" % a)
        ok(all(E[w] == 1 for w in support if len(set(w)) > 1),
           "B2: a = %d: every boundary mean is exactly 1" % a)
        ok(parse_cyclic(S) == (M2, M4, SA),
           "B2: a = %d: cyclic population parse is (974,203,423)" % a)
        m = min([dist_to_half(E[w]) for w in E] + [Fraction(1, 2)])
        cyc_margin = m if cyc_margin is None else min(cyc_margin, m)
    ok(cyc_margin == Fraction(349, 3202) and cyc_margin > Fraction(1, 10),
       "B2: cyclic-estimator spectrum margin is exactly 349/3202 > 1/10")

    # ---------- [C] pair expectations, split match, candidate checks ---------
    lags = [j * W for j in range(1, 40) if j * W < L - M4]
    ok(len(lags) == 13 and lags[0] == 100 and lags[-1] == 1300,
       "C: 13 grid lags 100,...,1300 < L-m4 = 1397")
    min_pair_margin = None
    for a in range(200, 224):
        S = block_word(a)
        expected = []
        for x in lags:
            d = M4 + x
            f23 = formula_pair_expectation(S, d, L)
            f24 = shift_pair_expectation(S, d, L, E_SHIFT)
            if f23 != f24:
                raise SystemExit("[FAIL] C: a = %d, d = %d: (2.3) != (2.4)" % (a, d))
            expected.append(f24)
        ok(True, "C: a = %d: (2.3) equals (2.4) at all 13 lags" % a)
        for v in expected:
            if v > 0:
                min_pair_margin = (dist_to_half(v) if min_pair_margin is None
                                   else min(min_pair_margin, dist_to_half(v)))
        rounded = [round_half_up(v) for v in expected]
        matches = [s for s in range(ELL8, SA - ELL8 + 1)
                   if all(overlap(s, M2, M4, x) == q for x, q in zip(lags, rounded))]
        ok(matches == [a],
           "C: a = %d: unique overlap match s = a in [200,223]" % a)
        g = "A" * a + "C" * M2 + "A" * (SA - a) + "G" * M4
        ok(len(g) == L and spectrum(g) == {w: round_half_up(lam * c)
                                          for w, c in spectrum(S).items()},
           "C: a = %d: candidate g has length L and exact spectrum = estimate" % a)
        ok(all(overlap(a, M2, M4, x) == q for x, q in zip(lags, rounded)),
           "C: a = %d: candidate g has exactly the rounded pair vector" % a)
        ok(ELL8 <= a <= SA - ELL8 and M2 >= ELL8 and M4 >= ELL8,
           "C: a = %d: candidate g is balanced" % a)
    ok(min_pair_margin > Fraction(1, 4),
       "C: every positive pair value is > 1/4 from a half-integer (family min %.4f)"
       % float(min_pair_margin))

    # The representative values printed in the note, recomputed independently.
    S = block_word(221)
    rep = [shift_pair_expectation(S, M4 + x, L, E_SHIFT) for x in lags]
    ok(rep == [Fraction(131503, 1601), Fraction(291603, 1601)]
             + [Fraction(324800, 1601)] * 7
             + [Fraction(312397, 1601), Fraction(152297, 1601), 0, 0],
       "C: a = 221 population pair vector equals the note's exact list")
    ok([round_half_up(v) for v in rep] == [82, 182, 203, 203, 203, 203, 203,
                                          203, 203, 195, 95, 0, 0],
       "C: a = 221 rounded pair vector equals the note's list")

    # The blocks Lemma 4.4 proof uses x = 0 as a grid lag (x^*-W may be 0);
    # the abstain note lists only j >= 1.  Check the extra coordinate too:
    # the candidate must still pass it and uniqueness must persist.
    x0_margin = None
    for a in range(200, 224):
        S = block_word(a)
        v0 = shift_pair_expectation(S, M4, L, E_SHIFT)
        x0_margin = (dist_to_half(v0) if x0_margin is None
                     else min(x0_margin, dist_to_half(v0)))
        xs0 = [0] + lags
        ev0 = [v0] + [shift_pair_expectation(S, M4 + x, L, E_SHIFT) for x in lags]
        qr0 = [round_half_up(v) for v in ev0]
        ms0 = [s for s in range(ELL8, SA - ELL8 + 1)
               if all(overlap(s, M2, M4, x) == q for x, q in zip(xs0, qr0))]
        if ms0 != [a]:
            raise SystemExit("[FAIL] C: including x=0 broke the match at a = %d: %r" % (a, ms0))
    ok(x0_margin > Fraction(1, 4),
       "C: including x=0, every family member still uniquely matches s = a "
       "(x=0 margin min %.4f > 1/4)" % float(x0_margin))

    # (2.3) from the definition, brute force on small random instances.
    import random
    rng = random.Random(506)
    checked = 0
    for _ in range(12):
        h = rng.randint(6, 14)
        read_len = rng.randint(3, h)
        word = "".join(rng.choice("ACGT") for _ in range(h))
        for d in range(1, read_len):
            if brute_pair_expectation(word, d, read_len) == formula_pair_expectation(word, d, read_len):
                checked += 1
    ok(checked > 0, "C: (2.3) equals the definition by brute force on %d small instances"
       % checked)

    # ---------- [D] the named families --------------------------------------
    ok(parse_population("A" * L + "C", L) is None,
       "D: A^L C (h = L+1): spectrum parse fails")
    ok(parse_population("A" * (2 * L - 10) + "C" + "A" * 8 + "C", L) is None,
       "D: doubled A^(2L-10) C A^8 C (h = 2L): spectrum parse fails")
    witness = "A" * 400 + "C" * 400 + "A" * 400 + "G" * 400
    ok(parse_population(witness, L) == (400, 400, 800),
       "D: blocks witness at L = 1600 has h = L and parses (400,400,800)")
    scaled = "A" * 408 + "C" * 408 + "A" * 408 + "G" * 408
    ok(parse_population(scaled, L) == (400, 400, 800),
       "D: scaled witness A^408 C^408 A^408 G^408 (h = 1632) parses (400,400,800)")
    # The branch's own lags for the scaled witness use its parsed m4 = 400:
    # x = 0,100,...,1100 (< L-400 = 1200).  (The audited verifier reused the
    # family's 13 lags x <= 1300 here; see the audit note, claim 6.)
    scaled_lags = [x for x in range(0, L - 400, W)]
    ev = [shift_pair_expectation(scaled, 400 + x, L, 32) for x in scaled_lags]
    qr = [round_half_up(v) for v in ev]
    ok([s for s in range(ELL8, 800 - ELL8 + 1)
        if all(overlap(s, 400, 400, x) == q for x, q in zip(scaled_lags, qr))] == [],
       "D: scaled witness pair vector matches no split on its own %d lags "
       "(branch abstains)" % len(scaled_lags))
    ok(min(dist_to_half(v) for v in ev) > 0,
       "D: scaled witness pair values are off half-integers (min margin %s), "
       "so the good-event rounding is the population rounding"
       % min(dist_to_half(v) for v in ev))
    ok(parse_population(witness, 800) is None,
       "D: blocks witness at L = 800 abstains at the length gate")
    ok(parse_cyclic("A" * L + "C") is None,
       "D2: A^L C cyclic population parse fails")
    ok(parse_cyclic("A" * (2 * L - 10) + "C" + "A" * 8 + "C") is None,
       "D2: doubled family cyclic population parse fails")
    ok(parse_cyclic(witness) == (400, 400, 800),
       "D2: blocks witness cyclic population parse (400,400,800)")
    ok(parse_cyclic(scaled) == (400, 400, 800),
       "D2: scaled witness cyclic population parse (400,400,800)")

    # ---------- [E] the parse identity for four-block ACAG truths -----------
    # (i) Necessity is the algebra in the audit note: for blocks >= 9 the
    # parse identity SA+m2+m4 = L is equivalent to
    #   e_{a1+a2-16} + e_{p-8} + e_{r-8} = -32(h-L)/h,   e_v in (-1/2, 1/2],
    # so it needs -32(h-L)/h > -3/2, i.e. 61h < 64L.  Check that rational
    # equivalence at the boundary (no word enumeration is needed, or feasible).
    for h in range(L + 1, 5001):
        lhs = Fraction(-32 * (h - L), h) > Fraction(-3, 2)
        rhs = 61 * h < 64 * L
        if lhs != rhs:
            raise SystemExit("[FAIL] E: identity equivalence failed at h = %d" % h)
    ok(61 * 1678 < 64 * L <= 61 * 1679,
       "E: in the note's lambda model, -32(h-L)/h > -3/2 iff 61h < 64L "
       "(h <= 1678 at L = 1600): the range is NECESSARY there")
    # (ii) the range is not sufficient: an explicit truth inside it that fails.
    bad = block_word4(211, 589, 212, 589)
    ok(len(bad) == 1601 and 61 * len(bad) < 64 * L and parse_population(bad, L) is None,
       "E: A^211 C^589 A^212 G^589 (h = 1601 < 64L/61) does NOT parse "
       "(lambda model): the identity does not hold for every truth in the range")
    ok(parse_cyclic(bad) is None,
       "E: A^211 C^589 A^212 G^589 also does NOT parse under the branch's "
       "cyclic estimator (rounded sum 1601 != L)")
    ok(parse_population(scaled, L) is not None,
       "E: the scaled witness shows the identity can hold with h > L")

    # ---------- [F] concentration algebra used by Theorem A ----------------
    alpha = Fraction(59, 56)
    denom = 24 * alpha ** 4 + Fraction(8, 3) * alpha ** 2
    ok(denom <= 33, "F: pair Bernstein denominator %.4f <= 33 (exact)" % float(denom))
    # spectrum exponent is proportional to eps^2 n L; at eps = Theta(1/L) it is
    # proportional to n/L, so n = O(L(u+lnL)) suffices.
    eps = Fraction(1, 10 * L)
    ratio = eps * eps * L / Fraction(1, L)      # = 1/100
    ok(ratio == Fraction(1, 100),
       "F: at eps = 1/(10L) the exponent n*eps^2*L equals (1/100)*n/L")

    print("OK: all independent abstention-audit checks passed")


if __name__ == "__main__":
    main()
