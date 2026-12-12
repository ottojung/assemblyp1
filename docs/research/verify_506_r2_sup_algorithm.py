#!/usr/bin/env python3
"""Finite exact checks for r2-sup-algorithm-506.md (#506, X8' / SUP).

Standard library only; exact int/Fraction arithmetic; no floating point in
any assertion; no randomness (the exhaustive block enumerates every word of
a small analogue).  These checks verify finite instances and the arithmetic
steps of the note's proofs; they do not check any analytical proof.

Blocks:
  A  channel constants at eps = 1/20 (pair-read distances, hard-assignment
     error for a distance-one window pair);
  B  the planted family parameters L = 30m, h = 2^m, m >= 134: the band
     inequalities (h < K, h >= 6L/5), the segment bound ceil((L-1)/3) = 10m,
     and the union-bound exponent;
  C  superpolynomiality: finite instances of 2^m > (30m)^k and of the
     binomial inequalities used in the text proof;
  D  exhaustive Z2 analogue of the random-modification collision lemma
     (every base word enumerated; per-pair frequencies exact Fractions);
  E  the first good word of the analogue: distinct (L-1)-mers, distinct
     windows, dmin <= 2, primitivity, singleton spectrum fibre by brute
     force over all words of that length;
  F  the +1 mod 4 letter change used in the DNA construction;
  G  the superset-scope rounding of (SUP'): a spurious entry rounds to 0,
     h is accepted, and h' < h keeps its rejection margin;
  H  the (SUP') output-size exponent: r <= 3 is the threshold r - 3 <= 0;
  I  the Bcap_G >= B algebra (C c_B u >= Gamma) and Bcap_G = O(B) at
     n = O(B^4 t/L) with u = Theta(t).
"""

from __future__ import annotations

import collections
from fractions import Fraction
from math import comb, factorial

CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(message)


# --------------------------------------------------------------------------
# Block A: channel constants
# --------------------------------------------------------------------------

def block_a() -> None:
    stay = Fraction(19, 20)
    switch = Fraction(1, 60)  # to each specific other letter
    check(stay + 3 * switch == 1, "A: channel row sums to 1")
    # Two independent reads of the same underlying window differ at a
    # coordinate with probability 1 - (stay^2 + 3*switch^2).
    p_same = 1 - (stay * stay + 3 * switch * switch)
    check(p_same == Fraction(29, 300), "A: same-window coordinate differs w.p. 29/300")
    # Underlying letters differ: outputs agree w.p.
    # 2*stay*switch + 2*switch^2.
    p_agree_diff = 2 * stay * switch + 2 * switch * switch
    p_diff = 1 - p_agree_diff
    check(p_diff == Fraction(871, 900), "A: differing coordinate outputs differ w.p. 871/900")
    check(p_diff - p_same == Fraction(196, 225), "A: per-coordinate separation 196/225")
    # Hard assignment between two windows at Hamming distance one, by the
    # single differing coordinate: wrong if the noise flips to the other
    # window's letter (1/60), tie if it flips to either of the other two
    # letters (1/60 each, half assigned wrong under symmetric tie-breaking;
    # a fixed tie-break gives errors 1/60 and 1/20 for the two windows).
    hard_err = switch + Fraction(1, 2) * (2 * switch)
    check(hard_err == Fraction(1, 30), "A: distance-one hard-assignment error 1/30")


# --------------------------------------------------------------------------
# Block B: parameters L = 30m, h = 2^m, m >= 134
# --------------------------------------------------------------------------

def block_b() -> None:
    # V = 3307/3136, V^15 > 2 (exact integers).
    check(3307**15 > 2 * 3136**15, "B: V^15 > 2")

    # Largest alignment segment: ceil((L-1)/3) = 10m for L = 30m.
    for m in range(1, 300):
        L = 30 * m
        check((L - 1 + 2) // 3 == 10 * m, "B: ceil((L-1)/3) = 10m")

    # Union-bound exponent: (h^2/2) * 4^{-10m} = 2^{-18m-1} <= 1/2.
    for m in range(1, 60):
        bound = Fraction(2 ** (2 * m - 1)) * Fraction(1, 4 ** (10 * m))
        check(bound == Fraction(1, 2 ** (18 * m + 1)), "B: union bound is 2^{-18m-1}")
        check(bound <= Fraction(1, 2), "B: union bound <= 1/2")

    # 2^m >= m^2 for m >= 4 (finite range; induction in the text).
    for m in range(4, 300):
        check(2**m >= m * m, "B: 2^m >= m^2")

    # Endpoint m = 134 (L = 4020, h = 2^134): the exact band inequalities.
    m = 134
    L = 30 * m
    h = 2**m
    check(h > 4 * L, "B: h > 4L at m=134 (room for p=2L with p+L<h)")
    check(5 * h >= 6 * L, "B: h >= 6L/5 at m=134")
    # h < K(L) = ceil(L * V^{15m}): suffices h * 3136^{15m} < L * 3307^{15m}.
    check(
        h * 3136 ** (15 * m) < L * 3307 ** (15 * m),
        "B: h < L*V^{15m} <= K(L) at m=134",
    )
    # dmin <= 2 is below the H_gamma3 tier-C threshold 13L/50 - 1.
    check(Fraction(13 * L, 50) - 1 > 2, "B: 2 < 13L/50 - 1 at L=4020")
    check(Fraction(2 * L, 5) - 1 > 2, "B: 2 < 2L/5 - 1 at L=4020 (outside W_band)")


# --------------------------------------------------------------------------
# Block C: superpolynomiality, finite instances
# --------------------------------------------------------------------------

def block_c() -> None:
    # For each k <= 12, some m >= 134 has 2^m > (30m)^k (loop is exact).
    for k in range(0, 13):
        m = 134
        while 2**m <= (30 * m) ** k:
            m += 1
            check(m < 100000, "C: threshold search terminated")
        check(2**m > (30 * m) ** k, f"C: 2^m > (30m)^{k} at m={m}")

    # Binomial ingredients of the text proof, on a finite grid:
    # binom(m, k+1) <= 2^m and binom(m, k+1) >= (m-k)^{k+1} / (k+1)!.
    for k in range(0, 11):
        for m in range(134, 200, 7):
            if m < k + 1:
                continue
            c = comb(m, k + 1)
            check(c <= 2**m, "C: binom(m,k+1) <= 2^m")
            check(
                Fraction(c) >= Fraction((m - k) ** (k + 1), factorial(k + 1)),
                "C: binom(m,k+1) >= (m-k)^{k+1}/(k+1)!",
            )


# --------------------------------------------------------------------------
# Blocks D/E: exhaustive Z2 analogue of the modification lemma
# --------------------------------------------------------------------------

def circ_window(word: tuple[int, ...], start: int, length: int) -> tuple[int, ...]:
    h = len(word)
    return tuple(word[(start + j) % h] for j in range(length))


def block_d_e() -> None:
    # Analogue parameters: alphabet Z2 (the +1 change is a bit flip),
    # h=16, L=5, p=10=2L, I=[10,15).  Every one of the 2^16 base words is
    # enumerated; frequencies are exact Fractions.  This checks the
    # collision-lemma mechanism on a finite instance only.
    h, L, p = 16, 5, 10
    interval = set(range(p, p + L))

    def modify(xbits: tuple[int, ...]) -> tuple[int, ...]:
        y = list(xbits)
        for pos in range(p, p + L):
            flip = 1 if pos in (p, p + L - 1) else 0
            y[pos] = xbits[pos - p] ^ flip
        return tuple(y)

    pair_counts: collections.Counter[tuple[int, int]] = collections.Counter()
    total = 0
    first_good: tuple[int, ...] | None = None
    good_count = 0
    for code in range(2**h):
        xbits = tuple((code >> i) & 1 for i in range(h))
        y = modify(xbits)
        total += 1
        # Planted pair: windows at 0 and p differ in exactly 2 positions.
        w0 = circ_window(y, 0, L)
        wp = circ_window(y, p, L)
        dist = sum(1 for a, b in zip(w0, wp) if a != b)
        check(dist == 2, "D: planted windows at Hamming distance exactly 2")
        subs = [circ_window(y, s, L - 1) for s in range(h)]
        if len(set(subs)) == h:
            good_count += 1
            if first_good is None:
                first_good = y
        by_sub: dict[tuple[int, ...], list[int]] = {}
        for s, sub in enumerate(subs):
            by_sub.setdefault(sub, []).append(s)
        for starts in by_sub.values():
            if len(starts) > 1:
                for ii in range(len(starts)):
                    for jj in range(ii + 1, len(starts)):
                        pair_counts[(starts[ii], starts[jj])] += 1

    check(total == 2**h, "D: enumerated all 2^16 base words")
    bound = Fraction(1, 2 ** ((L - 1 + 2) // 3))  # 2^{-ceil((L-1)/3)}
    for s in range(h):
        for t in range(s + 1, h):
            freq = Fraction(pair_counts.get((s, t), 0), total)
            check(freq <= bound, f"D: pair ({s},{t}) collision frequency <= bound")
    # Pairs aligned with the copy (t = s+p, s=0..3) never collide: the
    # modified end letters make the segment equations inconsistent.
    for s in range(0, L):
        freq = Fraction(pair_counts.get((s, s + p), 0), total)
        check(freq == 0, f"D: copy-aligned pair ({s},{s+p}) has frequency 0")
    check(good_count > 0, "D: good modified words exist in the analogue")
    check(first_good is not None, "D: a first good word was recorded")

    # Block E: properties of the first good word, brute force.
    y = first_good
    assert y is not None
    subs = [circ_window(y, s, L - 1) for s in range(h)]
    check(len(set(subs)) == h, "E: all (L-1)-mers distinct")
    wins = [circ_window(y, s, L) for s in range(h)]
    check(len(set(wins)) == h, "E: all L-windows distinct, |A| = h")
    dmin = min(
        sum(1 for a, b in zip(wins[s], wins[t]) if a != b)
        for s in range(h)
        for t in range(s + 1, h)
    )
    check(dmin <= 2, "E: dmin <= 2")
    # Primitive: no nontrivial rotation fixes y.
    for d in range(1, h):
        rot = tuple(y[(i + d) % h] for i in range(h))
        check(rot != y, "E: no nontrivial period (primitive)")
    # Singleton fibre: enumerate every word of length h over {0,1} and
    # collect those with the same L-spectrum; all must be rotations of y.
    spec_y = collections.Counter(wins)
    canon_y = min(tuple(y[i:] + y[:i]) for i in range(h))
    n_match = 0
    for code in range(2**h):
        tbits = tuple((code >> i) & 1 for i in range(h))
        spec_t = collections.Counter(circ_window(tbits, s, L) for s in range(h))
        if spec_t == spec_y:
            n_match += 1
            canon_t = min(tuple(tbits[i:] + tbits[:i]) for i in range(h))
            check(canon_t == canon_y, "E: same-spectrum word is a rotation of y")
    check(n_match == h, "E: exactly the h rotations share the spectrum")


# --------------------------------------------------------------------------
# Block F: the +1 mod 4 change
# --------------------------------------------------------------------------

def block_f() -> None:
    for a in range(4):
        check((a + 1) % 4 != a, "F: +1 mod 4 changes the letter")


# --------------------------------------------------------------------------
# Block G: superset-scope rounding of (SUP')
# --------------------------------------------------------------------------

def block_g() -> None:
    # For a spurious w in Ahat \ A: m_w = 0 and |thetahat_w h| <= 1/(8 Bcap),
    # so round(thetahat_w h) = 0.  At h' = h every entry is within
    # 1/(8 Bcap) < 1/(2 Bcap); a true entry rejecting h' < h keeps
    # 1/h - 1/(8 Bcap) >= 1/(2 Bcap) because Bcap >= h.
    for h in [2, 3, 5, 10, 4020, 10**6]:
        for ratio in [Fraction(1), Fraction(5, 4), Fraction(2), Fraction(10)]:
            Bcap = ratio * h
            bound = Fraction(1, 8 * Bcap)
            check(bound < Fraction(1, 2), "G: spurious weight below 1/2")
            check(round(bound) == 0 and round(-bound) == 0,
                  "G: spurious weight rounds to multiplicity 0")
            check(bound < Fraction(1, 2 * Bcap), "G: h accepted with margin")
            check(Fraction(1, h) - bound >= Fraction(1, 2 * Bcap),
                  "G: rejection margin at h' < h survives the superset")
    # An exact multiplicity plus one admissible coordinate error rounds back.
    for h in [2, 5, 10]:
        for Bcap in [h, 3 * h, 100 * h]:
            for m in [(1,), (2, 1), (2, 3, 5), (1, 1, 1, 1)]:
                if sum(m) != h:
                    continue
                for k in range(len(m)):
                    for sign in [1, -1]:
                        e = [Fraction(0)] * len(m)
                        e[k] = sign * Fraction(1, 8 * Bcap)
                        rounded = [round((Fraction(mw, h) + ew) * h)
                                   for mw, ew in zip(m, e)]
                        check(rounded == list(m),
                              "G: admissible error does not change rounding")


# --------------------------------------------------------------------------
# Block H: the (SUP') size exponent and the r <= 3 threshold
# --------------------------------------------------------------------------

def block_h() -> None:
    # At the promise scale with B = L, nL = C c_B L^4 u and
    # Bcap_G <= (nL/u)^{1/4}, so (|Ahat|/(nL))^4 <=
    # (nL/u)(3L+1)^{4r}/(nL)^4; the exponent of L is r - 3.
    cB = Fraction(1, 52500)
    for C in [Fraction(10**13), Fraction(10**15), Fraction(2**4149)]:
        for u in [3, 10]:
            for L in [400, 4020, 10**6]:
                nL = C * cB * L**4 * u
                for r in range(0, 7):
                    check((r <= 3) == (r - 3 <= 0),
                          "H: r <= 3 is the threshold r - 3 <= 0")
                    if r <= 3:
                        check((nL / u) * (3 * L + 1) ** (4 * r) <= nL**4,
                              "H: r <= 3 gives |Ahat| = O(nL)")
                    # exact L-scaling of the exponent part L^{r-3}
                    q = L ** (r - 3) if r >= 3 else Fraction(1, L ** (3 - r))
                    q2 = ((2 * L) ** (r - 3) if r >= 3
                          else Fraction(1, (2 * L) ** (3 - r)))
                    check(q2 == q * Fraction(2) ** (r - 3),
                          "H: the ratio scales exactly as L^{r-3}")
                    if r <= 3:
                        check(q <= 1, "H: r <= 3 keeps the ratio bounded")
                    else:
                        check(q2 > q, "H: r >= 4 grows with L")


# --------------------------------------------------------------------------
# Block I: the Bcap_G >= B algebra and Bcap_G = O(B)
# --------------------------------------------------------------------------

def block_i() -> None:
    cB = Fraction(1, 52500)
    for u in [3, 10, 100]:
        for C in [Fraction(10**13), Fraction(10**15), Fraction(2**4149)]:
            for Gamma in [Fraction(1), Fraction(10), Fraction(100)]:
                for B in [10, 1000, 10**6]:
                    # n >= C c_B B^4 u / L gives nL >= C c_B B^4 u^2.
                    nL = C * cB * B**4 * u**2
                    if Gamma <= C * cB * u:
                        check(Gamma * B**4 * u <= nL,
                              "I: Bcap >= B when C c_B u >= Gamma")
                    else:
                        check(Gamma * B**4 * u > nL,
                              "I: Bcap >= B can fail when Gamma > C c_B u")
    # Bcap = O(B) at n = O(B^4 t/L) with u = Theta(t): Bcap^4 is at most
    # (C'/Gamma) B^4 (t/u), a constant times B^4 when t/u is bounded.
    for Cprime in [Fraction(10**13), Fraction(10**15)]:
        for (u, t) in [(3, 3), (10, 10), (100, 100), (10, 30)]:
            for Gamma in [Fraction(1), Fraction(10)]:
                for B in [100, 1000]:
                    cap4 = Cprime * B**4 * t / (Gamma * u)
                    check(cap4 == (Cprime / Gamma) * B**4 * Fraction(t, u),
                          "I: Bcap^4 = (C'/Gamma) B^4 (t/u)")
                    check(cap4 <= 3 * (Cprime / Gamma) * B**4,
                          "I: Bcap = O(B) when u = Theta(t)")


def main() -> int:
    block_a()
    block_b()
    block_c()
    block_d_e()
    block_f()
    block_g()
    block_h()
    block_i()
    print(f"OK: {CHECKS} exact checks passed (r2-sup-algorithm-506)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
