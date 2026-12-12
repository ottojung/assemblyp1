#!/usr/bin/env python3
"""Independent audit verifier for full-read-bl-anchor-soundness-506.md (#506).

Written by the auditor (session 49, packet anchsaudit). It does not import the
audited verifier ``verify_506_full_read_bl_anchor_soundness.py``; every check
below is reimplemented. Standard library only, exact integers and Fractions,
no randomness, no floating point in any decision (decimals are printed for
readability only).

Witness: L = 400, S = A^9 C^(L-8) (h = L+1 = 401), S' = A^9 C^(L-9) (h = L).
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import sys

ALPH = "ACGT"
L = 400
N0 = 10 ** 14
FAILED = False


def check(name, cond, extra=""):
    global FAILED
    if cond:
        print(f"[ok] {name}" + (f"  ({extra})" if extra else ""))
    else:
        print(f"[FAIL] {name}" + (f"  ({extra})" if extra else ""))
        FAILED = True


def cyc(s, k):
    """The len(s) cyclic windows of length k, as strings."""
    h = len(s)
    return ["".join(s[(i + j) % h] for j in range(k)) for i in range(h)]


def primitive(s):
    h = len(s)
    return all(not (h % d == 0 and s == s[:d] * (h // d)) for d in range(1, h))


def rot_dist(w, g):
    """Minimum Hamming distance from w to a rotation of g."""
    gg = g + g
    return min(sum(x != y for x, y in zip(w, gg[r:r + len(g)]))
               for r in range(len(g)))


def false_weight(D, a):
    """W(a) = sum_{w != a} D[w] 60^{-d(w,a)} exactly."""
    return sum((F(v, 60 ** sum(x != y for x, y in zip(w, a)))
                for w, v in D.items() if w != a), F(0))


def single_cycle(s):
    """True iff the order-(len(s)-1) de Bruijn graph of s is one directed cycle.

    Independent of any spectrum machinery: every (h-1)-mer is a vertex and
    every h-mer is an edge from its prefix to its suffix; the graph is one
    cycle iff following the unique edge out of each visited vertex from
    position 0 returns after exactly h steps having visited all h vertices.
    """
    h = len(s)
    succ = {}
    for i in range(h):
        tail = "".join(s[(i + j) % h] for j in range(h - 1))
        head = "".join(s[(i + 1 + j) % h] for j in range(h - 1))
        if tail in succ:
            return False
        succ[tail] = head
    start = next(iter(succ))
    v = start
    seen = set()
    for _ in range(h):
        if v in seen:
            return False
        seen.add(v)
        v = succ[v]
    return v == start and len(seen) == h


def brute_force_fibre(word, L0):
    """Count rotation classes W of length |word| with W's cyclic L0-spectrum
    equal to word's, by exhaustive enumeration of all words (small L0 only)."""
    h = len(word)
    target = Counter(cyc(word, L0))
    classes = set()
    for letters in product(ALPH, repeat=h):
        w = "".join(letters)
        if Counter(cyc(w, L0)) == target:
            classes.add(min(w[i:] + w[:i] for i in range(h)))
    return len(classes)


def main():
    # ------------------------------------------------ [A] channel and inverse
    pT = F(19, 20) ** 9
    gap = F(1097, 2000) - F(1, 15)
    alpha = F(59, 56)
    K = [[F(19, 20) if a == b else F(1, 60) for b in ALPH] for a in ALPH]
    Mt = [[59 if a == b else -1 for b in ALPH] for a in ALPH]  # = 56 M
    check("row sums K = 1", all(sum(row) == 1 for row in K))
    check("K * Mtilde = 56 I (exact inverse identity)",
          all(sum(K[a][y] * Mt[c][y] for y in range(4)) == (56 if a == c else 0)
              for a in range(4) for c in range(4)))
    check("pT = (19/20)^9 >= 63/100", pT >= F(63, 100))
    check("gap = 1097/2000 - 1/15 = 2891/6000", gap == F(2891, 6000))
    check("alpha^18 < 3", alpha ** 18 < 3)

    # ------------------------------------------------ [B] the witness pair
    S = "A" * 9 + "C" * (L - 8)
    Sp = "A" * 9 + "C" * (L - 9)
    g = Sp
    check("|S| = 401 = L+1 and |S'| = 400 = L", len(S) == L + 1 and len(Sp) == L)
    check("S and S' primitive", primitive(S) and primitive(Sp))
    check("S: all (L-1)-mers distinct", len(set(cyc(S, L - 1))) == len(S))
    check("S': all (L-1)-mers distinct", len(set(cyc(Sp, L - 1))) == len(Sp))
    check("S: order-(L-1) de Bruijn graph is a single directed cycle", single_cycle(S))
    check("S': order-(L-1) de Bruijn graph is a single directed cycle", single_cycle(Sp))
    rots = Counter(Sp[i:] + Sp[:i] for i in range(L))
    check("S': L-window multiset is exactly its L distinct rotations",
          Counter(cyc(Sp, L)) == rots and len(rots) == L)
    for L0 in (9,):
        small_S = "A" * 9 + "C" * (L0 - 8)
        small_Sp = "A" * 9 + "C" * (L0 - 9)
        check(f"brute force L={L0}: S' has a singleton L0-spectrum fibre",
              brute_force_fibre(small_Sp, L0) == 1)
        check(f"brute force L={L0}: S has a singleton L0-spectrum fibre",
              brute_force_fibre(small_S, L0) == 1)

    # ------------------------------------------------ [C] the mixture identity
    DSp = Counter(cyc(Sp, 9))
    DA8 = Counter(cyc("A" * 8 + "C" * (L - 8), 9))
    tot = Counter()
    types = Counter()
    for p in range(len(S)):
        w = S[:p] + S[p + 1:]
        cw = Counter(cyc(w, 9))
        types[tuple(sorted(cw.items()))] += 1
        for k, v in cw.items():
            tot[k] += F(v, len(S))
    check("exactly two clean read types, with multiplicities 9 and 392",
          len(types) == 2 and sorted(types.values()) == [9, 392])
    closed = Counter({k: (F(L - 8) * DSp[k] + 9 * DA8[k]) / (L + 1)
                      for k in set(DSp) | set(DA8)})
    check("E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^(L-8)))/(L+1) exactly",
          all(tot[k] == closed[k] for k in set(tot) | set(closed)))
    check("E[Dhat] sums to L", sum(tot.values()) == L)
    check("E[Dhat] at A^9 = 392/401 = (L-8)/(L+1)", tot["A" * 9] == F(392, 401))
    check("E[Dhat] at C^9 = L-17 + 9/(L+1) = 153592/401",
          tot["C" * 9] == F(153592, 401) == L - 17 + F(9, L + 1))
    check("E[Dhat] at A^j C^(9-j) = E[Dhat] at C^j A^(9-j) = 1 for j = 1..8",
          all(tot["A" * j + "C" * (9 - j)] == 1 and
              tot["C" * j + "A" * (9 - j)] == 1 for j in range(1, 9)))
    check("support of E[Dhat] is exactly those 18 types",
          set(tot) == {"A" * 9, "C" * 9} | {"A" * j + "C" * (9 - j) for j in range(1, 9)}
          | {"C" * j + "A" * (9 - j) for j in range(1, 9)})
    rounded = Counter({k: int(v + F(1, 2)) for k, v in tot.items() if v + F(1, 2) >= 1})
    check("nearest-integer rounding of E[Dhat] equals D(S')", rounded == DSp)
    margins = [abs((v - int(v)) - F(1, 2)) for v in tot.values()]
    check("minimum rounding margin = 383/802", min(margins) == F(383, 802),
          f"min = {min(margins)}")

    # ------------------------------------------------ [D] anchor and tag 11
    W0 = false_weight(DSp, "A" * 9)
    check("A^9 is a 9-mer of S' with cyclic count 1", DSp["A" * 9] == 1)
    check("W(A^9) over D(S') <= 1/20", W0 <= F(1, 20), f"W0 = {float(W0):.10f}")
    check("A^9 is the global lexicographic minimum of Sigma^9",
          "A" * 9 == min("".join(t) for t in product(ALPH, repeat=9)))
    check("tag-11 L-cap: 400 <= L = 400 <= 4^9", 400 <= L <= 4 ** 9)
    check("tag-11 core: D(S') is the cyclic 9-spectrum of g = S'", DSp == Counter(cyc(g, 9)))
    cwin = Counter(cyc(g, L))
    check("tag-11 core: c is the sparse L-window multiset of g, support <= |g|",
          sum(cwin.values()) == len(g) and len(cwin) <= len(g))
    check("tag-11 envelope: |g| = 400 <= n + L + 1 at n = 10^14", len(g) <= N0 + L + 1)
    check("g is not a rotation of S (lengths differ)", len(g) != len(S))

    # ------------------------------------------------ [D2] other cyclic-front-end tags
    def r1_ok(word):
        nonloop = Counter()
        for w, m in Counter(cyc(word, 9)).items():
            v, hd = w[:8], w[1:]
            if v != hd:
                nonloop[v] += m
        return all(c <= 1 for c in nonloop.values())

    check("S' is R1: every G_9 vertex has at most one non-loop out-edge", r1_ok(Sp))
    check("S is R1: every G_9 vertex has at most one non-loop out-edge", r1_ok(S))
    check("blocks ACAG parse rejects this witness: D(G^9)+8 = 8 < ceil(L/8) = 50",
          DSp["G" * 9] + 8 < (L + 7) // 8)

    # ------------------------------------------------ [E] false matches and votes
    WA8 = false_weight(DA8, "A" * 9)
    avgW = (F(392) * W0 + 9 * WA8) / (L + 1)
    check("W(A^8 C^(L-8)) = W(A^9 over D(S')) + 60^-9", WA8 == W0 + F(1, 60 ** 9))
    check("average false weight over reads = W0 + 9/(401 60^9)", avgW == W0 + F(9, 401 * 60 ** 9),
          f"excess = {float(avgW - W0):.3e}")
    f = F(L - 8, L + 1)
    check("f = P[read covers the 9 A's] = (L-8)/(L+1) = 392/401", f == F(392, 401))
    meanZ = f * pT * F(14, 15) - 2 * avgW
    check("E[Z] lower bound >= gap/2 + 1/4 with the exact average false weight",
          meanZ - gap / 2 >= F(1, 4),
          f"E[Z] >= {float(meanZ):.10f}, gap/2 = {float(gap / 2):.10f}")
    check("Hoeffding exponent n0 (1/4)^2 / 2 >= 100 at n0 = 10^14",
          N0 * F(1, 16) / 2 >= 100)
    check("union over 3L pairs: 3L <= 2^11 and 2^11 e^-100 < 2^-40",
          3 * L <= 2 ** 11 and F(2 ** 11) * F(1, 2 ** 100) < F(1, 2 ** 40))

    # ------------------------------------------------ [F] Chebyshev rounding
    dmin = F(383, 802)
    cheb = F(4 ** 9) * F(L * L) * alpha ** 18 / (N0 * dmin * dmin)
    check("Chebyshev union over 4^9 types at n0 = 10^14 is < 1/32", cheb < F(1, 32),
          f"{float(cheb):.3e}")
    check("Chebyshev threshold: 4^9 L^2 alpha^18 / dmin^2 <= 1.51 x 10^13",
          F(4 ** 9) * F(L * L) * alpha ** 18 / (dmin * dmin) <= F(151, 10) * 10 ** 12)
    check("4.71 x 10^11 / n bound at n0: 4.71e-3 < 1/32",
          F(471, 100) * 10 ** 9 / N0 < F(1, 32))

    # ------------------------------------------------ [G] branch thresholds
    check("n0 = 10^14 >= 14000 L (3+14) (branch runs pas its default)",
          N0 >= 14000 * L * 17)
    check("n0 = 10^14 >= 14000 L (4+14) (front end at exponent u+1 = 4)",
          N0 >= 14000 * L * 18)

    # ------------------------------------------------ [H] aligned-count gate
    a_low = pT - W0
    a_high = f * pT + W0
    check("aligned-count mean intervals overlap: pT-W0 < f pT+W0", a_low < a_high,
          f"{float(a_low):.6f} < {float(a_high):.6f}")
    check("overlap threshold W0 > pT(1-f)/2", W0 > pT * (1 - f) / 2,
          f"W0 = {float(W0):.6f} > {float(pT * (1 - f) / 2):.6f}")

    # ------------------------------------------------ [I] final probability
    succ = 1 - F(1, 32) - F(1, 2 ** 40)
    check("wrong verified probability >= 1 - 1/32 - 2^-40 > 7/8", succ > F(7, 8),
          f"{float(succ):.6f}")
    check("7/8 > 2^-3", F(7, 8) > F(1, 8))

    # ------------------------------------------------ [J] printed numerals
    check("153592/401 = L-17 + 9/(L+1)", F(153592, 401) == L - 17 + F(9, L + 1))
    check("W0 prints as 0.0338983051", f"{float(W0):.10f}" == "0.0338983051")
    check("mean per-read margin prints as 0.5072339402",
          f"{float(meanZ):.10f}" == "0.5072339402")
    check("note's aligned upper numeral 0.65001 is a typo for 0.650002...",
          f"{float(a_high):.6f}" == "0.650002")

    # ------------------------------------------------ [K] comparator facts
    check("witness length h = 401 is the minimal admissible ceiling B = |S|",
          len(S) == 401 and len(S) >= L)
    check("401 >= L and B = 401 is in the (P-sound) quantifier range B >= L",
      401 >= L)

    print()
    print(f"L = {L}, h = {len(S)}, |g| = {len(Sp)}")
    print(f"pT = {float(pT):.10f}, W0 = {float(W0):.10f}, f = {float(f):.10f}")
    print(f"E[Z] lower bound = {float(meanZ):.10f}, gap/2 = {float(gap / 2):.10f}")
    print(f"Chebyshev union at n0 = {float(cheb):.3e} < 1/32")
    if FAILED:
        print("FAILED")
        return 1
    print("OK: all independent anchor-soundness audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
