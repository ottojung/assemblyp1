#!/usr/bin/env python3
"""Exact finite checks for full-read-bl-anchor-soundness-506.md.

Standard library only; exact integers and Fractions; no floating point in any
decision (decimals are printed for readability only); no randomness.

Witness: L = 400, S = A^9 C^(L-8) (h = L+1) against S' = A^9 C^(L-9) (h = L).
The anchor branch's cyclic 9-mer front end recovers, with high probability, the
exact spectrum of S', after which the tag-11 branch certifies S' on S.
"""

from collections import Counter
from fractions import Fraction as F
import sys

FAILED = False


def check(name, cond):
    global FAILED
    if cond:
        print(f"[ok] {name}")
    else:
        print(f"[FAIL] {name}")
        FAILED = True


def windows_cyclic(s, k):
    L = len(s)
    return ["".join(s[(i + j) % L] for j in range(k)) for i in range(L)]


def is_primitive(s):
    h = len(s)
    for d in range(1, h):
        if h % d == 0 and s == s[:d] * (h // d):
            return False
    return True


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def min_rotation_distance(w, g):
    """Minimum Hamming distance from w to a rotation of g."""
    gg = g + g
    if w in gg:  # O(L) fast path for the exact-rotation case
        return 0
    best = len(g)
    for r in range(len(g)):
        d = 0
        for x, y in zip(w, gg[r:r + len(g)]):
            if x != y:
                d += 1
                if d >= best:
                    break
        best = min(best, d)
    return best


def false_weight(D, a):
    """W(a) = sum over windows w != a of 60^{-d(w,a)}, summed over D's counts."""
    total = F(0)
    for w, v in D.items():
        if w == a:
            continue
        total += F(v, 60 ** hamming(w, a))
    return total


def euler_circuits_cyclic(s, L):
    """Number of distinct cyclic words (rotation classes) with the L-spectrum of s.

    Small instances only: enumerate Euler circuits of the order-(L-1) de Bruijn
    multigraph. Returns (count, is_singleton).
    """
    h = len(s)
    spec = Counter(windows_cyclic(s, L))
    out_edges = {}
    for w in sorted(spec):
        out_edges.setdefault(w[:-1], Counter())[w[1:]] += spec[w]
    words = set()
    # fix the first edge to kill rotations
    first = sorted(spec)[0]
    start = first[:0]  # start at the tail vertex of the first edge

    def dfs(word, used, remaining):
        if remaining == 0:
            words.add(min_rotation(word))
            return
        v = word[-(L - 1):] if len(word) >= L - 1 else word
        for nxt, cnt in list(out_edges.get(v, {}).items()):
            if cnt > used.get((v, nxt), 0):
                used[(v, nxt)] = used.get((v, nxt), 0) + 1
                dfs(word + nxt, used, remaining - 1)
                used[(v, nxt)] -= 1

    # seed with the first edge (its full label) so the walk is nonempty
    dfs(first, {(first[:-1], first[1:]): 1}, h - 1)
    return len(words)


def min_rotation(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def main():
    # ---------------------------------------------------------------- [A]
    pT = F(19, 20) ** 9
    gap = F(1097, 2000) - F(1, 15)
    alpha = F(59, 56)
    check("channel: K(a,a)=19/20, K(a,b)=1/60, M=56*K^{-1} (59 diag, -1 off)",
          F(19, 20) + 3 * F(1, 60) == 1
          and (F(19, 20) * 59 + 3 * F(1, 60) * (-1)) == 56
          and (F(19, 20) * (-1) + F(1, 60) * 59 + 2 * F(1, 60) * (-1)) == 0)
    check("pT = (19/20)^9 >= 63/100", pT >= F(63, 100))
    check("gap = 1097/2000 - 1/15 = 2891/6000", gap == F(2891, 6000))
    check("alpha^18 < 3", alpha ** 18 < 3)

    # ---------------------------------------------------------------- [B]
    L = 400
    S = "A" * 9 + "C" * (L - 8)      # h = L + 1
    Sp = "A" * 9 + "C" * (L - 9)     # h = L
    g = S[:len(Sp)]                 # the length-L word the branch certifies
    check(f"lengths: |S| = {len(S)} = L+1, |S'| = {len(Sp)} = L",
          len(S) == L + 1 and len(Sp) == L)
    check("S and S' primitive", is_primitive(S) and is_primitive(Sp))
    check("S: all (L-1)-mers distinct (=> in=out=1 => singleton L-fibre)",
          len(set(windows_cyclic(S, L - 1))) == len(S))
    check("S': all (L-1)-mers distinct (=> singleton L-fibre)",
          len(set(windows_cyclic(Sp, L - 1))) == len(Sp))
    for l in (10, 11, 12):
        sl = "A" * 9 + "C" * (l - 8)
        spl = "A" * 9 + "C" * (l - 9)
        check(f"small L={l}: S has a singleton L-spectrum fibre (Euler enumeration)",
              euler_circuits_cyclic(sl, l) == 1)
        check(f"small L={l}: S' has a singleton L-spectrum fibre (Euler enumeration)",
              euler_circuits_cyclic(spl, l) == 1)

    # ---------------------------------------------------------------- [C]
    DSp = Counter(windows_cyclic(Sp, 9))
    check("spectrum of S' has total L", sum(DSp.values()) == L)
    # exact expectation of the cyclic front end on S: average over the h deletions
    tot = Counter()
    read_types = {}
    for p in range(len(S)):
        w = S[:p] + S[p + 1:]
        cw = Counter(windows_cyclic(w, 9))
        read_types.setdefault(tuple(sorted(cw.items())), []).append(p)
        for k, v in cw.items():
            tot[k] += F(v, len(S))
    check("cyclic front end is a mixture of exactly two clean read types",
          len(read_types) == 2
          and all(len(ps) == (9 if S[ps[0]] == "A" else L - 8)
                  for ps in read_types.values()))
    expected = Counter({k: F(v) for k, v in DSp.items()})
    expected["A" * 9] = F(L - 8, L + 1)
    expected["C" * 9] = F(L - 17) + F(9, L + 1)
    check("E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^(L-8)))/(L+1) exactly",
          all(tot[k] == expected[k] for k in set(tot) | set(expected))
          and all(v == 0 for k, v in tot.items() if k not in expected))
    check("E[Dhat] sums to L", sum(tot.values()) == L)
    rounded = Counter({k: int(v + F(1, 2)) for k, v in tot.items() if int(v + F(1, 2)) > 0})
    check("nearest-integer rounding of E[Dhat] is exactly the spectrum of S'",
          rounded == DSp)
    check("all rounding margins stay >= 383/802",
          all(abs((v - int(v)) - F(1, 2)) >= F(383, 802)
              for v in tot.values()))
    # read-type geometry: each clean read is at rotation distance 0 or 1 from g
    dists = Counter()
    for p in range(len(S)):
        w = S[:p] + S[p + 1:]
        dists[min_rotation_distance(w, g)] += 1
    check("every clean read is at rotation distance <= 1 from g "
          "(distance 0: C-deletions, 1: A-deletions)",
          set(dists) == {0, 1} and dists[0] == L - 8 and dists[1] == 9)
    check("g is not a rotation of S (lengths differ)", len(g) != len(S))

    # ---------------------------------------------------------------- [D]
    W0 = false_weight(DSp, "A" * 9)
    check("W(A^9) over D(S') <= 1/20", W0 <= F(1, 20))
    uniq = [w for w, v in DSp.items() if v == 1]
    admitted = sorted(w for w in uniq if false_weight(DSp, w) <= F(1, 20))
    check("A^9 is the lexicographically least admitted unique 9-mer",
          admitted[0] == "A" * 9)
    check("S' lies in A_dag", W0 <= F(1, 20))

    # ---------------------------------------------------------------- [E]
    f = F(L - 8, L + 1)
    mean_Z = f * pT * F(14, 15) - 2 * W0   # false matches enter both sides
    t = mean_Z - gap / 2
    n0 = 10 ** 14
    check("f = (L-8)/(L+1)", f == F(392, 401))
    check("mean per-read margin > gap/2 + 1/4", t >= F(1, 4))
    check("Hoeffding exponent n0*t^2/2 >= 100 at n0 = 10^14", n0 * t * t / 2 >= 100)
    check("Hoeffding union at n0: 3L*e^-100 < 2^11*2^-100 = 2^-89 < 2^-40",
          3 * L <= 2 ** 11)

    # ---------------------------------------------------------------- [F]
    dmin = F(383, 802)
    cheb = F(4 ** 9) * F(L * L) * alpha ** 18 / (n0 * dmin * dmin)
    check("Chebyshev union over 4^9 types at n0 is < 1/32", cheb < F(1, 32))

    # ---------------------------------------------------------------- [G]
    check("n0 = 10^14 >= 14000*L*(3+14) (branch runs past its default)",
          n0 >= 14000 * L * 17)

    # ---------------------------------------------------------------- [H]
    check("aligned-count gate intervals overlap: pT-W0 < f*pT+W0",
          pT - W0 < f * pT + W0)
    check("aligned-count overlap threshold: W0 > pT(1-f)/2", W0 > pT * (1 - f) / 2)

    # ---------------------------------------------------------------- [I]
    check("wrong verified probability at n0: 1 - 1/32 - 2^-40 > 1/8 = 2^-3",
          F(1) - F(1, 32) - F(1, 2 ** 40) > F(1, 8))

    print()
    print(f"L = {L}, h = {len(S)}, g = |S'| = {len(Sp)}")
    print(f"W(A^9) = {float(W0):.10f} <= 1/20 = 0.05")
    print(f"mean per-read margin lower bound = {float(mean_Z):.10f}, gap/2 = {float(gap/2):.10f}")
    print(f"rounding union bound at n0 = {float(cheb):.3e} < 1/32")
    if FAILED:
        print("FAILED")
        return 1
    print("OK: all full-read B=L anchor soundness checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
