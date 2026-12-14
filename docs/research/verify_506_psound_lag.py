#!/usr/bin/env python3
"""Exact finite verifier for docs/research/psound-lag-506.md (#506, leaf O7).

Standard library only; integers and Fraction only; no randomness; no floating
point in any decision.  It checks the finite instances and the constant
arithmetic of the note; it checks no analytical proof.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


# ---------------------------------------------------------------- basics

def rotations(W):
    return {W[i:] + W[:i] for i in range(len(W))}


def primitive(W):
    n = len(W)
    for r in range(1, n):
        if n % r == 0 and all(W[i] == W[i % r] for i in range(n)):
            return False
    return True


def kmer_counts(W, k):
    n = len(W)
    d = defaultdict(int)
    for i in range(n):
        d[tuple(W[(i + j) % n] for j in range(k))] += 1
    return d


def pair_counts(W, k):
    n = len(W)
    d = defaultdict(int)
    for i in range(n):
        d[(W[i], W[(i + k) % n])] += 1
    return d


def pair_marginal(W, k):
    n = len(W)
    c = pair_counts(W, k)
    return {key: Fraction(v, n) for key, v in c.items()}


def marginal_counts(W, subset):
    n = len(W)
    d = defaultdict(int)
    for i in range(n):
        d[tuple(W[(i + j) % n] for j in subset)] += 1
    return d


def fibre_classes(W, L):
    """All rotation classes of the width-L fibre of W (Euler circuits of the
    (L-1)-mer multigraph with edge multiplicities D_L(W))."""
    n = len(W)
    if n < L:
        return None
    d = kmer_counts(W, L)
    adj = Counter()
    for w, c in d.items():
        for _ in range(c):
            adj[(w[:-1], w[-1])] += 1
    start = min(v for (v, c) in adj)
    target = sum(adj.values())
    classes = set()

    def dfs(v, word, used):
        if used == target:
            if v == start:
                classes.add(min(rotations(word)))
            return
        for (u, c) in list(adj.keys()):
            if u == v and adj[(u, c)] > 0:
                adj[(u, c)] -= 1
                dfs((v + (c,))[1:], word + c, used + 1)
                adj[(u, c)] += 1

    dfs(start, "", 0)
    return classes


def in_class(W, L):
    cls = fibre_classes(W, L)
    return cls is not None and len(cls) == 1 and next(iter(cls)) in rotations(W)


K = {(a, b): Fraction(19, 20) if a == b else Fraction(1, 60)
     for a in "AC" for b in "AC"}


def noisy_pair(W, k, cell):
    P = pair_marginal(W, k)
    a0, b0 = cell
    return sum(K[(a0, a)] * K[(b0, b)] * P.get((a, b), 0)
               for a in "AC" for b in "AC")


# ---------------------------------------------------------------- ln 2

def ln2_bounds(terms=8):
    """Exact lower/upper bounds for ln 2 = 2 atanh(1/3) by the atanh series."""
    partial = Fraction(0)
    for i in range(terms):
        partial += Fraction(2, 2 * i + 1) * Fraction(1, 3) ** (2 * i + 1)
    # remainder of the alternating-free positive series:
    # 2 sum_{i>=N} (1/3)^{2i+1}/(2i+1) <= 2 (1/3)^{2N+1} (9/8)/(2N+1)
    tail = Fraction(2 * 9, 8 * (2 * terms + 1)) * Fraction(1, 3) ** (2 * terms + 1)
    return partial, partial + tail


# ---------------------------------------------------------------- blocks

def block_A():
    lo, hi = ln2_bounds()
    ok(hi < Fraction(7, 10), "ln 2 < 7/10 (exact atanh bound)")
    ok(lo < hi, "ln 2 bounds ordered")
    # z <= (7/10)(u+6) <= (21/10) u for u >= 3
    for u in range(3, 601):
        ok(Fraction(7, 10) * (u + 6) <= Fraction(21, 10) * u,
           f"(7/10)(u+6) <= (21/10)u at u={u}")
    # (L+118)(L+6) <= 20.5 L^2 for L >= 10 by induction
    f = lambda L: Fraction(41, 2) * L * L - 124 * L - 708
    ok(f(10) >= 0, "(L+118)(L+6) <= 20.5L^2 at L=10")
    ok(39 * 10 - Fraction(209, 2) >= 0, "f(L+1)-f(L) = 39L - 209/2 >= 0 at L=10")
    for L in range(10, 201):
        ok(f(L) >= 0, f"quadratic at L={L}")
    ok(6 <= Fraction(3, 5) * 10, "L+6 <= 1.6 L at L=10")
    ok(2 * 10 + 12 <= 4 * 10, "2L+12 <= 4L at L=10")
    ok(48 <= 49, "sqrt(48) <= 7")
    ok(96 <= Fraction(2401, 25), "sqrt(96) <= 49/5")
    ok(2 <= Fraction(9, 4), "sqrt(2) <= 3/2")
    ok(Fraction(3, 2) + 7 <= Fraction(21, 2), "sqrt(2)+sqrt(48) < 21/2")
    ok(Fraction(2, 3) + Fraction(49, 5) + 3 <= Fraction(27, 2), "2/3+sqrt(96)+3 < 27/2")
    ok(2 ** 43 * 16 >= 2 ** 31 * 52500, "2^43*16/52500 >= 2^31")
    ok(2 ** 23 * 52500 <= 2 ** 60 * 16, "2^23 <= 2^60*16/52500")
    ok(441 * 3600 * 20 <= 13 * 1568 ** 2, "441*3600/1568^2 <= 13/20")
    ok(27 * 3600 <= 62 * 1568, "27*3600/1568 <= 62")


def family(L):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    return S, g


def block_B():
    for L in range(2, 25):
        S, g = family(L)
        ok(len(S) == L + 6 and len(g) == 2 * L + 12, f"family lengths at L={L}")
        for k in range(1, L):
            dS = kmer_counts(S, k)
            dg = kmer_counts(g, k)
            ok(all(dg.get(w, 0) == 2 * c for w, c in dS.items()),
               f"D_k(g)=2D_k(S), L={L}, k={k}")
            ok(all(dS.get(w, 0) == 0 for w in dg if dg[w] != 2 * dS.get(w, 0)),
               f"no extra k-mers, L={L}, k={k}")
        dS = kmer_counts(S, L)
        dg = kmer_counts(g, L)
        ok(dS[("A",) * L] == 6, f"A^L count of S at L={L}")
        ok(dg[("A",) * L] == 13, f"A^L count of g at L={L}")
        ok(dg != {w: 2 * c for w, c in dS.items()}, f"D_L not proportional at L={L}")


def block_C():
    for L in list(range(10, 61)) + [100, 200, 1000]:
        S, g = family(L)
        PS = pair_marginal(S, L - 1)
        Pg = pair_marginal(g, L - 1)
        ok(PS.get(("A", "A"), 0) == Fraction(L + 4, L + 6), f"P_S(AA) L={L}")
        ok(PS.get(("C", "A"), 0) == Fraction(1, L + 6), f"P_S(CA) L={L}")
        ok(PS.get(("A", "C"), 0) == Fraction(1, L + 6), f"P_S(AC) L={L}")
        ok(PS.get(("C", "C"), 0) == 0, f"P_S(CC)=0 L={L}")
        ok(Pg.get(("A", "A"), 0) == Fraction(2 * L + 9, 2 * L + 12), f"P_g(AA) L={L}")
        ok(Pg.get(("C", "C"), 0) == Fraction(1, 2 * L + 12), f"P_g(CC) L={L}")
        ok(Pg.get(("C", "A"), 0) == Fraction(1, 2 * L + 12), f"P_g(CA) L={L}")
        ok(Pg.get(("A", "C"), 0) == Fraction(1, 2 * L + 12), f"P_g(AC) L={L}")
        qS = noisy_pair(S, L - 1, ("C", "C"))
        qg = noisy_pair(g, L - 1, ("C", "C"))
        ok(qS == Fraction(L + 118, 3600 * (L + 6)), f"q_S(CC) L={L}")
        ok(qg == Fraction(L + 1686, 3600 * (L + 6)), f"q_g(CC) L={L}")
        ok(qg - qS == Fraction(1568, 3600 * (L + 6)), f"gap L={L}")
        ok(qg - qS == Fraction(98, 225 * (L + 6)), f"gap reduced L={L}")
    S = "A" * 15 + "C"
    g = "A" * 22 + "C" + "A" * 8 + "C"
    ok(noisy_pair(S, 9, ("C", "C")) == Fraction(1, 450), "audited q_S(CC)")
    ok(noisy_pair(g, 9, ("C", "C")) == Fraction(53, 1800), "audited q_g(CC)")
    ok(noisy_pair(g, 9, ("C", "C")) - noisy_pair(S, 9, ("C", "C")) == Fraction(49, 1800),
       "audited gap")


def block_D():
    u = 3
    z_ub = Fraction(7, 10) * (u + 6)          # >= ln 512
    for L in range(10, 201):
        gap = Fraction(98, 225 * (L + 6))
        qS = Fraction(L + 118, 3600 * (L + 6))
        ok(441 * qS * z_ub / gap ** 2 <= 28 * u * L * L,
           f"441 q z/gap^2 <= 28 u L^2 at L={L}")
        ok(27 * z_ub / gap <= 209 * u * L, f"27 z/gap <= 209 u L at L={L}")
        nstar_lb = Fraction(16 * L ** 3 * u, 52500)
        ok(28 * u * L * L <= 2 ** 43 * nstar_lb, f"lag term vs C_1 N* at L={L}")
        ok(209 * u * L <= 2 ** 43 * nstar_lb, f"z term vs C_1 N* at L={L}")
        ok(2 ** 31 * L ** 3 * u <= 2 ** 43 * nstar_lb, f"header vs C_1 N* at L={L}")
    z10 = Fraction(7)                          # ln 512 <= 7
    qS = Fraction(1, 450)
    gap = Fraction(49, 1800)
    ok(441 * qS * z10 / gap ** 2 <= 10 ** 4, "audited 441 q z/gap^2 <= 10^4")
    ok(27 * z10 / gap <= 10 ** 4, "audited 27 z/gap <= 10^4")
    n_hdr = -(-(3 * 2 ** 23 * 32 ** 4) // 10)
    ok(n_hdr == 2638827906663, "audited n_hdr")
    ok(n_hdr >= 10 ** 4, "n_hdr >= 10^4")


def minimal_order(S, g, L):
    h, m = len(S), len(g)
    for r in range(1, L + 1):
        for subset in combinations(range(L), r):
            dS = marginal_counts(S, subset)
            dg = marginal_counts(g, subset)
            for key in set(dS) | set(dg):
                if dg.get(key, 0) * h != dS.get(key, 0) * m:
                    return r
    return None


def block_E():
    # Lemma Rev: transpose identity on a grid
    for h in range(2, 10):
        for tup in product("AC", repeat=h):
            W = "".join(tup)
            R = W[::-1]
            for k in range(0, min(h, 6)):
                NW = pair_counts(W, k)
                NR = pair_counts(R, k)
                for a in "AC":
                    for b in "AC":
                        ok(NR.get((a, b), 0) == NW.get((b, a), 0),
                           f"reversal transpose h={h} k={k}")
    S = "AACACC"
    ok("AACCAC" in rotations(S[::-1]), "AACCAC is a rotation of reverse(AACACC)")
    ok(primitive(S) and primitive("AACCAC"), "S and reversal rotation primitive")
    # different-length pairs
    for L, gword in [(4, "AACAACCACACC"), (5, "AACACCAACCAC")]:
        ok(primitive(gword), f"g primitive L={L}")
        for k in range(L):
            ok(pair_marginal(S, k) == pair_marginal(gword, k),
               f"pair marginals equal k={k}, L={L}")
        ok(minimal_order(S, gword, L) == 3, f"minimal order 3, L={L}")
        ok(in_class(S, L), f"S in C_506({L})")
        ok(len(fibre_classes(gword, L)) == (4 if L == 4 else 2),
           f"cross-length g fibre size at L={L}")
        # differing triple at (0,1,3)
        dS = marginal_counts(S, (0, 1, 3))
        dg = marginal_counts(gword, (0, 1, 3))
        order = [("A", "A", "A"), ("A", "A", "C"), ("A", "C", "A"),
                 ("A", "C", "C"), ("C", "A", "A"), ("C", "A", "C")]
        valsS = [dS.get(key, 0) for key in order]
        valsG = [dg.get(key, 0) for key in order]
        ok(valsS == [1, 0, 1, 1, 0, 2], f"triple counts S, L={L}")
        ok(valsG == [1, 1, 3, 1, 1, 3], f"triple counts g, L={L}")
        ok(all(Fraction(a, 6) - Fraction(b, 12) == Fraction(d, 12)
               for a, b, d in zip(valsS, valsG, [1, -1, -1, 1, -1, 1])),
           f"triple differences +-1/12, L={L}")
        ok(kmer_counts(S, L) != kmer_counts(gword, L), f"D_L differs, L={L}")
    # same-length both-in-class pairs
    for L in (4, 5):
        gword = "AACCAC"
        ok(in_class(S, L) and in_class(gword, L), f"both in C_506({L})")
        ok(len(S) == len(gword) == 6, "same length 6")
        for k in range(L):
            ok(pair_marginal(S, k) == pair_marginal(gword, k),
               f"same-length pair marginals equal k={k}, L={L}")
        ok(minimal_order(S, gword, L) == 3, f"same-length minimal order 3, L={L}")
        dS = marginal_counts(S, (0, 1, 3))
        dg = marginal_counts(gword, (0, 1, 3))
        order = [("A", "A", "A"), ("A", "A", "C"), ("A", "C", "A"),
                 ("A", "C", "C"), ("C", "A", "A"), ("C", "A", "C")]
        ok([dS.get(key, 0) for key in order] == [1, 0, 1, 1, 0, 2],
           f"same-length triple S, L={L}")
        ok([dg.get(key, 0) for key in order] == [0, 1, 2, 0, 1, 1],
           f"same-length triple g, L={L}")
        ok(kmer_counts(S, L) != kmer_counts(gword, L), f"same-length D_L differs, L={L}")


def block_F():
    table = []
    for L, H in [(3, 10), (4, 10), (5, 10), (6, 12)]:
        inclass = []
        for n in range(L, H + 1):
            for tup in product("AC", repeat=n):
                W = "".join(tup)
                if primitive(W) and in_class(W, L):
                    inclass.append(W)
        groups = defaultdict(list)
        for W in inclass:
            prof = []
            for k in range(L):
                P = pair_marginal(W, k)
                for a in "AC":
                    for b in "AC":
                        prof.append(P.get((a, b), 0))
            groups[tuple(prof)].append(W)
        multi_len = sum(1 for ws in groups.values() if len({len(w) for w in ws}) > 1)
        same = [ws for ws in groups.values() if len(ws) > 1 and len({len(w) for w in ws}) == 1]
        multi_rot = 0
        for ws in same:
            reps = {min(rotations(w)) for w in ws}
            if len(reps) > 1:
                multi_rot += 1
        table.append((L, len(inclass), multi_len, len(same), multi_rot))
    ok(table[0] == (3, 680, 0, 85, 1), f"census L=3 {table[0]}")
    ok(table[1] == (4, 1416, 0, 135, 28), f"census L=4 {table[1]}")
    ok(table[2] == (5, 1788, 0, 153, 45), f"census L=5 {table[2]}")
    ok(table[3] == (6, 7648, 0, 451, 226), f"census L=6 {table[3]}")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    print(f"OK: all {CHECKS} psound-lag checks passed")


if __name__ == "__main__":
    main()
