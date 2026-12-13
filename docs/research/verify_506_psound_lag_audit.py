#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/psound-lag-506.md
(#506, milestone 2, leaf O7).

Written from scratch for the audit (no code shared with
verify_506_psound_lag.py).  Standard library only; integers and Fraction
only; no randomness; no floating point in any decision.

Blocks:
  [A] Lemma Blind and its m-normalisation, at several L >= 10.
  [B] Counterexample to Corollary Blind as literally stated ("order" = number
      of coordinates): order-2 marginals at a span-L coordinate set differ,
      while every marginal of span <= L-1 agrees.  Span is the correct notion.
  [C] Top-lag clean tables, noisy q_S/q_g/gap, and the variance (Theta(1)).
  [D] The C_1 = 2^43 / C_0 = 2^60 arithmetic and the audited L = 10 pair.
  [E] The order-3 obstruction pairs: equal lag-pair marginals, class
      membership, primitivity, singleton fibres, minimal order, reversal.
  [F] Independent census of class words by lag-pair profile.
  [G] Break search: no counterexample to Lemma Blind / minimal span L.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, combinations

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


# --------------------------------------------------------------- basics

def rotate(W, i):
    return W[i:] + W[:i]


def rotations(W):
    return {rotate(W, i) for i in range(len(W))}


def canonical(W):
    return min(rotations(W))


def primitive(W):
    n = len(W)
    for r in range(1, n):
        if n % r == 0 and all(W[i] == W[i % r] for i in range(n)):
            return False
    return True


def kmers(W, k):
    """Cyclic k-mer multiplicities, as a dict of tuples."""
    n = len(W)
    return Counter(tuple(W[(i + t) % n] for t in range(k)) for i in range(n))


def pair_counts(W, k):
    n = len(W)
    return Counter((W[i], W[(i + k) % n]) for i in range(n))


def pair_marginal(W, k):
    n = len(W)
    c = pair_counts(W, k)
    return {key: Fraction(v, n) for key, v in c.items()}


# 5% symmetric substitution channel, P(observed b | true a)
K = {}
for a in "ACGT":
    for b in "ACGT":
        K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)


def noisy_pair(W, k, cell):
    """Noisy probability of the observed pair `cell` at lag k in word W."""
    a0, b0 = cell
    P = pair_marginal(W, k)
    total = Fraction(0)
    for (c, d), v in P.items():
        total += v * K[(c, a0)] * K[(d, b0)]
    return total


def window_marginal(W, L, J, pattern):
    """Clean window-law marginal at coordinate set J (subset of 0..L-1)."""
    n = len(W)
    total = 0
    for p in range(n):
        if all(W[(p + J[t]) % n] == pattern[t] for t in range(len(J))):
            total += 1
    return Fraction(total, n)


def noisy_window_marginal(W, L, J, observed):
    """Noisy window-law marginal at J, summed over all true patterns."""
    r = len(J)
    total = Fraction(0)
    for true in product("AC", repeat=r):
        clean = window_marginal(W, L, J, true)
        if clean == 0:
            continue
        weight = Fraction(1)
        for t in range(r):
            weight *= K[(true[t], observed[t])]
        total += clean * weight
    return total


# --------------------------------------------------------------- fibres

def fibre_classes(W, L):
    """All rotation classes of the width-L fibre of W (Euler circuits of the
    (L-1)-mer multigraph with edge multiplicities D_L(W)).  Independent
    implementation: enumerate edge sequences and canonicalise by rotation."""
    n = len(W)
    if n < L:
        return None
    edge_mult = Counter()
    for w, c in kmers(W, L).items():
        edge_mult[(w[:-1], w[1:])] += c
    vertices = sorted({v for e in edge_mult for v in e})
    start = vertices[0]
    total_edges = sum(edge_mult.values())
    classes = set()

    def walk(v, used, letters):
        if used == total_edges:
            if v == start:
                classes.add(canonical("".join(letters)))
            return
        for (x, y) in list(edge_mult.keys()):
            if x == v and edge_mult[(x, y)] > 0:
                edge_mult[(x, y)] -= 1
                letters.append(y[-1])
                walk(y, used + 1, letters)
                letters.pop()
                edge_mult[(x, y)] += 1

    walk(start, 0, [])
    return classes


def in_class(W, L):
    cls = fibre_classes(W, L)
    return cls is not None and len(cls) == 1 and canonical(W) in cls


# --------------------------------------------------------------- family

def family(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def block_A():
    # Lemma Blind: D_k(g) = 2 D_k(S) for 1 <= k <= L-1, at several L >= 10.
    for L in (10, 11, 12, 13, 17, 20, 25, 30, 40):
        S, g = family(L)
        ok(len(S) == L + 6 and len(g) == 2 * L + 12, f"lengths L={L}")
        ok(len(g) == 2 * len(S), f"normalisation |g| = 2|S| at L={L}")
        for k in range(1, L):
            dS, dg = kmers(S, k), kmers(g, k)
            ok(all(dg.get(w, 0) == 2 * c for w, c in dS.items()),
               f"D_k(g)=2D_k(S) L={L} k={k}")
            ok(all(dS.get(w, 0) == 0 for w in dg if dg[w] != 2 * dS.get(w, 0)),
               f"no extra k-mers L={L} k={k}")
            # normalised k-mer marginals agree (this is the m-normalisation)
            ok(all(Fraction(dg[w], len(g)) == Fraction(dS[w], len(S))
                   for w in dS), f"normalised k-mers L={L} k={k}")
        # at k = L the counts differ
        ok(kmers(S, L)[("A",) * L] == 6, f"A^L(S)=6 L={L}")
        ok(kmers(g, L)[("A",) * L] == 13, f"A^L(g)=13 L={L}")
        ok(kmers(g, L) != {w: 2 * c for w, c in kmers(S, L).items()},
           f"D_L not proportional L={L}")
        # pair marginals: agree at every lag k <= L-2, differ at k = L-1 (CC)
        for k in range(0, L - 1):
            ok(pair_marginal(S, k) == pair_marginal(g, k),
               f"pair marginals agree L={L} k={k}")
        ok(pair_marginal(S, L - 1).get(("C", "C"), 0) == 0,
           f"CC(S)=0 at top lag L={L}")
        ok(pair_marginal(g, L - 1).get(("C", "C"), 0) == Fraction(1, 2 * L + 12),
           f"CC(g)=1/m at top lag L={L}")
        ok(noisy_pair(S, L - 1, ("C", "C")) != noisy_pair(g, L - 1, ("C", "C")),
           f"noisy CC differs at top lag L={L}")


def block_B():
    # Corollary Blind as literally stated uses "order r" (number of
    # coordinates) but its proof needs span r.  Every span <= L-1 marginal
    # agrees; the order-2 marginal at {0, L-1} (span L) differs.
    for L in range(4, 11):
        S, g = family(L)
        for j1 in range(L):
            for j2 in range(j1 + 1, L):
                J = (j1, j2)
                span = j2 - j1 + 1
                if span <= L - 1:
                    for obs in product("AC", repeat=2):
                        ok(noisy_window_marginal(S, L, J, obs) ==
                           noisy_window_marginal(g, L, J, obs),
                           f"span<={L-1} pair marginal agrees L={L} J={J} {obs}")
                else:
                    # span = L only for J = (0, L-1)
                    ok(J == (0, L - 1), f"span-L pair is (0,L-1) L={L}")
                    ok(noisy_window_marginal(S, L, J, ("C", "C")) !=
                       noisy_window_marginal(g, L, J, ("C", "C")),
                       f"order-2 marginal at (0,L-1) differs in CC L={L}")
        # order 3: some span-L triple differs (report; checked for L >= 5)
        if L >= 5:
            J = (0, 1, L - 1)
            differs = any(noisy_window_marginal(S, L, J, obs) !=
                          noisy_window_marginal(g, L, J, obs)
                          for obs in product("AC", repeat=3))
            ok(differs, f"order-3 marginal at {J} differs L={L}")
        # every span <= L-1 triple agrees
        for J in combinations(range(L), 3):
            if J[-1] - J[0] + 1 <= L - 1:
                for obs in product("AC", repeat=3):
                    ok(noisy_window_marginal(S, L, J, obs) ==
                       noisy_window_marginal(g, L, J, obs),
                       f"span<={L-1} triple agrees L={L} J={J}")


def block_C():
    for L in list(range(10, 41)) + [100, 200, 1000, 10 ** 6]:
        S, g = family(L)
        PS = pair_marginal(S, L - 1)
        Pg = pair_marginal(g, L - 1)
        ok(PS.get(("A", "A"), 0) == Fraction(L + 4, L + 6), f"P_S(AA) L={L}")
        ok(PS.get(("A", "C"), 0) == Fraction(1, L + 6), f"P_S(AC) L={L}")
        ok(PS.get(("C", "A"), 0) == Fraction(1, L + 6), f"P_S(CA) L={L}")
        ok(PS.get(("C", "C"), 0) == 0, f"P_S(CC)=0 L={L}")
        ok(Pg.get(("A", "A"), 0) == Fraction(2 * L + 9, 2 * L + 12), f"P_g(AA) L={L}")
        ok(Pg.get(("C", "C"), 0) == Fraction(1, 2 * L + 12), f"P_g(CC) L={L}")
        ok(Pg.get(("C", "A"), 0) == Fraction(1, 2 * L + 12), f"P_g(CA) L={L}")
        ok(Pg.get(("A", "C"), 0) == Fraction(1, 2 * L + 12), f"P_g(AC) L={L}")
        qS = noisy_pair(S, L - 1, ("C", "C"))
        qg = noisy_pair(g, L - 1, ("C", "C"))
        ok(qS == Fraction(L + 118, 3600 * (L + 6)), f"q_S(CC) L={L}")
        ok(qg == Fraction(L + 1686, 3600 * (L + 6)), f"q_g(CC) L={L}")
        ok(qg - qS == Fraction(98, 225 * (L + 6)), f"gap L={L}")
        # the top-lag per-read variable is a single indicator: variance q(1-q)
        var = qS * (1 - qS)
        ok(var >= Fraction(1, 4000), f"variance >= 1/4000 (Theta(1)) L={L}")
    # not O(1/L): variance * L diverges
    L = 10 ** 6
    S, _ = family(L)
    q = noisy_pair(S, L - 1, ("C", "C"))
    ok(q * (1 - q) * L > 250, "variance*L is not bounded (so not O(1/L))")
    # audited pair
    S = "A" * 15 + "C"
    g = "A" * 22 + "C" + "A" * 8 + "C"
    ok(noisy_pair(S, 9, ("C", "C")) == Fraction(1, 450), "audited q_S")
    ok(noisy_pair(g, 9, ("C", "C")) == Fraction(53, 1800), "audited q_g")
    ok(noisy_pair(g, 9, ("C", "C")) - noisy_pair(S, 9, ("C", "C")) == Fraction(49, 1800),
       "audited gap")


def block_D():
    # exact rational re-derivation of the two threshold terms against C_1 N*
    for u in (3, 4, 10):
        z_ub = Fraction(7, 10) * (u + 6)
        for L in range(10, 301):
            gap = Fraction(98, 225 * (L + 6))
            q = Fraction(L + 118, 3600 * (L + 6))
            ok(441 * q * z_ub / gap ** 2 <= 28 * u * L * L,
               f"lag term <= 28uL^2 L={L} u={u}")
            ok(27 * z_ub / gap <= 209 * u * L,
               f"z term <= 209uL L={L} u={u}")
            nstar_lb = Fraction(16 * L ** 3 * u, 52500)
            ok(28 * u * L * L <= 2 ** 43 * nstar_lb, f"lag <= C1 N* L={L} u={u}")
            ok(209 * u * L <= 2 ** 43 * nstar_lb, f"z <= C1 N* L={L} u={u}")
            ok(2 ** 31 * L ** 3 * u <= 2 ** 43 * nstar_lb, f"header <= C1 N* L={L} u={u}")
            ok(2 ** 23 * L ** 3 * u <= 2 ** 60 * nstar_lb, f"completeness U>=L L={L} u={u}")
    # audited pair constants
    z10 = Fraction(7)
    qS = Fraction(1, 450)
    gap = Fraction(49, 1800)
    ok(441 * qS * z10 / gap ** 2 <= 10 ** 4, "audited lag term")
    ok(27 * z10 / gap <= 10 ** 4, "audited z term")
    n_hdr = -(-(3 * 2 ** 23 * 32 ** 4) // 10)
    ok(n_hdr == 2638827906663, "audited n_hdr")
    ok(n_hdr >= 10 ** 4, "audited n_hdr >= 10^4")


def minimal_order(S, g, L):
    h, m = len(S), len(g)
    for r in range(1, L + 1):
        for subset in combinations(range(L), r):
            dS = Counter(tuple(S[(i + j) % h] for j in subset) for i in range(h))
            dg = Counter(tuple(g[(i + j) % m] for j in subset) for i in range(m))
            if any(Fraction(dg.get(key, 0), m) != Fraction(dS.get(key, 0), h)
                   for key in set(dS) | set(dg)):
                return r
    return None


def block_E():
    S = "AACACC"
    # reversal transpose identity
    for h in range(2, 10):
        for tup in product("AC", repeat=h):
            W = "".join(tup)
            R = W[::-1]
            for k in range(0, min(h, 6)):
                NW, NR = pair_counts(W, k), pair_counts(R, k)
                ok(all(NR.get((a, b), 0) == NW.get((b, a), 0)
                       for a in "ACGT" for b in "ACGT"),
                   f"reversal transpose h={h} k={k}")
    ok("AACCAC" in rotations(S[::-1]), "AACCAC is a rotation of reverse(AACACC)")
    ok(primitive(S) and primitive("AACCAC"), "S and AACCAC primitive")
    # (i) cross-length pairs
    for L, gword in [(4, "AACAACCACACC"), (5, "AACACCAACCAC")]:
        ok(primitive(gword), f"g primitive L={L}")
        for k in range(L):
            ok(pair_marginal(S, k) == pair_marginal(gword, k),
               f"pair marginals equal L={L} k={k}")
            # hence the predicted noisy pair marginals agree in all 16 cells
            for a in "ACGT":
                for b in "ACGT":
                    ok(noisy_pair(S, k, (a, b)) == noisy_pair(gword, k, (a, b)),
                       f"noisy pair marginals equal L={L} k={k} {(a, b)}")
        ok(minimal_order(S, gword, L) == 3, f"minimal order 3 L={L}")
        ok(in_class(S, L), f"S in C_506({L})")
        ok(len(fibre_classes(gword, L)) == (4 if L == 4 else 2),
           f"cross-length g fibre size L={L}")
        dS = Counter(tuple(S[(i + j) % 6] for j in (0, 1, 3)) for i in range(6))
        dg = Counter(tuple(gword[(i + j) % 12] for j in (0, 1, 3)) for i in range(12))
        order = [("A", "A", "A"), ("A", "A", "C"), ("A", "C", "A"),
                 ("A", "C", "C"), ("C", "A", "A"), ("C", "A", "C")]
        ok([dS.get(k, 0) for k in order] == [1, 0, 1, 1, 0, 2], f"triples S L={L}")
        ok([dg.get(k, 0) for k in order] == [1, 1, 3, 1, 1, 3], f"triples g L={L}")
        ok(kmers(S, L) != kmers(gword, L), f"D_L differs L={L}")
    # (ii) same-length both-in-class
    for L in (4, 5):
        gword = "AACCAC"
        ok(in_class(S, L) and in_class(gword, L), f"both in C_506({L})")
        ok(len(S) == len(gword) == 6, "same length 6")
        ok(canonical(S) != canonical(gword), f"g is not a rotation of S at L={L}")
        for k in range(L):
            ok(pair_marginal(S, k) == pair_marginal(gword, k),
               f"same-length pair marginals L={L} k={k}")
        ok(minimal_order(S, gword, L) == 3, f"same-length minimal order 3 L={L}")
        dS = Counter(tuple(S[(i + j) % 6] for j in (0, 1, 3)) for i in range(6))
        dg = Counter(tuple(gword[(i + j) % 6] for j in (0, 1, 3)) for i in range(6))
        order = [("A", "A", "A"), ("A", "A", "C"), ("A", "C", "A"),
                 ("A", "C", "C"), ("C", "A", "A"), ("C", "A", "C")]
        ok([dS.get(k, 0) for k in order] == [1, 0, 1, 1, 0, 2], f"same triples S L={L}")
        ok([dg.get(k, 0) for k in order] == [0, 1, 2, 0, 1, 1], f"same triples g L={L}")
        ok(kmers(S, L) != kmers(gword, L), f"same-length D_L differs L={L}")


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
        same = [ws for ws in groups.values()
                if len(ws) > 1 and len({len(w) for w in ws}) == 1]
        multi_rot = sum(1 for ws in same if len({canonical(w) for w in ws}) > 1)
        table.append((L, len(inclass), multi_len, len(same), multi_rot))
    ok(table[0] == (3, 680, 0, 85, 1), f"census L=3 {table[0]}")
    ok(table[1] == (4, 1416, 0, 135, 28), f"census L=4 {table[1]}")
    ok(table[2] == (5, 1788, 0, 153, 45), f"census L=5 {table[2]}")
    ok(table[3] == (6, 7648, 0, 451, 226), f"census L=6 {table[3]}")


def block_G():
    # Break search: no L in 10..60 where some k <= L-1 breaks Blind, and the
    # normalised k-mer marginals agree at every width <= L-1.
    for L in range(10, 61):
        S, g = family(L)
        for k in range(1, L):
            dS, dg = kmers(S, k), kmers(g, k)
            ok(all(dg.get(w, 0) == 2 * c for w, c in dS.items()),
               f"break search D_k L={L} k={k}")
            ok(all(Fraction(dg.get(w, 0), len(g)) == Fraction(dS[w], len(S))
                   for w in dS), f"break search normalised L={L} k={k}")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK: all {CHECKS} psound-lag audit checks passed")


if __name__ == "__main__":
    main()
