#!/usr/bin/env python3
"""Finite exact checks for the audit of the middle-band certified-branch note (#506).

Standard library only. Exact integer/Fraction arithmetic except block 8,
which is explicitly labelled floating-point evidence for two finite
instances. This script is an independent re-implementation; it does not
import the audited verifier.

Blocks:
1. obstruction family for g=0011 (L=3) via the dichotomy path construction
   of the audit (chord to the support, else off-support shortest path);
2. L=9 band instance (exact K, WinSep threshold, simple spectrum), plus a
   mixed-segment candidate (segment length >= 2);
3. Hamiltonian cases (support = all vertices): L=2 word 0123 and the
   length-16 de Bruijn word at L=3, both repaired by a one-edge chord;
4. exact read-law TV distances and the channel-contraction bound;
5. R0 explicit simple truth A^(L-1)C;
6. coupling arithmetic for Theorem 3.3;
7. promise-exclusion arithmetic (repaired Lemma 5.2) and the
   Cc_B >= 1 counterexample for the audited Hoeffding step;
8. score counterexamples: q_g(y) > 1/|g| (range bound) and the collapsing
   mean gap for the one-C pair (labelled floats).
"""

import math
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product

MATCH = Fraction(19, 20)
MIS = Fraction(1, 60)


def windows(word, L):
    h = len(word)
    return Counter(tuple(word[(x + i) % h] for i in range(L)) for x in range(h))


def canonical(word):
    h = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(h))


def is_primitive(word):
    h = len(word)
    return all(
        not (h % p == 0 and all(word[i] == word[i % p] for i in range(h)))
        for p in range(1, h)
    )


def euler_classes(spectrum, cap=2000000):
    """Rotation classes of words with this spectrum (edge-type Euler circuits)."""
    types = sorted(spectrum)
    out = defaultdict(list)
    for w in types:
        out[w[:-1]].append(w)
    rem = dict(spectrum)
    total = sum(spectrum.values())
    classes = set()
    steps = [0]

    def dfs(v, trail):
        steps[0] += 1
        assert steps[0] <= cap, "Euler enumeration cap exceeded"
        if len(trail) == total:
            word = (tuple(trail[0]) + tuple(w[-1] for w in trail[1:]))[:total]
            classes.add(canonical(word))
            return
        for w in out[v]:
            if rem[w] > 0:
                rem[w] -= 1
                dfs(w[1:], trail + [w])
                rem[w] += 1

    first = types[0]
    rem[first] -= 1
    dfs(first[1:], [first])
    rem[first] += 1
    return classes


def q_at(word, L, y):
    h = len(word)
    tot = Fraction(0)
    for x in range(h):
        term = Fraction(1)
        for i in range(L):
            term *= MATCH if y[i] == word[(x + i) % h] else MIS
        tot += term
    return tot / h


def read_law(word, L):
    return {y: q_at(word, L, y) for y in product(range(4), repeat=L)}


def tv(p, q):
    return sum(abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0)))
               for k in set(p) | set(q)) / 2


def all_candidates(word, L):
    """All dichotomy candidates (v, e, A, p, seg, E) for a simple-spectrum word."""
    Mg = windows(word, L)
    P = {w[:-1] for w in Mg}
    succ = {w[:-1]: w for w in Mg}
    cands = []
    for v in sorted(P):
        e = succ[v]
        T = e[1:]
        for a in range(4):
            ep = v + (a,)
            if ep == e:
                continue
            p0 = ep[1:]
            if p0 in P:
                A = [ep]
                pf = p0
            else:
                prev = {p0: None}
                queue = deque([p0])
                pf = None
                while queue and pf is None:
                    cur = queue.popleft()
                    for b in range(4):
                        u = cur[1:] + (b,)
                        if u in P:
                            prev[u] = cur
                            pf = u
                            break
                        if u not in prev:
                            prev[u] = cur
                            queue.append(u)
                if pf is None:
                    continue
                path = []
                cur = pf
                while prev[cur] is not None:
                    path.append(prev[cur] + (cur[-1],))
                    cur = prev[cur]
                path.reverse()
                A = [ep] + path
            seg = []
            cur = pf
            while cur != T:
                w = succ[cur]
                seg.append(w)
                cur = w[1:]
            cands.append((v, e, A, pf, seg, A + seg))
    return Mg, cands


def check_candidate(word, L, cand, ks, label):
    Mg = windows(word, L)
    hg = len(word)
    P = {w[:-1] for w in Mg}
    v, e, A, pf, seg, E = cand
    # A: nonempty, internal vertices outside support, edges not in M_g, simple
    assert A and all(w not in Mg for w in A), (label, "A edges")
    assert len(set(A)) == len(A), (label, "A simple")
    iv = [A[i][1:] for i in range(len(A) - 1)]
    assert all(x not in P for x in iv), (label, "A internal")
    # E is a contiguous path v -> head(e)
    assert E[0][:-1] == v and E[-1][1:] == e[1:], (label, "E ends")
    for w1, w2 in zip(E, E[1:]):
        assert w1[1:] == w2[:-1], (label, "E contiguous")
    ell = len(E)
    out = []
    for k in ks:
        Mk = Counter({w: k * m for w, m in Mg.items()})
        Mk[e] -= 1
        if Mk[e] == 0:
            del Mk[e]
        for w in E:
            Mk[w] += 1
        hk = sum(Mk.values())
        assert hk == k * hg - 1 + ell
        bal = Counter()
        for w, m in Mk.items():
            bal[w[:-1]] += m
            bal[w[1:]] -= m
        assert all(x == 0 for x in bal.values()), (label, k, "balanced")
        verts = {w[:-1] for w in Mk} | {w[1:] for w in Mk}
        seen = {next(iter(Mk))[:-1]}
        frontier = list(seen)
        while frontier:
            x = frontier.pop()
            for w in Mk:
                if w[:-1] == x and w[1:] not in seen:
                    seen.add(w[1:])
                    frontier.append(w[1:])
        assert seen == verts, (label, k, "connected")
        classes = euler_classes(Mk)
        assert len(classes) == 1, (label, k, len(classes))
        assert is_primitive(next(iter(classes))), (label, k, "primitive")
        out.append((hk, next(iter(classes))))
    return out


def main():
    checked = 0

    # ---------- block 1: g=0011 at L=3 ----------
    g = (0, 0, 1, 1)
    Mg, cands = all_candidates(g, 3)
    cand = min(cands, key=lambda c: len(c[5]))
    check_candidate(g, 3, cand, range(1, 8), "0011")
    print("block1 0011: shortest E len", len(cand[5]), "A len", len(cand[2]),
          "seg len", len(cand[4]))
    checked += 1

    # ---------- block 2: L=9 band instance + mixed segment ----------
    Lb = 9
    gb = (3, 0, 3, 2, 1, 2, 1, 1, 1, 0, 2)
    Kb = Lb
    while Kb * Kb * 3136 ** Lb < Lb * Lb * 3307 ** Lb:
        Kb += 1
    assert Kb == 12
    hb = len(gb)
    assert (6 * Lb + 4) // 5 <= hb < Kb
    Mb = windows(gb, Lb)
    assert len(Mb) == hb and len({w[:-1] for w in Mb}) == hb
    winb = list(Mb)
    # WinSep(2/5-1/L): Hamming d >= 2L/5-1  <=>  5d >= 2L-5 (exact)
    assert all(5 * sum(x != y for x, y in zip(winb[i], winb[j])) >= 2 * Lb - 5
               for i in range(hb) for j in range(i))
    _, candsb = all_candidates(gb, Lb)
    candb = min(candsb, key=lambda c: len(c[5]))
    check_candidate(gb, Lb, candb, range(1, 4), "L9-shortest")
    mixed = [c for c in candsb if len(c[4]) >= 2]
    assert mixed, "no mixed-segment candidate at L=9"
    check_candidate(gb, Lb, mixed[0], range(1, 4), "L9-mixed")
    print("block2 L9 band: K=12, shortest E len", len(candb[5]),
          "mixed E len", len(mixed[0][5]), "seg len", len(mixed[0][4]))
    checked += 2

    # ---------- block 3: Hamiltonian cases (support = all vertices) ----------
    g2 = (0, 1, 2, 3)
    assert len({w[:-1] for w in windows(g2, 2)}) == 4  # all B(4,1) vertices
    _, cands2 = all_candidates(g2, 2)
    cand2 = min(cands2, key=lambda c: len(c[5]))
    assert len(cand2[2]) == 1  # one-edge chord
    check_candidate(g2, 2, cand2, range(1, 5), "HamL2")

    def de_bruijn(k, n):
        a = [0] * (k * n)
        seq = []

        def db(t, p):
            if t > n:
                if n % p == 0:
                    seq.extend(a[1:p + 1])
            else:
                a[t] = a[t - p]
                db(t + 1, p)
                for j in range(a[t - p] + 1, k):
                    a[t] = j
                    db(t + 1, t)

        db(1, 1)
        return tuple(seq)

    g16 = de_bruijn(4, 2)
    assert len(g16) == 16 and len(windows(g16, 3)) == 16
    assert len({w[:-1] for w in windows(g16, 3)}) == 16  # all B(4,2) vertices
    _, cands16 = all_candidates(g16, 3)
    cand16 = min(cands16, key=lambda c: len(c[5]))
    assert len(cand16[2]) == 1
    check_candidate(g16, 3, cand16, (1, 2), "HamL3")
    print("block3 Hamiltonian: L2 chord E len", len(cand2[5]),
          "L3 de Bruijn chord E len", len(cand16[5]))
    checked += 2

    # ---------- block 4: exact TV + contraction (0011 family) ----------
    v, e, A, pf, seg, E = cand
    ell = len(E)
    qg = read_law(g, 3)
    dists = []
    for k in range(1, 5):
        Mk = Counter({w: k * m for w, m in Mg.items()})
        Mk[e] -= 1
        if Mk[e] == 0:
            del Mk[e]
        for w in E:
            Mk[w] += 1
        hk = sum(Mk.values())
        Sk = next(iter(euler_classes(Mk)))
        d = tv(read_law(Sk, 3), qg)
        mu1 = sum(abs(Fraction(Mk[w], hk) - Fraction(Mg[w], 4))
                  for w in set(Mk) | set(Mg))
        assert d <= mu1 <= Fraction(2 * ell, hk), (k, d, mu1)
        dists.append(d)
        checked += 1
    assert all(dists[i + 1] <= dists[i] for i in range(3))
    print("block4 TV k=1..4:", ", ".join(str(d) for d in dists))

    # ---------- block 5: R0 explicit simple truth A^(L-1)C ----------
    for L in (2, 3, 5, 10):
        gr = tuple([0] * (L - 1) + [1])
        Mr = windows(gr, L)
        assert len(Mr) == L and len({w[:-1] for w in Mr}) == L
        assert is_primitive(gr) and len(euler_classes(Mr)) == 1
        checked += 1
    print("block5 R0 A^(L-1)C: simple singleton for L=2,3,5,10")

    # ---------- block 6: coupling arithmetic ----------
    for t in range(3, 13):
        for n in (1, 8, 64, 4096):
            for ell_ in (2, 5, 27):
                hk = 8 * ell_ * n * 2 ** t
                assert Fraction(2 * ell_ * n, hk) <= Fraction(1, 2 ** (t + 1))
                wrong = 1 - Fraction(2, 2 ** t) - Fraction(1, 2 ** (t + 1))
                assert wrong > Fraction(1, 2 ** t)
                checked += 1
    print("block6 coupling: OK for t=3..12")

    # ---------- block 7: promise arithmetic ----------
    # Repaired Lemma 5.2: both n >= C0 cB h^4 t/L and n <= h/(8 l 2^t)
    # imply C0 cB t 8 l 2^t h^3 <= L. For tiny C0 cB the audited
    # sufficient condition (product > 1/4) fails, yet large h still excludes.
    c0cb = Fraction(1, 52500)
    t, ell_, L = 3, 2, 2
    prod = c0cb * t * 8 * ell_ * 2 ** t
    assert prod <= Fraction(1, 4)
    H0 = 0
    while prod * (H0 + 1) ** 3 <= L:
        H0 += 1
    H0 += 1
    assert prod * H0 ** 3 > L
    assert prod * (H0 + 10) ** 3 > prod * H0 ** 3 > L
    checked += 1
    # Audited Hoeffding step needs C cB >= 1: with C=1, cB=1/1000 < 1,
    # C cB B^4 t/L < L^3 t at B=L=10, t=3.
    assert Fraction(1, 1000) * 10 ** 4 * 3 / 10 < 10 ** 3 * 3
    checked += 1
    print(f"block7 promise: product={float(prod):.3e} <=1/4 yet h>={H0} excluded")

    # ---------- block 8: score counterexamples (labelled floats) ----------
    g99 = tuple([0] * 99 + [1])
    qaaa = q_at(g99, 3, (0, 0, 0))
    assert qaaa > Fraction(1, 100), (qaaa,)
    print(f"block8 range: q_A99C(AAA)={qaaa} > 1/100 (s_g <= -log h is false)")
    checked += 1
    for B in (50, 200):
        gB = tuple([0] * (B - 1) + [1])
        SB = tuple([0] * (B - 2) + [1])
        qgB = read_law(gB, 3)
        qSB = read_law(SB, 3)
        kl = sum(float(qSB[k]) * math.log(float(qSB[k] / qgB[k]))
                 for k in qSB if qSB[k] > 0)
        Eg = sum(float(qgB[k]) * math.log(float(qgB[k])) for k in qgB)
        ES = sum(float(qSB[k]) * math.log(float(qgB[k])) for k in qSB)
        print(f"block8 separation (floats) B={B}: KL={kl:.3e} "
              f"E_gap={Eg - ES:.3e} < 1/4")
        assert 0 < Eg - ES < Fraction(1, 4)
        checked += 1

    print(f"OK: middle-band certified audit checks passed ({checked} checks)")


if __name__ == "__main__":
    main()
