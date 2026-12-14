#!/usr/bin/env python3
"""Exact finite verifier for docs/research/psound-triple-506.md (#506, leaf O7).

Standard library only; integers and Fraction only; no randomness; no floating
point in any decision.  It checks the finite instances, the census and the
constant arithmetic of the note; it checks no analytical proof.

Default run: the L = 3..6 census and every other block (a few seconds).
--extended : also the L = 7 and L = 8 census rows (slower).
"""

import sys
import hashlib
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


def marginal_counts(W, subset):
    n = len(W)
    d = defaultdict(int)
    for i in range(n):
        d[tuple(W[(i + j) % n] for j in subset)] += 1
    return d


def fibre_classes(W, L, cap=2):
    """Rotation classes of the width-L fibre, enumerated by Euler circuits.

    Stops as soon as `cap` classes are found; with cap = 2 the answer
    len(...) == 1 is exact (a singleton fibre enumerates fully)."""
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
        if len(classes) >= cap:
            return
        if used == target:
            if v == start:
                classes.add(min(rotations(word)))
            return
        for (u, c) in list(adj.keys()):
            if len(classes) >= cap:
                return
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


def noisy_marginal(W, subset, pattern):
    d = marginal_counts(W, subset)
    n = len(W)
    tot = Fraction(0)
    for x, c in d.items():
        w = Fraction(1)
        for xi, pi in zip(x, pattern):
            w *= K[(xi, pi)]
        tot += w * Fraction(c, n)
    return tot


# ---------------------------------------------------------------- ln 2

def ln2_bounds(terms=10):
    """Exact lower/upper bounds for ln 2 = 2 atanh(1/3) by the atanh series."""
    partial = Fraction(0)
    for i in range(terms):
        partial += Fraction(2, 2 * i + 1) * Fraction(1, 3) ** (2 * i + 1)
    tail = Fraction(2 * 9, 8 * (2 * terms + 1)) * Fraction(1, 3) ** (2 * terms + 1)
    return partial, partial + tail


def z_bound(u):
    """z = ln(256) + u ln 2 = (8+u) ln 2 for one triple; returns the bound
    (13/5) u and checks it exactly for u >= 3."""
    lo, hi = ln2_bounds()
    ok(hi * (8 + u) <= Fraction(13, 5) * u, f"z <= (13/5)u at u={u}")


# ---------------------------------------------------------------- family

def family(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def family_cell(L):
    """Exact triple counts of S_L and g_L at J = (0,1,L-1)."""
    S, g = family(L)
    NS = marginal_counts(S, (0, 1, L - 1))
    Ng = marginal_counts(g, (0, 1, L - 1))
    return NS, Ng


def block_B():
    # closed forms at J = (0,1,L-1), pattern (C,A,C)
    for L in range(10, 61):
        NS, Ng = family_cell(L)
        S, g = family(L)
        # hand-derived exact tables
        ok(NS.get(("A", "A", "A"), 0) == L + 3, f"NS AAA L={L}")
        ok(NS.get(("C", "A", "A"), 0) == 1, f"NS CAA L={L}")
        ok(NS.get(("A", "C", "A"), 0) == 1, f"NS ACA L={L}")
        ok(NS.get(("A", "A", "C"), 0) == 1, f"NS AAC L={L}")
        ok(sum(NS.values()) == L + 6, f"NS total L={L}")
        ok(Ng.get(("A", "A", "A"), 0) == 2 * L + 7, f"Ng AAA L={L}")
        ok(Ng.get(("C", "A", "C"), 0) == 1, f"Ng CAC L={L}")
        ok(Ng.get(("C", "A", "A"), 0) == 1, f"Ng CAA L={L}")
        ok(Ng.get(("A", "C", "A"), 0) == 2, f"Ng ACA L={L}")
        ok(Ng.get(("A", "A", "C"), 0) == 1, f"Ng AAC L={L}")
        ok(sum(Ng.values()) == 2 * L + 12, f"Ng total L={L}")
        qS = noisy_marginal(S, (0, 1, L - 1), ("C", "A", "C"))
        qg = noisy_marginal(g, (0, 1, L - 1), ("C", "A", "C"))
        ok(qS == Fraction(57 * L + 6670, 216000 * (L + 6)), f"qS formula L={L}")
        ok(qg == Fraction(57 * L + 96046, 216000 * (L + 6)), f"qg formula L={L}")
        gap = Fraction(931, 2250 * (L + 6))
        ok(qg - qS == gap, f"gap formula L={L}")
        ok(qS <= Fraction(181, 86400), f"qS <= 181/86400 L={L}")
        ok(gap >= Fraction(931, 4500 * L), f"gap >= 931/(4500L) L={L}")
        ok(primitive(S) and primitive(g), f"family primitive L={L}")
    # qS is decreasing in L: qS(L+1) <= qS(L)
    for L in range(10, 200):
        ok(Fraction(57 * L + 6670, 216000 * (L + 6))
           >= Fraction(57 * (L + 1) + 6670, 216000 * (L + 7)), f"qS decreasing L={L}")


def block_C():
    # exact rational comparisons behind Theorem TriLag (family at 2^15 N*)
    for L in range(10, 201):
        qS = Fraction(57 * L + 6670, 216000 * (L + 6))
        gap = Fraction(931, 2250 * (L + 6))
        ok(441 * qS / gap ** 2 <= 24 * L * L, f"441 q/gap^2 <= 24 L^2 L={L}")
        ok(27 / gap <= 131 * L, f"27/gap <= 131 L L={L}")
    # z <= (13/5)u for u >= 3
    for u in range(3, 601):
        z_bound(u)
    # 2^15 * (16 L^3 u / 52500) >= 24 L^2 (13/5) u for L >= 10
    for L in range(10, 201):
        ok(2 ** 15 * Fraction(16 * L ** 3, 52500) >= 24 * L * L * Fraction(13, 5),
           f"2^15 N*_lb >= n0 L={L}")


def block_D():
    # order-3 pairs: the triple check at J = (0,1,3) separates them
    pairs = [(4, "AACACC", "AACAACCACACC"), (5, "AACACC", "AACACCAACCAC"),
             (4, "AACACC", "AACCAC"), (5, "AACACC", "AACCAC")]
    for (L, S, g) in pairs:
        h, m = len(S), len(g)
        ok(h >= L and m >= L, f"lengths L={L}")
        ok(primitive(S) and primitive(g), f"primitive L={L}")
        ok(in_class(S, L), f"S in class L={L}")
        ok(profile(S, L, 2) == profile(g, L, 2), f"pair marginals equal L={L}")
        ok(profile(S, L, 3) != profile(g, L, 3), f"triple marginals differ L={L}")
        best = None
        for pat in product("AC", repeat=3):
            qS = noisy_marginal(S, (0, 1, 3), pat)
            qg = noisy_marginal(g, (0, 1, 3), pat)
            gap = abs(qS - qg)
            if gap == 0 or qS == 0:
                continue
            n0 = max(441 * qS / gap ** 2, 27 / gap)
            if best is None or n0 < best[0]:
                best = (n0, pat, qS, qg, gap)
        n0, pat, qS, qg, gap = best
        ok(pat == ("A", "A", "C"), f"best cell L={L}")
        ok((qS, qg, gap) == (Fraction(6527, 648000),
                            Fraction(50431, 648000) if m == 12 else Fraction(6289, 43200),
                            Fraction(686, 10125) if m == 12 else Fraction(1372, 10125)),
           f"exact cell values L={L}")
        # n0/z recorded
        expected = Fraction(594772875, 614656) if m == 12 else Fraction(594772875, 2458624)
        ok(n0 == expected, f"n0/z L={L}")
        # with z <= (13/5)*3 and N* >= B^4 u/(52500 L), C = 2^17 suffices
        B = max(h, m)
        ok(n0 * Fraction(39, 5) <= 2 ** 17 * Fraction(B ** 4 * 3, 52500 * L),
           f"C = 2^17 suffices L={L}")


def profile(W, L, order):
    h = len(W)
    out = []
    for r in range(1, order + 1):
        for sub in combinations(range(1, L), r - 1):
            J = (0,) + sub
            d = marginal_counts(W, J)
            for pat in product("AC", repeat=order):
                out.append(Fraction(d.get(pat, 0), h))
    return tuple(out)


def profile_digest(prof):
    h = hashlib.sha256()
    for f in prof:
        h.update(str(f.numerator).encode())
        h.update(b"/")
        h.update(str(f.denominator).encode())
        h.update(b",")
    return h.hexdigest()


def exact_groups(words, L, order):
    """Exact grouping by the full order-`order` lag profile.

    Words are bucketed by a digest of their profile (equal profiles always
    share a bucket) and every bucket is then refined by exact comparisons,
    so the result does not depend on the digest being collision-free."""
    buckets = defaultdict(list)
    for W in words:
        buckets[profile_digest(profile(W, L, order))].append(W)
    groups = []
    for ws in buckets.values():
        reps = []          # (profile, words)
        for W in ws:
            prof = profile(W, L, order)
            for p, lst in reps:
                if p == prof:
                    lst.append(W)
                    break
            else:
                reps.append((prof, [W]))
        groups.extend(lst for _, lst in reps)
    return groups


def rotation_reps(ws):
    seen = set()
    reps = []
    for w in ws:
        r = min(rotations(w))
        if r not in seen:
            seen.add(r)
            reps.append(w)
    return reps


def first_diff(S, g, L, order):
    h, m = len(S), len(g)
    for sub in combinations(range(1, L), order - 1):
        J = (0,) + sub
        dS = marginal_counts(S, J)
        dg = marginal_counts(g, J)
        for pat in product("AC", repeat=order):
            if Fraction(dS.get(pat, 0), h) != Fraction(dg.get(pat, 0), m):
                return J, pat, Fraction(dS.get(pat, 0), h), Fraction(dg.get(pat, 0), m)
    return None


def census(L, H):
    inclass = []
    for h in range(L, H + 1):
        for tup in product("AC", repeat=h):
            W = "".join(tup)
            if not primitive(W):
                continue
            if in_class(W, L):
                inclass.append(W)
    res = {"class_words": len(inclass)}
    pair_groups = exact_groups(inclass, L, 2)
    tri_groups = exact_groups(inclass, L, 3)
    res["pair_groups"] = len(pair_groups)
    res["pair_multirot"] = sum(1 for ws in pair_groups if len(rotation_reps(ws)) > 1)
    res["pair_crosslen"] = sum(1 for ws in pair_groups
                              if len({len(w) for w in rotation_reps(ws)}) > 1)
    res["tri_groups"] = len(tri_groups)
    multi = [ws for ws in tri_groups if len(rotation_reps(ws)) > 1]
    res["tri_multirot"] = len(multi)
    res["tri_crosslen"] = sum(1 for ws in multi
                             if len({len(w) for w in rotation_reps(ws)}) > 1)
    n_obstr = 0
    for ws in multi:
        reps = rotation_reps(ws)
        if any(first_diff(reps[i], reps[j], L, 4)
               for i in range(len(reps)) for j in range(i + 1, len(reps))):
            n_obstr += 1
    res["tri_multirot_with_order4_diff"] = n_obstr
    return res


def block_F(extended):
    rows = [(3, 10, (680, 85, 1, 0, 86, 0, 0, 0)),
            (4, 10, (1416, 135, 28, 0, 165, 0, 0, 0)),
            (5, 10, (1788, 153, 45, 0, 202, 0, 0, 0)),
            (6, 12, (7648, 451, 226, 0, 704, 1, 0, 1))]
    if extended:
        rows += [(7, 14, (31634, 1397, 894, 0, 2459, 2, 0, 2)),
                 (8, 16, (128818, 4343, 3330, 0, 8659, 8, 0, 8))]
    for L, H, expected in rows:
        res = census(L, H)
        got = (res["class_words"], res["pair_groups"], res["pair_multirot"],
               res["pair_crosslen"], res["tri_groups"], res["tri_multirot"],
               res["tri_crosslen"], res["tri_multirot_with_order4_diff"])
        ok(got == expected, f"census L={L} H={H}: {got}")
        # part (3): no cross-length pair-profile collision on this range
        ok(res["pair_crosslen"] == 0, f"no cross-length pair collision L={L}")


def block_E():
    # the exact order-4 obstruction pair from the L = 6 census
    S = "AAACAACCCACC"
    g = "AAACCACCCAAC"
    for L in (6, 7):
        ok(len(S) == len(g) == 12, f"same length L={L}")
        ok(primitive(S) and primitive(g), f"primitive L={L}")
        ok(in_class(S, L) and in_class(g, L), f"both in C_506({L})")
        ok(min(rotations(S)) != min(rotations(g)), f"distinct rotation classes L={L}")
        pS = profile(S, L, 3)
        pg = profile(g, L, 3)
        ok(pS == pg, f"all triple marginals equal L={L}")
        # deterministic quadruple difference at J = (0,1,2,4)
        J = (0, 1, 2, 4)
        dS = marginal_counts(S, J)
        dg = marginal_counts(g, J)
        ok(Fraction(dS.get(("C", "C", "A", "C"), 0), 12) == Fraction(1, 12),
           f"quadruple S CCAC L={L}")
        ok(Fraction(dg.get(("C", "C", "A", "C"), 0), 12) == Fraction(1, 6),
           f"quadruple g CCAC L={L}")
        ok(profile(S, L, 4) != profile(g, L, 4), f"quadruple profile differs L={L}")
        # the noisy triple marginals are equal too (K is invertible; check directly)
        for a in range(1, L):
            for b in range(a + 1, L):
                for pat in product("AC", repeat=3):
                    ok(noisy_marginal(S, (0, a, b), pat) == noisy_marginal(g, (0, a, b), pat),
                       f"noisy triple equal L={L} a={a} b={b} {pat}")


def block_H():
    # Theorem TriClass constants: Q0 = 1/400, b0 = 931/4500
    Q0 = Fraction(1, 400)
    b0 = Fraction(931, 4500)
    mx = max(441 * Q0 / b0 ** 2, 27 / b0)
    ok(mx == 27 / b0, "max is 27/b0")
    ok(all(Fraction(13, 5) * 52500 * max(441 * Q0 * L * L / b0 ** 2,
                                        27 * L / b0) / L ** 3 <= 2 ** 23
           for L in range(2, 201)), "C = 2^23 for B > L (corrected ratio)")
    ok(all(2 ** 23 * L ** 3 >= Fraction(13, 5) * max(441 * Q0 * L * L / b0 ** 2,
                                                   27 * L / b0)
           for L in range(2, 201)), "B = L by the header (U >= L implies n >= n0)")
    # the family satisfies the class cell condition for every L >= 10
    for L in range(10, 201):
        qS = Fraction(57 * L + 6670, 216000 * (L + 6))
        gap = Fraction(931, 2250 * (L + 6))
        ok(qS <= Q0, f"family q <= Q0 L={L}")
        ok(gap >= b0 / L, f"family gap >= b0/L L={L}")


def main():
    extended = "--extended" in sys.argv[1:]
    block_B()
    block_C()
    block_D()
    block_E()
    block_H()
    block_F(extended)
    print(f"OK: all {CHECKS} psound-triple checks passed")


if __name__ == "__main__":
    main()
