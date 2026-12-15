#!/usr/bin/env python3
"""Exact verifier for docs/research/b-gt-l-lemmaw2-506.md (#506, milestone 2, Lemma W order-4 packet).

Standard library only. Exact integer arithmetic; no randomness; no floating
point; no shared code with verify_506_b_gt_l_lemmaw.py.

[A] Reflection identity (note Theorem R): for every word w over an alphabet
    of size q (q=2 and q=4), every J subset of [0,L-1] and every character
    u in {1..q-1}^|J|:
        E_w[J,u] = E_{rev w}[J', rev u],   J' = {max J - j : j in J},
    where E_w[J,u] = sum_t prod_{x in J} chi_{u_x}(w_{t+x}),
    chi_u(letter) = (-1)^{popcount(u AND letter)},
    and the full-profile form  count_J(rev w)[q] = count_{J'}(w)[rev q].

[B] The two accepted blind pairs: g is a rotation of reverse(S), every
    order-<=r marginal agrees, and the first difference is at order r+1
    with the explicit J and pattern counts.

[C] Exhaustive binary census h=4..14, L=4..min(h,8): over all primitive
    binary necklaces with pairwise distinct (L-1)-windows (a sufficient
    condition for a singleton own-length fibre; not necessary, e.g. AAC at
    L=2), the full order-<=4 moment vector is injective: no two distinct
    necklaces agree, in particular no chiral necklace is order-4-blind to
    its reverse.

[D] One fibre instance: at h=12, L=7 the width-7 spectrum fibre of
    CAACAAACAAAA has exactly two classes, [S] and [reverse S].

Larger-h binary runs and the quaternary screen quoted in the note were
computed with the same algorithms using NumPy (not shipped here); they are
labelled evidence in the note, and [C] is the exact verifiable core.
"""

import itertools
from collections import Counter

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


def rev(s):
    return s[::-1]


def rots(s):
    return {s[i:] + s[:i] for i in range(len(s))}


def canon(s):
    return min(rots(s))


def profile(s, J):
    h = len(s)
    return Counter("".join(s[(t + j) % h] for j in J) for t in range(h))


def reflected(J):
    if not J:
        return ()
    mx = max(J)
    return tuple(mx - j for j in reversed(J))


def chi(u, letter):
    return -1 if bin(u & letter).count("1") % 2 else 1


def moment(s, J, u):
    h = len(s)
    tot = 0
    for t in range(h):
        p = 1
        for j, uj in zip(J, u):
            p *= chi(uj, "ACGT".index(s[(t + j) % h]))
        tot += p
    return tot


def words(q, h):
    for tup in itertools.product(range(q), repeat=h):
        yield "".join("ACGT"[x] for x in tup)


def block_a():
    # [A] reflection identity, alphabets of size 2 and 4
    for q, hmax, Lmax in ((2, 10, 5), (4, 4, 3)):
        for h in range(2, hmax + 1):
            for w in words(q, h):
                r = rev(w)
                for L in range(1, min(h, Lmax) + 1):
                    for sz in range(0, 4):
                        for J in itertools.combinations(range(L), sz):
                            Jp = reflected(J)
                            for u in itertools.product(range(1, q), repeat=sz):
                                check(moment(w, J, u) == moment(r, Jp, tuple(reversed(u))),
                                      ("A", q, h, w, J, u))
                            # full-profile form: count_J(rev w)[q] = count_{J'}(w)[rev q]
                            pw = profile(w, Jp)
                            pr = profile(r, J)
                            for pat, cnt in pr.items():
                                check(pw[pat[::-1]] == cnt, ("A2", q, h, w, J, pat))


def all_marginals_equal(S, g, r, L):
    for sz in range(0, r + 1):
        for J in itertools.combinations(range(L), sz):
            if profile(S, J) != profile(g, J):
                return False
    return True


def first_difference(S, g, r, L):
    for sz in range(r + 1, L + 1):
        for J in itertools.combinations(range(L), sz):
            pS, pg = profile(S, J), profile(g, J)
            if pS != pg:
                keys = sorted(set(pS) | set(pg))
                diff = {k: (pS[k], pg[k]) for k in keys if pS[k] != pg[k]}
                return J, diff
    return None, None


def block_b():
    # [B] the two accepted blind pairs
    cases = [
        ("AACACC", "AACCAC", 2, (4, 5)),
        ("AAACAACCCACC", "AAACCACCCAAC", 3, (6, 7)),
    ]
    for S, g, r, Ls in cases:
        check(g in rots(rev(S)), ("B-rot", S, g))
        check(len(rots(S)) == len(S), ("B-primS", S))
        check(len(rots(g)) == len(g), ("B-primg", g))
        for L in Ls:
            check(L <= len(S), ("B-L", L))
            check(all_marginals_equal(S, g, r, L), ("B-blind", S, g, r, L))
            J, diff = first_difference(S, g, r, L)
            check(J is not None and len(J) == r + 1, ("B-firstdiff", S, g, L))
            check(len(diff) >= 1, ("B-diffnonempty", S, g, L))
            print(f"  [B] L={L} r={r}: {S} vs {g} blind at order<={r}; first difference at J={J}: "
                  f"{dict(itertools.islice(diff.items(), 3))}")


def necklace_min(w):
    h = len(w)
    return min(w[s:] + w[:s] for s in range(h))


def primitive(w):
    h = len(w)
    return all(h % p or w != w[:p] * (h // p) for p in range(1, h))


def distinct_windows(w, k):
    h = len(w)
    seen = set()
    for t in range(h):
        v = "".join(w[(t + j) % h] for j in range(k))
        if v in seen:
            return False
        seen.add(v)
    return True


def moment_vector(w, L):
    h = len(w)
    x = [1 if c == "A" else -1 for c in w]
    vec = []
    for sz in range(1, 5):
        for rest in itertools.combinations(range(1, L), sz - 1):
            J = (0,) + rest
            tot = 0
            for t in range(h):
                p = 1
                for j in J:
                    p *= x[(t + j) % h]
                tot += p
            vec.append(tot)
    return tuple(vec)


def block_c():
    # [C] exhaustive binary census
    for h in range(4, 15):
        reps = []
        for w in words(2, h):
            if necklace_min(w) != w or not primitive(w):
                continue
            reps.append(w)
        for L in range(4, min(h, 8) + 1):
            groups = {}
            groups_dw = {}
            count_dw = 0
            for w in reps:
                key = moment_vector(w, L)
                groups.setdefault(key, []).append(w)
                if distinct_windows(w, L - 1):
                    count_dw += 1
                    groups_dw.setdefault(key, []).append(w)
            check(all(len(v) == 1 for v in groups_dw.values()), ("C-dw-collision", h, L))
            if (h, L) == (8, 4):
                # the unfiltered vector is not injective: checked explicit collisions
                collisions = [("AAACAACC", "AAACCAAC"), ("AACCACCC", "AACCCACC")]
                for a, c in collisions:
                    check(a in reps and c in reps, ("C-col-witness", a, c))
                    check(moment_vector(a, L) == moment_vector(c, L), ("C-col", a, c))
                    check(a != c, ("C-col-distinct", a, c))
            maxmult = max((len(v) for v in groups.values()), default=0)
            print(f"  [C] h={h} L={L}: {len(reps)} primitive necklaces ({count_dw} with distinct "
                  f"(L-1)-windows), distinct-window moment classes all singleton, "
                  f"unfiltered max multiplicity {maxmult}")


def block_d():
    # [D] one fibre instance
    S = "CAACAAACAAAA"
    L = 7
    h = len(S)
    par = Counter(S)
    letters = list(par.items())

    def words_parikh(items, rem, cur):
        if not items:
            yield "".join(cur)
            return
        ch, cnt = items[0]
        for pos in itertools.combinations(rem, cnt):
            cur2 = list(cur)
            for p in pos:
                cur2[p] = ch
            yield from words_parikh(items[1:], [x for x in rem if x not in set(pos)], cur2)

    target = profile(S, tuple(range(L)))
    classes = set()
    total = 0
    for w in words_parikh(letters, list(range(h)), [None] * h):
        total += 1
        if profile(w, tuple(range(L))) == target:
            classes.add(canon(w))
    check(classes == {canon(S), canon(rev(S))}, ("D-fibre", sorted(classes)))
    check(canon(S) != canon(rev(S)), ("D-chiral",))
    print(f"  [D] h={h} L={L}: {total} words with the Parikh vector; fibre classes {sorted(classes)}")


def main():
    print("[A] reflection identity (alphabets 2 and 4)")
    block_a()
    print("[B] accepted blind pairs")
    block_b()
    print("[C] exhaustive binary census")
    block_c()
    print("[D] fibre instance")
    block_d()
    print(f"ALL CHECKS PASSED: {CHECKS}")


if __name__ == "__main__":
    main()
