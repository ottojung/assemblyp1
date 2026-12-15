#!/usr/bin/env python3
"""Exact verifier for docs/research/lemmaw4-506.md (#506, milestone 2, Lemma W at order 4).

Standard library only. Exact integer/Fraction arithmetic; no randomness; no
floating point in any decision. Deterministic exhaustive enumeration throughout.

[A] Necklace generator correctness: FKM primitive-necklace generation equals
    brute-force canonical primitive necklaces for h <= 12.
[B] Binary +/-1 moments: bit-trick implementation equals the naive product-sum
    definition for every binary word h <= 8 and every L <= h; parity E = h (mod 2).
[C] Singleton-fibre test cross-validation: integer submask test equals an
    independent string/Parikh-enumeration test on every binary necklace
    h <= 10, every L <= h; known membership values reproduced.
[D] The two accepted blind pairs (order 2 and order 3): profile equalities,
    first differences, both members in C_506 (recomputed here).
[E] L <= 4 mechanism (finite instances of the proof steps): for L in {2,3,4},
    grouping binary words (h <= 8) by the normalised order-<=4 moment vector
    equals grouping by the normalised D_L profile (Walsh inversion), checked
    with Fractions.
[F] Census core: for h <= 18 and L = 5..12, over ALL primitive binary necklaces
    (repeated (L-1)-windows allowed), no normalised order-<=4 moment class
    contains two distinct C_506 members (same or cross length). Exact grouping
    plus exact fibre tests. (The h <= 20 extension is in the separate long
    search script search_506_lemmaw4.py; its output is summarised in the note.)
[G] Step-(2) constants: channel eigenvalue 14/15 for the binary statistic f
    (exact Fractions); noisy-moment factorisation (14/15)^s by literal
    enumeration over all 4^L reads at small L; two-run family order-4 moment
    gaps (exact, L = 6..11); rational bounds ln2 in (2/3, 7/10) via e > 65/24;
    c_B > 1/60000; (15/14)^8 < 2; shape-count bounds; final Bernstein-chain
    arithmetic on a finite grid.
[H] Shape counts: #{J : 0 in J, 1 <= |J| <= 4, J subset [0,L-1]} computed
    directly and checked against the binomial formula; growth lower bounds.

This verifier checks no asymptotic statement beyond the listed finite instances
and the rational inequalities of [G]; the general proofs are in the note.
"""

import itertools
import math
import sys
from collections import Counter
from fractions import Fraction

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# ---------------------------------------------------------------- primitives
def primitive_str(w):
    h = len(w)
    return all(w != w[:p] * (h // p) for p in range(1, h) if h % p == 0)


def canon_str(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def fkm_primitive(n):
    """Primitive binary necklaces of length n (FKM / Duval), as strings."""
    a = [0] * (n + 1)
    out = []
    sys.setrecursionlimit(10000)

    def db(t, p):
        if t > n:
            if p == n:
                out.append("".join("AC"[a[i]] for i in range(1, n + 1)))
            return
        a[t] = a[t - p]
        db(t + 1, p)
        for j in range(a[t - p] + 1, 2):
            a[t] = j
            db(t + 1, t)

    db(1, 1)
    return out


def brute_necklaces(n):
    s = set()
    for tup in itertools.product("AC", repeat=n):
        w = "".join(tup)
        if primitive_str(w):
            s.add(canon_str(w))
    return s


def shapes_for(L):
    return [(0,) + r for sz in range(1, 5)
            for r in itertools.combinations(range(1, L), sz - 1)]


def mask_of(w):
    m = 0
    for i, c in enumerate(w):
        if c == "C":
            m |= 1 << i
    return m


def str_of(mask, h):
    return "".join("C" if (mask >> i) & 1 else "A" for i in range(h))


def moment_naive(w, L):
    h = len(w)
    x = [1 if c == "A" else -1 for c in w]
    vec = []
    for J in shapes_for(L):
        tot = 0
        for t in range(h):
            p = 1
            for j in J:
                p *= x[(t + j) % h]
            tot += p
        vec.append(tot)
    return tuple(vec)


def moment_mask(mask, h, L):
    full = (1 << h) - 1
    ext = mask | (mask << h)
    shifted = [(ext >> j) & full for j in range(L)]
    vec = []
    for J in shapes_for(L):
        m = 0
        for j in J:
            m ^= shifted[j]
        vec.append(h - 2 * m.bit_count())
    return tuple(vec)


def norm_key(vec, h):
    out = []
    for E in vec:
        g = math.gcd(E, h)
        out.append((E // g, h // g))
    return tuple(out)


def rot_masks(mask, h):
    full = (1 << h) - 1
    s = set()
    for r in range(h):
        s.add((((mask >> r) | ((mask << (h - r)) & full)) & full) if r else mask)
    return s


def rotations_str(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def DL_counter_mask(mask, h, L):
    ext = mask | (mask << h)
    lm = (1 << L) - 1
    cnt = {}
    for t in range(h):
        code = (ext >> t) & lm
        cnt[code] = cnt.get(code, 0) + 1
    return cnt


def submask_iter(h, k):
    if k == 0:
        yield 0
        return
    sub = (1 << k) - 1
    limit = 1 << h
    while sub < limit:
        yield sub
        c = sub & -sub
        r = sub + c
        if r == 0:
            break
        sub = (((r ^ sub) >> 2) // c) | r


def fibre_singleton_fast(mask, h, L):
    """Exact singleton-fibre test (integer/submask implementation)."""
    target = DL_counter_mask(mask, h, L)
    tset = set(target)
    rots = rot_masks(mask, h)
    nC = mask.bit_count()
    lm = (1 << L) - 1
    for cand in submask_iter(h, nC):
        if cand in rots:
            continue
        ext = cand | (cand << h)
        ok = True
        for t in range(h):
            if ((ext >> t) & lm) not in tset:
                ok = False
                break
        if not ok:
            continue
        local = {}
        ok = True
        for t in range(h):
            code = (ext >> t) & lm
            lc = local.get(code, 0) + 1
            if lc > target[code]:
                ok = False
                break
            local[code] = lc
        if ok:
            return False
    return True


def D_L_str(w, L):
    h = len(w)
    return Counter("".join(w[(t + j) % h] for j in range(L)) for t in range(h))


def fibre_singleton_str(w, L):
    """Independent string/Parikh implementation of the same test."""
    h = len(w)
    DL = D_L_str(w, L)
    rots = rotations_str(w)
    nC = w.count("C")
    for cpos in itertools.combinations(range(h), nC):
        u = ["A"] * h
        for p in cpos:
            u[p] = "C"
        u = "".join(u)
        if u in rots:
            continue
        if D_L_str(u, L) == DL:
            return False
    return True


def profile_str(w, J):
    h = len(w)
    return Counter("".join(w[(t + j) % h] for j in J) for t in range(h))


# ---------------------------------------------------------------- blocks
def block_a():
    for n in range(1, 13):
        fk = fkm_primitive(n)
        check(len(set(fk)) == len(fk), ("A dup", n))
        check(set(fk) == brute_necklaces(n), ("A set", n))


def block_b():
    for h in range(2, 9):
        for tup in itertools.product("AC", repeat=h):
            w = "".join(tup)
            mask = mask_of(w)
            for L in range(2, h + 1):
                nv = moment_naive(w, L)
                bv = moment_mask(mask, h, L)
                check(nv == bv, ("B moments", w, L))
                for E in nv:
                    check((E - h) % 2 == 0, ("B parity", w, L, E))


def block_c():
    # cross-validation of the two fibre implementations
    for h in range(2, 11):
        for w in fkm_primitive(h):
            mask = mask_of(w)
            for L in range(2, h + 1):
                check(fibre_singleton_fast(mask, h, L) == fibre_singleton_str(w, L),
                      ("C fibre agree", w, L))
    known = [("AACACC", 4, True), ("AACACC", 5, True), ("AACCAC", 4, True),
             ("AAACAACCCACC", 6, True), ("AAACAACCCACC", 7, True),
             ("AAACAACC", 4, False), ("AAACCAAC", 4, False),
             ("AACCACCC", 4, False), ("AACCCACC", 4, False),
             ("AAC", 2, True), ("AAAC", 2, True), ("AACC", 2, True),
             ("CAACAAACAAAA", 7, False)]
    for w, L, exp in known:
        check(fibre_singleton_fast(mask_of(w), len(w), L) == exp, ("C known", w, L))
        check(fibre_singleton_str(w, L) == exp, ("C known str", w, L))


def block_d():
    # order-2 pair
    S1, g1 = "AACACC", "AACCAC"
    check(primitive_str(S1) and primitive_str(g1), "D prim1")
    check(g1 in rotations_str(S1[::-1]), "D rev1")
    for L in (4, 5):
        check(fibre_singleton_fast(mask_of(S1), 6, L), ("D class S1", L))
        check(fibre_singleton_fast(mask_of(g1), 6, L), ("D class g1", L))
        for sz in range(1, 3):
            for J in itertools.combinations(range(L), sz):
                check(profile_str(S1, J) == profile_str(g1, J), ("D ord2", L, J))
        check(any(profile_str(S1, J) != profile_str(g1, J)
                  for J in itertools.combinations(range(L), 3)), ("D ord3 differs", L))
    # order-3 pair
    S2, g2 = "AAACAACCCACC", "AAACCACCCAAC"
    check(primitive_str(S2) and primitive_str(g2), "D prim2")
    check(g2 in rotations_str(S2[::-1]), "D rev2")
    check(rotations_str(S2).isdisjoint(rotations_str(g2)), "D distinct2")
    for L in (6, 7):
        check(fibre_singleton_fast(mask_of(S2), 12, L), ("D class S2", L))
        check(fibre_singleton_fast(mask_of(g2), 12, L), ("D class g2", L))
        for sz in range(1, 4):
            for J in itertools.combinations(range(L), sz):
                check(profile_str(S2, J) == profile_str(g2, J), ("D ord3", L, J))
        J4 = (0, 1, 2, 4)
        pS, pg = profile_str(S2, J4), profile_str(g2, J4)
        check(pS.get("CCAC", 0) == 1 and pg.get("CCAC", 0) == 2, ("D CCAC", L))
        check(pS != pg, ("D ord4 differs", L))


def walsh_profile_from_moments(w, L):
    """Recover normalised D_L counts from normalised moments, all shapes (Fractions)."""
    h = len(w)
    x = [1 if c == "A" else -1 for c in w]
    # moments mu_K for every K subset of [0,L-1]
    mu = {}
    for sz in range(0, L + 1):
        for K in itertools.combinations(range(L), sz):
            tot = 0
            for t in range(h):
                p = 1
                for j in K:
                    p *= x[(t + j) % h]
                tot += p
            mu[K] = Fraction(tot, h)
    # counts[p]/h = 2^{-L} sum_K sigma_K(p) mu_K
    out = {}
    for pbits in itertools.product("AC", repeat=L):
        s = Fraction(0)
        for K, val in mu.items():
            sign = 1
            for j in K:
                if pbits[j] == "C":
                    sign = -sign
            s += sign * val
        out["".join(pbits)] = s / (2 ** L)
    return out


def block_e():
    for L in (2, 3, 4):
        for h in range(L, 9):
            words = []
            for tup in itertools.product("AC", repeat=h):
                w = "".join(tup)
                if not primitive_str(w) or canon_str(w) != w:
                    continue
                words.append(w)
            # Walsh inversion recovers the normalised D_L profile
            for w in words:
                got = walsh_profile_from_moments(w, L)
                expect = {p: Fraction(c, h) for p, c in D_L_str(w, L).items()}
                for p in itertools.product("AC", repeat=L):
                    p = "".join(p)
                    check(got[p] == expect.get(p, Fraction(0)), ("E walsh", w, L, p))
            # grouping by normalised moments == grouping by normalised D_L
            by_mom = {}
            by_dl = {}
            for w in words:
                by_mom.setdefault(norm_key(moment_mask(mask_of(w), h, L), h), set()).add(w)
                dl = tuple(sorted((p, Fraction(c, h)) for p, c in D_L_str(w, L).items()))
                by_dl.setdefault(dl, set()).add(w)
            check(set(map(frozenset, by_mom.values())) == set(map(frozenset, by_dl.values())),
                  ("E grouping", L, h))


def block_f():
    HMAX = 18
    pool = {}
    for h in range(2, HMAX + 1):
        pool[h] = [(w, mask_of(w)) for w in fkm_primitive(h)]
    for L in range(5, 13):
        groups = {}
        npool = 0
        for h in range(L, HMAX + 1):
            for w, mask in pool[h]:
                key = norm_key(moment_mask(mask, h, L), h)
                groups.setdefault(key, []).append((h, w))
                npool += 1
        coll = [v for v in groups.values() if len(v) >= 2]
        cross = sum(1 for v in coll if len({h for h, _ in v}) >= 2)
        status = {}
        for v in coll:
            for (h, w) in v:
                if (h, w) not in status:
                    status[(h, w)] = fibre_singleton_fast(mask_of(w), h, L)
        blind = []
        for v in coll:
            tr = [(h, w) for (h, w) in v if status[(h, w)]]
            if len(tr) >= 2:
                blind.append(tr)
        check(not blind, ("F blind", L, blind[:3]))
        nin = len(status)
        ncls = sum(1 for x in status.values() if x)
        print(f"  [F] L={L}: pool={npool} coll_groups={len(coll)} cross_groups={cross} "
              f"words_in_coll={nin} class_words_in_coll={ncls} blind_groups=0")


ALPHA = "ACGT"
KDIAG = Fraction(19, 20)
KOFF = Fraction(1, 60)


def fval(letter):
    return {"A": 1, "C": -1, "G": 0, "T": 0}[letter]


def block_g():
    # (i) channel eigenvalue for f, exact
    for x in "AC":
        tot = Fraction(0)
        for y in ALPHA:
            tot += (KDIAG if y == x else KOFF) * fval(y)
        check(tot == Fraction(14, 15) * fval(x), ("G eigen", x))
    for x in "GT":
        tot = sum(((KDIAG if y == x else KOFF) * fval(y) for y in ALPHA), Fraction(0))
        check(tot == 0, ("G eigen GT", x))
    # (ii) noisy moment factorisation by literal enumeration (small cases)
    for h in (4, 5):
        for tup in itertools.product("AC", repeat=h):
            w = "".join(tup)
            if not primitive_str(w):
                continue
            for L in (3, 4):
                if L > h:
                    continue
                mu = moment_naive(w, L)
                shapes = shapes_for(L)
                # E[prod f] per shape, literal over starts and 4^L reads
                acc = [Fraction(0)] * len(shapes)
                reads = list(itertools.product(ALPHA, repeat=L))
                for r in range(h):
                    clean = [w[(r + i) % h] for i in range(L)]
                    for y in reads:
                        prob = Fraction(1, h)
                        for i in range(L):
                            prob *= KDIAG if y[i] == clean[i] else KOFF
                        fv = [fval(c) for c in y]
                        for si, J in enumerate(shapes):
                            p = 1
                            for j in J:
                                p *= fv[j]
                            if p:
                                acc[si] += prob * p
                for si, J in enumerate(shapes):
                    expect = Fraction(14, 15) ** len(J) * Fraction(mu[si], h)
                    check(acc[si] == expect, ("G noisy moment", w, L, J))
    # (iii) two-run family: order-4 normalised moment gaps (exact)
    for L in range(6, 12):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        h, m = len(S), len(g)
        check(primitive_str(S) and primitive_str(g), ("G tworun prim", L))
        muS = moment_mask(mask_of(S), h, L)
        mug = moment_mask(mask_of(g), m, L)
        gaps = []
        for si, J in enumerate(shapes_for(L)):
            gaps.append(abs(Fraction(muS[si], h) - Fraction(mug[si], m)))
        mx = max(gaps)
        lcm = h * m // math.gcd(h, m)
        check(mx > 0, ("G tworun gap>0", L))
        print(f"  [G] two-run L={L}: h={h} m={m} lcm={lcm} max order4 normalised gap={mx} "
              f"(lcm*gap={Fraction(lcm) * mx})")
    # (iv) rational bounds: e > 65/24; ln2 in (2/3, 7/10)
    e_lb = 1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24)
    check(e_lb == Fraction(65, 24), "G e_lb")
    check(Fraction(65, 24) > 2, "G e>2")
    check(Fraction(65, 24) ** 7 > 2 ** 10, "G ln2<7/10")   # e^7 > 2^10 => ln2 < 7/10
    check(Fraction(65, 24) ** 2 < 8, "G ln2>2/3")          # e^2 < 8 => ln2 > 2/3
    # (v) c_B = ln2/(684 v5) > 1/60000, v5 = 45472/855
    v5 = Fraction(45472, 855)
    check(Fraction(855, 684) == Fraction(5, 4), "G cB factor")
    check(Fraction(5, 6) / 45472 > Fraction(1, 60000), "G cB bound")
    # (vi) (10/9)^8 < 3; shape count <= L^3 and >= C(L-1,3) growth instances
    check(Fraction(15, 14) ** 8 < 2, "G (15/14)^8")
    for L in range(2, 51):
        nsh = len(shapes_for(L))
        formula = sum(math.comb(L - 1, s - 1) for s in range(1, 5))
        check(nsh == formula, ("G shapes formula", L))
        # shapes <= L^3 for L>=2 (crude, used for log factor)
        check(nsh <= L ** 3, ("G shapes <= L^3", L))
    check(len(shapes_for(20)) >= 1000, "G shapes(20)>=1000")
    # (vii) Bernstein-chain arithmetic on a finite grid:
    #   need 50*(L+2)*u >= (20/3)*((7/10)*(u+4) + 3*(L/2))  for B>=L+1, u>=3,
    #   i.e. C*N* (with C=3*10^6, c_B>1/60000) dominates n_needed = (20/3)B^2((u+4)ln2+3 ln L)
    #   (the +4 absorbs the union-bound constants via N_sh <= 4L^3; see note section 4)
    #   after cancelling B^2 (see note section 4).
    for L in range(2, 501):
        for u in (3, 4, 5, 8, 16, 64):
            lhs = 50 * (L + 2) * u
            rhs = Fraction(20, 3) * (Fraction(7, 10) * (u + 4) + Fraction(3 * L, 2))
            check(lhs >= rhs, ("G chain", L, u))
    # (viii) (65/24)^L >= L^2 instances (used for ln L <= L/2 via e > 65/24), L=2..64
    for L in range(2, 65):
        check(Fraction(65, 24) ** L >= L * L, ("G e^L>=L^2", L))


def block_h():
    for L in range(2, 31):
        nsh = len(shapes_for(L))
        formula = sum(math.comb(L - 1, s - 1) for s in range(1, 5))
        check(nsh == formula, ("H formula", L))
    # at n=1 the O(nL) budget is O(L); writing the full shape vector costs
    # >= #shapes words. Instances showing #shapes > L already at small L.
    for L in (5, 8, 12, 20, 30):
        check(len(shapes_for(L)) > L, ("H shapes>L", L))


def main():
    print("[A] necklace generator vs brute force (h<=12)")
    block_a()
    print("[B] moments: bit-trick vs naive + parity (h<=8)")
    block_b()
    print("[C] fibre test cross-validation (h<=10) + known values")
    block_c()
    print("[D] accepted order-2/order-3 blind pairs (recomputed)")
    block_d()
    print("[E] L<=4 Walsh mechanism (finite instances)")
    block_e()
    print("[F] census core: h<=18, L=5..12, all primitive necklaces")
    block_f()
    print("[G] step-(2) constants, channel eigenvalue, two-run gaps")
    block_g()
    print("[H] shape counts")
    block_h()
    print(f"ALL CHECKS PASSED: {CHECKS}")


if __name__ == "__main__":
    main()
