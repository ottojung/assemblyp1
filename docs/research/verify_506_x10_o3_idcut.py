#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-idcut-506.md (#506 milestone 2).

Standard library only, exact integers (and exact rationals for the rank
computation), no randomness, no floating point in any decision.  The engine is
a bit-mask pair-count engine on the length-`2m` circle:
n_11(W, s) = popcount(W & rot(W, s)) for the binary mask W.

This verifier concerns ID-CUT,

    L_{q+rho}(q, rho, t) = -cut_t                         (quadratic forms,
                                                          modulo p_i^2 - p_i)

which is a CONJECTURE for all q (proved only for rho = 0, Theorem ID-CUT-0,
imported audited).  It is computed exactly on the full binary cube for q <= 9
(default) / q <= 11 (--deep), and the exact obstructions to a general proof
are computed exactly:

  * the middle k range at d = q is open: D-Q-COND requires min(k,G-k) <= q-1,
    so at (q,d,G,L,k) = (8,8,44,44,21), where min(k,G-k) = 21 >= q = 8,
    its proof does not apply; no bound on S0 that settles the whole middle
    range is proved, and the exact values at the witness are S0 = 4 at the
    instance's rho = 4 (so the reduction condition holds there) and S0 = 20
    at rho = 5 (the audited review's quoted value);
  * the same-instance G-DIFF-POS form is refuted exactly at
    (q,d,G,k) = (4,8,45,14), p = 0101: D_{G+q} - D_G = -4 != 0 = -cut_A;
  * the fixed-instance span certificate fails near G at
    (q,d,G,L,k) = (4,4,21,21,19): rank{E_s} = 3 < 4 = rank{E_s, cut_A};
  * END-JUNCTION is false off locus at (q,k,rho,s,p) = (2,1,1,1,01).

Blocks:
  A  ID-CUT identity L_{q+rho} = -cut_t as evaluation vectors on the cube
     (q <= 9 default, q <= 11 with --deep).
  B  rho = 0 case: L_s = -cut_t for s = q, 2q, 3q (q <= 8) (PROVED here from
     the audited Lemma E-RHO0; verified exactly).
  C  exact hit set of s -> (L_s == -cut_t) for s in [1, 4q] (q <= 6).
  D  exact least S0(q, rho, t) for t < q (q <= 7 default, q <= 8 deep);
     maxima 1,2,3,5,5,9,9 for q = 2..8.
  E  range arithmetic of the conditional closure of d = q from S0 <= 2q-1
     (q <= 200) and the exact witness that S0 <= 4q alone does not fit
     G = 5q+1 ((8,7,47,41)).
  F  middle k range at d = q (goal 2): at (8,8,44,44,21), rho = 44 mod 8 = 4,
     min(k,G-k) = 21 >= q = 8 so D-Q-COND's hypothesis fails; ID-CUT at
     middle k is not an instance (no cut_t matches, 240/256 at t = 5); the
     exact S0 values are 4 at rho = 4 (the instance's rho, so the direct
     reduction condition G >= S0+q+k actually holds there) and 20 at
     rho = 5 (the value quoted in the audited review).
  G  G-DIFF-POS same-instance refutation at (4,8,45,14), p = 0101.
  H  fixed-instance span rank failure at (4,4,21,21,19): rank{E_s} = 3 <
     4 = rank{E_s, cut_A} (R-O3S-5).
  M  --mutate: semantic mutations, each a wrong variant that must be caught.

Every reported count is asserted against a pinned table.  Every block failure
is fatal: `check` raises CheckError and `main` returns nonzero unless every
block passes.  Peak memory is well below 1.5 GB; default runtime is well under
20 minutes; longer runs are behind --deep / --mutate.
"""

import itertools
import sys
from math import gcd
from fractions import Fraction

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)

def words(q):
    return list(itertools.product((0, 1), repeat=q))

def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

def word_mask(seq):
    m = 0
    for i, b in enumerate(seq):
        if b:
            m |= 1 << i
    return m

def instance_masks(q, d, G, k, p):
    """The length-2m circular masks S = w+v+z and T = w+w of the normal form."""
    m = G + d
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    S = w + v + z
    T = w + w
    return word_mask(S), word_mask(T), 2 * m

def defects(q, d, G, k, p, smax):
    """D_s for s = 0..smax at one instance and one word p (exact integers)."""
    S, T, n = instance_masks(q, d, G, k, p)
    mask = (1 << n) - 1
    out = []
    for s in range(smax + 1):
        if s == 0:
            rs, rt = S, T
        else:
            rs = ((S >> s) | (S << (n - s))) & mask
            rt = ((T >> s) | (T << (n - s))) & mask
        out.append((S & rs).bit_count() - (T & rt).bit_count())
    return out

def limit_vectors(q, rho, k, smax):
    """Evaluation vector of (L_1, ..., L_smax) over the binary cube.

    L_s = D_{s+q} - D_s at d = q and any G = rho (mod q) with
    G >= smax+q+k; L_s is G- and d-independent (Lemma M-IND, Corollary L-IND,
    audited)."""
    check(q >= 2, "q >= 2")
    check(k >= 1, "k >= 1")
    check(0 <= rho < q, "rho in [0,q)")
    G = rho
    while G < smax + q + k:
        G += q
    check(G % q == rho, "G class")
    check(G >= smax + q + k, "G side condition")
    d = q
    out = []
    for p in words(q):
        D = defects(q, d, G, k, p, smax + q)
        out.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return tuple(out)

def cut_vector(q, t):
    return tuple(sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))
                 for p in words(q))

def neg(vec):
    return tuple(-v for v in vec)

def s0_exact(q, rho, t, smax):
    """Least S in [1, smax] with no primitive common zero of L_1..L_S, or None."""
    L = limit_vectors(q, rho, t, smax)
    ws = words(q)
    prim = [i for i, p in enumerate(ws) if minperiod(p) == q]
    for S in range(1, smax + 1):
        if all(any(L[i][s - 1] != 0 for s in range(1, S + 1)) for i in prim):
            return S
    return None

def hit_pred(q, rho, t, s):
    """Predicted set {s : L_s(q,rho,t) = -cut_t}: s = rho (mod q), s >= q+rho,
    plus s = rho when t <= rho (rho >= 1)."""
    check(1 <= s <= 4 * q, "hit range")
    main = (s % q == rho % q) and (s >= q + rho)
    small = (rho >= 1) and (t <= rho) and (s == rho)
    return main or small

# ---------------------------------------------------------------- ranks

def rational_rank(rows):
    """Exact rank over Q of a list of rational vectors (Gaussian elimination)."""
    mat = [[Fraction(v) for v in row] for row in rows]
    nrows = len(mat)
    ncols = len(mat[0]) if nrows else 0
    rank = 0
    col = 0
    while col < ncols and rank < nrows:
        piv = None
        for r in range(rank, nrows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            col += 1
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        pv = mat[rank][col]
        mat[rank] = [x / pv for x in mat[rank]]
        for r in range(nrows):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [a - factor * b for a, b in zip(mat[r], mat[rank])]
        rank += 1
        col += 1
    return rank

# ---------------------------------------------------------------- blocks

PINS = {
    "A_cases": 240,
    "A_coords": 59384,
    "A_deep_cases": 440,
    "A_deep_coords": 376824,
    "B_cases": 84,
    "B_coords": 9228,
    "C_cases": 1400,
    "C_coords": 62592,
    "C_hits": 260,
    "D_cases": 112,
    "D_maxima": (1, 2, 3, 5, 5, 9),
    "D_deep_cases": 168,
    "D_deep_maxima": (1, 2, 3, 5, 5, 9, 9),
    "E_checks": 18666200,
    "E_fourq_witness": (8, 7, 47, 41),
    # F: middle k range at d = q
    "F_witness": (8, 8, 44, 44, 21),
    "F_rho": 4,               # rho = G mod q = 44 mod 8
    "F_s0_rho4": 4,           # exact S0(8,4,21)
    "F_s0_rho5": 20,          # exact S0(8,5,21) -- the value quoted in the review
    "F_minkgk": 21,           # min(k, G-k) at the witness
    "F_mid_t5_mism": 240,      # mismatches L_12 vs -cut_5 out of 2^8
    "F_mid_min_mism": 230,     # min over t of the mismatches (no cut_t matches)
    # G: G-DIFF-POS same-instance refutation
    "G_ddiff": -4,
    "G_cut": 0,
    # H: fixed-instance span rank failure
    "H_rank_e": 3,
    "H_rank_ecut": 4,
}

def block_A(qmax, mutate=None):
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                s = q + rho
                if mutate == "A_s_q":
                    s = q
                if mutate == "A_cut_k":
                    target = neg(cut_vector(q, t))
                    other = neg(cut_vector(q, 1 + (t % (q - 1)) if q > 2 else 1))
                    if target == other:
                        continue
                else:
                    target = neg(cut_vector(q, t))
                L = limit_vectors(q, rho, t, s)
                got = tuple(v[s - 1] for v in L)
                if mutate == "A_k_plus_1":
                    L2 = limit_vectors(q, rho, (t % (q - 1)) + 1, s)
                    got = tuple(v[s - 1] for v in L2)
                cases += 1
                check(len(got) == 2 ** q, "A length")
                for a, b in zip(got, target):
                    coords += 1
                    check(a == b, f"A mismatch q={q} rho={rho} t={t} s={s}")
    return cases, coords

def block_B(qmax):
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        Lmin = 5 * q + 1          # least admissible L at d = q (G > 5q)
        for t in range(1, q):
            for s in (q, 2 * q, 3 * q):
                check(s <= Lmin - q, "B E-RHO0 range s <= L-q")
                L = limit_vectors(q, 0, t, s)
                got = tuple(v[s - 1] for v in L)
                target = neg(cut_vector(q, t))
                cases += 1
                for a, b in zip(got, target):
                    coords += 1
                    check(a == b, f"B mismatch q={q} t={t} s={s}")
    return cases, coords

def block_C(qmax):
    cases = 0
    coords = 0
    hits = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                L = limit_vectors(q, rho, t, 4 * q)
                target = neg(cut_vector(q, t))
                for s in range(1, 4 * q + 1):
                    cases += 1
                    got = tuple(v[s - 1] for v in L)
                    is_hit = got == target
                    coords += len(got)
                    check(is_hit == hit_pred(q, rho, t, s),
                          f"C hit-set mismatch q={q} rho={rho} t={t} s={s}")
                    if is_hit:
                        hits += 1
    return cases, coords, hits

def block_D(qmax):
    table = {}
    for q in range(2, qmax + 1):
        row = []
        for rho in range(q):
            for t in range(1, q):
                v = s0_exact(q, rho, t, 4 * q)
                check(v is not None, f"D no S0 q={q} rho={rho} t={t}")
                row.append(v)
        table[q] = tuple(row)
    maxima = tuple(max(table[q]) for q in range(2, qmax + 1))
    return sum(len(v) for v in table.values()), maxima, table

def block_E(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = 2 * q - 1          # would follow from L_{q+rho} = -cut_t
            for G in range(5 * q + 1, 12 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                if Lmin > G:
                    continue
                checks += 1
                check(G >= S0 + q + t, f"E G condition q={q} t={t} G={G}")
                check(S0 <= Lmin - q - 1, f"E L condition q={q} t={t} G={G}")
    # The 4q claim alone does NOT fit G = 5q+1 for every t: exact witness.
    q, t = 8, 7
    G = 5 * q + 1
    four = 4 * q
    check(G < four + q + t, "E 4q witness")
    return checks, (q, t, four + q + t, G)

def block_F():
    """Middle k range at d = q (goal 2): q <= k <= G-q, where neither the
    t = G-k < q reduction nor its complement (k < q) is structural.
    D-Q-COND requires min(k,G-k) <= q-1; at (8,8,44,44,21),
    min(k,G-k) = 21 >= q = 8, so its proof does not apply.  ID-CUT's statement
    is only about t < q; at middle k no cut_t matches (computed exactly).
    The exact S0 values are 4 at the instance's rho = 4 (so the direct
    LIMIT-REDUCTION condition G >= S0+q+k holds there) and 20 at rho = 5
    (the value quoted in the audited review, x10-o3-s0bound-506-review.md)."""
    q, d, G, L, k = 8, 8, 44, 44, 21
    rho = G % q
    check(q == d, "F d=q")
    check(G > 5 * q, "F admissible G>5q (m=52, 5m=260<264=6L)")
    check(q <= k <= G - q, "F middle range q <= k <= G-q")
    check(rho == PINS["F_rho"], f"F rho {rho}, expected 4")
    minkgk = min(k, G - k)
    check(minkgk >= q, "F D-Q-COND hypothesis min(k,G-k)<=q-1 fails")
    check(minkgk == PINS["F_minkgk"], f"F min(k,G-k) {minkgk}")
    # ID-CUT at middle k: no cut_t matches L_{q+rho}.
    s = q + rho
    Lvec = limit_vectors(q, rho, k, s)
    got = tuple(vv[s - 1] for vv in Lvec)
    mism = []
    for t in range(q):
        target = neg(cut_vector(q, t))
        mism.append(sum(1 for a, b in zip(got, target) if a != b))
    check(mism[k % q] == PINS["F_mid_t5_mism"],
          f"F mismatches at t=k mod q: {mism[k % q]}")
    check(min(mism) == PINS["F_mid_min_mism"],
          f"F least mismatches {min(mism)}, expected 230")
    check(all(x > 0 for x in mism), "F no cut_t matches at middle k")
    # Exact S0 values: 4 at the instance's rho, 20 at rho = 5.
    s0_rho4 = s0_exact(q, rho, k, 20)
    s0_rho5 = s0_exact(q, 5, k, 20)
    check(s0_rho4 == PINS["F_s0_rho4"], f"F S0(8,4,21) = {s0_rho4}")
    check(s0_rho5 == PINS["F_s0_rho5"], f"F S0(8,5,21) = {s0_rho5}")
    # The direct reduction condition at the instance's rho holds; at rho = 5
    # it fails (G < S0+q+k).
    red_rho4 = G >= s0_rho4 + q + k
    red_rho5 = G >= s0_rho5 + q + k
    check(red_rho4, "F reduction at rho=4 must hold (G=44 >= 33)")
    check(not red_rho5, "F reduction at rho=5 must fail (G=44 < 49)")
    return (q, d, G, L, k), rho, minkgk, s0_rho4, s0_rho5, (red_rho4, red_rho5)

def block_G():
    """G-DIFF-POS same-instance refutation at (q,d,G,k)=(4,8,45,14), p=0101.

    The audited kernel-lag identity compares D at lag G of instance G+q with
    D at lag G-q of instance G; the same-instance form D_{G+q}-D_G (both lags
    at the single instance G) is refuted exactly here: D_{G+q} - D_G = -4
    while cut_A = cut_{k mod q} = cut_2 = 0 (R-O3M-1)."""
    q, d, G, k = 4, 8, 45, 14
    p = (0, 1, 0, 1)           # 0101
    D = defects(q, d, G, k, p, G + q)   # D_s at the single instance G
    ddiff = D[G + q] - D[G]
    check(ddiff == PINS["G_ddiff"], f"G D_(G+q)-D_G = {ddiff}, expected -4")
    cutA = sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))
    check(cutA == PINS["G_cut"], f"G cut_A = {cutA}, expected 0")
    check(ddiff != cutA, "G same-instance form refuted: -4 != 0")
    return ddiff, cutA

def block_H():
    """Fixed-instance span rank failure at (q,d,G,L,k)=(4,4,21,21,19).

    R-O3S-5: cut_A is not in the span of the E_s at the instance;
    rank{E_s} = 3 < 4 = rank{E_s, cut_A} (computed exactly over Q from the
    definitional E_s = D_{s+q} - D_s on the 2^q-word cube)."""
    q, d, G, L, k = 4, 4, 21, 21, 19
    pw = words(q)
    rows = []
    for s in range(1, L - q):
        vec = []
        for p in pw:
            D = defects(q, d, G, k, p, s + q)
            vec.append(D[s + q] - D[s])
        rows.append(tuple(vec))
    cutA = cut_vector(q, k)
    rank_e = rational_rank(rows)
    rank_ecut = rational_rank(rows + [cutA])
    check(rank_e == PINS["H_rank_e"], f"H rank{{E_s}} = {rank_e}, expected 3")
    check(rank_ecut == PINS["H_rank_ecut"],
          f"H rank{{E_s,cut_A}} = {rank_ecut}, expected 4")
    check(rank_e < rank_ecut, "H span failure: cut_A not in span{E_s}")
    return rank_e, rank_ecut

# ---------------------------------------------------------------- mutations

def mutations():
    """Each mutation is a wrong variant that must be detected: the function
    asserts the mutated (false) conclusion and must raise CheckError."""
    caught = []
    total = []

    def expect_caught(name, fn):
        total.append(name)
        try:
            fn()
        except CheckError:
            caught.append(name)
            return
        raise CheckError(f"mutation {name} survived")

    # m1: use s = q instead of s = q+rho (at q=7, rho=3, t=5: L_7 != -cut_5).
    def m1():
        q, rho, t, s = 7, 3, 5, 7
        got = tuple(v[s - 1] for v in limit_vectors(q, rho, t, s))
        check(got == neg(cut_vector(q, t)), "m1 mutated identity")
    expect_caught("m1_s_q", m1)

    # m2: cut_1 instead of cut_t (q=5, rho=1, t=2, s=6).
    def m2():
        q, rho, t, s = 5, 1, 2, 6
        got = tuple(v[s - 1] for v in limit_vectors(q, rho, t, s))
        check(got == neg(cut_vector(q, t)), "m2 true identity")
        check(got == neg(cut_vector(q, 1)), "m2 mutated identity")
    expect_caught("m2_cut_1", m2)

    # m3: limit form at k+1 (q=4, rho=1, t=1, s=5).
    def m3():
        q, rho, t, s = 4, 1, 1, 5
        got = tuple(v[s - 1] for v in limit_vectors(q, rho, t + 1, s))
        check(got == neg(cut_vector(q, t)), "m3 mutated identity")
    expect_caught("m3_k_plus_1", m3)

    # m4: primitive filter dropped in the S0 scan.
    def m4():
        q, rho, t = 4, 1, 2
        L = limit_vectors(q, rho, t, 4 * q)
        ws = words(q)
        sep = None
        for S in range(1, 4 * q + 1):
            zero = [i for i in range(len(ws))
                    if all(L[i][s - 1] == 0 for s in range(1, S + 1))]
            if not zero:
                sep = S
                break
        check(sep is not None, "m4 mutated separator exists")
    expect_caught("m4_no_primitive_filter", m4)

    # m5: the middle-k range wrongly claimed covered by D-Q-COND
    # (min(k,G-k)<=q-1) at a witness where min(k,G-k)>=q.
    def m5():
        q, d, G, L, k = 8, 8, 44, 44, 21
        check(min(k, G - k) <= q - 1, "m5 mutated middle-k covered")
    expect_caught("m5_middle_k_covered", m5)

    # m6: G-DIFF-POS same-instance form holds (it is refuted).
    def m6():
        q, d, G, k = 4, 8, 45, 14
        p = (0, 1, 0, 1)
        D = defects(q, d, G, k, p, G + q)
        check(D[G + q] - D[G] == 0, "m6 mutated G-DIFF-POS holds")
    expect_caught("m6_gdiff_pos", m6)

    # m7: the span certificate holds (it fails).
    def m7():
        q, d, G, L, k = 4, 4, 21, 21, 19
        pw = words(q)
        rows = []
        for s in range(1, L - q):
            vec = []
            for p in pw:
                D = defects(q, d, G, k, p, s + q)
                vec.append(D[s + q] - D[s])
            rows.append(tuple(vec))
        cutA = cut_vector(q, k)
        check(rational_rank(rows) == rational_rank(rows + [cutA]),
              "m7 mutated span holds")
    expect_caught("m7_span_holds", m7)

    # m8: the S0 <= 4q claim closes every admissible instance.
    def m8():
        q, t = 8, 7
        G = 5 * q + 1
        check(G >= 4 * q + q + t, "m8 mutated range")
    expect_caught("m8_four_q_range", m8)

    return caught, total

# ---------------------------------------------------------------- main

def main(argv):
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    pins = dict(PINS)

    if mutate:
        caught, total = mutations()
        check(len(caught) == len(total) and len(total) == 8,
              f"M caught {len(caught)}/{len(total)}")
        print(f"M: {len(caught)}/{len(total)} semantic mutations caught")
        print("OK")
        return 0

    qmaxA = 11 if deep else 9
    cases, coords = block_A(qmaxA)
    if deep:
        check(cases == pins["A_deep_cases"], f"A cases {cases}")
        check(coords == pins["A_deep_coords"], f"A coords {coords}")
    else:
        check(cases == pins["A_cases"], f"A cases {cases}")
        check(coords == pins["A_coords"], f"A coords {coords}")
    print(f"A: {cases} cases, {coords} coordinates, L_(q+rho) = -cut_t")

    cases, coords = block_B(8)
    check(cases == pins["B_cases"], f"B cases {cases}")
    check(coords == pins["B_coords"], f"B coords {coords}")
    print(f"B: {cases} cases, {coords} coordinates, rho = 0 case")

    cases, coords, hits = block_C(6)
    check(cases == pins["C_cases"], f"C cases {cases}")
    check(coords == pins["C_coords"], f"C coords {coords}")
    check(hits == pins["C_hits"], f"C hits {hits}")
    print(f"C: {cases} lags, {hits} hits, exact hit set")

    qmaxD = 8 if deep else 7
    n, maxima, table = block_D(qmaxD)
    if deep:
        check(n == pins["D_deep_cases"], f"D cases {n}")
        check(maxima == pins["D_deep_maxima"], f"D maxima {maxima}")
    else:
        check(n == pins["D_cases"], f"D cases {n}")
        check(maxima == pins["D_maxima"], f"D maxima {maxima}")
    print(f"D: {n} S0 values, maxima {maxima}")

    checks, witness = block_E(200)
    check(checks == pins["E_checks"], f"E checks {checks}")
    check(witness == pins["E_fourq_witness"], f"E witness {witness}")
    print(f"E: {checks} range checks, 4q witness {witness}")

    witness, rho, minkgk, s0_rho4, s0_rho5, reds = block_F()
    check(witness == pins["F_witness"], f"F witness {witness}")
    check(rho == pins["F_rho"], f"F rho {rho}")
    check(minkgk == pins["F_minkgk"], f"F min(k,G-k) {minkgk}")
    check(s0_rho4 == pins["F_s0_rho4"], f"F S0 rho4 {s0_rho4}")
    check(s0_rho5 == pins["F_s0_rho5"], f"F S0 rho5 {s0_rho5}")
    print(f"F: witness {witness}, rho={rho}, min(k,G-k)={minkgk}>=q, "
          f"S0(rho=4)={s0_rho4} (reduction holds {reds[0]}), "
          f"S0(rho=5)={s0_rho5} (reduction holds {reds[1]})")

    ddiff, cutA = block_G()
    check(ddiff == pins["G_ddiff"], f"G ddiff {ddiff}")
    check(cutA == pins["G_cut"], f"G cutA {cutA}")
    print(f"G: D_(G+q)-D_G = {ddiff}, cut_A = {cutA}, same-instance form refuted")

    rank_e, rank_ecut = block_H()
    check(rank_e == pins["H_rank_e"], f"H rank_e {rank_e}")
    check(rank_ecut == pins["H_rank_ecut"], f"H rank_ecut {rank_ecut}")
    print(f"H: rank{{E_s}} = {rank_e}, rank{{E_s,cut_A}} = {rank_ecut}, span fails")

    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
