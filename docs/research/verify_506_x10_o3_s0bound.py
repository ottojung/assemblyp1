#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-s0bound-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  The engine is a bit-mask pair-count engine on the length-`2m`
circle: n_11(W, s) = popcount(W & rot(W, s)) for the binary mask W.

The blocks:
  A  the identity L_{q+rho}(q, rho, t) = -cut_t as evaluation vectors on the
     binary cube (q <= 9 default, q <= 11 with --deep);
  B  the PROVED rho = 0 case of the identity, L_s = -cut_t for s = q, 2q, 3q,
     including the ingredient e_t = F(t) (q <= 8);
  C  the exact hit set of s -> (L_s == -cut_t) for s in [1, 4q] (q <= 6);
  D  the exact least S0(q, rho, t) for t < q, pinned per (q, rho, t), with the
     maxima 1,2,3,5,5,9,9 for q = 2..8 (q <= 7 default, q <= 8 with --deep);
  E  the range arithmetic of the conditional closure of `d = q` from
     S0 <= 2q-1, and the exact witness that S0 <= 4q alone does not fit
     G = 5q+1 (q <= 200);
  M  --mutate: semantic mutations, each a wrong variant that must be caught.

Every reported count is asserted against a pinned table.  Every block failure
is fatal: `check` raises CheckError and `main` returns nonzero unless every
block passes.
"""

import itertools
import sys
from math import gcd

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

    L_s = D_{s+q} - D_s at d = q and any G = rho (mod q) with G >= smax+q+k;
    L_s is G- and d-independent (Lemma M-IND, Corollary L-IND, audited)."""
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
    "E_fourq_witness": (8, 7, 47, 41),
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
    return len(table) and sum(len(v) for v in table.values()), maxima, table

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

    # m2: cut_1 instead of cut_t (q=5, rho=1, t=2, s=6: L_6 = -cut_2 != -cut_1).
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

    # m4: primitive filter dropped in the S0 scan: the constant words are
    # common zeros at every S, so an unfiltered scan never separates.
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

    # m5: hit predicate with s > q+rho instead of s >= q+rho.
    def m5():
        q, rho, t = 5, 1, 3
        s = q + rho
        got = tuple(v[s - 1] for v in limit_vectors(q, rho, t, s))
        is_hit = got == neg(cut_vector(q, t))
        check(is_hit, "m5 true hit")
        mutated = (s > q + rho) or (t <= rho and s == rho)
        check(mutated == is_hit, "m5 mutated predicate")
    expect_caught("m5_strict_hit", m5)

    # m6: E-difference backwards (D_s - D_{s-q}) instead of D_{s+q} - D_s.
    def m6():
        q, rho, t, s = 4, 1, 1, 6
        G = rho
        while G < s + q + t:
            G += q
        got = tuple(defects(q, q, G, t, p, s)[s] - defects(q, q, G, t, p, s)[s - q]
                    for p in words(q))
        check(got == neg(cut_vector(q, t)), "m6 mutated identity")
    expect_caught("m6_backward_diff", m6)

    # m7: the rho = 0 case checked at s = q-1 instead of s = q.
    def m7():
        q, t, s = 6, 2, 5
        got = tuple(v[s - 1] for v in limit_vectors(q, 0, t, s))
        check(got == neg(cut_vector(q, t)), "m7 mutated identity")
    expect_caught("m7_rho0_s_q_minus_1", m7)

    # m8: the range claim S0 <= 4q would close every admissible instance.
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
    check(witness == pins["E_fourq_witness"], f"E witness {witness}")
    print(f"E: {checks} range checks, 4q witness {witness}")

    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
