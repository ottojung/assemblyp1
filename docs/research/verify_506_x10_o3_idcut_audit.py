#!/usr/bin/env python3
"""Independent exact audit verifier for docs/research/x10-o3-idcut-506.md (#506).

Written from scratch for the audit of the O3 ID-CUT packet; it shares no code
with docs/research/verify_506_x10_o3_idcut.py.  Standard library only, exact
integers (exact rationals only for the rank), no randomness, no floating
point in any decision.

Engine (different from the packet's rotation/popcount engine): for a binary
sequence W of length n, n_11(W,s) = sum_i W_i W_{i+s} is the coefficient of
x^s in the group-ring product A(x) A(x^-1) mod (x^n - 1).  It is computed by
one exact big-integer multiplication with base B = 2^8 (n < 256 here, so the
linear coefficients are < B and there are no carries), then reading the
digits of the product.

Blocks (every count is pinned and asserted; every block failure is fatal):

  A  ID-CUT identity L_{q+rho}(q,rho,t) = -cut_t on the full binary cube,
     q = 2..9 (q = 2..11 with --deep): 240/59384 (440/376824) coordinates.
  B  rho = 0 slice at s = q, 2q, 3q, 4q for q <= 8 (the packet checks 3q).
  C  exact hit set of s -> (L_s == -cut_t) for s in [1,4q], q <= 6:
     1400 lags, 62592 coordinates, 260 hits.
  D  exact S0(q,rho,t) table for t < q, q <= 7 (q <= 8 with --deep), pinned
     entry by entry, maxima 1,2,3,5,5,9,9, and S0 <= q+rho in every case.
  E  the range arithmetic of D-Q-COND for q <= 200, t < q,
     G in [5q+1,12q]: 18,666,200 checks, and the 4q witness (8,7,47,41).
  F  the middle-k witness (8,8,44,44,21): admissibility, non-orbit, rho = 4,
     min(k,G-k) = 21 >= q, mismatch profile against every cut_t
     (240 at t = 5, minimum 230 at t = 2,6), S0(8,4,21) = 4 and
     S0(8,5,21) = 20, and the two reduction conditions.
  G  G-DIFF-POS same-instance refutation at (4,8,45,14), p = 0101:
     D_{G+q} - D_G = -4 != 0 = cut_A.
  H  fixed-instance span failure at (4,4,21,21,19): exact ranks 3 < 4.
  I  (G,d)-independence spot check of L_s: same value at G and G+q and at
     d = q and d = 2q for every rho, t < q, q <= 5 (the property imported
     from M-IND / L-IND).

--packet-mutations additionally runs the packet verifier on mutated copies
(statement-level mutations included) and asserts the pinned outcome of each:
the audit's mutation table in x10-o3-idcut-506-review.md.
"""

import argparse
import itertools
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = HERE / "verify_506_x10_o3_idcut.py"


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


# ---------------------------------------------------------------- engine

def auto_corr(seq):
    """Circular autocorrelation c[s] = #{i : seq[i] = seq[i+s] = 1}, exact."""
    n = len(seq)
    check(n < 256, "engine base: n < 256")
    left = int.from_bytes(bytes(seq), "little")
    rev = bytes([seq[0]]) + bytes(reversed(seq[1:])) if n > 1 else bytes(seq)
    right = int.from_bytes(rev, "little")
    prod = left * right
    digits = prod.to_bytes(2 * n, "little")
    out = []
    for s in range(n):
        value = digits[s]
        if s + n < 2 * n:
            value += digits[s + n]
        out.append(value)
    return out


def defects(q, d, G, k, p, smax):
    """D_0..D_smax at one instance (S = w+v+z, T = w+w) for one word p."""
    m = G + d
    pattern = bytes(p)
    w = (pattern * ((m + q - 1) // q))[:m]
    prefix = w[:G]
    z = prefix[k:] + prefix[:k] if G else b""
    S = w + w[G:m] + z
    T = w + w
    corr_s = auto_corr(S)
    corr_t = auto_corr(T)
    return [corr_s[s] - corr_t[s] for s in range(smax + 1)]


def words(q):
    return list(itertools.product((0, 1), repeat=q))


def min_period(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q


def cut(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))


def cut_vec(q, t):
    return tuple(cut(p, t) for p in words(q))


def limit_vec(q, rho, k, smax, d=None, G=None):
    """(L_1..L_smax) for every binary q-word at one admissible G (and d)."""
    check(q >= 2 and k >= 1 and 0 <= rho < q, "limit arguments")
    if d is None:
        d = q
    if G is None:
        G = rho
        while G < smax + q + k:
            G += q
    check(G % q == rho, "G residue")
    check(G >= smax + q + k, "G side condition")
    out = []
    for p in words(q):
        D = defects(q, d, G, k, p, smax + q)
        out.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return tuple(out)


def s0_exact(q, rho, k, cap):
    """Least S with no primitive common zero of L_1..L_S (max first nonzero)."""
    L = limit_vec(q, rho, k, cap)
    best = 0
    for i, p in enumerate(words(q)):
        if min_period(p) != q:
            continue
        first = next((s for s in range(1, cap + 1) if L[i][s - 1] != 0), None)
        if first is None:
            return None
        if first > best:
            best = first
    return best


def rational_rank(rows):
    """Exact rank over Q (Gaussian elimination, exact Fractions)."""
    mat = [[Fraction(v) for v in row] for row in rows]
    nrows = len(mat)
    ncols = len(mat[0]) if nrows else 0
    rank = 0
    col = 0
    while col < ncols and rank < nrows:
        pivot = next((r for r in range(rank, nrows) if mat[r][col] != 0), None)
        if pivot is None:
            col += 1
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        value = mat[rank][col]
        mat[rank] = [x / value for x in mat[rank]]
        for r in range(nrows):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [a - factor * b for a, b in zip(mat[r], mat[rank])]
        rank += 1
        col += 1
    return rank


# ---------------------------------------------------------------- pins

PINS = {
    "A_cases": 240,
    "A_coords": 59384,
    "A_deep_cases": 440,
    "A_deep_coords": 376824,
    "B_cases": 112,
    "B_coords": 12304,
    "B2_cases": 15,
    "B2_coords": 372,
    "C_cases": 1400,
    "C_coords": 62592,
    "C_hits": 260,
    "D_cases": 112,
    "D_deep_cases": 168,
    "D_maxima": (1, 2, 3, 5, 5, 9, 9),
    "E_checks": 18666200,
    "E_fourq_witness": (8, 7, 47, 41),
    "F_witness": (8, 8, 44, 44, 21),
    "F_rho": 4,
    "F_minkgk": 21,
    "F_mism_t5": 240,
    "F_mism_min": 230,
    "F_mism_argmin": (2, 6),
    "F_s0_rho4": 4,
    "F_s0_rho5": 20,
    "F_s0_rho4_t": 4,
    "G_ddiff": -4,
    "G_cut": 0,
    "H_rank_e": 3,
    "H_rank_ecut": 4,
    "I_coord_comparisons": 1776,
}

# Exact S0(q,rho,t) table for q = 2..8, t < q, rho in [0,q) (rho-major,
# t-minor).  Computed by this independent engine; identical entry by entry
# to the packet verifier's table.
S0_TABLE = {
    2: (1, 1),
    3: (1, 1, 1, 1, 1, 2),
    4: (2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 3),
    5: (2, 2, 2, 2, 1, 1, 5, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4),
    6: (3, 2, 3, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3,
        3, 2, 1, 4, 4, 4, 3, 2, 3, 5),
    7: (3, 3, 3, 3, 3, 3, 1, 1, 1, 7, 7, 1, 2, 2, 2, 2, 2, 2, 3, 3,
        3, 3, 9, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5,
        5, 6),
    8: (4, 4, 4, 4, 4, 4, 4, 1, 1, 8, 1, 1, 5, 1, 2, 2, 2, 2, 9, 2,
        2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 1, 5,
        5, 5, 5, 4, 5, 2, 5, 6, 6, 6, 5, 6, 3, 6, 5, 7),
}


# ---------------------------------------------------------------- blocks

def block_A(qmax):
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                s = q + rho
                got = tuple(v[s - 1] for v in limit_vec(q, rho, t, s))
                target = tuple(-x for x in cut_vec(q, t))
                cases += 1
                check(len(got) == 2 ** q, "A length")
                for a, b in zip(got, target):
                    coords += 1
                    check(a == b, f"A mismatch q={q} rho={rho} t={t}")
    return cases, coords


def block_B(qmax):
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            for s in (q, 2 * q, 3 * q, 4 * q):
                got = tuple(v[s - 1] for v in limit_vec(q, 0, t, s))
                target = tuple(-x for x in cut_vec(q, t))
                cases += 1
                for a, b in zip(got, target):
                    coords += 1
                    check(a == b, f"B mismatch q={q} t={t} s={s}")
    return cases, coords


def block_B2(qmax):
    """ID-CUT-0 (rho = 0) outside the t < q slice: k >= q (k = q, q+1, 2q+1)."""
    cases = 0
    coords = 0
    for q in range(2, qmax + 1):
        for k in (q, q + 1, 2 * q + 1):
            s = q
            got = tuple(v[s - 1] for v in limit_vec(q, 0, k, s))
            target = tuple(-x for x in cut_vec(q, k))
            cases += 1
            for a, b in zip(got, target):
                coords += 1
                check(a == b, f"B2 mismatch q={q} k={k} s={s}")
    return cases, coords


def hit_pred(q, rho, t, s):
    main = (s % q == rho) and (s >= q + rho)
    small = (rho >= 1) and (t <= rho) and (s == rho)
    return main or small


def block_C(qmax):
    cases = 0
    coords = 0
    hits = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                L = limit_vec(q, rho, t, 4 * q)
                target = tuple(-x for x in cut_vec(q, t))
                for s in range(1, 4 * q + 1):
                    got = tuple(v[s - 1] for v in L)
                    is_hit = got == target
                    cases += 1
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
                row.append(s0_exact(q, rho, t, 4 * q))
        table[q] = tuple(row)
    n = sum(len(v) for v in table.values())
    maxima = tuple(max(table[q]) for q in range(2, qmax + 1))
    for q, row in table.items():
        check(row == S0_TABLE[q][:len(row)], f"D table mismatch q={q}")
    # ID-CUT would give S0 <= q+rho; a computed failure would refute ID-CUT.
    for q, row in table.items():
        pos = 0
        for rho in range(q):
            for t in range(1, q):
                check(row[pos] <= q + rho,
                      f"D S0 > q+rho at q={q} rho={rho} t={t}")
                pos += 1
    return n, maxima


def block_E(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = 2 * q - 1
            for G in range(5 * q + 1, 12 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                check(Lmin <= G, "E Lmin <= G")
                checks += 1
                check(G >= S0 + q + t, f"E G condition q={q} t={t} G={G}")
                check(S0 <= Lmin - q - 1, f"E L condition q={q} t={t} G={G}")
    q, t = 8, 7
    G = 5 * q + 1
    four = 4 * q
    check(G < four + q + t, "E 4q witness")
    return checks, (q, t, four + q + t, G)


def block_F():
    q, d, G, L, k = 8, 8, 44, 44, 21
    m = G + d
    check(5 * m < 6 * L, "F admissible 5m < 6L")
    check(L <= G, "F G >= L")
    check(q % q == 0 and k % q != 0 and (G - k) % q != 0, "F non-orbit")
    rho = G % q
    check(rho == 4, f"F rho {rho}")
    minkgk = min(k, G - k)
    check(minkgk == 21 and minkgk >= q, "F middle range min(k,G-k) >= q")
    check(q <= k <= G - q, "F q <= k <= G-q")
    got = tuple(v[q + rho - 1] for v in limit_vec(q, rho, k, q + rho))
    mism = []
    for t in range(q):
        target = tuple(-x for x in cut_vec(q, t))
        mism.append(sum(1 for a, b in zip(got, target) if a != b))
    check(mism[k % q] == PINS["F_mism_t5"], f"F mism at t=k mod q {mism[k % q]}")
    check(min(mism) == PINS["F_mism_min"], f"F mism min {min(mism)}")
    check(tuple(t for t in range(q) if mism[t] == min(mism))
          == PINS["F_mism_argmin"], "F mism argmin")
    check(all(x > 0 for x in mism), "F no cut_t matches at middle k")
    s0_rho4 = s0_exact(q, rho, k, 20)
    s0_rho5 = s0_exact(q, 5, k, 20)
    check(s0_rho4 == PINS["F_s0_rho4"], f"F S0(8,4,21) {s0_rho4}")
    check(s0_rho5 == PINS["F_s0_rho5"], f"F S0(8,5,21) {s0_rho5}")
    red4 = G >= s0_rho4 + q + k
    red5 = G >= s0_rho5 + q + k
    check(red4, "F reduction at rho=4 holds (44 >= 33)")
    check(not red5, "F reduction at rho=5 fails (44 < 49)")
    # The REFL route at the instance's own rho: t = G-k = 23.
    s0_rho4_t = s0_exact(q, rho, G - k, 20)
    check(s0_rho4_t == PINS["F_s0_rho4_t"], f"F S0(8,4,23) {s0_rho4_t}")
    red4_t = G >= s0_rho4_t + q + (G - k)
    check(red4_t, "F t-route at rho=4 holds (44 >= 35)")
    return ((q, d, G, L, k), rho, minkgk, s0_rho4, s0_rho5,
            (red4, red5), s0_rho4_t, red4_t)


def block_G():
    q, d, G, k = 4, 8, 45, 14
    p = (0, 1, 0, 1)
    D = defects(q, d, G, k, p, G + q)
    ddiff = D[G + q] - D[G]
    cut_a = cut(p, k % q)
    check(ddiff == PINS["G_ddiff"], f"G D_(G+q)-D_G = {ddiff}")
    check(cut_a == PINS["G_cut"], f"G cut_A = {cut_a}")
    check(ddiff != cut_a, "G same-instance form is refuted")
    return ddiff, cut_a


def block_H():
    q, d, G, L, k = 4, 4, 21, 21, 19
    pw = words(q)
    rows = []
    for s in range(1, L - q):
        vec = []
        for p in pw:
            D = defects(q, d, G, k, p, s + q)
            vec.append(D[s + q] - D[s])
        rows.append(tuple(vec))
    cut_a = tuple(cut(p, k) for p in pw)
    rank_e = rational_rank(rows)
    rank_ecut = rational_rank(rows + [cut_a])
    check(rank_e == PINS["H_rank_e"], f"H rank E = {rank_e}")
    check(rank_ecut == PINS["H_rank_ecut"], f"H rank E,cut = {rank_ecut}")
    check(rank_e < rank_ecut, "H cut_A is not in span{E_s}")
    return rank_e, rank_ecut


def block_I(qmax):
    """L_s is (G,d)-free (M-IND / L-IND): spot-check both invariances."""
    comparisons = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                s = q + rho
                base = limit_vec(q, rho, t, s)
                G = rho
                while G < s + q + t:
                    G += q
                shifted = limit_vec(q, rho, t, s, G=G + q)
                check(base == shifted, f"I G-independence q={q} rho={rho} t={t}")
                doubled = limit_vec(q, rho, t, s, d=2 * q, G=G + q)
                check(base == doubled, f"I d-independence q={q} rho={rho} t={t}")
                comparisons += 2 * len(base)
    return comparisons


# ---------------------------------------------------------------- packet mutations

# (name, exact old text, exact new text, expected outcome, level)
# "caught" = the mutated packet verifier exits nonzero; "survives" = it still
# prints OK.  Statement-level mutations are marked in the review's table.
PACKET_MUTATIONS = [
    ("A_s_q", "                s = q + rho\n                if mutate",
     "                s = q\n                if mutate", "caught"),
    ("A_cut_sign", "                else:\n                    target = neg(cut_vector(q, t))",
     "                else:\n                    target = cut_vector(q, t)", "caught"),
    ("A_rotate_k1", "    z = [P[(i + k) % G] for i in range(G)]",
     "    z = [P[(i + k + 1) % G] for i in range(G)]", "caught"),
    ("A_T_reversed", "    T = w + w\n    return word_mask(S)",
     "    T = w + w[::-1]\n    return word_mask(S)", "caught"),
    ("A_G_step_2q", "    while G < smax + q + k:\n        G += q",
     "    while G < smax + q + k:\n        G += 2 * q", "survives"),
    ("A_check_removed", "                    check(a == b, f\"A mismatch q={q} rho={rho} t={t} s={s}\")",
     "                    pass", "survives"),
    ("B_three_to_two", "            for s in (q, 2 * q, 3 * q):",
     "            for s in (q, 2 * q):", "caught"),
    ("C_s_range", "        for s in range(1, 4 * q + 1):",
     "        for s in range(1, 4 * q):", "caught"),
    ("C_hit_t_lt", "    small = (rho >= 1) and (t <= rho) and (s == rho)",
     "    small = (rho >= 1) and (t < rho) and (s == rho)", "caught"),
    ("D_S_from_2", "    for S in range(1, smax + 1):", "    for S in range(2, smax + 1):",
     "caught"),
    ("E_G_range", "            for G in range(5 * q + 1, 12 * q + 1):",
     "            for G in range(5 * q + 2, 12 * q + 1):", "caught"),
    ("E_S0_2q", "            S0 = 2 * q - 1", "            S0 = 2 * q", "survives"),
    ("F_mink_weak", "    check(minkgk >= q, \"F D-Q-COND hypothesis min(k,G-k)<=q-1 fails\")",
     "    check(minkgk >= q - 1, \"F D-Q-COND hypothesis min(k,G-k)<=q-1 fails\")",
     "survives"),
    ("F_witness_k20", "    q, d, G, L, k = 8, 8, 44, 44, 21\n    rho = G % q",
     "    q, d, G, L, k = 8, 8, 44, 44, 20\n    rho = G % q", "caught"),
    ("G_sign", "    ddiff = D[G + q] - D[G]", "    ddiff = D[G] - D[G + q]",
     "caught"),
    ("H_short_rows", "        for s in range(1, L - q):", "        for s in range(1, 10):",
     "survives"),
    ("H_check_removed", "    check(rank_e < rank_ecut, \"H span failure: cut_A not in span{E_s}\")",
     "    pass", "survives"),
]


def run_packet_mutations():
    source = PACKET.read_text()
    outcomes = []
    with tempfile.TemporaryDirectory() as tmp:
        for name, old, new, expected in PACKET_MUTATIONS:
            check(source.count(old) == 1, f"mutation {name}: old text not unique")
            mutated = source.replace(old, new)
            path = Path(tmp) / (name + ".py")
            path.write_text(mutated)
            proc = subprocess.run([sys.executable, str(path)],
                                  capture_output=True, text=True, timeout=1800)
            got = "survives" if proc.returncode == 0 else "caught"
            check(got == expected,
                  f"mutation {name}: expected {expected}, got {got}")
            outcomes.append((name, got))
    return outcomes


# ---------------------------------------------------------------- main

def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--packet-mutations", action="store_true")
    args = parser.parse_args(argv)

    if args.packet_mutations:
        outcomes = run_packet_mutations()
        caught = sum(1 for _, o in outcomes if o == "caught")
        print(f"M: {caught}/{len(outcomes)} packet mutations caught, "
              f"{len(outcomes) - caught} pinned survivors")
        print("OK")
        return 0

    qmax_a = 11 if args.deep else 9
    cases, coords = block_A(qmax_a)
    if args.deep:
        check(cases == PINS["A_deep_cases"], f"A cases {cases}")
        check(coords == PINS["A_deep_coords"], f"A coords {coords}")
    else:
        check(cases == PINS["A_cases"], f"A cases {cases}")
        check(coords == PINS["A_coords"], f"A coords {coords}")
    print(f"A: {cases} cases, {coords} coordinates, ID-CUT on the cube")

    cases, coords = block_B(8)
    check(cases == PINS["B_cases"], f"B cases {cases}")
    check(coords == PINS["B_coords"], f"B coords {coords}")
    print(f"B: {cases} cases, {coords} coordinates, rho = 0 slice (4 s values)")

    cases, coords = block_B2(6)
    check(cases == PINS["B2_cases"], f"B2 cases {cases}")
    check(coords == PINS["B2_coords"], f"B2 coords {coords}")
    print(f"B2: {cases} cases, {coords} coordinates, rho = 0 with k >= q")

    cases, coords, hits = block_C(6)
    check(cases == PINS["C_cases"], f"C cases {cases}")
    check(coords == PINS["C_coords"], f"C coords {coords}")
    check(hits == PINS["C_hits"], f"C hits {hits}")
    print(f"C: {cases} lags, {coords} coordinates, {hits} hits, exact hit set")

    qmax_d = 8 if args.deep else 7
    n, maxima = block_D(qmax_d)
    check(n == (PINS["D_deep_cases"] if args.deep else PINS["D_cases"]),
          f"D cases {n}")
    check(maxima == PINS["D_maxima"][:qmax_d - 1], f"D maxima {maxima}")
    print(f"D: {n} S0 values, maxima {maxima}, full table pinned")

    checks, witness = block_E(200)
    check(checks == PINS["E_checks"], f"E checks {checks}")
    check(witness == PINS["E_fourq_witness"], f"E witness {witness}")
    print(f"E: {checks} range checks, 4q witness {witness}")

    witness, rho, minkgk, s0_4, s0_5, reds, s0_4t, red4t = block_F()
    check(witness == PINS["F_witness"] and rho == PINS["F_rho"], "F witness")
    check(minkgk == PINS["F_minkgk"], f"F min(k,G-k) {minkgk}")
    check(s0_4 == PINS["F_s0_rho4"] and s0_5 == PINS["F_s0_rho5"], "F S0")
    print(f"F: witness {witness}, rho={rho}, min(k,G-k)={minkgk}>=q, "
          f"S0(rho=4)={s0_4} (reduction {reds[0]}), "
          f"S0(rho=5)={s0_5} (reduction {reds[1]}), "
          f"S0(rho=4,t=23)={s0_4t} (t-route {red4t})")

    ddiff, cut_a = block_G()
    check(ddiff == PINS["G_ddiff"] and cut_a == PINS["G_cut"], "G pins")
    print(f"G: D_(G+q)-D_G = {ddiff}, cut_A = {cut_a}, same-instance refuted")

    rank_e, rank_ecut = block_H()
    check(rank_e == PINS["H_rank_e"] and rank_ecut == PINS["H_rank_ecut"], "H pins")
    print(f"H: rank{{E_s}} = {rank_e} < {rank_ecut} = rank{{E_s,cut_A}}")

    comparisons = block_I(5)
    check(comparisons == PINS["I_coord_comparisons"], f"I comparisons {comparisons}")
    print(f"I: {comparisons} coordinate comparisons, (G,d)-independence")

    print("OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
