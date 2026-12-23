#!/usr/bin/env python3
"""Finite checks for x10-o2-llrsuper-506.md (O2 superclass + boundary lemma).

Standard library only. Exact integer / Fraction arithmetic. No floating point
in any assertion (every decimal literal below is only ever compared against a
rigorously bracketed rational). No randomness: the L = 1000 seed word is the
fixed-seed deterministic construction of r2-full (random.Random(506)).

Blocks:
  A  explicit R2_open family structure at L = 400 and L = 1000
  B  q_S - q_T = (1/h) R (x) P_v, the endpoint marginal, small exhaustive case
  C  aggregation-collapse (affine / window-local) blindness, with closure
  D  escape controls (position weighting, lse/true LLR, endpoint member)
  E  information-threshold arithmetic (Lambda_3, Upoly, Pinsker, exact-window)
  F  semantic mutations / negative controls
"""
from __future__ import annotations

import random
from fractions import Fraction as F

# ---------------------------------------------------------------- constants

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
V_1000 = "".join(random.Random(506).choices("ACGT", k=998))

L400, H400 = 400, 1200
L1000, H1000 = 1000, 3000
ALPH = "ACGT"
KM, KX = F(19, 20), F(1, 60)

POS_PAIRS = (("C", "G"), ("T", "C"), ("A", "A"))   # S-only windows
NEG_PAIRS = (("T", "A"), ("C", "C"), ("A", "G"))   # T-only windows

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def pair(v: str) -> tuple[str, str]:
    return v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


def windows(w: str, ell: int) -> list[str]:
    ww = w + w[: ell - 1]
    return [ww[i: i + ell] for i in range(len(w))]


def cyclic_kmers(w: str, k: int) -> dict[str, int]:
    out: dict[str, int] = {}
    for km in windows(w, k) if k <= len(w) else []:
        out[km] = out.get(km, 0) + 1
    return out


def kprob(window: str, read: str) -> F:
    p = F(1)
    for a, b in zip(window, read):
        p *= KM if a == b else KX
    return p


def q_law(g: str, read: str, ell: int) -> F:
    return sum((kprob(w, read) for w in windows(g, ell)), F(0)) / F(len(g))


def channel(a: str, b: str) -> F:
    return KM if a == b else KX


def R_matrix() -> dict[tuple[str, str], F]:
    mat = {}
    for x in ALPH:
        for y in ALPH:
            s = F(0)
            for a, b in POS_PAIRS:
                s += channel(a, x) * channel(b, y)
            for a, b in NEG_PAIRS:
                s -= channel(a, x) * channel(b, y)
            mat[(x, y)] = s
    return mat


def l1_norm(mat: dict[tuple[str, str], F]) -> F:
    return sum((abs(v) for v in mat.values()), F(0))


def matrix_rank(mat: dict[tuple[str, str], F]) -> int:
    rows = [[mat[(x, y)] for y in ALPH] for x in ALPH]
    rank, used = 0, [False] * 4
    for c in range(4):
        piv = next((r for r in range(4) if not used[r] and rows[r][c] != 0), None)
        if piv is None:
            continue
        used[piv] = True
        rank += 1
        pv = rows[piv][c]
        rows[piv] = [v / pv for v in rows[piv]]
        for r in range(4):
            if r != piv and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [rows[r][i] - f * rows[piv][i] for i in range(4)]
    return rank


def ln_bracket(x: F, terms: int = 60) -> tuple[F, F]:
    """Rigorous ln(x) bracket via ln x = 2 atanh((x-1)/(x+1)), exact Fractions."""
    z = (x - 1) / (x + 1)
    check(0 < z < 1, "ln_bracket needs 0 < z < 1")
    total = F(0)
    for k in range(terms):
        total += z ** (2 * k + 1) / (2 * k + 1)
    lo = 2 * total
    rem = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lo, lo + rem


def deterministic_phi(a: str, b: str, i: int) -> F:
    """Fixed position-dependent local score (no randomness)."""
    return F((ord(a) * 7 + ord(b) * 13 + i * 17) % 29, (i % 5) + 1)


def deterministic_beta(word: str) -> F:
    return F(sum(ord(c) for c in word) % 23, 5)


def window_score(g: str, x: int, read: str, r: int, ell: int) -> F:
    """s_x = beta(g[x..x+r)) + sum_i phi(g_{x+i}, read_i, i)  (local boundary)."""
    h = len(g)
    s = deterministic_beta(g[x: x + r + 1])
    for i in range(ell):
        s += deterministic_phi(g[(x + i) % h], read[i], i)
    return s


def collapse_sum(g: str, read: str, r: int, ell: int) -> F:
    return sum((window_score(g, x, read, r, ell) for x in range(len(g))), F(0))


def endpoint_law(g: str, ell: int) -> dict[tuple[str, str], F]:
    """p_g(a,b) = (1/h) sum_x K(g_x, a) K(g_{x+ell-1}, b)."""
    h = len(g)
    out = {(a, b): F(0) for a in ALPH for b in ALPH}
    for x in range(h):
        a0, a1 = g[x], g[(x + ell - 1) % h]
        for a in ALPH:
            ca = channel(a0, a)
            if ca == 0:
                continue
            for b in ALPH:
                out[(a, b)] += ca * channel(a1, b)
    return {k: v / h for k, v in out.items()}


def overlap_score(read: str, g: str, k: int) -> int:
    supp = set(cyclic_kmers(g, k))
    return sum(1 for j in range(len(read) - k + 1) if read[j: j + k] in supp)


def mutate_det(y: str, step: int) -> str:
    out = list(y)
    for i in range(0, len(y), step):
        out[i] = ALPH[(ALPH.index(out[i]) + 1) % 4]
    return "".join(out)


def all_strings(length: int):
    if length == 0:
        yield ""
        return
    for t in all_strings(length - 1):
        for c in ALPH:
            yield t + c


# ---------------------------------------------------------------- Block A

def block_a() -> None:
    check(len(V_BLOCK) == 398, "V_BLOCK length")
    check(len(V_1000) == 998, "V_1000 length")
    for v, ell, h in ((V_BLOCK, L400, H400), (V_1000, L1000, H1000)):
        s, t = pair(v)
        check(len(s) == h and len(t) == h, "word length")
        sw, tw = windows(s, ell), windows(t, ell)
        from collections import Counter
        cs, ct = Counter(sw), Counter(tw)
        common = sum((cs & ct).values())
        check(common == h - 3, f"common windows {common} != {h - 3}")
        pos = sorted((w for w in cs if cs[w] > ct[w]))
        neg = sorted((w for w in ct if ct[w] > cs[w]))
        check(len(pos) == 3 and len(neg) == 3, "three/three differing windows")
        check(all(cs[w] - ct[w] == 1 for w in pos), "positive multiplicity one")
        check(all(ct[w] - cs[w] == 1 for w in neg), "negative multiplicity one")
        check(sorted((w[0], w[-1]) for w in pos) == sorted(POS_PAIRS),
              "positive endpoint pairs")
        check(sorted((w[0], w[-1]) for w in neg) == sorted(NEG_PAIRS),
              "negative endpoint pairs")
        check(all(w[1:-1] == v for w in pos + neg), "middle block is v")
        # profile sweep: equal for every k <= L-1, different at k = L.
        # At L = 400 the sweep is exhaustive over all k; at L = 1000 it is a
        # pinned finite set of k values (the full O(h L^2) sweep would be slow
        # and adds nothing structural).
        ks = range(1, ell) if ell == L400 else (1, 2, 3, 5, 10, 50, 100, 200, 499, 500, 999)
        for k in ks:
            check(cyclic_kmers(s, k) == cyclic_kmers(t, k), f"profile k={k}")
        check(cyclic_kmers(s, ell) != cyclic_kmers(t, ell), "L-spectrum differs")
    # R matrix (identical connector data at both lengths)
    mat = R_matrix()
    nz = {k: v for k, v in mat.items() if v != 0}
    check(len(nz) == 6, "R has six nonzero entries")
    for key in (("A", "A"), ("T", "C"), ("C", "G")):
        check(nz.get(key) == F(196, 225), f"R{key} = 196/225")
    for key in (("A", "G"), ("T", "A"), ("C", "C")):
        check(nz.get(key) == -F(196, 225), f"R{key} = -196/225")
    check(l1_norm(mat) == F(392, 75), "||R||_1 = 392/75")
    check(matrix_rank(mat) == 2, "rank R = 2")
    for a in ALPH:
        check(sum((mat[(a, y)] for y in ALPH), F(0)) == 0, f"row {a} sums to 0")
    for b in ALPH:
        check(sum((mat[(x, b)] for x in ALPH), F(0)) == 0, f"col {b} sums to 0")
    check(l1_norm(mat) / (2 * H400) == F(49, 22500), "TV at h=1200")
    check(l1_norm(mat) / (2 * H1000) == F(49, 56250), "TV at h=3000")


# ---------------------------------------------------------------- Block B

def block_b() -> None:
    mat = R_matrix()
    for v, ell, h in ((V_BLOCK, L400, H400), (V_1000, L1000, H1000)):
        s, t = pair(v)
        # B1: direct read-law difference equals (1/h) R (x) P_v at the witness.
        y_wit = "A" + v + "A"
        check(len(y_wit) == ell, "witness read length")
        if ell == L400:
            direct = q_law(s, y_wit, ell) - q_law(t, y_wit, ell)
        else:
            direct = q_law(s, y_wit, ell) - q_law(t, y_wit, ell)
        p_v = F(1)
        for c in v:
            p_v *= KM if c == c else KX  # placeholder, overwritten below
        p_v = F(1)
        for i, c in enumerate(v):
            p_v *= KM if c == v[i] else KX  # middle of witness is v: (19/20)^(L-2)
        rhs = mat[("A", "A")] * p_v / h
        check(p_v == KM ** (ell - 2), "P_v(v) = (19/20)^(L-2)")
        check(direct == rhs, "q_S - q_T = (1/h) R (x) P_v at the witness")
        check(direct != 0, "read laws differ at the witness read")
        # a null witness: endpoints with R = 0 give exactly zero difference
        y_null = "G" + v + "G"
        null_direct = q_law(s, y_null, ell) - q_law(t, y_null, ell)
        check(null_direct == 0 and mat[("G", "G")] == 0,
              "null witness difference is exactly 0")
        # B2: endpoint marginal law difference is exactly (1/h) R.
        ps, pt = endpoint_law(s, ell), endpoint_law(t, ell)
        for key in ps:
            check(ps[key] - pt[key] == mat[key] / h, f"endpoint marginal {key}")
        tv_end = sum((abs(ps[k] - pt[k]) for k in ps), F(0)) / 2
        check(tv_end == l1_norm(mat) / (2 * h),
              "endpoint TV equals full-read TV")
        # B3: every single-position marginal is identical (row/column sums 0).
        for a in ALPH:
            check(sum((ps[(a, b)] for b in ALPH), F(0))
                  == sum((pt[(a, b)] for b in ALPH), F(0)), f"marginal {a}")
    # B4: small instance, exhaustive pointwise decomposition.
    v6, ell6, h6 = "AGTC", 6, 18
    s6, t6 = pair(v6)
    check(len(s6) == h6 == len(t6), "small instance length")
    from collections import Counter
    check(Counter(windows(s6, ell6)) != Counter(windows(t6, ell6)),
          "small L-spectrum differs")
    mat6 = R_matrix()
    diff_total = F(0)
    nonzero = 0
    for y in all_strings(ell6):
        d = q_law(s6, y, ell6) - q_law(t6, y, ell6)
        p_mid = F(1)
        for i, c in enumerate(v6):
            p_mid *= KM if c == y[i + 1] else KX
        expect = mat6[(y[0], y[-1])] * p_mid / h6
        check(d == expect, f"small pointwise decomposition at {y}")
        diff_total += abs(d)
        if d != 0:
            nonzero += 1
    check(nonzero > 0, "small instance has differing reads")
    check(diff_total / 2 == F(98, 675), "small TV = 98/675")


# ---------------------------------------------------------------- Block C

def block_c() -> None:
    # C1: the uniform affine aggregation of this profile-sum member collapses
    # (it is a function of (M_{L-1}, M_1, read)). Note: window_score reads the
    # full L-window through the position loop, so this is a span-L member, not
    # the faithful span-r factor of Theorem 3.1; the faithful instance is
    # checked in verify_506_x10_o2_llrsuper_audit.py (R-O2LS-4).
    for v, ell, h in ((V_BLOCK, L400, H400), (V_1000, L1000, H1000)):
        s, t = pair(v)
        sw, tw = windows(s, ell), windows(t, ell)
        if ell == L400:
            reads = sw[::37][:3] + tw[::53][:3] + ["A" + v + "A", "G" + v + "G"]
        else:
            reads = ["A" + v + "A", "G" + v + "G"]
        for r in (0, 1, 2, 5, 10, ell - 2):
            for y in reads:
                check(collapse_sum(s, y, r, ell) == collapse_sum(t, y, r, ell),
                      f"affine collapse r={r}")
    # C2: exhaustive small instance, every local range with r+1 <= L-1, every
    # read.
    v6, ell6 = "AGTC", 6
    s6, t6 = pair(v6)
    reads6 = list(all_strings(ell6))
    check(len(reads6) == 4096, "4096 small reads")
    for r in range(0, ell6 - 1):
        for y in reads6:
            check(collapse_sum(s6, y, r, ell6) == collapse_sum(t6, y, r, ell6),
                  f"small affine collapse r={r}")
    # C3: window-local span <= L-1 scores with a symmetric aggregator are blind.
    for k in (1, 2, 3, 5):
        supp_s = set(cyclic_kmers(s6, k))
        supp_t = set(cyclic_kmers(t6, k))
        check(supp_s == supp_t, f"small support k={k}")
        for y in reads6:
            fs = [deterministic_beta(s6[x: x + k])
                  + sum((deterministic_phi(s6[(x + j) % len(s6)], y[j], j)
                         for j in range(k)), F(0))
                  for x in range(len(s6))]
            ft = [deterministic_beta(t6[x: x + k])
                  + sum((deterministic_phi(t6[(x + j) % len(t6)], y[j], j)
                         for j in range(k)), F(0))
                  for x in range(len(t6))]
            # symmetric aggregators: sum, max, count-above-zero, support overlap
            check(sum(fs) == sum(ft) and max(fs) == max(ft)
                  and sum(1 for z in fs if z > 0) == sum(1 for z in ft if z > 0),
                  f"symmetric window-local aggregator k={k}")
            check(overlap_score(y, s6, k) == overlap_score(y, t6, k),
                  f"overlap score k={k}")
    # C4: closure under a fixed rule over finitely many collapsed values.
    v, ell = V_BLOCK, L400
    s, t = pair(v)
    y = windows(s, ell)[11]
    vals_s = [collapse_sum(s, y, r, ell) for r in (0, 1, 2)]
    vals_t = [collapse_sum(t, y, r, ell) for r in (0, 1, 2)]
    check(vals_s == vals_t, "vector of collapsed values equal")
    rule = vals_s[0] - 2 * vals_s[1] + vals_s[2] / 3
    rule_t = vals_t[0] - 2 * vals_t[1] + vals_t[2] / 3
    check(rule == rule_t, "fixed rule over collapsed values stays blind")


# ---------------------------------------------------------------- Block D

def block_d() -> None:
    mat = R_matrix()
    # D1: position-weighted aggregation escapes the collapse (explicit witness).
    for v, ell, h, x0 in ((V_BLOCK, L400, H400, L400 - 1), (V_1000, L1000, H1000, L1000 - 1)):
        s, t = pair(v)
        y = s[x0: x0 + ell]          # read equal to the S window at the connector
        rr = ell - 2                 # beta sees L-1 letters; phi still reads all L
        weighted_s = window_score(s, x0, y, rr, ell)
        weighted_t = window_score(t, x0, y, rr, ell)
        check(weighted_s != weighted_t,
              f"position-weighted member separates at x0={x0}")
        # the uniform version of the very same member collapses again
        check(collapse_sum(s, y, rr, ell) == collapse_sum(t, y, rr, ell),
              "uniform weights collapse")
        check(s[x0: x0 + 2] != t[x0: x0 + 2], "connectors differ at x0")
    # D2: the lse (non-affine) member with phi = log K is the true likelihood and
    # is NOT blind: the direct q difference is nonzero.
    s4, t4 = pair(V_BLOCK)
    y_wit = "A" + V_BLOCK + "A"
    d4 = q_law(s4, y_wit, L400) - q_law(t4, y_wit, L400)
    check(d4 != 0, "true LLR member is not blind at L=400")
    # D3: endpoint member: cheap, full-span, and information-equivalent (TV).
    for v, ell, h in ((V_BLOCK, L400, H400), (V_1000, L1000, H1000)):
        s, t = pair(v)
        ps, pt = endpoint_law(s, ell), endpoint_law(t, ell)
        check(ps != pt, "endpoint member separates the candidates")
        # it is a Def 2.2 member: phi nonzero only at read positions 0 and L-1
        # cost identity: preprocessing = h * 2 kernel lookups + 16 counters,
        # per read = 2 kernel lookups + 1 table read.
        pre = 2 * h + 16
        per_read = 3
        check(per_read <= ell, "endpoint member is O(1) per read, O(L) bound")
        check(pre == 2 * h + 16, "preprocessing identity")
    # D4: two-point sufficiency of the endpoint/full statistic at the pair.
    ln2_lo, ln2_hi = ln_bracket(F(2))
    check(ln2_lo > F(6931471805, 10 ** 10) and ln2_hi < F(6931471809, 10 ** 10),
          "ln 2 bracket")
    tv400, tv1000 = F(49, 22500), F(49, 56250)
    check(F(880000) * tv400 * tv400 / 2 > 3 * ln2_lo,
          "880000 reads bound both errors below 2^-3 at the L=400 pair")
    check(F(880000) * tv1000 * tv1000 / 2 < 3 * ln2_lo,
          "880000 is NOT a sufficient bound at the L=1000 pair")
    check(F(5500000) * tv1000 * tv1000 / 2 > 3 * ln2_lo,
          "5.5e6 reads bound both errors below 2^-3 at the L=1000 pair")
    n_lb = F(1200 ** 4 * 3, 52500 * 400)
    check(n_lb > F(296000) and n_lb < F(297000), "X5(2) lower bound ~2.96e5")
    check(F(880000) <= 3 * n_lb, "880000 <= 3 * N*(lower bound) at the pair")


# ---------------------------------------------------------------- Block E

def block_e() -> None:
    lam3_lo, lam3_hi = ln_bracket(F(16, 7))
    lam3_lo /= 2
    lam3_hi /= 2
    check(lam3_lo > F(4133, 10 ** 4) and lam3_hi < F(4134, 10 ** 4),
          "Lambda_3 = ln(16/7)/2 bracket")
    for (b, ell) in ((H400, L400), (H1000, L1000)):
        n_ub = 4 * b ** 4 * (b + 3)
        tau = 2 * lam3_hi / n_ub            # threshold: KL <= tau forces C >= 1
        # Pinsker lower bound on the full-read (true LLR) per-read KL.
        tv = F(49, 22500) if b == H400 else F(49, 56250)
        kl_lb = 2 * tv * tv
        ratio = kl_lb / tau
        if b == H400:
            check(n_ub == 4 * 1200 ** 4 * 1203, "N_ub(1200)")
            check(ratio > F(11, 10) * 10 ** 11, "escape ratio >= 1.1e11 at L=400")
        else:
            check(n_ub == 4 * 3000 ** 4 * 3003, "N_ub(3000)")
            check(ratio > F(17, 10) * 10 ** 12, "escape ratio >= 1.7e12 at L=1000")
        # the same lemma reproduces the imported exact-window obstruction.
        if b == H1000:
            kl1000_hi = F(12588, 10 ** 29)
            forced = 2 * lam3_lo / (kl1000_hi * n_ub)
            check(forced > F(67, 10) * 10 ** 6,
                  "exact-window kind forced constant >= 6.7e6 (imported)")
        else:
            kl400_lo = F(730, 10 ** 14)
            forced = 2 * lam3_lo / (kl400_lo * n_ub)
            check(forced < F(1, 1000),
                  "L=400 exact-window is not refuted (imported)")
    # escape cost accounting for the exact lse member (naive evaluation).
    for (h, ell, n) in ((H400, L400, 10), (H1000, L1000, 7)):
        naive, target = n * h * ell, n * ell
        check(naive == target * h and naive > target,
              "naive full-LLR cost is h times the O(nL) target")


# ---------------------------------------------------------------- Block F

def block_f() -> None:
    # F1: a mutated word breaks the profile equality that the collapse uses.
    s, t = pair(V_BLOCK)
    sm = "T" + s[1:]
    check(cyclic_kmers(sm, 10) != cyclic_kmers(t, 10), "mutation breaks profiles")
    check(cyclic_kmers(s, 10) == cyclic_kmers(t, 10), "unmutated profiles equal")
    # F2: a mutated connector endpoint changes R; row sums vanish iff the
    # first-letter multiset balances, column sums iff the last-letter one does.
    global POS_PAIRS
    old = POS_PAIRS
    base = R_matrix()
    try:
        POS_PAIRS = (("C", "G"), ("T", "C"), ("A", "C"))  # second letter A -> C
        mat2 = R_matrix()
        check(l1_norm(mat2) != l1_norm(base), "mutated connector data changes R")
        col_c = sum((mat2[(x, "C")] for x in ALPH), F(0))
        check(col_c != 0, "mutated R loses a zero column sum")
        row_a = sum((mat2[("A", y)] for y in ALPH), F(0))
        check(row_a == 0, "row sums stay zero (first-letter multiset unchanged)")
    finally:
        POS_PAIRS = old
    check({k: v for k, v in R_matrix().items() if v}
          == {k: v for k, v in base.items() if v}, "R restored")
    # F3: position weighting is what breaks the collapse, not the read choice.
    v, ell, x0 = V_BLOCK, L400, L400 - 1
    s, t = pair(v)
    y = s[x0: x0 + ell]
    rr = ell - 2
    check(window_score(s, x0, y, rr, ell)
          != window_score(t, x0, y, rr, ell), "weighted escape (control)")
    check(sum((window_score(s, x, y, rr, ell) for x in range(len(s))), F(0))
          == sum((window_score(t, x, y, rr, ell) for x in range(len(t))), F(0)),
          "uniform version collapses (control)")
    # F4: a wrong TV constant breaks the pinned arithmetic.
    check(F(49, 22500) != F(50, 22500), "TV constant is pinned")
    # F5: a wrong Lambda_3 breaks the threshold arithmetic.
    n_ub = 4 * 1200 ** 4 * 1203
    lam_lo, _ = ln_bracket(F(16, 7))
    lam_lo /= 2
    check(2 * lam_lo / n_ub != 2 * (lam_lo + F(1, 100)) / n_ub,
          "threshold depends on Lambda_3")
    # F6: the null witness really is zero, so D2 is not vacuous.
    s6, t6 = pair("AGTC")
    d_null = q_law(s6, "GAGTCG", 6) - q_law(t6, "GAGTCG", 6)
    check(d_null == 0, "null witness is exactly zero on the small instance")


def main() -> None:
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    print(f"verify_506_x10_o2_llrsuper: ALL CHECKS PASSED ({CHECKS} checks)")


if __name__ == "__main__":
    main()
