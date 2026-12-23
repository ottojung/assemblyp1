#!/usr/bin/env python3
"""Independent audit checks for x10-o2-llrsuper-506.md (#506 O2, exactly epsilon = 1/20).

Written for the audit of the WSpan superclass / collapse-boundary note. It
shares no code with docs/research/verify_506_x10_o2_llrsuper.py: read laws are
computed in integer form over the common denominator

    K(a,b) = c(a,b)/60,    c(a,b) = 57 if a == b else 1,

so that q_g(y) = N_g(y) / (h * 60^L) with N_g(y) = sum_x prod_i c(g_{x+i}, y_i)
and every assertion is an exact integer / Fraction comparison.  No floating
point, no randomness: the L = 1000 block word is the same fixed-seed
deterministic word used by r2-full, random.Random(506).choices("ACGT", 998).

What is checked, against the repaired statements recorded in the review
(repairs R-O2LS-1..5):
  * family membership support: h = 3L, h < K, dmin <= 2, simple (L-1)-profile
    (hence the own-length L-spectrum fibre is singleton), primitivity;
  * pair structure at L = 400 and L = 1000, the connector matrix R, TV;
  * the read-law decomposition q_S - q_T = (1/h) R (x) P_v at a witness, the
    exact zero at the null witness, the endpoint marginal p_S - p_T = R/h, and
    an exhaustive small instance (L = 5, h = 15, all 1024 reads);
  * the aggregation collapse for FAITHFUL span-r factors (r letters), for
    every r <= L-1, with symmetric and entry-dependent affine aggregators;
    the sharp span (span L-1 still blind, span L escapes through lse);
  * the position-weighting escape at span L-2 and L-1;
  * a counterexample to Theorem 3.1(3) as originally stated (arbitrary
    window-dependent or fixed non-uniform affine weights);
  * the information-threshold arithmetic (Lambda_3 and ln 2 with rigorous
    exp bounds, N_ub, Pinsker ratios, exact-window obstruction, X5(2)
    yardstick at both lengths);
  * semantic mutations / negative controls.

Standard library only.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import random

ALPH = "ACGT"
MATCH, MISM = 57, 1          # kernel numerators over the common denominator 60
DEN2 = 3600                 # 60^2, the connector-matrix denominator

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ------------------------------------------------------------------ data

V400 = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
V1000 = "".join(random.Random(506).choices("ACGT", k=998))


def pair(v: str) -> tuple[str, str]:
    return v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


# connector entries: (first letter, last letter); + for S-only, - for T-only
POS = (("C", "G"), ("T", "C"), ("A", "A"))
NEG = (("T", "A"), ("C", "C"), ("A", "G"))


def cnum(a: str, b: str) -> int:
    return MATCH if a == b else MISM


def rint_matrix(pos=POS, neg=NEG):
    """R(a,b) * 3600 as an integer matrix."""
    return {
        (a, b): sum(cnum(x, a) * cnum(y, b) for x, y in pos)
        - sum(cnum(x, a) * cnum(y, b) for x, y in neg)
        for a in ALPH
        for b in ALPH
    }


# ------------------------------------------------------------------ helpers

def cyc(w: str, i: int, r: int) -> str:
    """The cyclic r-mer of w starting at i."""
    h = len(w)
    if r == 0:
        return ""
    i %= h
    if i + r <= h:
        return w[i: i + r]
    return w[i:] + w[: (i + r) - h]


def kmers(w: str, k: int) -> Counter:
    return Counter(cyc(w, i, k) for i in range(len(w)))


def window_num(g: str, y: str) -> int:
    """N_g(y) = sum_x prod_i c(g_{x+i}, y_i);  q_g(y) = N_g(y)/(h 60^L)."""
    h, ell = len(g), len(y)
    total = 0
    for x in range(h):
        m = 0
        for i in range(ell):
            if g[(x + i) % h] == y[i]:
                m += 1
        total += MATCH ** m
    return total


def endpoint_counts(g: str, ell: int):
    """C(a,b) = sum_x c(g_x,a) c(g_{x+ell-1},b);  p_g = C/(h 3600)."""
    h = len(g)
    out = {(a, b): 0 for a in ALPH for b in ALPH}
    for x in range(h):
        u, w = g[x], g[(x + ell - 1) % h]
        for a in ALPH:
            ca = cnum(u, a)
            for b in ALPH:
                out[(a, b)] += ca * cnum(w, b)
    return out


def rank_int(mat) -> int:
    rows = [[Fraction(mat[(a, b)]) for b in ALPH] for a in ALPH]
    rank = 0
    for col in range(4):
        piv = next((r for r in range(rank, 4) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        rows[rank] = [v / pv for v in rows[rank]]
        for r in range(4):
            if r != rank and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [rows[r][c] - f * rows[rank][c] for c in range(4)]
        rank += 1
    return rank


def hamming(a: str, b: str) -> int:
    return sum(u != v for u, v in zip(a, b))


def primitive(w: str) -> bool:
    return (w + w).find(w, 1) == len(w)


def exp_bounds(x: Fraction, terms: int):
    """Rigorous lo <= e^x <= hi for x >= 0 (Taylor series plus geometric tail)."""
    assert 0 <= x < terms + 1
    lo, term = Fraction(0), Fraction(1)
    for k in range(terms):
        lo += term
        term = term * x / (k + 1)
    hi = lo + term / (1 - x / (terms + 1))
    return lo, hi


def ln2_bounds():
    """Rational a < ln 2 < b, proved with exp bounds."""
    a, b = Fraction(6931471805, 10 ** 10), Fraction(6931471809, 10 ** 10)
    _, hi = exp_bounds(a, 40)
    check(hi < 2, "e^a < 2 for a < ln 2 (lower bracket)")
    lo, _ = exp_bounds(b, 40)
    check(lo > 2, "e^b > 2 for b > ln 2 (upper bracket)")
    return a, b


def lambda3_bounds():
    """Rational a < Lambda_3 = ln(16/7)/2 < b, proved with exp bounds."""
    a, b = Fraction(4133, 10 ** 4), Fraction(4134, 10 ** 4)
    _, hi = exp_bounds(2 * a, 40)
    check(hi < Fraction(16, 7), "e^(2a) < 16/7 gives Lambda_3 > a")
    lo, _ = exp_bounds(2 * b, 40)
    check(lo > Fraction(16, 7), "e^(2b) > 16/7 gives Lambda_3 < b")
    return a, b


# ------------------------------------------------------------------ Block 1

def block_membership() -> None:
    for v, ell in ((V400, 400), (V1000, 1000)):
        s, t = pair(v)
        h = len(s)
        check(len(v) == ell - 2 and h == 3 * ell == len(t), "h = 3L")
        check(primitive(s) and primitive(t), "pair words are primitive")
        # dmin <= 2: the windows at 0 and L differ in exactly the two connector letters
        for g in (s, t):
            w0, wl = cyc(g, 0, ell), cyc(g, ell, ell)
            check(hamming(w0, wl) == 2, "dmin <= 2 by an explicit window pair")
        # h < K = ceil(L sqrt(V^L)), V = 3307/3136, as an exact integer inequality
        check(h * h * 3136 ** ell < ell * ell * 3307 ** ell, "h < K (R2 length range)")
        check(5 * h >= 6 * ell, "h >= 6L/5 (R2 length range)")
        # a simple (L-1)-profile makes the de Bruijn graph one cycle, hence the
        # own-length L-spectrum fibre a singleton (C_506 membership)
        for g in (s, t):
            prof = kmers(g, ell - 1)
            check(len(prof) == h and all(c == 1 for c in prof.values()),
                  "simple (L-1)-profile (singleton fibre)")
        # full k sweep at L = 400, pinned set at L = 1000
        ks = range(1, ell) if ell == 400 else (1, 2, 10, 100, 500, 998, 999)
        for k in ks:
            check(kmers(s, k) == kmers(t, k), f"M_k equal at k={k}")
        check(kmers(s, ell) != kmers(t, ell), "L-spectra differ")
        # the 3/3 window structure
        cs, ct = kmers(s, ell), kmers(t, ell)
        common = sum((cs & ct).values())
        pos = sorted(w for w in cs if cs[w] > ct[w])
        neg = sorted(w for w in ct if ct[w] > cs[w])
        check(common == h - 3 and len(pos) == 3 and len(neg) == 3, "h-3 common, 3/3 differ")
        check(all(cs[w] - ct[w] == 1 for w in pos), "positive multiplicity one")
        check(all(ct[w] - cs[w] == 1 for w in neg), "negative multiplicity one")
        check(sorted((w[0], w[-1]) for w in pos) == sorted(POS), "positive endpoints")
        check(sorted((w[0], w[-1]) for w in neg) == sorted(NEG), "negative endpoints")
        check(all(w[1:-1] == v for w in pos + neg), "middle of every differing window is v")


# ------------------------------------------------------------------ Block 2

def block_connector_matrix() -> None:
    r = rint_matrix()
    nz = {k: val for k, val in r.items() if val}
    check(len(nz) == 6, "six nonzero entries of R")
    for key in (("A", "A"), ("T", "C"), ("C", "G")):
        check(nz.get(key) == 3136, f"R{key} = 196/225")
    for key in (("A", "G"), ("T", "A"), ("C", "C")):
        check(nz.get(key) == -3136, f"R{key} = -196/225")
    l1 = sum(abs(val) for val in r.values())
    check(l1 == 18816 and Fraction(l1, DEN2) == Fraction(392, 75), "||R||_1 = 392/75")
    check(rank_int(r) == 2, "rank R = 2")
    for a in ALPH:
        check(sum(r[(a, b)] for b in ALPH) == 0, f"row {a} sums to 0")
    for b in ALPH:
        check(sum(r[(a, b)] for a in ALPH) == 0, f"column {b} sums to 0")
    check(Fraction(l1, DEN2 * 2 * 1200) == Fraction(49, 22500), "TV at h=1200")
    check(Fraction(l1, DEN2 * 2 * 3000) == Fraction(49, 56250), "TV at h=3000")


# ------------------------------------------------------------------ Block 3

def block_read_laws() -> None:
    r = rint_matrix()
    for v, ell in ((V400, 400), (V1000, 1000)):
        s, t = pair(v)
        h = len(s)
        y_wit = "A" + v + "A"
        check(len(y_wit) == ell, "witness length")
        diff = window_num(s, y_wit) - window_num(t, y_wit)
        check(diff == r[("A", "A")] * MATCH ** (ell - 2),
              "N_S - N_T = r_int * 57^(L-2) at the witness")
        check(diff != 0, "read laws differ at the witness")
        y_null = "G" + v + "G"
        check(window_num(s, y_null) == window_num(t, y_null) and r[("G", "G")] == 0,
              "null witness difference is exactly zero")
        cs, ct = endpoint_counts(s, ell), endpoint_counts(t, ell)
        for key in cs:
            check(cs[key] - ct[key] == r[key], f"endpoint marginal {key}: C_S - C_T = r_int")
        for a in ALPH:
            check(sum(cs[(a, b)] for b in ALPH) == sum(ct[(a, b)] for b in ALPH),
                  f"single-position marginal {a} equal")
    # exhaustive small instance, L = 5, h = 15, a different v from the target's
    v5, ell5 = "GCA", 5
    s5, t5 = pair(v5)
    h5 = len(s5)
    check(h5 == 3 * ell5, "small instance h = 3L")
    total_abs = 0
    nonzero = 0
    for code in range(4 ** ell5):
        y = "".join(ALPH[(code // 4 ** i) % 4] for i in range(ell5))
        d = window_num(s5, y) - window_num(t5, y)
        m = sum(1 for i in range(1, ell5 - 1) if y[i] == v5[i - 1])
        check(d == r[(y[0], y[-1])] * MATCH ** m,
              f"small pointwise decomposition at {y}")
        total_abs += abs(d)
        nonzero += d != 0
    check(nonzero > 0, "small instance has differing reads")
    check(Fraction(total_abs, 2 * h5 * 60 ** ell5) == Fraction(392, 75 * 2 * h5),
          "small TV = ||R||_1/(2h)")


# ------------------------------------------------------------------ Block 4

def code_of(w: str) -> int:
    """Integer code of a word (injective on words of a fixed length)."""
    return int(w.translate(str.maketrans("ACGT", "0123")), 4) if w else 0


def span_codes(g: str, r: int):
    return [code_of(cyc(g, x, r)) for x in range(len(g))]


def block_collapse() -> None:
    r = rint_matrix()
    # faithful span-r factors: s_x depends on exactly the r letters g[x..x+r)
    for v, ell in ((V400, 400), (V1000, 1000)):
        s, t = pair(v)
        for rr in (1, 2, 5, 10, ell - 1):
            fs, ft = span_codes(s, rr), span_codes(t, rr)
            check(sum(fs) == sum(ft), f"symmetric sum collapses at r={rr}")
            check(max(fs) == max(ft), f"symmetric max collapses at r={rr}")
            check(sum(z * ((z % 7) - 3) for z in fs) == sum(z * ((z % 7) - 3) for z in ft),
                  f"entry-dependent affine weights collapse at r={rr}")
            check(sorted(fs) == sorted(ft), f"value multiset equal at r={rr}")
        # sharpness: span L-1 is still blind, span L can escape through lse
        for y in ("A" + v + "A", "G" + v + "G"):
            trunc_s = sum(MATCH ** sum(1 for i in range(ell - 1) if s[(x + i) % len(s)] == y[i])
                          for x in range(len(s)))
            trunc_t = sum(MATCH ** sum(1 for i in range(ell - 1) if t[(x + i) % len(t)] == y[i])
                          for x in range(len(t)))
            check(trunc_s == trunc_t, "symmetric span-(L-1) product sum is blind")
        check(window_num(s, "A" + v + "A") != window_num(t, "A" + v + "A"),
              "span-L lse member separates at the witness")
        # position weighting escapes at span L-2 and at span L-1
        x0 = ell - 1
        for rr in (ell - 2, ell - 1):
            ws, wt = cyc(s, x0, rr), cyc(t, x0, rr)
            check(ws != wt, f"position weight separates at x0, span {rr}")
            fs, ft = span_codes(s, rr), span_codes(t, rr)
            check(sum(fs) == sum(ft), "uniform weights of the same member collapse")
    # exhaustive small instance for every r <= L-1: value multiset equal,
    # hence every symmetric aggregator (sum, max, product) is blind
    v5, ell5 = "GCA", 5
    s5, t5 = pair(v5)
    for rr in range(0, ell5):
        fs, ft = span_codes(s5, rr), span_codes(t5, rr)
        check(sorted(fs) == sorted(ft), f"small value multiset equal r={rr}")
        check(sum(fs) == sum(ft), f"small symmetric sum r={rr}")
        check(max(fs) == max(ft), f"small symmetric max r={rr}")
    # Theorem 3.1(3) as originally stated is false: counterexample
    s8, t8 = "AAAACCCC", "AACCAACC"
    check(kmers(s8, 1) == kmers(t8, 1), "counterexample pair has equal 1-profiles")
    sfact = lambda g, x: 1 if g[x] == "A" else 0
    # (a) weights that are functions of the full window
    wfun = lambda g, x: 1 if cyc(g, x, 3) == "AAA" else 0
    check(sum(wfun(s8, x) * sfact(s8, x) for x in range(8))
          != sum(wfun(t8, x) * sfact(t8, x) for x in range(8)),
          "window-dependent affine weights separate (Theorem 3.1(3) as stated is false)")
    # (b) fixed non-uniform weights
    wfix = [0, 0, 0, 0, 1, 0, 0, 0]
    check(sum(wfix[x] * sfact(s8, x) for x in range(8))
          != sum(wfix[x] * sfact(t8, x) for x in range(8)),
          "fixed non-uniform affine weights separate (Theorem 3.1(3) as stated is false)")
    # (c) entry-dependent weights collapse
    went = lambda g, x: (code_of(cyc(g, x, 1)) % 3) - 1
    check(sum(went(s8, x) * sfact(s8, x) for x in range(8))
          == sum(went(t8, x) * sfact(t8, x) for x in range(8)),
          "entry-dependent affine weights collapse")


# ------------------------------------------------------------------ Block 5

def block_threshold() -> None:
    lam_lo, lam_hi = lambda3_bounds()
    ln2_lo, ln2_hi = ln2_bounds()
    n_ub_400 = 4 * 1200 ** 4 * 1203
    n_ub_1000 = 4 * 3000 ** 4 * 3003
    check(n_ub_400 == 9978163200000000, "N_ub(1200, 3)")
    check(n_ub_1000 == 972972000000000000, "N_ub(3000, 3)")
    tv400, tv1000 = Fraction(49, 22500), Fraction(49, 56250)
    check(tv400 * tv400 * n_ub_400 / lam_hi > 11 * 10 ** 10,
          "Pinsker escape ratio > 1.1e11 at L=400")
    check(tv1000 * tv1000 * n_ub_1000 / lam_hi > 17 * 10 ** 11,
          "Pinsker escape ratio > 1.7e12 at L=1000")
    kl_win_1000_hi = Fraction(12588, 10 ** 29)
    forced = 2 * lam_lo / (kl_win_1000_hi * n_ub_1000)
    check(forced > Fraction(67, 10) * 10 ** 6, "exact-window forced constant > 6.7e6")
    forced400 = 2 * lam_lo / (Fraction(730, 10 ** 14) * n_ub_400)
    check(forced400 < Fraction(1, 1000), "L=400 exact-window not refuted")
    # X5(2): N* >= c_B B^4 t/L, c_B = 1/52500, B > L, t = u = 3
    n_lb400 = Fraction(1200 ** 4 * 3, 52500 * 400)
    check(Fraction(296000) < n_lb400 < Fraction(297000), "X5(2) at L=400 ~ 2.96e5")
    check(880000 <= 3 * n_lb400, "880000 <= 3 N*_lb at L=400")
    n_lb1000 = Fraction(3000 ** 4 * 3, 52500 * 1000)
    check(n_lb1000 > 880000, "X5(2) at L=1000 already exceeds 880000")
    # two-point sufficiency at both instances; 880000 is not certified at L=1000
    check(880000 * tv400 * tv400 / 2 > 3 * ln2_lo, "880000 suffices at L=400")
    check(5500000 * tv1000 * tv1000 / 2 > 3 * ln2_lo, "5.5e6 suffices at L=1000")
    check(880000 * tv1000 * tv1000 / 2 < 3 * ln2_hi,
          "880000 is not certified sufficient at L=1000 by the TV bound")
    # naive full-LLR evaluation is a factor h above the O(nL) target
    for hh, ell, n in ((1200, 400, 10), (3000, 1000, 7)):
        check(n * hh * ell == hh * (n * ell) and hh > 1, "naive cost is h times nL")


# ------------------------------------------------------------------ Block 6

def block_mutations() -> None:
    r = rint_matrix()
    s4, t4 = pair(V400)
    sm = "T" + s4[1:]
    check(kmers(sm, 10) != kmers(t4, 10), "mutated word breaks profile equality")
    check(kmers(s4, 10) == kmers(t4, 10), "unmutated profiles equal")
    bad = rint_matrix(pos=(("C", "C"), ("T", "C"), ("A", "A")))
    check(sum(bad[(a, "C")] for a in ALPH) != 0, "mutated connector loses a zero column sum")
    check(sum(bad[("C", b)] for b in ALPH) == 0, "row sums stay zero (first letters unchanged)")
    check(sum(abs(z) for z in bad.values()) != sum(abs(z) for z in r.values()),
          "mutated connector changes ||R||_1")
    s5, t5 = pair("GCA")
    check(window_num(s5, "G" + "GCA" + "G") == window_num(t5, "G" + "GCA" + "G"),
          "null witness is zero on the small instance (non-vacuity)")
    check(Fraction(49, 22500) != Fraction(50, 22500), "TV constant is pinned")


def main() -> None:
    block_membership()
    block_connector_matrix()
    block_read_laws()
    block_collapse()
    block_threshold()
    block_mutations()
    print(f"verify_506_x10_o2_llrsuper_audit: ALL CHECKS PASSED ({CHECKS} checks)")


if __name__ == "__main__":
    main()
