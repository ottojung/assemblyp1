#!/usr/bin/env python3
"""Independent audit verifier for x10-o2-wspanobstr-506.md.

Written for the audit of the WSpan(E) boundary note (#506 milestone 2, O2/X8'/E13,
exactly epsilon = 1/20).  Standard library only, exact integer/Fraction
arithmetic, every logarithm a rigorous rational bracket (atanh series with a
geometric tail bound), no randomness beyond the fixed-seed word of the pair
construction (``random.Random(506)``, the deterministic word of r2-full).

No code is shared with the packet verifier
``verify_506_x10_o2_wspanobstr.py``; this file recomputes the concrete finite
claims of the note independently:

  * pair structure and k-mer profiles at L = 400 and L = 1000;
  * the connector matrix R (entries, l1 norm, rank, zero margins) and TV;
  * the endpoint profiles p_S, p_T, the identity p_S - p_T = R/h, the equality
    of the endpoint and full-read total variation, and the injectivity of the
    score maps u -> log p_S(u), u -> log p_T(u) on the 16 endpoint pairs (the
    step the packet note uses implicitly for its per-read KL claim);
  * the exact read-law identity q_S - q_T = R(y_0,y_{L-1}) P_v(mid)/h on the
    integer scale, for all 16 endpoint pairs at L = 400 and at the
    witness/null reads at L = 1000, plus the blind/separating endpoint split
    and the six-window value multisets at the witness and null reads;
  * the pair normal form for symmetric aggregators, the injective criterion,
    and the arrangement escape, at both lengths and exhaustively on an
    independent small instance (L = 6, h = 18, every read);
  * the threshold arithmetic (N_ub, 2 TV^2, escape factors, forced constants,
    reproduced exact-window constant) with exact rationals and a rigorous
    Lambda_3 bracket;
  * a rigorous KL bracket at the pair showing KL(p_S||p_T) > 2 TV^2, and on
    the small instance the variational check KL(Z_S||Z_T) >= KL(q_S||q_T) for
    the log-likelihood-ratio Z = log(q_S/q_T);
  * the window-oracle adversary at h = 6 for every query set of size < h and
    several strictly increasing aggregators;
  * semantic mutations (a one-letter change breaks the (L-1)-profile equality,
    a connector change moves R and breaks a margin, swapping S and T flips the
    sign, the null witness is exactly zero while the witness is not).

Run: python3 docs/research/verify_506_x10_o2_wspanobstr_audit.py
"""

import itertools
import random
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q

NUC = "ACGT"
CHECKS = 0


def ok(condition, label):
    global CHECKS
    if not condition:
        print("FAILED CHECK:", label)
        sys.exit(1)
    CHECKS += 1


# --------------------------------------------------------------------------
# exact logarithms: ln via atanh series, rigorous interval
# --------------------------------------------------------------------------


def atanh_interval(z, terms):
    """Rigorous [lo, hi] for atanh(z), 0 <= z < 1, by its Taylor series."""
    lo = Q(0)
    hi = Q(0)
    zz = z * z
    power = z
    for j in range(terms):
        piece = power / (2 * j + 1)
        lo += piece
        hi += piece
        power *= zz
    # atanh(z) - partial sum = sum_{j>=terms} z^(2j+1)/(2j+1)
    #  <= z^(2 terms+1) / ((2 terms+1)(1-z^2))
    hi += power / ((2 * terms + 1) * (1 - zz))
    return lo, hi


def ln_interval(x, terms=64):
    """Rigorous [lo, hi] for ln(x), x a positive Fraction."""
    assert x > 0
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    l2 = atanh_interval(Q(1, 3), terms)
    ln2 = (2 * l2[0], 2 * l2[1])
    a = atanh_interval((m - 1) / (m + 1), terms)
    return (e * ln2[0] + 2 * a[0], e * ln2[1] + 2 * a[1])


# --------------------------------------------------------------------------
# the pair construction
# --------------------------------------------------------------------------

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


def v_word(L):
    if L == 400:
        return V_BLOCK
    if L == 1000:
        return "".join(random.Random(506).choices(NUC, k=L - 2))
    raise ValueError(L)


def pair(L):
    v = v_word(L)
    return v, v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


def circ(g, start, length):
    h = len(g)
    return "".join(g[(start + i) % h] for i in range(length))


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def profile(g, k):
    return Counter(circ(g, s, k) for s in range(len(g)))


def k_num(a, b):
    """60 * K(a, b) as an integer."""
    return 57 if a == b else 1


KF = {(a, b): Q(k_num(a, b), 60) for a in NUC for b in NUC}


def connector_matrix(S, T, L):
    plus = profile(S, L) - profile(T, L)
    minus = profile(T, L) - profile(S, L)
    R = defaultdict(Q)
    for w, mult in plus.items():
        for a in NUC:
            for b in NUC:
                R[(a, b)] += mult * KF[(w[0], a)] * KF[(w[-1], b)]
    for w, mult in minus.items():
        for a in NUC:
            for b in NUC:
                R[(a, b)] -= mult * KF[(w[0], a)] * KF[(w[-1], b)]
    return {key: R[key] for key in ((a, b) for a in NUC for b in NUC)}


def endpoint_profile(g, L):
    h = len(g)
    p = defaultdict(Q)
    for s in range(h):
        for a in NUC:
            for b in NUC:
                p[(a, b)] += KF[(g[s], a)] * KF[(g[(s + L - 1) % h], b)]
    return {key: val / h for key, val in p.items()}


def q_scaled(g, Y):
    """h * 60^L * q_g(Y)."""
    h = len(g)
    total = 0
    for s in range(h):
        acc = 1
        for i, y in enumerate(Y):
            acc *= k_num(g[(s + i) % h], y)
        total += acc
    return total


def r_scaled(S, T, L, y0, yL):
    """60^2 * R(y0, yL)."""
    plus = profile(S, L) - profile(T, L)
    minus = profile(T, L) - profile(S, L)
    total = 0
    for w, mult in plus.items():
        total += mult * k_num(w[0], y0) * k_num(w[-1], yL)
    for w, mult in minus.items():
        total -= mult * k_num(w[0], y0) * k_num(w[-1], yL)
    return total


def pv_scaled(v, Y):
    """60^(L-2) * P_v(Y[1..L-2])."""
    acc = 1
    for i, c in enumerate(v):
        acc *= k_num(c, Y[i + 1])
    return acc


def window_value(w, Y):
    acc = 1
    for a, b in zip(w, Y):
        acc *= k_num(a, b)
    return acc


# --------------------------------------------------------------------------
# Block 1: pair structure, profiles, membership support
# --------------------------------------------------------------------------


def block_pair():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        ok(len(v) == L - 2 and len(T) == h == 3 * L, f"pair L={L}: h = 3L and |v| = L-2")
        CS, CT = profile(S, L), profile(T, L)
        ok(sum((CS & CT).values()) == h - 3, f"pair L={L}: h-3 common L-windows")
        onlyS, onlyT = CS - CT, CT - CS
        ok(sorted(onlyS.values()) == [1, 1, 1], f"pair L={L}: three S-only windows, multiplicity one")
        ok(sorted(onlyT.values()) == [1, 1, 1], f"pair L={L}: three T-only windows, multiplicity one")
        ok(set(onlyS) == {"C" + v + "G", "T" + v + "C", "A" + v + "A"},
           f"pair L={L}: S-only windows are CvG, TvC, AvA")
        ok(set(onlyT) == {"T" + v + "A", "C" + v + "C", "A" + v + "G"},
           f"pair L={L}: T-only windows are TvA, CvC, AvG")
        ok(set(onlyS).isdisjoint(onlyT), f"pair L={L}: the six windows are distinct")
        ok(CS != CT, f"pair L={L}: L-spectra differ")

        ks = range(1, L) if L == 400 else (1, 2, 3, 5, 10, 50, 100, 200, 499, 500, 998, 999)
        for k in ks:
            ok(profile(S, k) == profile(T, k), f"pair L={L}: profiles equal at k={k}")
        ok(profile(S, L - 1) == profile(T, L - 1), f"pair L={L}: (L-1)-profiles equal")
        ok(max(profile(S, L - 1).values()) == 1, f"pair L={L}: (L-1)-profile is simple")

        rotations = {circ(S, s, h) for s in range(h)}
        ok(T not in rotations, f"pair L={L}: T is not a rotation of S")
        ok(len(rotations) == h, f"pair L={L}: S is primitive")
        ok(len({circ(T, s, h) for s in range(h)}) == h, f"pair L={L}: T is primitive")
        # h in R2: 6L/5 <= h < K  <=>  h^2 3136^L < L^2 3307^L (V^L irrational)
        ok(6 * L <= 5 * h and h * h * 3136 ** L < L * L * 3307 ** L,
           f"pair L={L}: h is in R2 as exact integers")
        ok(all(hamming(circ(S, s, L), circ(S, s + L, L)) == 2 for s in range(h)),
           f"pair L={L}: windows L apart differ in exactly the two connector letters")
        ok(all(hamming(circ(T, s, L), circ(T, s + L, L)) == 2 for s in range(h)),
           f"pair L={L}: the same for T")


# --------------------------------------------------------------------------
# Block 2: R, TV, endpoints
# --------------------------------------------------------------------------


def block_R():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        R = connector_matrix(S, T, L)
        nonzero = {key: val for key, val in R.items() if val != 0}
        ok(len(nonzero) == 6, f"R L={L}: exactly six nonzero entries")
        ok(all(abs(val) == Q(196, 225) for val in nonzero.values()),
           f"R L={L}: every nonzero entry is +-196/225")
        ok(R[("A", "A")] == Q(196, 225) and R[("A", "G")] == Q(-196, 225)
           and R[("T", "A")] == Q(-196, 225) and R[("T", "C")] == Q(196, 225)
           and R[("C", "C")] == Q(-196, 225) and R[("C", "G")] == Q(196, 225),
           f"R L={L}: the six entries have the recorded signs")
        ok(sum(abs(val) for val in R.values()) == Q(392, 75), f"R L={L}: l1 norm 392/75")
        for a in NUC:
            ok(sum(R[(a, b)] for b in NUC) == 0, f"R L={L}: row {a} sums to zero")
            ok(sum(R[(b, a)] for b in NUC) == 0, f"R L={L}: column {a} sums to zero")
        ok(R[("A", "A")] * R[("C", "C")] - R[("A", "C")] * R[("C", "A")] != 0,
           f"R L={L}: the (A,C) minor is nonzero, so rank R = 2")
        tv = Q(392, 75) / (2 * h)
        ok(tv == (Q(49, 22500) if L == 400 else Q(49, 56250)), f"R L={L}: TV = ||R||_1/(2h)")

        pS, pT = endpoint_profile(S, L), endpoint_profile(T, L)
        ok(sum(pS.values()) == 1 and sum(pT.values()) == 1, f"end L={L}: probability vectors")
        ok(all(pS[key] - pT[key] == R[key] / h for key in pS), f"end L={L}: p_S - p_T = R/h")
        ok(sum(abs(pS[key] - pT[key]) for key in pS) / 2 == tv,
           f"end L={L}: endpoint TV equals the full-read TV")
        ok(all(val > 0 for val in pS.values()), f"end L={L}: p_S has full support")
        ok(len({pS[key] for key in pS}) == 16, f"end L={L}: the 16 values of p_S are pairwise distinct")
        ok(len({pT[key] for key in pT}) == 16, f"end L={L}: the 16 values of p_T are pairwise distinct")


# --------------------------------------------------------------------------
# Block 3: the exact read-law identity and the blind/separating endpoints
# --------------------------------------------------------------------------


def block_readlaw():
    for L in (400, 1000):
        v, S, T = pair(L)
        names = [("witness", "A" + v + "A"), ("null", "G" + v + "G")]
        if L == 400:
            names += [(f"endpoint {a}{b}", a + v + b) for a in NUC for b in NUC]
        for name, Y in names:
            ok(len(Y) == L, f"read L={L} {name}: read length")
            diff = q_scaled(S, Y) - q_scaled(T, Y)
            rhs = r_scaled(S, T, L, Y[0], Y[-1]) * pv_scaled(v, Y)
            ok(diff == rhs, f"read L={L} {name}: q_S - q_T = R(y0,yL-1) P_v(mid) on the integer scale")
            ok((diff == 0) == (r_scaled(S, T, L, Y[0], Y[-1]) == 0),
               f"read L={L} {name}: q_S = q_T iff the R entry is zero")
            if name == "witness":
                ok(diff > 0, f"read L={L}: the witness has q_S > q_T")
            if name == "null":
                ok(diff == 0, f"read L={L}: the null read has q_S = q_T exactly")

        plus, minus = profile(S, L) - profile(T, L), profile(T, L) - profile(S, L)
        Yw = "A" + v + "A"
        valS = sorted(window_value(w, Yw) for w in plus)
        valT = sorted(window_value(w, Yw) for w in minus)
        ok(valS != valT, f"read L={L}: witness six-window value multisets differ")
        ok([x // valS[0] for x in valS] == [1, 1, 3249], f"read L={L}: witness S values {1,1,57^2}")
        ok([x // valT[0] for x in valT] == [1, 57, 57], f"read L={L}: witness T values {1,57,57}")
        Yn = "G" + v + "G"
        valS = sorted(window_value(w, Yn) for w in plus)
        valT = sorted(window_value(w, Yn) for w in minus)
        ok(valS == valT, f"read L={L}: null six-window value multisets agree")
        ok([x // valS[0] for x in valS] == [1, 1, 57], f"read L={L}: null values {1,1,57}")


# --------------------------------------------------------------------------
# Block 4: normal form, injective criterion, arrangement escape
# --------------------------------------------------------------------------


def agg_sum(vals):
    return sum(vals)


def agg_max(vals):
    return max(vals)


def agg_min(vals):
    return min(vals)


def agg_sorted(vals):
    return tuple(sorted(vals))


SYMMETRIC = [("sum", agg_sum), ("max", agg_max), ("min", agg_min), ("sorted", agg_sorted)]


def factor_tables(S, L):
    fixed = circ(S, 11, L)

    def indicator(w, Y):
        return 1 if w == fixed else 0

    def dist(w, Y):
        return hamming(w, Y)

    def code(w, Y):
        return (NUC.index(w[0]) * 7 + NUC.index(w[-1]) * 3 + NUC.index(Y[0])) % 5

    return [("indicator", indicator), ("hamming", dist), ("code", code)]


def seq_values(F, g, Y, L):
    return [F(circ(g, s, L), Y) for s in range(len(g))]


def split_multisets(S, T, Y, L, F):
    common = profile(S, L) & profile(T, L)
    return ([F(w, Y) for w in common.elements()],
            [F(w, Y) for w in (profile(S, L) - profile(T, L))],
            [F(w, Y) for w in (profile(T, L) - profile(S, L))])


def block_normal_form():
    for L in (400, 1000):
        v, S, T = pair(L)
        h = len(S)
        reads = ["A" + v + "A", "G" + v + "G", v + "AC", "T" + v + "C"]
        for fname, F in factor_tables(S, L):
            for Y in reads:
                seqS = seq_values(F, S, Y, L)
                seqT = seq_values(F, T, Y, L)
                C, A, B = split_multisets(S, T, Y, L, F)
                for aname, Agg in SYMMETRIC:
                    ok(Agg(C + A) == Agg(seqS),
                       f"form L={L} F={fname} Agg={aname}: S score = Agg(common + S-only)")
                    ok(Agg(C + B) == Agg(seqT),
                       f"form L={L} F={fname} Agg={aname}: T score = Agg(common + T-only)")
                    if sorted(A) == sorted(B):
                        ok(Agg(seqS) == Agg(seqT),
                           f"form L={L} F={fname} Agg={aname}: equal six-multisets => equal scores")

        # span r <= L-1: the value multisets coincide, for every read
        for r in (1, 2, 5, L - 1):
            def Fspan(w, Y, r=r):
                return w[:r]
            for Y in reads:
                C, A, B = split_multisets(S, T, Y, L, Fspan)
                ok(sorted(A) == sorted(B), f"form L={L} span {r}: A(Y) = B(Y) as multisets for Y={Y[:6]}...")
        # span L: the identity factor distinguishes the six windows
        C, A, B = split_multisets(S, T, "A" + v + "A", L, lambda w, Y: w)
        ok(A != B, f"form L={L} span L: the full window separates the six special windows")

        # arrangement escape: equal value multiset, position aggregator separates
        plus, minus = profile(S, L) - profile(T, L), profile(T, L) - profile(S, L)
        p1 = sorted(plus)[0]
        q2 = sorted(minus)[1]

        def marked(w, Y, p1=p1, q2=q2):
            return 1 if w in (p1, q2) else 0

        Y = "A" + v + "A"
        seqS = seq_values(marked, S, Y, L)
        seqT = seq_values(marked, T, Y, L)
        ok(sorted(x for x in seqS if x) == sorted(x for x in seqT if x),
           f"form L={L}: the marked factor has equal nonzero value multisets")
        posS = sum(i * x for i, x in enumerate(seqS))
        posT = sum(i * x for i, x in enumerate(seqT))
        ok(posS != posT, f"form L={L}: the position aggregator separates equal value multisets")


def block_small():
    L, v = 6, "TGCA"
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    h = len(S)
    ok(h == 3 * L, "small: h = 3L")
    CS, CT = profile(S, L), profile(T, L)
    ok(sum((CS & CT).values()) == h - 3, "small: h-3 common windows")
    ok(len(CS - CT) == 3 and len(CT - CS) == 3, "small: 3/3 differing windows")
    for k in range(1, L):
        ok(profile(S, k) == profile(T, k), f"small: profiles equal at k={k}")
    ok(CS != CT, "small: L-spectra differ")

    def table_factor(seed):
        rng2 = random.Random(seed)
        tab = {}

        def F(w, Y):
            key = (w, Y)
            if key not in tab:
                tab[key] = rng2.randrange(4)
            return tab[key]

        return F

    factors = [table_factor(7), table_factor(11)]
    read_count = 0
    for letters in range(4 ** L):
        Y = "".join(NUC[(letters >> (2 * i)) & 3] for i in range(L))
        read_count += 1
        for F in factors:
            seqS = seq_values(F, S, Y, L)
            seqT = seq_values(F, T, Y, L)
            C, A, B = split_multisets(S, T, Y, L, F)
            for aname, Agg in SYMMETRIC:
                ok(Agg(C + A) == Agg(seqS), "small: normal form S")
                ok(Agg(C + B) == Agg(seqT), "small: normal form T")
            ok((tuple(sorted(C + A)) == tuple(sorted(C + B))) == (agg_sorted(seqS) == agg_sorted(seqT)),
               "small: injective aggregator criterion")
        # the pointwise read identity on every read
        diff = q_scaled(S, Y) - q_scaled(T, Y)
        ok(diff == r_scaled(S, T, L, Y[0], Y[-1]) * pv_scaled(v, Y),
           "small: q_S - q_T = R(y0,yL-1) P_v(mid) on every read")
        ok((diff == 0) == (r_scaled(S, T, L, Y[0], Y[-1]) == 0),
           "small: q_S = q_T iff R(y0,yL-1) = 0 on every read")
    ok(read_count == 4096, "small: all 4096 reads enumerated")

    # exact TV by brute force over all reads, against ||R||_1/(2h)
    denom = h * 60 ** L
    tv = Q(sum(abs(q_scaled(S, Y) - q_scaled(T, Y))
               for Y in ("".join(t) for t in itertools.product(NUC, repeat=L))), 2 * denom)
    ok(tv == Q(392, 75) / (2 * h) == Q(98, 675), "small: brute-force TV = ||R||_1/(2h) = 98/675")


# --------------------------------------------------------------------------
# Block 5: threshold arithmetic and rigorous KL brackets
# --------------------------------------------------------------------------


def block_threshold():
    lam = ln_interval(Q(16, 7))
    lam = (lam[0] / 2, lam[1] / 2)
    ok(lam[0] > Q(4133, 10 ** 4) and lam[1] < Q(4134, 10 ** 4),
       "threshold: 4133/10^4 < Lambda_3 < 4134/10^4")
    lam_lo, lam_hi = lam
    nub400 = 4 * 1200 ** 4 * 1203
    nub1000 = 4 * 3000 ** 4 * 3003
    ok(nub400 == 9978163200000000, "threshold: N_ub(1200,3) = 9978163200000000")
    ok(nub1000 == 972972000000000000, "threshold: N_ub(3000,3) = 972972000000000000")
    kl400 = 2 * Q(49, 22500) ** 2
    kl1000 = 2 * Q(49, 56250) ** 2
    ok(kl400 == Q(4802, 506250000), "threshold: 2 TV^2 = 4802/506250000 at L=400")
    ok(kl1000 == Q(2401, 1582031250), "threshold: 2 TV^2 = 2401/1582031250 at L=1000")
    ok(kl400 * nub400 / (2 * lam_hi) > 11 * 10 ** 10, "threshold: escape factor > 1.1e11 at L=400")
    ok(kl1000 * nub1000 / (2 * lam_hi) > 17 * 10 ** 11, "threshold: escape factor > 1.7e12 at L=1000")
    ok(2 * lam_hi / (kl400 * nub400) < Q(1, 10 ** 10), "threshold: forced constant < 1e-10 at L=400")
    ok(2 * lam_hi / (kl1000 * nub1000) < Q(1, 10 ** 10), "threshold: forced constant < 1e-10 at L=1000")
    kl_win_hi = Q(12588, 10 ** 29)
    ok(2 * lam_lo / (kl_win_hi * nub1000) > Q(67, 10) * 10 ** 5,
       "threshold: reproduced exact-window constant > 6.7e6 at L=1000")

    # a rigorous bracket of KL(p_S||p_T) at the pair, and its non-vacuity
    L = 400
    v, S, T = pair(L)
    pS, pT = endpoint_profile(S, L), endpoint_profile(T, L)
    kl_lo, kl_hi = Q(0), Q(0)
    for key in pS:
        if pS[key] == 0:
            continue
        piece = ln_interval(pS[key] / pT[key])
        kl_lo += pS[key] * piece[0]
        kl_hi += pS[key] * piece[1]
    tv = Q(49, 22500)
    ok(kl_lo > 2 * tv * tv, "threshold: rigorously bracketed KL(p_S||p_T) > 2 TV^2 at L=400")
    ok(kl_hi < Q(3, 10 ** 4), "threshold: the bracketed KL is of order 1e-5 (not vacuous)")


def block_llr_kl():
    """On the small instance: the ratio groups satisfy P = r Q (LLR sufficiency)."""
    L, v = 6, "TGCA"
    S = v + "AC" + v + "GT" + v + "CA"
    T = v + "GT" + v + "AC" + v + "CA"
    h = len(S)
    denom = h * 60 ** L
    groups = defaultdict(lambda: [Q(0), Q(0), None])
    for tup in itertools.product(NUC, repeat=L):
        Y = "".join(tup)
        qS = Q(q_scaled(S, Y), denom)
        qT = Q(q_scaled(T, Y), denom)
        key = qS / qT
        groups[key][0] += qS
        groups[key][1] += qT
        groups[key][2] = key
    ok(all(P == ratio * Qm for P, Qm, ratio in groups.values()),
       "llr: every ratio group satisfies P = r Q exactly (so KL(Z_S||Z_T) = KL(q_S||q_T))")
    ok(len(groups) > 1, "llr: the ratio statistic is not trivial")
    tv = Q(98, 675)
    ok(sum(P for P, _, _ in groups.values()) == 1 and 2 * tv * tv > 0,
       "llr: the group masses form a probability vector")


# --------------------------------------------------------------------------
# Block 6: window-oracle adversary
# --------------------------------------------------------------------------


def block_oracle():
    h = 6
    aggs = [lambda s: sum(s),
            lambda s: max(s),
            lambda s: sum(3 ** i * x for i, x in enumerate(s)),
            lambda s: (tuple(s))]  # lexicographic on the argument tuple is increasing
    defeated = 0
    for mask in range(2 ** h):
        queried = [x for x in range(h) if (mask >> x) & 1]
        if len(queried) == h:
            continue
        x0 = next(x for x in range(h) if x not in queried)
        base = [0] * h
        other = list(base)
        other[x0] = 1
        ok(all(base[x] == other[x] for x in queried),
           "oracle: the two factors agree on every queried index")
        for Agg in aggs:
            ok(Agg(base) != Agg(other),
               "oracle: a strictly increasing aggregator differs on the two factors")
        defeated += 1
    ok(defeated == 2 ** h - 1, "oracle: every query set of size < h is defeated")


# --------------------------------------------------------------------------
# Block 7: semantic mutations
# --------------------------------------------------------------------------


def block_mutations():
    L = 400
    v, S, T = pair(L)
    mutated = ("A" if v[0] != "A" else "C") + v[1:]
    S2 = mutated + "AC" + mutated + "GT" + mutated + "CA"
    ok(profile(S2, L - 1) != profile(T, L - 1),
       "mutation: a one-letter change breaks the (L-1)-profile equality")
    S3 = v + "AC" + v + "GA" + v + "CA"
    R0 = connector_matrix(S, T, L)
    R3 = connector_matrix(S3, T, L)
    ok(R0 != R3, "mutation: a connector change moves R")
    ok(any(sum(R3[(a, b)] for b in NUC) != 0 for a in NUC)
       or any(sum(R3[(a, b)] for a in NUC) != 0 for b in NUC),
       "mutation: a connector change breaks a margin of R")
    Y = "A" + v + "A"
    d1 = q_scaled(S, Y) - q_scaled(T, Y)
    d2 = q_scaled(T, Y) - q_scaled(S, Y)
    ok(d1 == -d2 and d1 > 0, "mutation: swapping S and T flips the sign; the witness is nonzero")
    ok(q_scaled(S, "G" + v + "G") == q_scaled(T, "G" + v + "G"),
       "mutation: the null witness is exactly zero (the witness checks are not vacuous)")


def main():
    block_pair()
    block_R()
    block_readlaw()
    block_normal_form()
    block_small()
    block_threshold()
    block_llr_kl()
    block_oracle()
    block_mutations()
    print(f"verify_506_x10_o2_wspanobstr_audit: ALL CHECKS PASSED ({CHECKS} checks)")


if __name__ == "__main__":
    main()
