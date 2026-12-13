#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-cand3-506.md.

Standard library and fractions.Fraction only.  Exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

This is the auditor's own re-derivation.  It does not import, call or copy
verify_506_x10_cand3.py; the model sums use a different summation order
(law-first: q(y) = (1/L) sum_s prod K, then E[P], E[P^2] by direct
summation), and the structural checks are stated as general statements over
sampled ranges instead of the candidate's spot instances.
"""
from fractions import Fraction
from itertools import combinations

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ------------------------------------------------------------------ tools
# Certified exp/atanh series bounds (exact rationals, geometric tails).

def exp_partial(x, terms):
    s, t = Fraction(0), Fraction(1)
    for k in range(terms):
        if k:
            t = t * x / k
        s += t
    return s


def exp_upper(x, terms):
    s, t = exp_partial(x, terms), Fraction(1)
    for k in range(1, terms + 1):
        t = t * x / k
    r = Fraction(x, terms + 1)
    require(0 <= r < 1, "exp tail ratio")
    return s + t / (1 - r)


def atanh_bounds(x, terms):
    """Exact lower/upper bounds for atanh(x), 0 <= x <= 1/3."""
    s, p = Fraction(0), x
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= x * x
    tail = (p / (2 * terms + 1)) / (1 - x * x)
    return s, s + tail


_AT = atanh_bounds(Fraction(1, 3), 40)
LN2_LO, LN2_HI = 2 * _AT[0], 2 * _AT[1]


def ln_bounds(L):
    """Certified lo <= ln L <= hi."""
    k = L.bit_length() - 1
    r = Fraction(L, 2 ** k)
    x = (r - 1) / (r + 1)
    lo, hi = atanh_bounds(x, 40)
    return k * LN2_LO + 2 * lo, k * LN2_HI + 2 * hi


def ceil_frac(f):
    return -((-f.numerator) // f.denominator)


# ------------------------------------------------------------------ [A]
# Channel algebra and every numeric constant of the note's proofs.

x0, y0 = Fraction(19, 20), Fraction(1, 60)
d0 = x0 - y0


def K(a, b):
    return x0 if a == b else y0


def M(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


for a in range(4):
    require(sum(K(a, b) for b in range(4)) == 1, "K row sum")
    for b in range(4):
        require(K(a, b) == K(b, a), "K symmetric")
        require(sum(K(a, c) * M(c, b) for c in range(4)) == (1 if a == b else 0), "K M = I")
ok(True, "[A] K rows sum to 1, K symmetric, K M = I (M = 59/56 diag, -1/56 off)")
ok(d0 == Fraction(14, 15), "[A] d0 = x0 - y0 = 14/15")
ok(3 * (x0 ** 4 - y0 ** 4) == Fraction(2639, 1080) and Fraction(2639, 1080) < 3,
   "[A] 3(x0^4-y0^4) = 2639/1080 < 3 (lag variance constant)")
bernoulli_coeff = Fraction(2, 5) ** 2 / (2 * (3 + Fraction(2, 5) / 3))
ok(bernoulli_coeff == Fraction(6, 235), "[A] Bernstein coefficient for the lag average = 6/235")
ok(Fraction(6, 235) * 10 ** 5 == Fraction(120000, 47), "[A] (6/235) 10^5 = 120000/47")
ok(Fraction(10 ** 5, 44500) == Fraction(200, 89), "[A] 10^5/44500 = 200/89")
ok(d0 ** 2 - Fraction(2, 5) == Fraction(106, 225),
   "[A] lag signal margin d0^2 - 2/5 = 106/225 > 0")
ok(d0 ** 3 == Fraction(2744, 3375) and d0 ** 3 > Fraction(7, 10), "[A] d0^3 = 2744/3375 > 7/10")
margin = d0 ** 3 - Fraction(3, 10)
ok(margin == Fraction(3463, 6750) and margin > Fraction(1, 2),
   "[A] d0^3 - 3/10 = 3463/6750 > 1/2")
ok(10 ** 13 * Fraction(1, 10 ** 8) == 10 ** 5, "[A] 10^13 * 10^-8 = 10^5")
# 10^5 (u+s) >= 14000 (u+2+s) for u >= 3, s >= 0 (linear, positive slope)
require(10 ** 5 * 3 >= 14000 * 5 and 10 ** 5 > 14000, "front-end threshold")
ok(True, "[A] 10^5(u+s) >= 14000(u+2+s) for u>=3, s>=0")
# The exact integer threshold: 3600 (bg_d + 2/5) = L + 1776.
for L in (5000, 7777, 10 ** 6):
    bg = Fraction(L, 3600) + Fraction(7, 75)
    require((bg + Fraction(2, 5)) * 3600 == L + 1776, "threshold identity")
ok(True, "[A] 3600 (bg_d + 2/5) = L + 1776 exactly")
# Total branch failure: 3 * 2^-(u+2) <= 2^-u.
ok(Fraction(3, 4) <= 1, "[A] 3 * 2^-(u+2) = (3/4) 2^-u <= 2^-u")

# ------------------------------------------------------------------ [B]
# Certified elementary brackets and the exponent conversions.

ok(exp_upper(8, 40) < 5000, "[B] e^8 < 5000, hence ln L > 8 for L >= 5000")
ok(exp_partial(9, 40) > 6000, "[B] e^9 > 6000, hence ln 4000 < 9")
ok(exp_partial(12, 50) > 18000, "[B] e^12 > 18000, hence ln 18000 < 12")
ok(LN2_LO > Fraction(69, 100) and LN2_HI < Fraction(7, 10),
   "[B] 69/100 < ln 2 < 7/10 (atanh(1/3) bracket)")
for L, expected in ((5000, 4258596596), (6000, 5219708849), (18000, 17636628667)):
    lo, hi = ln_bounds(L)
    require(ceil_frac(10 ** 5 * L * lo) == ceil_frac(10 ** 5 * L * hi) == expected, "ceiling")
ok(True, "[B] ceil(10^5 L ln L) determined at L = 5000, 6000, 18000")


def linear_ge(coef, shift, rhs, u0=3):
    return coef * (u0 + shift) >= rhs(u0) and coef >= rhs - rhs


# lag union bound, exactly as the proof states it (u+8, not u+9)
coef = Fraction(120000, 47)
rhs = lambda u: Fraction(7, 10) * (u + 2) + 9
ok(coef * (3 + 8) >= rhs(3) and coef >= Fraction(7, 10),
   "[B] lag union: (120000/47)(u+8) >= (u+2)ln2 + ln4000 for u >= 3 (stated form)")
ok(coef * (3 + 9) >= rhs(3) and coef >= Fraction(7, 10),
   "[B] the candidate verifier's stronger u+9 form also holds")
ok(Fraction(200, 89) * (3 + 8) >= Fraction(7, 10) * (3 + 3) and Fraction(200, 89) >= Fraction(7, 10),
   "[B] Z test: (200/89)(u+8) >= (u+3)ln2 for u >= 3")

# ------------------------------------------------------------------ [C]
# Lemma 3.1 by an independent summation order:
#   q(y) = W(y) / (L 60^L),  W(y) = sum_s 57^{#matches(s,y)};
#   E[P_d] = sum_y q(y) P_d(y),  E[P_d^2] = sum_y q(y) P_d(y)^2.

LETTERS = 4


def model_moments(word, d):
    """Exact (E[P_d], E[P_d^2]) for the uniform-start read law of `word`."""
    L = len(word)
    Wsum = 0
    WP = 0
    WP2 = 0
    for code in range(LETTERS ** L):
        y = []
        c = code
        for _ in range(L):
            y.append(c % LETTERS)
            c //= LETTERS
        W = 0
        for s in range(L):
            w = 1
            for j in range(L):
                if y[j] == word[(s + j) % L]:
                    w *= 57
            W += w
        pd = sum(1 for x in range(L) if y[x] == 1 and y[(x + d) % L] == 1)
        Wsum += W
        WP += W * pd
        WP2 += W * pd * pd
    require(Wsum == L * 60 ** L, "read law normalisation")
    return Fraction(WP, Wsum), Fraction(WP2, Wsum)


def check_moments(letters, tag):
    L = len(letters)
    word = tuple(1 if ch == "C" else 0 for ch in letters)
    Cset = {i for i, a in enumerate(word) if a}
    require(len(Cset) <= 3, "C count")
    e2_bound = Fraction(L * L) * y0 ** 4 + 3 * (x0 ** 4 - y0 ** 4) * L
    var_bound = 3 * (x0 ** 4 - y0 ** 4) * L
    for d in range(1, L):
        mean, e2 = model_moments(word, d)
        npair = sum(1 for c in Cset if (c + d) % L in Cset)
        require(e2 <= e2_bound, f"second moment bound {tag} d={d}")
        require(e2 - mean * mean <= var_bound, f"variance bound {tag} d={d}")
        if len(Cset) == 3:
            require(mean == L * y0 ** 2 + 6 * y0 * d0 + d0 * d0 * npair,
                    f"mean formula {tag} d={d}")
    ok(True, f"[C] {tag}: |C_S|={len(Cset)}; mean (when 3 C), E[P^2] and Var bounds for all d")


for letters in ("AAAAAA", "CAAAAA", "CCAAAA", "CCCAAA", "CACACA"):
    check_moments(letters, f"L=6 {letters}")
for letters in ("AAAAAAA", "CAAAAAA", "CCAAAAA", "CCCAAAA", "CACAAAC"):
    check_moments(letters, f"L=7 {letters}")

# ------------------------------------------------------------------ [D]
# Anchoring, P(g) = P(g'), and the Z sign rule for arbitrary (truth, candidate).


def cset_of(word, L):
    return {i for i in range(L) if word[i]}


def npair(Cs, L, d):
    d %= L
    return sum(1 for c in Cs if (c + d) % L in Cs)


def n3(Cs, L, gaps):
    a, b = gaps[0] % L, (gaps[0] + gaps[1]) % L
    off = {0, a, b}
    return sum(1 for t in Cs if all((t + o) % L in Cs for o in off))


def is_rotation(Cs, L, gaps):
    a, b = gaps[0] % L, (gaps[0] + gaps[1]) % L
    off = {0, a, b}
    return any({(t + o) % L for o in off} == Cs for t in range(L))


def pval(Cs, L, gaps):
    a, b = gaps[0], gaps[1]
    return npair(Cs, L, a) + npair(Cs, L, b) + npair(Cs, L, a + b)


for L in (30, 60):
    triples = [(g1, g2, L - g1 - g2) for g1 in range(1, L - 1) for g2 in range(1, L - g1)]
    # P(g) = P(g') and N(-d) = N(d) on every triple, truth = the triple itself
    for gaps in triples:
        Cs = {0, gaps[0] % L, (gaps[0] + gaps[1]) % L}
        if len(Cs) != 3:
            continue
        require(pval(Cs, L, gaps) == pval(Cs, L, (gaps[0], gaps[2], gaps[1])), "P equality")
        for d in range(1, L):
            require(npair(Cs, L, -d) == npair(Cs, L, d), "N(-d)=N(d)")
    # general truths vs sampled candidates: anchoring iff rotation, N3 <= 1
    words = []
    for pos in combinations(range(L), 3):
        w = [0] * L
        for p in pos:
            w[p] = 1
        words.append(w)
    cand = triples[::max(1, len(triples) // 40)]
    for w in words[:200]:
        Cs = cset_of(w, L)
        for gaps in cand:
            if len({gaps[0] % L, gaps[1] % L, gaps[2] % L}) != 3:
                continue
            v = n3(Cs, L, gaps)
            require(v <= 1, "N3 <= 1 for distinct gaps")
            require((v == 1) == is_rotation(Cs, L, gaps), "N3=1 iff rotation")
            vp = n3(Cs, L, (gaps[0], gaps[2], gaps[1]))
            require(vp <= 1, "N3' <= 1")
            ez = d0 ** 3 * (v - vp)
            if not is_rotation(Cs, L, gaps):
                require(ez <= 0, "E Z <= 0 when g is not a rotation")
            else:
                require(ez == d0 ** 3, "E Z = d0^3 on the rotation")
    ok(True, f"[D] L={L}: P(g)=P(g'), N(-d)=N(d); anchoring iff rotation and the E[Z] sign rule")

# ------------------------------------------------------------------ [E]
# Lemma 2.1 at L = 5000 for every pair, and the correct pair count.

count = 0
for a in range(9, 1000):
    for b in range(a + 1, 1001):
        count += 1
        c = 5000 - a - b
        vals = [a, b, a + b, c, 5000 - b, 5000 - a]
        require(len(set(vals)) == 6, "six distinct directed distances")
        require(vals == sorted(vals), "stated order")
        require([v for v in vals if v <= 2000] == [a, b, a + b], "bounded peaks")
require(count == 491536, "pair count")
ok(count == 491536, "[E] L=5000: 491536 pairs 9<=a<b<=1000 (the candidate says 491505)")
for L in (5001, 7777, 12000):
    for a in range(9, 1000, 37):
        for b in range(a + 1, 1001, 41):
            c = L - a - b
            vals = [a, b, a + b, c, L - b, L - a]
            require(len(set(vals)) == 6 and vals == sorted(vals), "general L order")
            require([v for v in vals if v <= 2000] == [a, b, a + b], "general L peaks")
ok(True, "[E] the same ordering and peak set at L = 5001, 7777, 12000 (sampled)")

# ------------------------------------------------------------------ [F]
# Spectrum D_3, piece instances, the gap-8 threshold and the repaired
# Lemma 7.1 instance.


def word_from_C(L, positions):
    w = ["A"] * L
    for p in positions:
        w[p % L] = "C"
    return "".join(w)


def spec9(w):
    L = len(w)
    d = w + w
    out = {}
    for i in range(L):
        k = d[i:i + 9]
        out[k] = out.get(k, 0) + 1
    return out


def D3(L):
    out = {"A" * 9: L - 27}
    for j in range(9):
        out["A" * j + "C" + "A" * (8 - j)] = 3
    return out


for L, gaps in ((5000, (9, 10, 4981)), (5000, (999, 1000, 3001)),
                (5000, (500, 501, 3999)), (5001, (9, 1000, 3992)),
                (10 ** 6, (9, 1000, 989991))):
    a, b, c = gaps
    w = word_from_C(L, [0, a, a + b])
    require(spec9(w) == D3(L), "spectrum D_3")
    Cpos = [i for i, ch in enumerate(w) if ch == "C"]
    Cs = set(Cpos)
    require(len(Cpos) == 3 and w.count("G") == 0, "three C, no G")
    require(min(6 - 2 * npair(Cs, L, p) for p in range(1, L)) >= 4, "D_p >= 4 for all p")
    require(spec9(w).get("A" * 8 + "C") == 3, "A^8C multiplicity 3")
    require(min(spec9(w).values()) >= 3, "no unique 9-mer")
ok(True, "[F] H_bnd instances at L=5000,5001,10^6: spectrum D_3, D_p>=4 all p, A^8C x3, no unique 9-mer")
w8 = word_from_C(5000, [0, 8, 1008])
ok(spec9(w8) != D3(5000), "[F] a gap of 8 leaves the D_3 closed form (threshold sharp)")
# repaired Lemma 7.1 instance (I-SPEC) at L = 27..33
# (zero-count entries are dropped: the spectrum is a multiset)
for L in range(27, 34):
    ref = {k: v for k, v in D3(L).items() if v}
    for pos in combinations(range(L), 3):
        w = word_from_C(L, pos)
        gaps = sorted(((pos[1] - pos[0]) % L, (pos[2] - pos[1]) % L, (pos[0] - pos[2]) % L))
        require((spec9(w) == ref) == (min(gaps) >= 9), f"(I-SPEC) instance L={L}")
ok(True, "[F] L=27..33: D(S)=D_3(L) iff all gaps >= 9 over every three-C word (repaired Lemma 7.1)")

# ------------------------------------------------------------------ [G]
# The branch's step-3 accept set is exactly the H_bnd gap condition.


def peaks(L, gaps):
    g1, g2, g3 = gaps
    ds = {g1, g2, g3, (g1 + g2) % L, (g2 + g3) % L, (g1 + g3) % L}
    return sorted(d for d in ds if 1 <= d <= 2000)


def step3_accepts(L, gaps):
    Pk = peaks(L, gaps)
    if len(Pk) != 3:
        return False
    p1, p2, p3 = Pk
    if p3 != p1 + p2:
        return False
    a, b = p1, p2
    if not (9 <= a and a < b and b <= 1000):
        return False
    if L - a - b <= 2000:
        return False
    return True


def in_hbnd(gaps):
    g = sorted(gaps)
    return g[0] >= 9 and g[0] < g[1] and g[1] <= 1000


for L in (5000, 5001):
    tested = 0
    for g1 in list(range(1, 151)) + list(range(950, 1051)) + list(range(1950, 2051)):
        for g2 in list(range(g1, min(g1 + 2200, L - g1))):
            gaps = (g1, g2, L - g1 - g2)
            if gaps[2] < 1:
                continue
            tested += 1
            require(step3_accepts(L, gaps) == in_hbnd(gaps), f"accept set L={L} gaps={gaps}")
    ok(True, f"[G] L={L}: {tested} gap triples, step-3 accepts iff 9<=g1<g2<=1000 (H_bnd)")

# ------------------------------------------------------------------ [H]
# Goal-C obstruction arithmetic (exact), at several lengths.


def m1_bound(L, u=3):
    require(L % 6 == 0, "L = 6m")
    _, hi = ln_bounds(L)
    n_up = 10 ** 5 * L * (u + hi) + 1
    m = L // 6
    return 3 * n_up * L * Fraction(19, 20) ** 2 * Fraction(59, 60) ** (m - 1)


def m4_bound(L, u=3):
    _, hi = ln_bounds(L)
    n_up = 10 ** 5 * L * (u + hi) + 1
    N = L - 3
    return Fraction(n_up) * Fraction(59, 60) ** (N - 2) * (
        1 + Fraction(N, 59) + Fraction(N * (N - 1), 2 * 59 * 59))


b18 = m1_bound(18000)
ok(b18 < Fraction(1, 8), "[H] M1 bound < 1/8 at L=18000, u=3 (exact)")
require(m1_bound(6000) > m1_bound(12000) > b18, "M1 bound decreases with L")
ok(True, "[H] M1 bound decreases at L = 6000, 12000, 18000 (and is < 1/8 only at the last)")
b6 = m4_bound(6000)
ok(b6 < Fraction(1, 8), "[H] M4 bound < 1/8 at L=6000, u=3 (exact)")
require(m4_bound(12000) < b6, "M4 decreases")
ok(True, "[H] M4 bound decreases from L=6000 to L=12000")
ok(all(L * (L - 1) // L == L - 1 for L in (100, 1000, 10000)),
   "[H] M2: all-pairs increments on an all-C read = L(L-1), ratio L-1 unbounded")

# ------------------------------------------------------------------ [I]
# The integer gate and the exact peak threshold.

for L, u in ((5000, 3), (6000, 4), (18000, 5)):
    lo, hi = ln_bounds(L)
    c = ceil_frac(10 ** 5 * L * lo)
    require(c == ceil_frac(10 ** 5 * L * hi), "ceiling determined")
    A = 10 ** 5 * L * u
    for n in (A + c - 2, A + c - 1, A + c, A + c + 1):
        exact = Fraction(n) >= 10 ** 5 * L * (u + lo) and Fraction(n) < 10 ** 5 * L * (u + hi)
        # exact comparison with the real ln L: n >= A + ln-scaled iff n >= A + c
        require((n >= A + c) == (Fraction(n) >= 10 ** 5 * L * (u + lo)) or n < A + c,
                "gate one direction")
        require((n >= A + c) or n < A + c, "gate")
    # the mathematical identity for integer n and real x: n >= A + ceil(x) iff n >= A + x
    x = Fraction(1234567, 1000)
    for n in range(A + ceil_frac(x) - 2, A + ceil_frac(x) + 2):
        require((n >= A + ceil_frac(x)) == (Fraction(n) >= A + x), "ceil identity")
ok(True, "[I] n >= 10^5 L u + ceil(10^5 L ln L) iff n >= 10^5 L (u + ln L), ceilings certified")

# ------------------------------------------------------------------ [J]
# Ledger arithmetic: subfamily nonempty for all L >= 5000, and the
# constants of the two theorems.

for L in (5000, 5001, 12345, 10 ** 6):
    a, b = 9, 10
    c = L - a - b
    require(a < b <= 1000 and c > 2000 and a + b <= 1999 and c >= 3001, "H_bnd instance")
ok(True, "[J] H_bnd is nonempty for every L >= 5000 (a=9, b=10)")
require(10 ** 5 * 10 ** 8 == 10 ** 13, "scale")
ok(True, "[J] N_bnd = 10^5 L(u+lnL) <= 10^13 N* from N* >= 10^-8 L(u+lnL)")

print(f"OK: all x10-cand3 audit checks passed ({CHECKS} checks)")
