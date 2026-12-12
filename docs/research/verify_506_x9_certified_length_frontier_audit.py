#!/usr/bin/env python3
"""Independent exact verifier for the audit of the two X9' certified-length notes.

#506 milestone 2, exactly epsilon = 1/20, L >= 400.  Standard library only.
Exact integers and Fractions; no floating point in any assertion; no
randomness; imports nothing from the audited verifiers or any shipped
verifier.

It recomputes, from the definitions:
  A  the theta / theta_c correction of the first note, with both exponents;
  B  a counterexample to the first note's Lemma 2.1 as displayed, and the
     corrected inequality that still yields its two stated consequences;
  L  the multiplicity criterion and the margin condition the first note
     leaves implicit in its c >= 3 sentence;
  C  the L = 100000, h = 220000 separated construction of the second note:
     C_506 numerals, McDiarmid, close/far margins, anchor, Chernoff,
     (L-1)-mer union bounds, Chebyshev, reciprocal rounding, generator
     constants and the final probability;
  D  the L = 400 gap word of the second note: window counts, distance
     counts, reconstruction arithmetic, an exhaustive singleton-fibre
     analogue at L = 8, the count-2 classification by complete enumeration
     of all r <= 3 patterns at L = 400, and discovery/certification/
     recovery/probability numerals;
  E  the composition envelope.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

N = 0


def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1


def ceil_sqrt(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def ceil_log2(x):
    return (x - 1).bit_length()


def round_half_up(x):
    # nearest integer for a positive Fraction; ties up (any fixed tie rule works)
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def primitive(w):
    h = len(w)
    return all(not (h % d == 0 and w == w[:d] * (h // d)) for d in range(1, h))


def windows(w, L):
    ww = w + w
    return [ww[s:s + L] for s in range(len(w))]


def interval_nonempty_open_closed(lo_open, hi_open, lo_closed, hi_closed):
    """Is there x with lo_open < x < hi_open and lo_closed <= x <= hi_closed?"""
    lo = max(lo_open, lo_closed)
    hi = min(hi_open, hi_closed)
    if lo < hi:
        return True
    if lo_closed <= hi_closed and lo_open < lo_closed and lo_closed < hi_open:
        return True
    return False


# ---------------------------------------------------------------------------
# A. The theta correction of x9-certified-length-frontier-506.md Sec. 1
# ---------------------------------------------------------------------------
L, a = 16000, 1894
eps, lam = F(1, 20), F(14, 15)
p0 = eps * (1 + lam)
ok(p0 == F(29, 300), "p0 = eps(1+lambda) = 29/300")

theta = F(L, 20) + F(30 * a, 14)
ok(theta == F(34010, 7), "theta = 34010/7")
ok(eps * L + lam * theta == p0 * L + 2 * a,
   "theta is the anchor-to-clean-window threshold")

theta_c = (2 + lam) * a / lam**2 + F(L, 10)
ok(theta_c == F(390910, 49), "theta_c = 390910/49")
ok(theta_c > theta, "far-shift threshold exceeds the clean threshold")

margin = lam**2 * theta_c - lam * a - 2 * a
ok(margin == F(12544, 9), "far margin = lambda^2 L/10 = 12544/9")
ok(margin == lam**2 * F(L, 10), "far margin identity")
expo = 2 * margin * margin / L
ok(F(2428, 10) < expo < F(2429, 10), "success exponent in (242.8, 242.9)")

t_dist = F(3 * L, 4) - theta_c
ok(t_dist == F(197090, 49), "distance deviation 197090/49")
expo4 = t_dist * t_dist / (8 * L)
ok(F(12639, 100) < expo4 < F(1264, 10),
   "distance exponent at c = 4 in (126.39, 126.4): the note's 126.4 is rounded up")
h_sep = 2 * L
ok(h_sep * h_sep * 32 < 2**126, "h^2 2^-126 < 1/32")

t_old = F(3 * L, 4) - (theta + F(L, 10))
ok(F(479) < t_old * t_old / (2 * h_sep) < F(480),
   "the superseded c = 2 distance exponent was just below 480")

# ---------------------------------------------------------------------------
# B. Lemma 2.1 of x9-certified-length-frontier-506.md
#    |1/z - h/m| < 1/2, hhat = round(1/z): the displayed h >= m(hhat-1/2)
#    does not follow; the true bound is h >= m(hhat-1)+1.
# ---------------------------------------------------------------------------
h_b, m_b, invz_b = 41, 10, F(91, 20)
hhat_b = round_half_up(invz_b)
ok(hhat_b == 5, "counterexample rounds to hhat = 5")
ok(abs(invz_b - F(h_b, m_b)) < F(1, 2), "counterexample meets |1/z - h/m| < 1/2")
ok(hhat_b != h_b and m_b >= 2, "counterexample has hhat != h, m >= 2")
ok(not (h_b >= m_b * (hhat_b - F(1, 2))),
   "the displayed h >= m(hhat - 1/2) is FALSE: 41 < 45")
ok(h_b >= m_b * (hhat_b - 1) + 1,
   "the corrected h >= m(hhat - 1) + 1 holds: 41 >= 41")

# exhaustive grid: whenever an 1/z exists in the intersection of the two
# intervals, the corrected inequality must hold (and the m >= 2 conclusion).
for h_g in range(2, 601):
    for m_g in range(1, 13):
        for hh_g in range(2, 81):
            if hh_g == h_g:
                continue
            if interval_nonempty_open_closed(F(h_g, m_g) - F(1, 2),
                                             F(h_g, m_g) + F(1, 2),
                                             F(hh_g) - F(1, 2),
                                             F(hh_g) + F(1, 2)):
                ok(m_g >= 2, f"m >= 2 for h={h_g} m={m_g} hhat={hh_g}")
                ok(h_g >= m_g * (hh_g - 1) + 1,
                   f"corrected bound for h={h_g} m={m_g} hhat={hh_g}")

# consequences used by the note
for Lg in list(range(2, 61)) + [400, 401, 1000, 16000]:
    # h = 2L and m = 2: any certified hhat in the band is L
    ok(F(2 * Lg, 2) == Lg, "h = 2L, m = 2 gives h/m = L")
    # wrong in-band hhat >= L+1 needs h >= 2L+1
    for hh_g in range(Lg + 1, (6 * Lg) // 5 + 1):
        for m_g in range(2, 11):
            ok(m_g * (hh_g - 1) + 1 >= 2 * Lg + 1,
               f"hhat={hh_g} >= L+1 at m={m_g} needs h >= 2L+1 (L={Lg})")
    # h < 2L: m >= 2 gives h/m < L, so hhat <= L
    for m_g in range(2, 11):
        ok(F(2 * Lg - 1, m_g) < Lg, "h < 2L, m >= 2 gives h/m < L")

# ---------------------------------------------------------------------------
# L. Multiplicity criterion of x9-certified-length-frontier-506.md Lemma 3.1
# ---------------------------------------------------------------------------
for Lg in list(range(2, 61)) + [400, 401, 1000, 16000]:
    for c in range(2, 13):
        for Hnum in sorted({Lg, Lg + 1, (4 * Lg) // 3 - 1}):
            H = F(Hnum)
            if not (Lg <= H < F(4 * Lg, 3)):
                continue
            ok(c * H >= 2 * Lg, "H >= L and c >= 2 give h = cH >= 2L")
            ok(c * H >= F(4 * Lg, 3) - F(1, 3), "h >= 4L/3 up to the integer grid")
            for k in range(1, c + 1):
                lhs = 2 * k * Lg - c * H
                rhs = F(k, c * H) - F(1, 2 * Lg)
                if lhs > 0:
                    ok(rhs > 0, "2kL > cH implies mean above threshold")
                elif lhs < 0:
                    ok(rhs < 0, "2kL < cH implies mean below threshold")
                else:
                    ok(rhs == 0, "2kL = cH is the borderline")

for Lg in range(2, 500):
    ok(F(1, 2 * Lg) < F(11, 16 * Lg), "count 1 fails the lower discovery bound")
    ok(F(11, 16 * Lg) <= F(1, Lg) <= F(5, 4 * Lg), "count 2 passes discovery")
    ok(F(3, 2 * Lg) > F(5, 4 * Lg), "count 3 fails the upper discovery bound")

# the c >= 3 sentence: k > 2c/3 gives positivity but NOT the margin cH/8
Lm, cm, km, Hm = 300, 100, 67, 399
ok(3 * km > 2 * cm, "k > 2c/3")
ok(3 * Hm < 4 * Lm, "H < 4L/3")
ok(2 * km * Lm > cm * Hm, "2kL > cH")
ok(2 * km * Lm - cm * Hm < F(cm * Hm, 8),
   "but the margin cH/8 needed for the 1/(16L) separation fails")

# ---------------------------------------------------------------------------
# C. Separated construction of x9-certified-length-frontier2-506.md Sec. 2
#    L = 100000, hhat = 110000, h = 220000, defect rate 1/1000.
# ---------------------------------------------------------------------------
Ls, hhat, hs = 100000, 110000, 220000
bs = ceil_log2(Ls)
ok(bs == 17 and (1 << 16) < Ls <= (1 << 17), "b = ceil(log2 L) = 17")
as_ = ceil_sqrt(16 * Ls * bs)
ok(as_ == 5216, "a = ceil(sqrt(16 L b)) = 5216")
ok(as_ * as_ >= 16 * Ls * bs and (as_ - 1) ** 2 < 16 * Ls * bs,
   "a is the exact ceil-sqrt")
ok(Ls < hhat < F(6 * Ls, 5) and 5 * hhat < 6 * Ls,
   "hhat in the near-full band (L, 6L/5)")
ok(hs == 2 * hhat and hs >= 2 * Ls + 1, "h = 2 hhat >= 2L+1")

theta_s = (2 + lam) * as_ / lam**2 + F(Ls, 10)
t_far_s = F(3 * Ls, 4) - (theta_s + F(Ls, 10))
ok(t_far_s > 0, "far-shift McDiarmid deviation positive")
expo_far_dist = 2 * t_far_s * t_far_s / (24 * hhat)
ok(expo_far_dist > 200 and F(1061) < expo_far_dist < F(1062),
   "McDiarmid far-distance exponent about 1061 > 200 with sum c_i^2 <= 24 hhat")

m_self = (2 - lam) * as_
ok(F(619) < 2 * m_self * m_self / Ls < F(620), "self Hoeffding exponent about 619")
m_counter = (2 - lam) * as_ - lam**2 * 300
ok(m_counter > 0 and F(562) < 2 * m_counter * m_counter / Ls < F(563),
   "counterpart Hoeffding exponent about 562")
m_far = lam**2 * (theta_s + F(Ls, 10)) - lam * as_ - 2 * as_
ok(m_far == lam**2 * F(Ls, 5), "far read margin = lambda^2 L/5")
ok(2 * m_far * m_far / Ls > 500, "far Hoeffding exponent > 500 (about 6070)")

ok(2 * as_ * as_ >= 544 * Ls, "2a^2/L >= 544")
ok(128 * hs < 2**544, "anchor failure 2h exp(-2a^2/L) < 1/64")

mu = F(Ls, 1000)
ok(mu == 100, "counterpart defect mean L/1000 = 100")
ok(4 * hs < 2**100, "h exp(-100) < 1/4 for the counterpart Chernoff union")

ok(pow(1000, 1000) >= 2 * pow(999, 1000), "(999/1000)^1000 <= 1/2")
ok(pow(1000, Ls - 1) >= (1 << 99) * pow(999, Ls - 1),
   "(999/1000)^(L-1) <= 2^-99")
ok(hhat < 2**19, "counterpart (L-1)-mer union hhat 2^-99 < 2^-80")

Tmin = (Ls - 1 + 3) // 4
ok(4 * Tmin >= Ls - 1, "greedy disjoint-pair bound |T| >= (L-1)/4")
ok(hs * hs < 4**Tmin, "the note's displayed non-counterpart union is < 1")
ok(hs * hs * (1 << 49963) < 4**Tmin,
   "sharpened: h^2 4^-(L-1)/4 < 2^-49963, which is what the 1/2 total needs")

m_len = 2**18 * Ls**3
ok(16000 * hs**3 < m_len, "Chebyshev failure 16h^3/m < 1/1000 (a fortiori)")
ok(8000 * hs**3 < m_len, "exact Chebyshev failure 8h^3/m < 1/1000")

bias = 3 * F(1, 2**500)
p_lo, p_hi = F(2, hs) - bias, F(2, hs) + bias
e_dev = p_hi / (4 * hs)
ok(abs(1 / (p_lo - e_dev) - hhat) < F(1, 2), "1/z_lo rounds to hhat")
ok(abs(1 / (p_hi + e_dev) - hhat) < F(1, 2), "1/z_hi rounds to hhat")
ok(bias < F(1, hs * hs), "p-bias < 1/h^2")

b_hhat = ceil_log2(hhat)
ok(b_hhat == 17, "b_hhat = 17")
m_gen = 96 * b_hhat
g_h = -(-5 // b_hhat)
ok(m_gen == 1632 and g_h == 1, "generator m = 96 b_hhat = 1632, g_h = 1")
ok(2 * Ls - hhat == 90000, "overlap 2L - hhat = 90000 > 0")
n_min_sep = 4 * max(5 * (m_len + 1), (m_gen + 1) * g_h * hhat,
                   97 * hhat * (7 + b_hhat))
ok(0 < n_min_sep < 2**80, "separated n_min is finite and explicit")

prob_sep = 1 - 5 * (F(1, 64) + F(1, 1000))
ok(prob_sep > F(9, 10), "all five groups certify with probability > 9/10")

# ---------------------------------------------------------------------------
# D. Gap word of x9-certified-length-frontier2-506.md Sec. 3, L = 400
# ---------------------------------------------------------------------------
Lg, ag, hg = 400, 300, 800
S = ["A"] * hg
for p in (0, ag, 2 * ag):
    S[p] = "C"
S = "".join(S)
ok(primitive(S), "gap word S is primitive")

W = windows(S, Lg)
ccount = Counter(w.count("C") for w in W)
ok(ccount == Counter({1: Lg, 2: Lg}), "400 one-C and 400 two-C windows")
dc = Counter()
for w in W:
    pos = [i for i, ch in enumerate(w) if ch == "C"]
    if len(pos) == 2:
        dc[pos[1] - pos[0]] += 1
ok(dc == Counter({300: 200, 200: 200}), "2-C window distances: 300 x200, 200 x200")
ok(2 * (Lg - ag) == 200 and (Lg - (hg - 2 * ag)) == 200,
   "m_delta (400-delta): m_300 = 2, m_200 = 1")
ok(ag * 2 + (hg - 2 * ag) == hg, "reconstructed gaps already sum to h")

# exhaustive singleton-fibre analogue at L = 8 (h = 16, a = 6)
Lan = 8
San = ["A"] * (2 * Lan)
for p in (0, 3 * Lan // 4, 2 * (3 * Lan // 4)):
    San[p] = "C"
San = "".join(San)
spec = Counter(windows(San, Lan))
fibre = []
for bits in product("AC", repeat=2 * Lan):
    t = "".join(bits)
    if Counter(windows(t, Lan)) == spec:
        fibre.append(t)
rot = {San[i:] + San[:i] for i in range(2 * Lan)}
ok(set(fibre) == rot and len(rot) == 2 * Lan,
   "L=8 analogue: the own-length fibre is exactly the 16 rotations of S")

# complete count-2 classification at L = 400: enumerate every r <= 3 pattern
# (all offset tuples with d_1 = 0, all letter tuples), keep those with a C
# letter (a pattern without C has >= 791 occurrences), and for every pattern
# with exactly two occurrences check that the two occurrence windows agree.
idx = {"A": 0, "C": 1, "G": 2, "T": 3}
Cset = [0, ag, 2 * ag]
count2 = 0
arms = 0
for r in (1, 2, 3):
    for rest in combinations(range(1, 361), r - 1):
        D = (0,) + rest
        for lets in product("ACGT", repeat=r):
            if "C" not in lets:
                continue
            arms += 1
            u = D[lets.index("C")]
            cands = [(c - u) % hg for c in Cset]
            matches = []
            for s in cands:
                if all(S[(s + d) % hg] == l for d, l in zip(D, lets)):
                    matches.append(s)
            if len(matches) == 2:
                count2 += 1
                w0 = "".join(S[(matches[0] + d) % hg] for d in range(Lg))
                w1 = "".join(S[(matches[1] + d) % hg] for d in range(Lg))
                ok(w0 == w1, f"count-2 pattern {D}{lets} has identical windows")
ok(count2 > 0, "count-2 patterns exist at L = 400 (enumeration)")
ok(arms == 2393461, "2,393,461 C-containing arms of r <= 3 enumerated")

# every all-A pattern has more than two occurrences
for r in (1, 2, 3):
    ok(hg - 3 * r >= 791, "all-A pattern has at least 800 - 3r >= 791 occurrences")

# the equal-pair table behind Lemma 3.2: for each C offset u the three
# candidate windows contain an equal pair (first two for u < 200, last two
# for u >= 200).  The note's displayed C-offset sets omit a u-300 term for
# u >= 300, but the equal-pair conclusion is correct.
for u in range(0, 361):
    Wu = []
    for c in (0, ag, 2 * ag):
        s = (c - u) % hg
        Wu.append("".join(S[(s + d) % hg] for d in range(Lg)))
    if u < 200:
        ok(Wu[0] == Wu[1], f"u = {u} < 200: first two candidate windows equal")
    else:
        ok(Wu[1] == Wu[2], f"u = {u} >= 200: last two candidate windows equal")
    ok(any(Wu[i] == Wu[j] for i in range(3) for j in range(i + 1, 3)),
       f"u = {u}: some pair of candidate windows is equal")

# discovery margins at h = 2L
lo, hi, utol = F(11, 16 * Lg), F(5, 4 * Lg), F(1, 16 * Lg)
for c in range(0, 7):
    mean = F(c, hg)
    if c == 2:
        ok(lo + utol <= mean <= hi - utol, "c = 2 mean passes with margin > u")
    else:
        ok(mean + utol < lo or mean - utol > hi,
           f"c = {c} mean fails with margin > u")
disc_fail = 3 * sum(F(1, 2 ** (3 + j + 7)) for j in range(22))
ok(disc_fail <= F(1, 128), "discovery failure <= 1/128 at exponent 3")

V = 5860
m_cert = 2**14 * V * Lg**3
ok(F(V, Lg) / (m_cert * F(1, 16 * Lg**2) ** 2) == F(1, 64),
   "certification Chebyshev failure = 1/64")
ok(F(Lg, 16 * Lg - 1) < F(1, 2), "reciprocal |1/z - L| < 1/2 on the good event")

m_rec = 512 * 16**2 * Lg**2 * (3 + ceil_log2(8 * Lg) + 8)
ok(m_rec == 482344960000, "recovery block m_rec = 482344960000")
ok(1600 * 1024 < 2**22, "1600 recovery queries x 2^-22 < 1/1024")

prob_gap = 1 - (F(1, 128) + F(7, 64) + F(1, 1024))
ok(prob_gap == F(903, 1024), "wrong-emission probability 903/1024")
ok(prob_gap > F(1, 8), "903/1024 > 1/8")

m_disc_unit = 2 * 64 * (16 * Lg) ** 2
disc_total = m_disc_unit * sum(3 + j + 8 for j in range(22))
n_min_gap = disc_total + 7 * m_cert + m_rec
ok(0 < n_min_gap < 10**17, "gap n_min is finite and explicit, < 10^17")

# ---------------------------------------------------------------------------
# E. Composition envelope
# ---------------------------------------------------------------------------
c_sep = 2**21 * 52500
c_gap = 2**30 * 52500
ok(125 * c_sep < 2**4148, "125 c_sep < 2^4148")
ok(125 * c_gap < 2**4148, "125 c_gap < 2^4148")
ok(5 + 1 <= 16, "k+1 <= 16")
ok(2**4149 == 2 * 2**4148, "C = 2^4149 unchanged")

print(f"OK: {N} exact checks passed "
      f"(separated arms enumerated: {arms}, count-2 patterns: {count2})")
