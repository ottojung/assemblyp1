#!/usr/bin/env python3
"""Finite exact checks for x9-certified-length-frontier2-506.md (#506, milestone 2).

Standard library only. Exact integers and Fractions throughout; no floating
point in any assertion; no randomness. Checks the finite numerals, exponent
bounds and small-analogue enumerations of the note; the analytical steps
(McDiarmid/Hoeffding/Chebyshev applications, the gap-reconstruction argument)
are the proofs in the note.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

N = 0


def ok(cond, msg):
    global N
    assert cond, "FAILED: " + msg
    N += 1


def ceil_isqrt(x):
    r = int(x ** 0.5)
    while r * r < x:
        r += 1
    while r * r > x and (r - 1) * (r - 1) >= x:
        r -= 1
    return r


def ceil_log2(x):
    # smallest b with 2**b >= x, exact integer arithmetic
    b = 0
    while (1 << b) < x:
        b += 1
    return b


# ---------- A: separated construction constants (L = 100000) ----------
L = 100000
hhat = 110000
h = 2 * hhat
lam = F(14, 15)
eps = F(1, 20)
p0 = F(29, 300)
ok(eps * (1 + lam) == p0, "p0 = eps(1+lambda)")
b = ceil_log2(L)
ok(b == 17 and (1 << 16) < L <= (1 << 17), "b = ceil(log2 L) = 17")
a = ceil_isqrt(16 * L * b)
ok(a == 5216, "a = ceil(sqrt(16Lb)) = 5216")
ok(a * a >= 16 * L * b and (a - 1) * (a - 1) < 16 * L * b, "a is the exact ceil-sqrt")
ok(L < hhat < F(6 * L, 5) and 5 * hhat < 6 * L, "hhat in the certified band (L, 6L/5)")
ok(h == 220000 and h >= 2 * L + 1, "h = 2*hhat >= 2L+1")

theta_c = (2 + lam) * a / lam**2 + F(L, 10)
t_far = F(3 * L, 4) - (theta_c + F(L, 10))
ok(t_far > 0, "far-shift deviation positive")
expo_far_dist = 2 * t_far * t_far / (24 * hhat)
ok(expo_far_dist > 200, "McDiarmid far-distance exponent > 200 (sum c_i^2 <= 24 hhat)")

margin_self = (2 - lam) * a
margin_counter = (2 - lam) * a - lam**2 * 300
margin_far = lam**2 * (theta_c + F(L, 10)) - lam * a - 2 * a
for name, mg in (("self", margin_self), ("counterpart", margin_counter), ("far", margin_far)):
    ok(mg > 0, f"{name} margin positive")
    ok(2 * mg * mg / L > 500, f"{name} Hoeffding exponent > 500")

# anchor good event: 2h exp(-2a^2/L) <= 1/64 via exp(-x) <= 2^-x
ok(2 * a * a >= 544 * L, "2a^2/L >= 544")
ok(64 * 2 * h < 2**544, "anchor failure < 1/64")

# counterpart distance Chernoff numbers: mu = L/1000 = 100, bound 300 (delta = 2)
mu = F(L, 1000)
ok(mu == 100, "counterpart defect mean 100")
ok(mu * 4 / 4 == 100, "multiplicative Chernoff exponent mu*delta^2/(2+delta) = 100 at delta=2")
ok(4 * h < 2**100, "h * exp(-100) < 1/4")

# (L-1)-mer distinctness numerals
ok(pow(1000, 1000) >= 2 * pow(999, 1000), "(999/1000)^1000 <= 1/2, hence ^99999 <= 2^-99")
ok(hhat < 2**19, "counterpart (L-1)-mer collision union hhat*2^-99 < 2^-80")
Tmin = (L - 1 + 3) // 4  # greedy disjoint pairs >= ceil((L-1)/4)
ok(4 * Tmin >= L - 1, "greedy block bound: |T| >= (L-1)/4")
ok(h * h < 4**Tmin, "non-counterpart (L-1)-mer union bound < 1")

# length-stage Chebyshev: 16 h^3 / m < 1/1000, m = 2^18 L^3
m_len = 2**18 * L**3
ok(16000 * h**3 < m_len, "Chebyshev failure 16h^3/m < 1/1000")
ok(F(1, 64) + F(1, 1000) <= F(1, 50), "per-group failure <= 1/50 (crude)")
ok(1 - 5 * (F(1, 64) + F(1, 1000)) > F(1, 8), "all-5-groups success > 1/8 (in fact > 9/10)")

# generator constants at hhat
b_hhat = ceil_log2(hhat)
ok(b_hhat == 17, "b_hhat = 17")
m_gen = 96 * b_hhat
g_h = -(-5 // b_hhat)
ok(m_gen == 1632 and g_h == 1, "generator m = 96 b_hhat = 1632, g_h = 1")
ok(2 * L - hhat > 0, "overlap of two length-L arcs on hhat-circle positive")

# n_min (explicit guard products, times 4 for half-blocks)
n_min_sep = 4 * max(5 * (m_len + 1), (m_gen + 1) * hhat, 97 * hhat * 24)
ok(0 < n_min_sep < 2**80, "separated n_min finite explicit bound")

# ---------- B: separated reciprocal rounding (exact endpoints) ----------
bias = 3 * F(1, 2**500)  # |p - 2/h| <= 3 * 2^-500
p_lo = F(2, h) - bias
p_hi = F(2, h) + bias
e_dev = p_hi / (4 * h)
z_lo, z_hi = p_lo - e_dev, p_hi + e_dev
ok(z_lo > 0, "z positive on the good event")
ok(abs(1 / z_lo - hhat) < F(1, 2), "1/z_lo within 1/2 of hhat: rounds to hhat")
ok(abs(1 / z_hi - hhat) < F(1, 2), "1/z_hi within 1/2 of hhat: rounds to hhat")
ok(bias < F(1, h * h), "p-bias < 1/h^2")

# ---------- C: gap construction constants (L = 400) ----------
Lg = 400
ag = 300
hg = 800
ok(4 * ag == 3 * Lg and 2 * ag + (hg - 2 * ag) == hg, "gaps a,a,2L-2a = 300,300,200 sum to h")
ok(ag <= (9 * Lg) // 10, "pattern span a <= floor(9L/10)")
ok(hg - 2 * ag == 200 and 2 * ag > Lg, "min 3-C covering arc 2a = 600 > L: no window has 3 C")
ok(ag - 1 < Lg and hg - 2 * ag - 1 < Lg, "max A-run 299 < L: no window has 0 C")
# window distance counts in S: dist a: 2*(L-a) = 200; dist 2L-2a: 1*(L-(2L-2a)) = 200
ok(2 * (Lg - ag) == 200 and (Lg - (hg - 2 * ag)) == 200, "2C-window distance counts 200/200")
ok(200 // (Lg - ag) == 2 and 200 // (Lg - (hg - 2 * ag)) == 1, "gap multiplicities 2 and 1")
ok(ag * 2 + (hg - 2 * ag) == hg, "reconstruction: sum of gaps < L already equals h")

# discovery: K arms, J rounds, margins at h = 2L
s_max = (9 * Lg) // 10
K = 4 + 16 * s_max + 64 * (s_max * (s_max - 1) // 2)
ok(K == 4141444, "K = 4141444 arms")
J = ceil_log2(K)
ok(J == 22, "J = 22 rounds")
lo, hi = F(11, 16 * Lg), F(5, 4 * Lg)
utol = F(1, 16 * Lg)
for c in range(0, 7):
    mean = F(c, hg)
    if c == 2:
        ok(lo + utol <= mean <= hi - utol, "c=2 mean passes test with margin > u")
    else:
        ok(mean + utol < lo or mean - utol > hi, f"c={c} mean fails test with margin > u")
# halving failure sum: 3 * sum_j 2^{-(3+j+7)} <= 1/128
disc_fail = 3 * sum(F(1, 2 ** (3 + j + 7)) for j in range(J))
ok(disc_fail <= F(1, 128), "discovery failure <= 1/128 at u=3")

# certification: m_group, Chebyshev 1/64, reciprocal
V = 5860
m_cert = 2**14 * V * Lg**3
ok(F(V, Lg) / (m_cert * F(1, 16 * Lg**2) ** 2) == F(1, 64), "certification Chebyshev = 1/64")
ok(F(Lg, 16 * Lg - 1) < F(1, 2), "reciprocal |1/z - L| < 1/2 on cert good event")
q_min = Lg - s_max
ok(q_min == 40 and 577 * 10 <= V, "variance 577/q <= 5860/L for q >= L/10")

# recovery: m_rec and union bound
m_rec = 512 * 16**2 * Lg**2 * (3 + ceil_log2(8 * Lg) + 8)
ok(m_rec == 482344960000, "m_rec = 482344960000")
ok(ceil_log2(8 * Lg) == 12, "ceil(log2(8L)) = 12 at L=400")
ok(1600 * 1024 < 2**22, "recovery union failure < 1/1024 (1600 queries x 2^-22)")

# total wrong-emission probability > 1/8
prob_gap = 1 - (F(1, 128) + F(7, 64) + F(1, 1024))
ok(prob_gap == F(903, 1024) and prob_gap > F(1, 8), "gap wrong-emission prob >= 903/1024 > 1/8")

# n_min total (discovery blocks + certification + recovery)
m_disc_unit = 2 * 64 * (16 * Lg) ** 2
disc_total = m_disc_unit * sum(3 + j + 8 for j in range(J))
n_min_gap = disc_total + 7 * m_cert + m_rec
ok(0 < n_min_gap < 10**17, "gap n_min finite explicit bound")
ok(disc_total == 5242880000 * 473, "discovery reserved total exact")

# ---------- D: gap analogue exhaustive at L = 20 ----------
def gap_word(Lx):
    ax = 3 * Lx // 4
    hx = 2 * Lx
    S = ["A"] * hx
    for p in (0, ax, 2 * ax):
        S[p] = "C"
    return "".join(S), ax


def windows_of(w, Lx):
    ww = w + w
    return [ww[s:s + Lx] for s in range(len(w))]


def primitive_of(w):
    hx = len(w)
    return all(not (hx % d == 0 and w == w[:d] * (hx // d)) for d in range(1, hx))


La = 20
Sa, aa = gap_word(La)
ha = 2 * La
smax_a = (9 * La) // 10
Wa = windows_of(Sa, La)
ok(primitive_of(Sa), "analogue S primitive")
ok(Counter(w.count("C") for w in Wa) == Counter({1: La, 2: La}), "analogue window C-counts")
dc = Counter()
for w in Wa:
    pos = [i for i, ch in enumerate(w) if ch == "C"]
    if len(pos) == 2:
        dc[pos[1] - pos[0]] += 1
ok(dc == Counter({15: 10, 10: 10}), "analogue 2C-window distance counts")
# reconstruction arithmetic at the analogue
ok(10 % (La - aa) == 0 and 10 // (La - aa) == 2, "analogue m_a = 2")
ok(10 % (La - (ha - 2 * aa)) == 0 and 10 // (La - (ha - 2 * aa)) == 1, "analogue m_long = 1")
ok(2 * aa + (ha - 2 * aa) == ha, "analogue gap sum = h")

wwa = Sa + Sa
c2_seen = 0
target_found = False
for r in (1, 2, 3):
    for rest in combinations(range(1, smax_a + 1), r - 1):
        offs = (0,) + rest
        for lets in product("ACGT", repeat=r):
            occ = []
            for t in range(ha):
                if all(wwa[t + o] == c for o, c in zip(offs, lets)):
                    occ.append(t)
                    if len(occ) > 2:
                        break
            if len(occ) == 2:
                c2_seen += 1
                ok(Wa[occ[0]] == Wa[occ[1]],
                   f"analogue c=2 pattern {offs}{lets} has identical occurrence windows")
                if offs == (0, aa) and lets == ("C", "C"):
                    target_found = True
                    ok(sorted(occ) == [0, aa], "target pattern occurrences {0,a}")
ok(c2_seen > 0 and target_found, "analogue: count-2 patterns exist incl. target")

# ---------- E: composition envelope (unchanged) ----------
c_sep = 2**21 * 52500
c_gap = 2**30 * 52500
ok(125 * c_sep < 2**4148, "125 c_sep < 2^4148")
ok(125 * c_gap < 2**4148, "125 c_gap < 2^4148")
ok(5 + 1 <= 16, "k+1 <= 16")
ok(2**4149 == 2 * 2**4148, "C = 2^4149 unchanged")

print(f"OK: {N} exact checks passed")
