#!/usr/bin/env python3
"""Independent audit checker for subsampled-exact-contest-506.md (#506, epsilon = 1/20).

Standard library only; run with `python3 -I`.  Shares no code with the note's
verifier.  Prints "OK: N checks passed" and exits 0, or lists failures and
exits 1.  `--mutate` swaps six claims for false variants; the run must fail.

  [A] constants, from first principles in exact rationals (ln 2 from the series
      sum 1/(j 2^j), e from 1/j!), with the monotonicity in t proved by the sign
      of the derivative of 4 (t + c)/(t - 2) (c > 0 checked) and spot grids.
  [B] the boundary chains: Theorem SX at psi = Psi_{a,theta} with the floor,
      Corollary CP at B = floor(C/71.6) with the floor, for every k = 1..16 and a
      grid of real t; and tightness (C/38.85, C/71.5 fail at t = 3, k = 16).
  [C] Lemma SL slack for all B >= 3 and all L >= 2 (monotone envelopes).
  [D] Lemma BP against a from-definition cyclic convolution (no NTT), with the
      sharp length: N = 2L - 1 suffices, N = 2L - 2 fails on some case.
  [E] Lemma LH on synthetic profiles (h up to 2400, L up to 300, m up to 1e6),
      including the worst tail (all other windows at level M* - K - 1), against
      an exact big-integer + 80-digit Decimal reference; N_K < 912 m L h^2.
  [F] Lemma SX / two-point facts exactly on small read laws: Pr[Lambda <= 1]
      <= e^{1/2} BC^m, the prefactor is needed, sum min(P^m,Q^m) >= BC^{2m}/2.
  [G] (R0) and Corollary BL arithmetic with integers: B > 1.3e20, BL > 7e28,
      h/L > 1.2e11 up to 2^62, the 2^{Psi - 2} equivalence; and the alternative
      share 2 * 3^8 / C of the audited Lemma 1 route (context for R-SX-1).
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

MUT = "--mutate" in sys.argv[1:]
N_OK = 0
BAD = []


def ok(c, msg):
    global N_OK
    N_OK += 1
    if not c:
        BAD.append(msg)


# ------------------------------------------------------------ brackets
def ln2_br(n=200):
    # ln 2 = sum_{j>=1} 1/(j 2^j); tail after n terms <= 1/((n+1) 2^n)
    s = sum(F(1, j * 2 ** j) for j in range(1, n + 1))
    return s, s + F(1, (n + 1) * 2 ** n)


def e_br(n=60):
    s, f = F(0), 1
    for j in range(n):
        f = f * j if j else 1
        s += F(1, f)
    return s, s + F(2, f * n)


L2LO, L2HI = ln2_br()
ELO, EHI = e_br()
ok(L2HI - L2LO < F(1, 10 ** 55), "ln2 bracket")
ok(F(2718281828, 10 ** 9) < ELO < EHI < F(2718281829, 10 ** 9), "e bracket")

C = F(3 * 10 ** 14)
PHI4 = F(388, 10) if MUT else F(389, 10)
PHI2 = F(349, 10)
SB = F(715, 10) if MUT else F(716, 10)
SL = (1 - 1 / C) * (1 - F(1, 10 ** 6))


# ------------------------------------------------------------ [A]
def phi_hi(t, a, k=16):
    # 4 (t ln2 + ln(a k) + 1/2)/((t-2) ln2) = 4 (t + log2(a k) + 1/(2 ln2))/(t-2)
    return 4 * (t + F(math.log2(a * k)) + 1 / (2 * L2LO)) / (t - 2)


def sb_hi(t, k=16):
    # eta = ln(8 e k / delta) = ln(8k) + 1 + t ln2 ; need 1.5 eta + 0.5
    # ratio 4 (1.5 eta + 0.5)/((t-2) ln2) = 4 (1.5 (t + log2 8k) + 2/ln2)/(t-2)
    return 4 * (F(3, 2) * (t + F(math.log2(8 * k))) + 2 / L2LO) / (t - 2)


for a in (2, 4):
    c = F(math.log2(16 * a)) + 1 / (2 * L2HI)
    ok(c > 0, "Phi_%d is 4(t+c)/(t-2) with c>0 (decreasing)" % a)
ok(F(3, 2) * 7 + 2 / L2HI > 0, "strong-beating ratio decreasing")
p4, p2, sb = phi_hi(F(3), 4), phi_hi(F(3), 2), sb_hi(F(3))
ok(F(388853, 10000) < p4 < F(388855, 10000), "Phi_4(3) = 38.8854")
ok(F(348853, 10000) < p2 < F(348855, 10000), "Phi_2(3) = 34.8854")
ok(F(715415, 10000) < sb < F(715416, 10000), "strong-beating(3) = 71.5416")
ok(p4 <= SL * PHI4, "Phi_4: 38.9 absorbs the slack")
ok(p2 <= SL * PHI2, "Phi_2: 34.9 absorbs the slack")
ok(sb <= SL * SB, "strong beating: 71.6 absorbs the slack")
for num in range(300, 100001, 97):
    t = F(num, 100)
    ok(phi_hi(t, 4) <= p4 and sb_hi(t) <= sb, "grid t=%s" % t)
    for k in (1, 2, 5, 16):
        ok(sb_hi(t, k) <= sb_hi(t, 16), "k-monotone t=%s k=%d" % (t, k))
PSI4, PSI2, CAPB = (3 * 10 ** 15) // 389, (3 * 10 ** 15) // 349, (3 * 10 ** 15) // 716
ok((PSI4, PSI2, CAPB) == (7712082262210, 8595988538681, 4189944134078), "Psi values")
V5 = F(45472, 855)
CB = L2LO / (684 * V5)
ok(C * CB > F(5716, 1000) * 10 ** 9, "C c_B > 5.716e9")


# ------------------------------------------------------------ [B] boundary chains
def ln_hi(x):
    """crude rigorous upper bound on ln x for rational x >= 1: ln x = ln2 * log2 x."""
    # use log2 x <= bitlen bound refined by 2^20-th power
    num, den = x.numerator, x.denominator
    p = 1 << 12
    # log2 x <= ceil(log2(x^p))/p, and x^p's log2 via bit lengths
    v = (num ** p).bit_length() - ((den ** p).bit_length() - 1)
    return L2HI * F(v, p)


for theta in (1, 2, 7):
    for a, PH in ((4, PHI4), (2, PHI2)):
        psi = (theta * C / PH).__floor__()  # Psi_{a,theta}
        for num in list(range(300, 2000, 37)) + [300]:
            t = F(num, 100)
            # worst case under the promise: n_2 D_B = (1-1/C) C (t-2) ln2/4 exactly,
            # theta n_2/psi >= 10^6 (Lemma SL); m >= theta n_2/psi - 1.
            n2D = (1 - 1 / C) * C * (t - 2) * L2LO / 4
            mD = (1 - F(1, 10 ** 6)) * theta * n2D / psi
            for k in (1, 3, 16):
                need = t * L2HI + ln_hi(F(a * k)) + F(1, 2)
                ok(mD >= need, "SX chain a=%d theta=%d t=%s k=%d" % (a, theta, t, k))
# Corollary CP at B = floor(C/71.6), every k = 1..16
for num in list(range(300, 3000, 53)) + [300]:
    t = F(num, 100)
    n2D = (1 - 1 / C) * C * (t - 2) * L2LO / 4
    mD = (1 - F(1, 10 ** 6)) * n2D / ((C / SB).__floor__())
    for k in range(1, 17):
        eta = ln_hi(F(8 * k)) + 1 + t * L2HI  # ln(8k) + 1 + t ln2 (upper bound)
        ok(mD >= F(3, 2) * eta + F(1, 2), "CP chain t=%s k=%d" % (t, k))
# tightness: the rounded constants cannot be lowered past the t = 3 values
t = F(3)
n2D = C * (t - 2) * L2HI / 4
ok(n2D / (C / F(3885, 100)) < 3 * L2LO + 6 * L2LO + F(1, 2), "C/38.85 fails at t=3 (a=4)")
ok(n2D / (C / F(715, 10)) < F(3, 2) * (7 * L2LO + 1 + 3 * L2LO) + F(1, 2), "C/71.5 fails CP at t=3")

# ------------------------------------------------------------ [C] Lemma SL slack
# B > L: psi/n_2 <= 4 (log2 B + 3)/((1-1/C) C c_B B^3 t); envelope decreasing in B;
# at B = 3, t = 3 with log2 3 < 1585/1000:
envB = 4 * (F(1585, 1000) + 3) / ((1 - 1 / C) * C * CB * 27 * 3)
ok(envB <= F(1, 10 ** 6), "SL B>L at B=3")
# monotone: (log2 B + 3)/B^3 decreasing for B >= 1 (derivative sign: 1/ln2 - 3 (log2 B + 3) < 0)
ok(1 / L2LO < 9, "SL envelope decreasing")
# direct psi = h <= B, CP's B/n_2: <= 2/((1-1/C) C c_B B^2 t)
ok(2 / ((1 - 1 / C) * C * CB * 9 * 3) <= F(1, 10 ** 6), "CP slack B/n_2 at B=3")
# B = L: psi <= log2 L + 3 and n_2 >= (1-1/C) C 1e-8 L (t + ln L)/2; at L = 2, t = 3
envL = (1 + 3) / ((1 - 1 / C) * C * F(1, 10 ** 8) * 2 * (3 + L2LO) / 2)
ok(envL <= F(1, 10 ** 6), "SL B=L at L=2")
# L/n_2 (direct at B = L, and CP at B = L): 1/((1-1/C) C 1e-8 (t + ln L)/2)
ok(1 / ((1 - 1 / C) * C * F(1, 10 ** 8) * 3 / 2) <= F(1, 10 ** 6), "CP slack L/n_2")


# ------------------------------------------------------------ [D] Lemma BP
def direct_profile(g, y):
    h, L = len(g), len(y)
    return [sum(y[j] == g[(p + j) % h] for j in range(L)) for p in range(h)]


def cyc(u, s, N):
    return [sum(u[i] * s[(k - i) % N] for i in range(N)) for k in range(N)]


def bp_profile(g, y, N):
    h, L = len(g), len(y)
    out = [0] * h
    for a in "ACGT":
        u = [1 if i < L and y[L - 1 - i] == a else 0 for i in range(N)]
        for b in range(-(-h // L)):
            s = [1 if i <= 2 * L - 2 and i < N and g[(b * L + i) % h] == a else 0 for i in range(N)]
            w = cyc(u, s, N)
            for p in range(L):
                if b * L + p < h:
                    out[b * L + p] += w[(p + L - 1) % N]
    return out


rng = random.Random(20261224)
cases = []
for L in (2, 3):
    for h in range(L, 2 * L + 2):
        for g in itertools.product("AC", repeat=h):
            for y in itertools.product("ACG", repeat=L):
                cases.append(("".join(g), "".join(y)))
for _ in range(120):
    L = rng.randint(2, 11)
    h = rng.randint(L, 6 * L)
    cases.append(("".join(rng.choice("ACGT") for _ in range(h)),
                  "".join(rng.choice("ACGT") for _ in range(L))))
sharp_fail = 0
for g, y in cases:
    L = len(y)
    d = direct_profile(g, y)
    N = 1
    while N < 2 * L:
        N *= 2
    ok(bp_profile(g, y, N) == d, "BP pow2 %s %s" % (g, y))
    ok(bp_profile(g, y, (2 * L - 2) if MUT else (2 * L - 1)) == d, "BP N=2L-1 %s %s" % (g, y))
    if bp_profile(g, y, 2 * L - 2) != d:
        sharp_fail += 1
ok(sharp_fail > 0, "N = 2L-2 fails somewhere (length is sharp)")

# ------------------------------------------------------------ [E] Lemma LH
getcontext().prec = 80
D57, D60 = Decimal(57).ln(), Decimal(60).ln()


def lh_estimate(M, L, m, drop=0):
    h = len(M)
    Ms = max(M)
    K = 0
    while 57 ** K < 16 * m * L * h:
        K += 1
    K = max(0, K - drop)
    cnt = {}
    for v in M:
        cnt[v] = cnt.get(v, 0) + 1
    NK = sum(cnt.get(Ms - j, 0) * 57 ** (K - j) for j in range(K + 1))
    exact_terms = -Decimal(h).ln() - L * D60 + (Ms - K) * D57 + Decimal(NK).ln()
    q = F(1, 32 * m * L)  # rounding each term to the nearest multiple: error <= 1/(64 m L)
    terms = [-Decimal(h).ln(), -L * D60, (Ms - K) * D57, Decimal(NK).ln()]
    rounded = sum(round(x / Decimal(q.numerator) * Decimal(q.denominator)) for x in terms)
    est = Decimal(rounded) * Decimal(q.numerator) / Decimal(q.denominator)
    return exact_terms, est, NK


def ref_lnq(M, L):
    tot = sum(57 ** v for v in M)
    return Decimal(tot).ln() - Decimal(len(M)).ln() - L * D60


worst = Decimal(0)
lh_cases = 0
lh_prof = []
for _ in range(60):
    L = rng.randint(2, 300)
    h = rng.randint(L, 2400)
    top = rng.randint(0, L)
    M = [max(0, top - rng.choice([0, 0, 1, 2, 3, 5, 8, 40])) for _ in range(h)]
    lh_prof.append((M, L))
for L in (2, 10, 100, 300):
    for h in (L, 5 * L, 2400):
        for m in (1, 7, 1000, 10 ** 6):
            K = 0
            while 57 ** K < 16 * m * L * h:
                K += 1
            top = L
            # worst tail: one window at M*, all others just below the cut
            M = [top] + [max(0, top - K - 1)] * (h - 1)
            lh_prof.append((M, L, m))
for item in lh_prof:
    if len(item) == 2:
        (M, L), ms = item, (1, 50, 10 ** 6)
    else:
        M, L, m0 = item
        ms = (m0,)
    ref = ref_lnq(M, L)
    for m in ms:
        ex, est, NK = lh_estimate(M, L, m, drop=2 if MUT else 0)
        tol = Decimal(1) / Decimal(8 * m * L)
        gap = ref - ex
        ok(-(Decimal(10) ** -60) <= gap <= Decimal(1) / Decimal(16 * m * L), "LH truncation one-sided L=%d m=%d" % (L, m))
        ok(abs(ref - est) <= tol, "LH accuracy L=%d h=%d m=%d" % (L, len(M), m))
        ok(NK < 912 * m * L * len(M) ** 2, "N_K bound")
        worst = max(worst, abs(ref - est) / tol)
        lh_cases += 1


# ------------------------------------------------------------ [F] Lemma SX exactly
def law(g, L):
    h = len(g)
    out = {}
    for y in itertools.product("ACGT", repeat=L):
        out["".join(y)] = F(sum(57 ** v for v in direct_profile(g, "".join(y))), h * 60 ** L)
    return out


def le_e(x, y):
    if x <= ELO * y:
        return True
    if x >= EHI * y:
        return False
    raise ValueError("undecided against e")


def sqrt_lo(x, bits=100):
    return F(math.isqrt((x.numerator << (2 * bits)) // x.denominator), 1 << bits)


def sqrt_hi(x, bits=100):
    return sqrt_lo(x, bits) + F(1, 1 << bits)


sx_pairs = [("AC", "AAC", 2), ("AAC", "AACC", 2), ("ACG", "ACGG", 2), ("AAC", "ACC", 2),
            ("AACGT", "AAACGT", 2), ("ACC", "AACC", 3)]
SQE_HI, SQE_LO = sqrt_hi(EHI), sqrt_lo(ELO)
need_pref = 0
sx_cases = 0
for S, g, L in sx_pairs:
    P, Q = law(S, L), law(g, L)
    ys = sorted(P)
    bcl = sum(sqrt_lo(P[y] * Q[y]) for y in ys)
    bch = sum(sqrt_hi(P[y] * Q[y]) for y in ys)
    for m in range(1, (4 if L == 2 else 2) + 1):
        pS = pg = smin = F(0)
        for ms in itertools.combinations_with_replacement(ys, m):
            cnt = {}
            for y in ms:
                cnt[y] = cnt.get(y, 0) + 1
            w = math.factorial(m)
            for c_ in cnt.values():
                w //= math.factorial(c_)
            a_, b_ = F(w), F(w)
            for y, c_ in cnt.items():
                a_ *= P[y] ** c_
                b_ *= Q[y] ** c_
            smin += min(a_, b_)
            # Lambda(S,g) <= 1  <=>  a_ <= e b_ ; decided rigorously by the e bracket
            pS += a_ if le_e(a_, b_) else 0
            pg += b_ if le_e(b_, a_) else 0
        pref = F(1) if MUT else SQE_LO
        for val in (pS, pg):
            ok(val <= pref * bcl ** m, "SX bound %s/%s m=%d" % (S, g, m))
            if val > bch ** m:
                need_pref += 1
            sx_cases += 1
        ok(smin >= bch ** (2 * m) / 2 - F(1, 10 ** 20), "two-point sum-min %s/%s m=%d" % (S, g, m))
ok(need_pref > 0, "the e^{1/2} prefactor is needed for the event Lambda <= 1")

# ------------------------------------------------------------ [G] (R0), Corollary BL, Lemma 1 route
L0 = 550000001
c0 = (4 * L0 - 1).bit_length()
ok(c0 == (31 if MUT else 32), "ceil(log2(4L)) = 32 just above 5.5e8")
c0 = (4 * L0 - 1).bit_length()
hmin = (PSI4 // c0) * L0 + 1  # smallest h with ceil(h/L) * c0 > Psi_4
ok(-(-hmin // L0) * c0 > PSI4 and -(-(hmin - 1) // L0) * c0 <= PSI4, "hmin exact")
ok(hmin > 13 * 10 ** 19, "B >= h > 1.3e20")
ok(hmin * L0 > 7 * 10 ** 28, "B L > 7e28")
ok(hmin > PSI4, "the FFT condition implies the direct one here")
prev = None
for e2 in range(30, 63):
    for Lx in (2 ** e2 - 1, 2 ** e2, 2 ** e2 + 1):
        if Lx <= 5.5e8 or Lx > 2 ** 62:
            continue
        cx = (4 * Lx - 1).bit_length()
        ok(cx <= 64, "ceil log2 4L <= 64 for L <= 2^62")
        hx = (PSI4 // cx) * Lx + 1
        ok(F(hx, Lx) > F(12, 10) * 10 ** 11, "h/L > 1.2e11 at L=%d" % Lx)
        ok(hx >= hmin, "minimum of h at the smallest L")
for P_ in range(3, 70):
    Lmax = 2 ** (P_ - 2)
    ok((4 * Lmax - 1).bit_length() <= P_ < (4 * (Lmax + 1) - 1).bit_length() + 1, "2^{P-2} max L")
    ok((4 * (Lmax + 1) - 1).bit_length() > P_, "L = 2^{P-2}+1 exceeds")
# audited Lemma 1 route (tournament-composition Lemma 1 + m2-plugin Lemma 2):
# delta'' = delta/(4 e k) >= delta/2^8 for k <= 16, so N*(delta'') <= 3^8 N*;
# share 2 * 3^8 / C of the second half suffices for the delta/(2k) budget.
ok(4 * EHI * 16 <= 2 ** 8, "4 e k <= 2^8")
ok(F(2 * 3 ** 8) / PHI2 > 375, "LC improves the audited share 13122/C by a factor > 375")
ok((3 * 10 ** 14) // 13122 == 22862368541, "Lemma 1 route direct range h <= C/13122")

# ------------------------------------------------------------ report
if BAD:
    print("FAILED: %d of %d checks" % (len(BAD), N_OK))
    for key in ("Phi_4:", "strong beating:", "SX chain", "CP chain", "BP N=2L-1", "LH ",
                "SX bound", "ceil(log2(4L))"):
        print("  %-16s %d failures" % (key, sum(1 for b in BAD if b.startswith(key))))
    for b in BAD[:6]:
        print("  -", b)
    sys.exit(1)
print("[A] Phi_4(3)=%.5f Phi_2(3)=%.5f strong-beating(3)=%.5f" % (float(p4), float(p2), float(sb)))
print("[D] Lemma BP cases %d (N=2L-2 fails on %d)" % (len(cases), sharp_fail))
print("[E] Lemma LH cases %d, worst error/tolerance %.4f" % (lh_cases, float(worst)))
print("[F] Lemma SX exact cases %d (prefactor needed in %d)" % (sx_cases, need_pref))
print("[G] (R0): h >= %d at L = %d" % (hmin, L0))
print("OK: %d checks passed" % N_OK)
