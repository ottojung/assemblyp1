#!/usr/bin/env python3
"""Exact verifier for the near-periodic noisy-count transfer note (#506, B=L slice).

Standard library only; integers and Fraction; no floats, no Monte Carlo.
Checks: [A] toolbox constants; [B] variance bound and Bernstein exponent
budgets (consensus constant 64, deviation max(1/6, B/8); coarse Hoeffding);
[C] robust-BN arithmetic grid (linear inequalities, M >= max(7h, 118));
[D] variance identity sigma^2(B) on exact cells; [E] repaired SC2/SC3
shape-split sweep at M=9 over all real p (no R=1 at D in {2,3,4});
[F] margin refutation cell: centre outputs, empirical declines with
probability >= 2/5 (Berry-Esseen constant 3/5, Chebyshev, Hoeffding);
[G] conditional-reproduction margin identities.
Run: python3 docs/research/verify_506_near_periodic_noisy.py
"""
from fractions import Fraction
from math import comb

FAIL = []


def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        FAIL.append(msg)


def rnd(x: Fraction) -> int:
    """Half-to-even rounding of a Fraction to an integer."""
    n = x.numerator // x.denominator  # floor
    rem = x - n
    if rem < Fraction(1, 2):
        return n
    if rem > Fraction(1, 2):
        return n + 1
    return n if n % 2 == 0 else n + 1


# ---------------------------------------------------------------- [A]
print("[A] toolbox")
ok(27**7 >= 2**10 * 10**7, "[A] ln2 <= 7/10 (27^7 >= 2^10*10^7)")
ok(Fraction(8877691, 3265920) < Fraction(14, 5),
   "[A] e < 14/5 by exact series bound (partial+tail = 8877691/3265920)")
ok(14**7 < 2000 * 5**7, "[A] (14/5)^7 < 2000, hence e^7 < 2000 <= L, ln L > 7")
ok(118**2 <= 2000 * 7, "[A] M >= sqrt(L ln L) >= sqrt(2000*7) > 118 for L>=2000")

# ---------------------------------------------------------------- [B]
print("[B] variance bound and Bernstein budgets (C_N = 64, dev = max(1/6, B/8))")
# sigma^2(B)/M <= 15/784 + 15B/(14M) + B(1-B/M) <= 15/784 + 15B/(14*118) + B.
# dev = 1/6 regime (B <= 4/3): denom/M = 2*sigma2/M + (15/14)*(2/3)*(1/6).
sig_over_M_small = Fraction(15, 784) + Fraction(15, 14 * 118) * Fraction(4, 3) + Fraction(4, 3)
denom_small = 2 * sig_over_M_small + Fraction(5, 42)
coef_small = Fraction(64, 36) / denom_small
ok(coef_small >= Fraction(62, 100),
   f"[B] dev=1/6 exponent >= {coef_small} sh >= (62/100) sh (B<=4/3)")
# dev = B/8 regime (B >= 4/3): denom/M <= c0 + c1*B with
# c0 = 30/784, c1 = 2*(1 + 15/1652) + 5/56. Exponent coeff = B^2/(c0+c1 B) (times sh).
c0 = Fraction(30, 784)
c1 = 2 * (1 + Fraction(15, 1652)) + Fraction(5, 56)
bstar = Fraction(62, 100) * c1 / 2
ok(bstar < Fraction(4, 3), f"[B] quadratic vertex B*={bstar} approx < 4/3 (increasing beyond)")
val43 = Fraction(100) * Fraction(16, 9) - 62 * (c0 + c1 * Fraction(4, 3))
ok(val43 >= 0, f"[B] 100B^2 >= 62(c0+c1B) at B=4/3 (margin {val43} >= 0), hence all B>=4/3")
# Lambda = ln(16h) + u ln2 <= 28/10 + (1/2)lnL + (7/10)u; LHS >= (62/100)*2*s (h>=2).
# LHS-RHS >= (54/100)u + (74/100)lnL - 28/10 >= (54*3 + 74*7 - 280)/100 > 0.
ok(54 * 3 + 74 * 7 - 280 > 0,
   "[B] (62/100)*2s >= ln(16h)+u*ln2 for h>=2 (u>=3, lnL>=7), margin 4")
# h=1 separate: sigma^2/M <= 225/784.
denom_h1 = 2 * Fraction(225, 784) + Fraction(5, 42)
coef_h1 = Fraction(64, 36) / denom_h1
ok(coef_h1 >= Fraction(5, 2), f"[B] h=1 dev exponent >= {coef_h1} s >= (5/2)s")
ok(Fraction(18, 10) * 3 + Fraction(5, 2) * 7 - Fraction(28, 10) > 0,
   "[B] (5/2)s >= ln16 + u ln2 for h=1 (u>=3, lnL>=7)")
ok(Fraction(16, 9) >= Fraction(5, 2) * (Fraction(225, 392) + Fraction(5, 56) * Fraction(4, 3)),
   "[B] h=1 dev=B/8 regime at B=4/3: B^2 >= (5/2)(225/392+5B/56)")
# Coarse Hoeffding event E1 (dev M/16): exponent >= 49N/7200 >= 871*s.
ok(49 * 128000 >= 7200 * 871, "[B] E1 exponent >= 871 s (N>=128000 s)")
ok(Fraction(8710) >= Fraction(7, 2) + Fraction(6, 5) * 10,
   "[B] E1 exponent >= ln(32h)+t ln2 <= 7/2 + (1/2)lnL + (7/10)u (s>=10, slopes < 871)")

# ---------------------------------------------------------------- [C]
print("[C] robust-BN arithmetic (grid h=1..5000, M0=max(7h,118); linear in h)")
bad = []
for h in range(1, 5001):
    M0 = max(7 * h, 118)
    bound = 2 * h + Fraction(22, 21)  # (12/7)+(3h-1)(2/3) = 2h + 22/21
    checks = [
        Fraction(12, 7) + (3 * h - 1) * Fraction(2, 3) == bound,
        Fraction(M0, 2) > bound,                              # p0<=1/2: Dbar>=M/2
        Fraction(3, 7) * M0 + Fraction(3, 7) > bound,         # single pair D>=3, p0<=4/7
        Fraction(1, 3) * M0 + Fraction(2, 3) > bound,         # >=2 pairs (1-p0>=1/3, D>=2)
        3 * (M0 - 2) > 14 * (h - 1),                          # structural D=2: 14(h-1)<3(M-2)
        M0 - 2 > 6 * h + Fraction(1, 7),                      # D=1: p0>2/3 (1-p0<1/3)
        M0 >= Fraction(11, 2) * h + Fraction(22, 21),         # Case B entry >= (7/2)h
    ]
    if not all(checks):
        bad.append(h)
ok(not bad, f"[C] all robust-BN linear inequalities on grid h=1..5000 (bad={bad[:5]})")
ok(Fraction(7, 2) * Fraction(7, 8) > Fraction(3, 2),
   "[C] Case B: z >= (7/8)(7h/2) > 3/2, round >= 3 (not 1)")

# ---------------------------------------------------------------- [D]
print("[D] variance identity on exact cells")
# Deterministic LCG; random fold profiles, rational p (denominator 20).
seed = 123456789


def nxt(n):
    global seed
    seed = (6364136223846793005 * seed + 1442695040888963407) % (1 << 64)
    return seed % n


def var_bound_check():
    Kdiag = Fraction(19, 20)
    Koff = Fraction(1, 60)
    trials = 0
    for _ in range(240):
        h = 2 + nxt(4)          # 2..5
        M = 5 + nxt(6)          # 5..10
        # class-0 fold rows: compositions of M into 4 letters
        rows0 = []
        for _c in range(h):
            cuts = sorted(nxt(M + 1) for _ in range(3))
            row = [cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], M - cuts[2]]
            rows0.append(row)
        # class kappa row for bin c is class-0 row c-kappa (Lemma S)
        pw = [nxt(21) for _ in range(h)]
        if sum(pw) == 0:
            pw[0] = 1
        tot = sum(pw)
        p = [Fraction(x, tot) for x in pw]
        for c in range(h):
            for a in range(4):
                # per-class mean/variance of g_{c,a}
                mus = []
                vars_ = []
                for kap in range(h):
                    row = rows0[(c - kap) % h]
                    mu = Fraction(M, 60) + Fraction(14, 15) * row[a]
                    var = sum(Fraction(row[l]) * (Kdiag if l == a else Koff)
                              * (1 - (Kdiag if l == a else Koff)) for l in range(4))
                    mus.append(mu)
                    vars_.append(var)
                mu_bar = sum(p[k] * mus[k] for k in range(h))
                var_bar = sum(p[k] * vars_[k] for k in range(h)) + \
                    sum(p[k] * (mus[k] - mu_bar) ** 2 for k in range(h))
                B = sum(p[k] * rows0[(c - k) % h][a] for k in range(h))
                # z-scale variance bound: sigma^2(B) = 15M/784 + 15B/14 + B(M-B)
                sig2 = Fraction(225, 196) * var_bar
                bound = Fraction(15, 784) * M + Fraction(15, 14) * B + B * (M - B)
                if not sig2 <= bound:
                    return trials, False
                trials += 1
    return trials, True


trials, allok = var_bound_check()
ok(allok, f"[D] sigma^2(B) bound holds on {trials} exact entry cells (h=2..5)")

# ---------------------------------------------------------------- [E]
print("[E] h*=2 shape split at M=9 over all real p (repaired SC2/SC3 sweep)")


def compositions(m, parts=4):
    if parts == 1:
        yield (m,)
        return
    for first in range(m + 1):
        for rest in compositions(m - first, parts - 1):
            yield (first,) + rest


def sweep_M9():
    M = 9
    comps = list(compositions(M))
    tests = 0
    for a in comps:
        A = max(a)
        for b in comps:
            Bm = max(b)
            D = 2 * M - A - Bm
            if D not in (2, 3, 4):
                continue
            s = [a[i] + b[i] for i in range(4)]
            cand = {Fraction(0), Fraction(1)}
            for i in range(4):
                d = a[i] - b[i]
                if d != 0:
                    for k in range(M + 1):
                        pp = (Fraction(2 * k + 1, 2) - b[i]) / d
                        if 0 < pp < 1:
                            cand.add(pp)
            for i in range(4):
                for j in range(i + 1, 4):
                    num = b[j] - b[i]
                    den = (a[i] - b[i]) - (a[j] - b[j])
                    if den != 0:
                        pp = Fraction(num, den)
                        if 0 < pp < 1:
                            cand.add(pp)
            sc = sorted(cand)
            pts = list(sc) + [(sc[i] + sc[i + 1]) / 2 for i in range(len(sc) - 1)]
            for p in pts:
                tests += 1
                x = [b[i] + p * (a[i] - b[i]) for i in range(4)]
                y = [s[i] - x[i] for i in range(4)]
                V0 = max(range(4), key=lambda i: (x[i], -i))
                V1 = max(range(4), key=lambda i: (y[i], -i))
                # letter-order argmax: first maximiser
                V0 = next(i for i in range(4) if x[i] == max(x))
                V1 = next(i for i in range(4) if y[i] == max(y))
                R = sum(rnd(x[i]) for i in range(4) if i != V0) + \
                    sum(rnd(y[i]) for i in range(4) if i != V1)
                if R == 1:
                    return tests, False
    return tests, True


ntests, sweepok = sweep_M9()
ok(sweepok, f"[E] M=9, D in {{2,3,4}}, all real p: no R=1 ({ntests} exact tests)")

# ---------------------------------------------------------------- [F]
print("[F] margin refutation cell (L=2000, h*=2, M=1000)")
L, hh, M = 2000, 2, 1000
S = []
for pos in range(L):
    if pos % 2 == 0:
        S.append("C" if pos == 1000 else "A")
    else:
        S.append("C")
# primitivity: every proper divisor period fails
divs = [d for d in range(1, L) if L % d == 0]
prim = all(any(S[i] != S[i % d] for i in range(L)) for d in divs)
ok(prim, "[F] S primitive (no proper period divides)")
row0 = [999, 1, 0, 0]    # bin0 letters A,C,G,T
row1 = [0, 1000, 0, 0]   # bin1
ok(sum(row0) == M and sum(row1) == M, "[F] fold rows sum to M=1000")
p0, p1 = Fraction(1999, 2000), Fraction(1, 2000)
# bars: bin0 = p0*row0 + p1*row1 ; bin1 = p0*row1 + p1*row0
bar00 = [p0 * row0[i] + p1 * row1[i] for i in range(4)]  # bin0 A,C,G,T
bar10 = [p0 * row1[i] + p1 * row0[i] for i in range(4)]  # bin1
ok(bar00[1] == Fraction(2999, 2000) and bar10[0] == Fraction(999, 2000),
   "[F] defect entry bar=2999/2000 rounds to 1; entry (1,A) bar=999/2000 rounds to 0")
Vbar = (next(i for i in range(4) if bar00[i] == max(bar00)),
        next(i for i in range(4) if bar10[i] == max(bar10)))
Rcen = sum(rnd(bar00[i]) for i in range(4) if i != Vbar[0]) + \
    sum(rnd(bar10[i]) for i in range(4) if i != Vbar[1])
ok(Vbar == (0, 1) and Rcen == 1, "[F] centre: V=(A,C) primitive, R=1 (outputs [S] by Thm BN)")
# Entry (1,A): mu_kappa and variance bounds (abstract conditional-law model).
mu_k0 = Fraction(M, 60)
mu_k1 = Fraction(M, 60) + Fraction(14, 15) * 999
mu_bar = p0 * mu_k0 + p1 * mu_k1
var_mean = Fraction(196, 225) * p0 * p1 * 999**2
sig2_max = mu_bar + var_mean   # Var(g) <= E Var + Var(mean) <= mu_bar + var_mean
ok(var_mean >= 400, f"[F] Var(E[g|kappa]) = {var_mean} >= 400, sigma_min >= 20")
ok(mu_bar + var_mean <= 460, "[F] sigma^2_max(1,A) <= 460 (exact value checked)")
Nmin = 64 * 2000 * 10
ok(1131**2 <= Nmin, "[F] sqrt(N) >= 1131 at N >= 64*2000*10")
be = Fraction(3, 5) * M * sig2_max / (20**3 * 1131)
ok(be <= Fraction(3, 100), f"[F] Berry-Esseen ratio <= {be} <= 3/100 (C_BE=3/5)")
# Entry (0,C) lower-tail by Chebyshev.
mu_bar_C = Fraction(M, 60) + Fraction(14, 15) * bar00[1]
var_mean_C = Fraction(196, 225) * p0 * p1 * 999**2
sig2_C = mu_bar_C + var_mean_C
var_zbar = Fraction(225, 196) * sig2_C / Nmin
dist = bar00[1] - Fraction(1, 2)
cheb = var_zbar / dist**2
ok(cheb <= Fraction(1, 1000), f"[F] Pr[z_(0,C) <= 1/2] <= {cheb} <= 1/1000 (Chebyshev)")
# E1 failure <= 32 * 2^-15 <= 1/1000.
ok(49 * Nmin >= 15 * 7200 and Fraction(32, 2**15) <= Fraction(1, 1000),
   "[F] Pr[E1^c] <= 32*2^-15 <= 1/1000 (Hoeffding exponent >= 15)")
# argmax gap on E1: dev <= M/16 = 125/2.
ok(bar00[0] - Fraction(125, 2) > bar00[1] + Fraction(125, 2)
   and bar10[1] - Fraction(125, 2) > bar10[0] + Fraction(125, 2),
   "[F] on E1, empirical argmax = (A,C) = centre V (gaps > 2*125/2)")
mismatch_lb = Fraction(1, 2) - be - cheb - Fraction(1, 1000)
ok(mismatch_lb >= Fraction(2, 5) and mismatch_lb > Fraction(1, 8),
   f"[F] Pr[empirical declines while centre outputs] >= {mismatch_lb} >= 2/5 > delta=1/8")

# ---------------------------------------------------------------- [G]
print("[G] conditional-reproduction margin identities")
ok(Fraction(44, 49) * Fraction(7, 8) == Fraction(11, 14),
   "[G] bar_top >= 44M/49 => z_top >= (7/8)bar_top >= 11M/14 (top gate)")
ok(Fraction(5, 4) + Fraction(1, 6) < Fraction(3, 2),
   "[G] bar_defect <= 5/4 => z_defect < 3/2 (dev <= 1/6)")
ok(Fraction(7, 10) - Fraction(1, 6) > Fraction(1, 2),
   "[G] bar_defect >= 7/10 => z_defect > 1/2 (dev <= 1/6)")
ok(Fraction(1, 3) + Fraction(1, 6) <= Fraction(1, 2),
   "[G] other bars <= 1/3 => z <= 1/2 (round 0)")
ok(Fraction(12, 7) + 3 * 2 * Fraction(2, 3) - Fraction(2, 3) == 2 * 2 + Fraction(22, 21),
   "[G] sum bound at h=2: 12/7 + (3h-1)(2/3) = 2h + 22/21")

print()
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s)")
    raise SystemExit(1)
print("OK: all near-periodic noisy-transfer checks passed")
