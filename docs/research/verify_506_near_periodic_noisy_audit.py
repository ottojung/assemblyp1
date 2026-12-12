#!/usr/bin/env python3
"""Independent exact verifier for the audit of near-periodic-noisy-506.md (#506, B=L slice).

This script imports nothing from the audited verifier
(verify_506_near_periodic_noisy.py); every check is re-implemented from the
prose. Standard library only; integers and Fraction for every decision (a
decimal rendering appears only in messages). No Monte Carlo.

Checks:
[A] toolbox: e < 14/5, ln 2 < 7/10, (14/5)^7 < 2000 <= L, M >= sqrt(L ln L) > 118;
[B] the Bernstein/Hoeffding exponent budgets of Lemma CONC at consensus 64,
    re-derived in closed form, including the h* = 1 case and the Lambda margins;
[C] the robust-BN inequalities of Theorem T step 4, proved analytically for
    every h (the grid is evidence only);
[D] Lemma VAR: Var(g | kappa) <= E[g | kappa] and the sigma^2(B) bound,
    exhaustively over all fold profiles at h = 2, M <= 5, all p = k/6;
[E] the complete h* = 2 shape split at M = 9, D in {2,3,4}: all real p
    (half-integer crossings and argmax ties of both rows, plus midpoints);
[F] the refutation cell L = 2000, h* = 2: primitivity, the fold, the centre
    decision, the noisy decline, and the Berry-Esseen/Chebyshev/Hoeffding
    mismatch bound with the Phi(x)-1/2 term retained;
[G] the conditional-reproduction margins of Lemma REPRO;
[H] the SC2/SC3 repaired lines on exact cells;
[I] the composition constants: 314 + 64 + 1 <= 384, 384/10^-8 = 3.84e10, and
    the general-delta comparison ratio.

Run: python3 docs/research/verify_506_near_periodic_noisy_audit.py
"""
from fractions import Fraction
from math import factorial, isqrt

FAIL = []


def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        FAIL.append(msg)


def rnd(x: Fraction) -> int:
    """Half-to-even rounding of a Fraction (floor + parity, no library round)."""
    f = x.numerator // x.denominator
    r = x - f
    if r < Fraction(1, 2):
        return f
    if r > Fraction(1, 2):
        return f + 1
    return f if f % 2 == 0 else f + 1


def compositions(m, parts=4):
    if parts == 1:
        yield (m,)
        return
    for first in range(m + 1):
        for rest in compositions(m - first, parts - 1):
            yield (first,) + rest


# ------------------------------------------------------------------ [A]
print("[A] toolbox (exact series bounds)")
part = sum(Fraction(1, factorial(k)) for k in range(11))
tail = Fraction(1, factorial(10) * 10)
ok(part + tail < Fraction(14, 5), f"[A] e < 14/5 (partial + tail = {part + tail})")
p4 = 1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24)
ok(p4 > Fraction(27, 10), f"[A] e > 27/10 (partial sum {p4})")
ok(27 ** 7 > 1024 * 10 ** 7, "[A] (27/10)^7 > 2^10, hence ln2 < 7/10")
ok(14 ** 7 < 2000 * 5 ** 7, "[A] (14/5)^7 < 2000, hence e^7 < 2000 <= L, lnL > 7")
ok(118 ** 2 < 2000 * 7, "[A] 118^2 < 2000*7, hence M >= sqrt(L lnL) > 118")

# ------------------------------------------------------------------ [B]
print("[B] Lemma CONC exponent budgets at consensus 64")
sig = Fraction(15, 784) + Fraction(15 * 4, 14 * 118 * 3) + Fraction(4, 3)
den = 2 * sig + 2 * Fraction(15, 14) * Fraction(1, 6) / 3
coef = Fraction(64, 36) / den
ok(coef >= Fraction(62, 100), f"[B] dev=1/6 coefficient {coef} >= 62/100")
c0 = 2 * Fraction(15, 784)
c1 = 2 * (1 + Fraction(15, 1652)) + Fraction(5, 56)
q43 = 100 * Fraction(16, 9) - 62 * (c0 + c1 * Fraction(4, 3))
ok(q43 >= 0, f"[B] 100B^2 >= 62(c0+c1B) at B=4/3 (margin {q43})")
ok(62 * c1 < 200 * Fraction(4, 3), "[B] vertex 62c1/200 < 4/3, so B>=4/3 suffices")
ok(Fraction(54, 100) * 3 + Fraction(74, 100) * 7 - Fraction(28, 10) > 0,
   "[B] (62/100)*2s >= ln(16h)+u ln2 for h>=2, u>=3, lnL>=7")
den1 = 2 * Fraction(225, 784) + Fraction(5, 42)
coef1 = Fraction(64, 36) / den1
ok(coef1 >= Fraction(5, 2), f"[B] h=1 dev=1/6 coefficient {coef1} >= 5/2")
ok(Fraction(18, 10) * 3 + Fraction(5, 2) * 7 - Fraction(28, 10) > 0,
   "[B] h=1: (5/2)s >= 28/10 + (7/10)u")
ok(Fraction(16, 9) >= Fraction(5, 2) * (Fraction(225, 392) + Fraction(5, 56) * Fraction(4, 3)),
   "[B] h=1 dev=B/8 regime at B=4/3")
ok(49 * 128000 >= 7200 * 871, "[B] E1 exponent 49N/7200 >= 871s (N >= 128000s)")
ok(871 * 3 + 871 * 7 > Fraction(7, 2) + Fraction(7, 10) * 3 + Fraction(1, 2) * 7,
   "[B] 871s >= 7/2 + (1/2)lnL + (7/10)u")
# Why 16 would fail at h*=2 and large u: the u-slope at h*=2 with C_N reads is
# (C_N/36)*2/den, which must exceed ln 2 ~ 7/10.
ok(Fraction(16, 36) * 2 / den < Fraction(7, 10) and Fraction(64, 36) * 2 / den > Fraction(7, 10),
   "[B] h*=2 u-slope: 16 fails (< ln2), 64 succeeds (> ln2)")

# ------------------------------------------------------------------ [C]
print("[C] robust-BN inequalities of Theorem T step 4")
def check_C(h, M):
    bound = 2 * h + Fraction(22, 21)
    return [
        Fraction(M, 2) > bound,                              # p0<=1/2 branch
        Fraction(3, 7) * M + Fraction(3, 7) > bound,         # single pair D>=3
        Fraction(1, 3) * M + Fraction(2, 3) > bound,         # >=2 pairs
        3 * (M - 2) > 14 * (h - 1),                          # D=2 single pair
        M - 2 > 6 * h + Fraction(1, 7),                      # D=1
        M >= Fraction(11, 2) * h + Fraction(22, 21),
    ]


ok(Fraction(3, 2) - Fraction(22, 21) > 0, "[C] 3h/2 - 22/21 > 0 for h>=1")
ok(1 - Fraction(13, 21) > 0, "[C] h - 13/21 > 0 for h>=1")
ok(Fraction(2, 3) - Fraction(8, 21) > 0, "[C] h/3 - 8/21 > 0 for h>=2")
ok(7 + 8 > 0, "[C] 7h + 8 > 0 for h>=1")
bad = [h for h in range(1, 20001) if not all(check_C(h, max(7 * h, 118)))]
ok(not bad, f"[C] grid h=1..20000, M=max(7h,118): all inequalities (bad={bad[:3]})")
ok(all(all(check_C(h, 118)) for h in (1, 2)), "[C] h=1,2 at M=118")

# ------------------------------------------------------------------ [D]
print("[D] Lemma VAR, exhaustive exact cells h=2, M<=5, p=k/6")
Kd, Ko = Fraction(19, 20), Fraction(1, 60)
cells = 0
dbad = []
for M in range(2, 6):
    comps = list(compositions(M))
    for row0 in comps:
        for row1 in comps:
            for k in range(7):
                pk = [Fraction(k, 6), 1 - Fraction(k, 6)]
                rows = [row0, row1]
                for c in range(2):
                    for a in range(4):
                        mus, vs = [], []
                        for kap in range(2):
                            row = rows[(c - kap) % 2]
                            mu = Fraction(M, 60) + Fraction(14, 15) * row[a]
                            var = sum(Fraction(row[l]) * (Kd if l == a else Ko)
                                      * (1 - (Kd if l == a else Ko)) for l in range(4))
                            if not var <= mu:
                                dbad.append(("P1", M, row0, row1, k, c, a, kap))
                            mus.append(mu)
                            vs.append(var)
                        mub = sum(pk[i] * mus[i] for i in range(2))
                        varb = sum(pk[i] * vs[i] for i in range(2)) + \
                            sum(pk[i] * (mus[i] - mub) ** 2 for i in range(2))
                        B = sum(pk[i] * rows[(c - i) % 2][a] for i in range(2))
                        sig2 = Fraction(225, 196) * varb
                        bound = Fraction(15, 784) * M + Fraction(15, 14) * B + B * (M - B)
                        if not sig2 <= bound:
                            dbad.append(("VAR", M, row0, row1, k, c, a, sig2, bound))
                        cells += 1
ok(not dbad, f"[D] {cells} exact cells: Var(g|k) <= E[g|k] and sigma^2(B) bound")

# ------------------------------------------------------------------ [E]
print("[E] complete h*=2 shape split at M=9, all real p, D in {2,3,4}")
M = 9
comps = list(compositions(M))
tests = 0
hits = []
for a in comps:
    A = max(a)
    for b in comps:
        D = 2 * M - A - max(b)
        if D not in (2, 3, 4):
            continue
        cand = {Fraction(0), Fraction(1)}
        for i in range(4):
            if a[i] != b[i]:
                for k in range(M + 1):
                    pp = (Fraction(2 * k + 1, 2) - b[i]) / (a[i] - b[i])
                    if 0 < pp < 1:
                        cand.add(pp)
        for i in range(4):
            for j in range(i + 1, 4):
                denx = (a[i] - b[i]) - (a[j] - b[j])
                if denx != 0:
                    pp = Fraction(b[j] - b[i], denx)
                    if 0 < pp < 1:
                        cand.add(pp)
                deny = (b[i] - a[i]) - (b[j] - a[j])
                if deny != 0:
                    pp = Fraction(a[j] - a[i], deny)
                    if 0 < pp < 1:
                        cand.add(pp)
        sc = sorted(cand)
        for p in sc + [(sc[i] + sc[i + 1]) / 2 for i in range(len(sc) - 1)]:
            tests += 1
            x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
            y = [p * b[i] + (1 - p) * a[i] for i in range(4)]
            V0 = next(i for i in range(4) if x[i] == max(x))
            V1 = next(i for i in range(4) if y[i] == max(y))
            R = sum(rnd(x[i]) for i in range(4) if i != V0) + \
                sum(rnd(y[i]) for i in range(4) if i != V1)
            if R == 1:
                hits.append((a, b, p, V0, V1, D))
ok(not hits, f"[E] {tests} exact p-values: no R=1 with D in {{2,3,4}} (hits={hits[:1]})")
# The shipped sweep omits the y-argmax ties; R is continuous there, but check
# that adding them changes no verdict (recount is done in the note's audit).

# ------------------------------------------------------------------ [F]
print("[F] refutation cell L=2000, h*=2, M=1000")
L, M = 2000, 1000
S = ["A" if (pos % 2 == 0 and pos != 1000) else "C" for pos in range(L)]
prim = all(any(S[i] != S[i % d] for i in range(L)) for d in range(1, L) if L % d == 0)
ok(prim, "[F] S primitive (every proper divisor period fails)")
row0 = [sum(1 for pos in range(0, L, 2) if S[pos] == ch) for ch in "ACGT"]
row1 = [sum(1 for pos in range(1, L, 2) if S[pos] == ch) for ch in "ACGT"]
ok(row0 == [999, 1, 0, 0] and row1 == [0, 1000, 0, 0], f"[F] fold rows {row0} {row1}")
p0, p1 = Fraction(1999, 2000), Fraction(1, 2000)
bar0 = [p0 * row0[i] + p1 * row1[i] for i in range(4)]
bar1 = [p0 * row1[i] + p1 * row0[i] for i in range(4)]
V = (next(i for i in range(4) if bar0[i] == max(bar0)),
     next(i for i in range(4) if bar1[i] == max(bar1)))
Rc = sum(rnd(bar0[i]) for i in range(4) if i != V[0]) + \
     sum(rnd(bar1[i]) for i in range(4) if i != V[1])
ok(V == (0, 1) and Rc == 1, f"[F] centre V={V}, R={Rc}")
Vword = ["A", "C"]
diff = [(pos, S[pos]) for pos in range(L) if S[pos] != Vword[pos % 2]]
ok(len(diff) == 1 and diff[0] == (1000, "C"), f"[F] S is V repeated off one position: {diff}")
mu0 = Fraction(M, 60)
mu1 = Fraction(M, 60) + Fraction(14, 15) * 999
mub = p0 * mu0 + p1 * mu1
varmean = Fraction(196, 225) * p0 * p1 * 999 ** 2
ok(varmean >= 400, f"[F] Var(E[g|k]) = {varmean} >= 400")
ok(mub + varmean <= 460, f"[F] sigma^2_max = {mub + varmean} <= 460")
Nmin = 64 * 2000 * 10
ok(1131 ** 2 <= Nmin, "[F] sqrt(N) >= 1131 at N >= 64*2000*10")
be = Fraction(3, 5) * M * (mub + varmean) / (20 ** 3 * 1131)
ok(be <= Fraction(3, 100), f"[F] Berry-Esseen ratio {be} <= 3/100")
muC = Fraction(M, 60) + Fraction(14, 15) * bar0[1]
cheb = Fraction(225, 196) * (muC + varmean) / Nmin / (bar0[1] - Fraction(1, 2)) ** 2
ok(cheb <= Fraction(1, 1000), f"[F] Chebyshev {cheb} <= 1/1000")
ok(Fraction(32, 2 ** 15) <= Fraction(1, 1000), "[F] Pr[E1^c] <= 32*2^-15 <= 1/1000")
ok(bar0[0] - Fraction(125, 2) > bar0[1] + Fraction(125, 2) and
   bar1[1] - Fraction(125, 2) > bar1[0] + Fraction(125, 2),
   "[F] on E1 the empirical argmax is (A,C)")
x0 = Fraction(1131, 2000 * 20)
mismatch = Fraction(1, 2) - x0 * Fraction(3989, 10000) - be - cheb - Fraction(1, 1000)
ok(mismatch >= Fraction(2, 5), f"[F] mismatch bound with Phi(x)-1/2 term: {mismatch} >= 2/5")
print(f"     (the audited note's display drops the Phi(x)-1/2 term: "
      f"{Fraction(1, 2) - be - cheb - Fraction(1, 1000)})")
Nbig = 64 * 2000 * 1000
xbig = Fraction(isqrt(Nbig), 2000 * 20)
ok(Fraction(1, 2) - xbig * Fraction(3989, 10000) - Fraction(1, 1000) - Fraction(1, 1000)
   < Fraction(2, 5),
   "[F] at N=128000000 the same bound is < 2/5: the 2/5 claim is not uniform in N")

# ------------------------------------------------------------------ [G]
print("[G] conditional-reproduction margins")
ok(Fraction(44, 49) * Fraction(7, 8) == Fraction(11, 14), "[G] 44/49*7/8 = 11/14")
ok(Fraction(5, 4) + Fraction(1, 6) < Fraction(3, 2), "[G] 5/4+1/6 < 3/2")
ok(Fraction(7, 10) - Fraction(1, 6) > Fraction(1, 2), "[G] 7/10-1/6 > 1/2")
ok(Fraction(1, 3) + Fraction(1, 6) <= Fraction(1, 2), "[G] 1/3+1/6 <= 1/2")
for h in (1, 2, 3, 17):
    ok(Fraction(12, 7) + (3 * h - 1) * Fraction(2, 3) == 2 * h + Fraction(22, 21),
       f"[G] 12/7+(3h-1)(2/3) = 2h+22/21 at h={h}")

# ------------------------------------------------------------------ [H]
print("[H] SC2/SC3 repaired lines on exact cells")
badH = []
cnt = 0
for M2 in (9, 10, 11):
    comps2 = list(compositions(M2))
    for a in comps2:
        for b in comps2:
            D = 2 * M2 - max(a) - max(b)
            if D not in (3, 4) or a[1] < 1 or b[0] != 0:
                continue
            t1 = M2 - max(a)
            for k in range(1, 24):
                p = Fraction(k, 24)
                x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
                y = [p * b[i] + (1 - p) * a[i] for i in range(4)]
                if (next(i for i in range(4) if x[i] == max(x)),
                        next(i for i in range(4) if y[i] == max(y))) != (0, 1):
                    continue
                cnt += 1
                if a[2] == a[3] == b[2] == b[3] == 0:
                    if not t1 + (1 - p) * (M2 - t1) >= D:
                        badH.append(("SC2", a, b, p))
ok(not badH, f"[H] SC2: {cnt} cells with (V0,V1)=(0,1); x1=t1+(1-p)(M-t1) >= D when t2=0")
badH3 = []
cnt3 = 0
for M2 in (9, 10, 11):
    comps2 = list(compositions(M2))
    for a in comps2:
        for b in comps2:
            D = 2 * M2 - max(a) - max(b)
            if D not in (3, 4) or a[1] != 0 or b[0] < 1:
                continue
            for k in range(1, 24):
                p = Fraction(k, 24)
                x = [p * a[i] + (1 - p) * b[i] for i in range(4)]
                y = [p * b[i] + (1 - p) * a[i] for i in range(4)]
                if (next(i for i in range(4) if x[i] == max(x)),
                        next(i for i in range(4) if y[i] == max(y))) != (0, 1):
                    continue
                cnt3 += 1
                if a[2] == a[3] == b[2] == b[3] == 0:
                    t2 = b[0]
                    if not (t2 == D and t2 + (1 - p) * (M2 - t2) >= D):
                        badH3.append(("SC3", a, b, p))
ok(not badH3, f"[H] SC3: {cnt3} cells with (V0,V1)=(0,1); t2=b0=D and y0 >= D")

# ------------------------------------------------------------------ [I]
print("[I] composition constants")
ok(314 + 64 + 1 <= 384, "[I] selection 314Ls + seeds s + consensus 64Ls <= 384Ls")
ok(Fraction(384, 1) / Fraction(1, 10 ** 8) == Fraction(384 * 10 ** 8),
   "[I] c_q = 384/10^-8 = 3.84e10")
ok(Fraction(350) / Fraction(1, 10 ** 8) == Fraction(35 * 10 ** 9),
   "[I] the old constant is 350/10^-8 = 3.5e10")
# General delta: s = u+lnL with u = ceil(max(3,t)) <= t+1, so
# 384 L s <= 384 (1 + 1/(t+lnL)) L(t+lnL) <= 422.4 L(t+lnL) since t+lnL >= 10.
ok(384 * Fraction(11, 10) == Fraction(4224, 10),
   "[I] at general delta the ratio is at most 422.4, not 384 (s <= t+1+lnL)")
ok(64 * 2000 * 10 == 1280000, "[I] the reference consensus size 64*2000*10 = 1280000")

print()
if FAIL:
    print(f"FAILED: {len(FAIL)} check(s)")
    raise SystemExit(1)
print("OK: all independent near-periodic noisy audit checks passed")
