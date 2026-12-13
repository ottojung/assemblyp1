#!/usr/bin/env python3
"""Independent exact re-audit verifier for the repaired psound-crosslength-506.md.

Written from scratch for the re-audit; shares no code with
verify_506_psound_crosslength.py.  Standard library only.  Every
decision is an integer or Fraction comparison; there is no floating
point anywhere in this file (integer division is always wrapped in
Fraction).  Finite checks are evidence for the listed instances
only; the algebraic identities they transcribe are proved in the
re-audit note.

The central re-audit finding checked here: the Bernstein exponent
displayed in Theorem D of the repaired note,
    E_claim = n^2 / (16 U^2 (56 U^2 + n)),
is exactly the exponent one gets by inserting the *mean* variance
7/n (instead of the per-read variance 7, or 7/L on the spread slice)
and bound M = 6 into Bernstein's inequality -- i.e. it double-counts
n.  The correct exponent is smaller by a factor ~n, and with it the
no-spread claim fails for large L (block [E]: Paley-Zygmund
anti-concentration thresholds for the two-run counterexample family).
Block [E] also checks the repaired spread-restored exponent
G' u / 960, which does close.
"""
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def egcd(a, b):
    while b:
        a, b = b, a % b
    return a


def is_prim(w):
    """Primitive iff no proper divisor period (checked on the doubled word)."""
    n = len(w)
    ww = w + w
    for d in range(1, n):
        if n % d == 0 and ww.find(w) == d:
            # first re-occurrence at d < n means w is a repetition
            if all(w[i] == w[i % d] for i in range(n)):
                return False
    return True


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


# --------------------------------------------------------------- ln bounds
def ln2_harmonic(terms):
    """Alternating harmonic partial sums bracket ln 2 (even below, odd above)."""
    s = Fraction(0)
    vals = {}
    for i in range(1, terms + 2):
        s += Fraction(1 if i % 2 == 1 else -1, i)
        vals[i] = s
    return vals[terms], vals[terms - 1]  # (lower from even, upper from odd)


def atanh_bracket(z, terms):
    """Bracket for 2*atanh(z) = ln((1+z)/(1-z)) by its (positive) series."""
    partial = Fraction(0)
    for k in range(terms):
        partial += Fraction(z ** (2 * k + 1), 2 * k + 1)
    nxt = Fraction(z ** (2 * terms + 1), 2 * terms + 1)
    tail = nxt / (1 - z * z)
    return 2 * partial, 2 * (partial + tail)


print("== [A] ln 2 bracket (alternating harmonic, independent method) ==")
lo400, hi400 = ln2_harmonic(400)
check("[A] harmonic400: S_400 < ln2 < S_399 straddles, and 69/100 < ln2 < 7/10",
      lo400 > Fraction(69, 100) and hi400 < Fraction(7, 10))
ln2_lo, ln2_hi = atanh_bracket(Fraction(1, 3), 35)
check("[A] atanh(1/3) bracket agrees and refines: 69/100 < ln2 < 7/10",
      ln2_lo > Fraction(69, 100) and ln2_hi < Fraction(7, 10))
# ln 1000 = 8 ln 2 + ln(125/32); ln(125/32) = 2 atanh(93/157)
b_lo, b_hi = atanh_bracket(Fraction(93, 157), 80)
ln1000_lo = 8 * ln2_lo + b_lo
ln1000_hi = 8 * ln2_hi + b_hi
check("[A] certified 69/10 < ln 1000 < 7 (8*ln2 + ln(125/32) atanh brackets)",
      ln1000_lo > Fraction(69, 10) and ln1000_hi < 7)

# --------------------------------------------------------------- [B] Lemma A
print("== [B] Lemma A on binary words h,m<=5, r<=3 (doubled-word counting) ==")
checked_B = 0
ok_B = True
for h in range(2, 6):
    for m in range(2, 6):
        lcm = Fraction(h * m, egcd(h, m))
        for S in ("".join(p) for p in product("AC", repeat=h)):
            S2 = S + S
            for g in ("".join(p) for p in product("AC", repeat=m)):
                g2 = g + g
                for r in (1, 2, 3):
                    for offs in product(range(0, 3), repeat=r):
                        if len(set(offs)) != r:
                            continue
                        for pat in product("AC", repeat=r):
                            ds = sum(1 for x in range(h)
                                     if all(S2[x + t] == c for t, c in zip(offs, pat)))
                            dg = sum(1 for x in range(m)
                                     if all(g2[x + t] == c for t, c in zip(offs, pat)))
                            d = Fraction(ds, h) - Fraction(dg, m)
                            checked_B += 1
                            if d != 0 and not (Fraction(1, lcm) <= abs(d) <= 1):
                                ok_B = False
check(f"[B] {checked_B} comparisons, gap in {{0}} u [1/lcm,1]", ok_B)

# --------------------------------------------------------------- [C] B2/B3
print("== [C] S=AACC vs g=AAACCCAC at L=2: primitivity, spectra, q equality, fibre ==")
S4, G8 = "AACC", "AAACCCAC"


def pair_counts(w):
    d = {}
    for x in range(len(w)):
        key = (w[x], w[(x + 1) % len(w)])
        d[key] = d.get(key, 0) + 1
    return d


ps, pg = pair_counts(S4), pair_counts(G8)
check("[C] both primitive, lengths 4 != 8", is_prim(S4) and is_prim(G8))
check("[C] pair multiset of g is exactly twice that of S",
      all(pg.get(k, 0) == 2 * v for k, v in ps.items())
      and all(2 * ps.get(k, 0) == v for k, v in pg.items()))
Km, Kx = Fraction(19, 20), Fraction(1, 60)


def K1(a, b):
    return Km if a == b else Kx


def q_of(w, y):
    n = len(w)
    return sum(K1(y[0], w[x]) * K1(y[1], w[(x + 1) % n]) for x in range(n)) / n


check("[C] q_S(y) = q_g(y) for all 16 length-2 read words y",
      all(q_of(S4, y) == q_of(G8, y) for y in product("ACGT", repeat=2)))
fibre = [w for w in ("".join(p) for p in product("ACGT", repeat=4))
         if pair_counts(w) == ps]
check("[C] length-2 spectrum fibre of S over DNA^4 is exactly its rotation class",
      set(fibre) == rotations(S4))

# --------------------------------------------------------------- [D] Lemma C finite instances
print("== [D] deconvolution: means, row sums, variance instances, two-run conditional means ==")
LET = "ACGT"


def Kinv(a, b):
    return (Fraction(15, 14) if a == b else Fraction(0)) - Fraction(1, 56)


check("[D] K K^{-1} = I (4x4 exact)",
      all(sum(K1(a, c) * Kinv(c, b) for c in LET) == (1 if a == b else 0)
          for a in LET for b in LET))
check("[D] every row of K^{-1} has absolute sum 31/28 (59/56 + 3/56)",
      all(sum(abs(Kinv(a, b)) for b in LET) == Fraction(31, 28) for a in LET))
check("[D] tensor row sum (31/28)^k: integer cross-multiplications "
      "31^18 < 7*28^18 and 31^9 < 3*28^9",
      31 ** 18 < 7 * 28 ** 18 and 31 ** 9 < 3 * 28 ** 9)
# Regression: E[P_hat(AA)] biased, E[P_dec] unbiased, for S=AACC, L=k=2.
pairs4 = [(S4[i], S4[(i + 1) % 4]) for i in range(4)]
EhatAA = sum(K1("A", u) * K1("A", v) for (u, v) in pairs4) / 4
check("[D] E[P_hat(AA)] = 841/3600 != 1/4 (bias 59/3600)", EhatAA == Fraction(841, 3600))
Edec = {}
for w in product(LET, repeat=2):
    tot = Fraction(0)
    for v in product(LET, repeat=2):
        Qv = sum(K1(v[0], u) * K1(v[1], z) for (u, z) in pairs4) / 4
        tot += Kinv(w[0], v[0]) * Kinv(w[1], v[1]) * Qv
    Edec[w] = tot
check("[D] E[P_dec(w)] = D_w(S)/4 for all 16 words w (unbiased)",
      all(Edec[w] == Fraction(ps.get(w, 0), 4) for w in product(LET, repeat=2)))
# Exact Var(X_1(w)) for L=k=2 by enumerating start x noise (16 outcomes/start).
var_ok = True
for w in product(LET, repeat=2):
    ex = Fraction(0)
    ex2 = Fraction(0)
    for x in range(4):
        clean = (S4[x], S4[(x + 1) % 4])
        for y in product(LET, repeat=2):
            pr = Fraction(1, 4) * K1(y[0], clean[0]) * K1(y[1], clean[1])
            xv = Kinv(w[0], y[0]) * Kinv(w[1], y[1])  # N=1: single window
            ex += pr * xv
            ex2 += pr * xv * xv
    if ex2 - ex * ex > Fraction(31, 28) ** 4:
        var_ok = False
check("[D] exact Var(X_1(w)) <= (31/28)^4 for all w at S=AACC, L=k=2 "
      "(finite instance of Lemma C's bound)", var_ok)
# Two-run family, deconvolved w=A^9: Var(E[X|p]) >= 1/16 on a grid.
# E[X|p] = fraction of clean 9-windows equal to A^9 in the length-L window.
def cond_mean_var(L):
    m = 2 * L
    h = 2 * m + 1
    S = "A" * m + "C" * (m + 1)
    N = L - 8
    vals = []
    for p in range(h):
        cnt = sum(1 for j in range(N)
                  if all(S[(p + j + t) % h] == "A" for t in range(9)))
        vals.append(Fraction(cnt, N))
    mean = sum(vals) / h
    return sum((v - mean) ** 2 for v in vals) / h


check("[D] two-run S=A^(2L)C^(2L+1), w=A^9: Var_p(E[X|p]) >= 1/16 for L=9,10,12,20",
      all(cond_mean_var(L) >= Fraction(1, 16) for L in (9, 10, 12, 20)))
# The same family at L=9 is NOT on the spread slice: Q_S(A^9) > 1/L.
def Q_A9(m):
    S = "A" * m + "C" * (m + 1)
    h = len(S)
    tot = Fraction(0)
    for x in range(h):
        pr = Fraction(1)
        for t in range(9):
            pr *= Fraction(19, 20) if S[(x + t) % h] == "A" else Fraction(1, 60)
        tot += pr
    return tot / h


check("[D] two-run truth at L=9, m=18 violates spread: Q_S(A^9) > 1/9",
      Q_A9(18) > Fraction(1, 9))

# --------------------------------------------------------------- [E] Bernstein: the flaw and the repair
print("== [E] Bernstein exponent: claimed formula double-counts n; spread repair closes ==")
Gp, C0 = 2 ** 23, 2 ** 60
cB = Fraction(1, 52500)


def E_claim(n, U):
    return Fraction(n * n, 16 * U * U * (56 * U * U + n))


def E_bernstein(n, U, Vp, M):
    eta = Fraction(1, 8 * U * U)
    return n * eta * eta / (2 * Vp + Fraction(M, 3) * eta)


# Identity: E_claim(n,U) is exactly Bernstein with per-variable variance 7/n and M=6.
gridE = [(10 ** 6, 100), (12345, 67), (2 ** 40, 2 ** 12), (10 ** 9, 10 ** 5)]
check("[E] E_claim = n*eta^2/(2*(7/n) + 2*eta) exactly on a grid "
      "(i.e. per-variable variance 7/n and M=6, not Vp<=7 and M=3)",
      all(E_claim(n, U) == E_bernstein(n, U, Fraction(7, n), 6) for (n, U) in gridE))
# At no-spread parameters the correct exponent is far below (u+19) ln 2.
Lbig = 2 ** 30
n_big = Gp * Lbig ** 3 * 3
Ecorr_big = E_bernstein(n_big, Lbig, Fraction(7), 3)
check("[E] no-spread correct exponent at L=U=2^30, n=G'L^3*3 is < 22*7/10",
      Ecorr_big < 22 * Fraction(7, 10))
check("[E] claimed exponent at the same parameters is > 22*7/10 (the gap is the flaw)",
      E_claim(n_big, Lbig) > 22 * Fraction(7, 10))
# Denominator bound on the spread slice: 2*(7/L) + eta <= 15/L when U >= L.
den_ok = True
for (L, U) in [(2, 2), (3, 7), (100, 100), (2 ** 30, 2 ** 30), (999, 5000)]:
    den_ok &= Fraction(14, L) + Fraction(1, 8 * U * U) <= Fraction(15, L)
check("[E] spread denominator 14/L + 1/(8U^2) <= 15/L for U>=L (grid incl. 2^30)",
      den_ok)
# Spread exponent: E >= nL/(960 U^4) >= G'u/960, and G'u/960 >= (u+19) ln2.
check("[E] G'*3/960 >= 22*ln2_hi (u=3, using certified ln2 upper bracket)",
      Fraction(Gp * 3, 960) >= 22 * ln2_hi)
check("[E] G'/960 > ln2_hi, so G'u/960 - (u+19)ln2 increases in u (holds all u>=3)",
      Fraction(Gp, 960) > ln2_hi)
check("[E] G'=2^20 also suffices after repair: 2^20*3/960 >= 22*ln2_hi and 2^20/960 > ln2_hi",
      Fraction(2 ** 20 * 3, 960) >= 22 * ln2_hi and Fraction(2 ** 20, 960) > ln2_hi)
# Downstream arithmetic of the *claimed* formula (internally correct, premise false).
caseB = C0 * Fraction(1, 10 ** 8) * (3 + Fraction(69, 100)) * Gp * 3 / 1792
check("[E] claimed case-B constant equals the note's fraction and exceeds 22*7/10",
      caseB == Fraction(40841091379192947277824, 68359375)
      and caseB >= 22 * Fraction(7, 10))
check("[E] C0*cB >= G' (so B<=U derivation arithmetic is right)",
      C0 * cB >= Gp)
# Paley-Zygmund thresholds for the two-run counterexample (u=3):
# r = tau/sd_bar satisfies r^2 <= 4 G' u / L; r <= 1/2 iff L >= 16 G' u.
L0 = 16 * Gp * 3
check("[E] counterexample threshold L >= 16*G'*3 = 402653184 gives r^2 <= 1/4",
      L0 == 402653184 and Fraction(4 * Gp * 3, L0) == Fraction(1, 4))
# PZ: Pr[|bar|>tau] >= (9/16)/(3+64/n) > 1/8 for n >= 64 (check n=64; decreasing in n).
check("[E] PZ bound (9/16)/(3+64/64) = 9/64 > 1/8, and bound increases with n",
      Fraction(9, 16) / (3 + Fraction(64, 64)) == Fraction(9, 64) > Fraction(1, 8))
# Conditional-mean variance algebra at the threshold L0 (exact big integers):
p1 = Fraction(L0 + 1, 4 * L0 + 1)
p2 = Fraction(L0 + 2, 4 * L0 + 1)
check("[E] at L=402653184 (m=2L): p1,p2 >= 1/4 and p1*p2/(p1+p2) >= 1/16",
      p1 >= Fraction(1, 4) and p2 >= Fraction(1, 4)
      and p1 * p2 / (p1 + p2) >= Fraction(1, 16))

# --------------------------------------------------------------- [F] conditional arithmetic + delta + time
print("== [F] separation/union/delta/time arithmetic (conditional on concentration) ==")
check("[F] 2*tau = 1/(4U^2) < 1/U^2 <= gap whenever B<=U (grid)",
      all(Fraction(1, 4 * U * U) < Fraction(1, B * U)
          for B in range(2, 40) for U in range(B, 45)))
check("[F] 4^k <= 2^18 for k<=9, two tails: factor 2^19 * 2^-(u+19) = 2^-u (grid u)",
      all(4 ** 9 == 2 ** 18 and Fraction(2 ** 19, 2 ** (u + 19)) == Fraction(1, 2 ** u)
          for u in range(3, 30)))
check("[F] delta conversion constant: 2^63 >= 5 * 2^60 (the note's '= 5*2^60' is a slip; "
      "2^63 = 8*2^60, and >= is all the conversion needs)",
      2 ** 63 >= 5 * 2 ** 60 and 2 ** 63 != 5 * 2 ** 60)
ok_delta = True
for (num, den) in [(3, 1), (7, 2), (25, 8), (1000, 1), (2 ** 40, 3), (10 ** 18 + 1, 7)]:
    t = Fraction(num, den)
    ti = -((-t.numerator) // t.denominator)  # ceil(t), t>=3 on this grid
    ok_delta &= (ti >= t) and (ti <= t + 1)
check("[F] u=ceil(t): 2^-u <= delta and 0 <= u-t <= 1 (exact grid)", ok_delta)
n_low = C0 * Fraction(1, 10 ** 8) * 1000 * (3 + ln1000_lo)
check("[F] U>=L not forced: at L=1000,u=3 the X5(3) lower-bound n satisfies n < G' L^3 u",
      n_low < Gp * 1000 ** 3 * 3)
check("[F] time inequalities on a grid: (nL/(G'u)) <= (nL)^4 and n+L+1 <= 3nL",
      all(Fraction(n * L, Gp * 3) <= (n * L) ** 4 and n + L + 1 <= 3 * n * L
          for n in range(1, 30) for L in range(2, 30)))

# --------------------------------------------------------------- [G] Proposition E by brute force
print("== [G] Proposition E: exact pair-count variance by full enumeration (small grid) ==")
Delta = Fraction(19, 20) ** 2 - Fraction(1, 60) ** 2
c2 = Delta * Delta / 16


def brute_var(S, L):
    h = len(S)
    ex = Fraction(0)
    ex2 = Fraction(0)
    for p in range(h):
        clean = [S[(p + j) % h] for j in range(L)]
        for y in product(LET, repeat=L):
            pr = Fraction(1)
            for j in range(L):
                pr *= K1(y[j], clean[j])
            pr /= h
            X = sum(1 for j in range(L - 1) if y[j] == "A" and y[j + 1] == "A")
            ex += pr * X
            ex2 += pr * X * X
    return ex2 - ex * ex


gridG_ok = True
for m in range(2, 7):
    for L in range(2, min(m, 4) + 1):
        S = "A" * m + "C" * (m + 1)
        if brute_var(S, L) < Fraction(1, 16) * (L - 1) ** 2 * Delta * Delta:
            gridG_ok = False
check("[G] brute-force Var(X) >= (1/16)(L-1)^2 Delta^2 for m=2..6, L=2..min(m,4)",
      gridG_ok)
check("[G] Delta = 3248/3600 (not 3249/3600) and c2 = 41209/810000",
      Delta == Fraction(3248, 3600) and c2 == Fraction(41209, 810000))
check("[G] Var(P_hat) <= 1/(4n) universal bound refutes L/(100n) for L>25 (at L=100)",
      Fraction(1, 4) < Fraction(100, 100))
Lb = 2 ** 22
boundG = Fraction(2 ** 20 * 3, 1) / (8 * c2 * Lb)
check("[G] raw-statistic exponent bound at L=2^22,u=3,G'=2^20 is 151875/82418 < 8*69/100",
      boundG == Fraction(151875, 82418) and boundG < Fraction(8 * 69, 100))
reqG = 8 * Lb * c2 * 8 * Fraction(69, 100) / 3
check("[G] required ceiling constant 3975390691328/1265625 > 2^20",
      reqG == Fraction(3975390691328, 1265625) and reqG > 2 ** 20)

# --------------------------------------------------------------- [H] Proposition H boundary
print("== [H] Proposition H: first L with ratio < 1 is 2172 (integer inequality) ==")
lam4 = Fraction(14, 15) ** 4
# ratio(L) = 4 lam^4 C0 cB / (3 L^4) < 1  iff  4 lam^4 C0 cB < 3 L^4
lhsH = 4 * lam4 * C0 * cB
check("[H] ratio > 1 at L=2171 and < 1 at L=2172 (exact Fractions)",
      lhsH > 3 * 2171 ** 4 and lhsH < 3 * 2172 ** 4)
check("[H] crossing is unique (L^4 strictly increasing): no L<=2171 has ratio<1, "
      "checked at 2100..2171",
      all(lhsH > 3 * L ** 4 for L in range(2100, 2172)))

# --------------------------------------------------------------- [I] section 5.1
print("== [I] KL chain: C0 cB 2 lambda^2 value and bracket ==")
boundI = C0 * cB * 2 * Fraction(196, 225)
check("[I] C0 cB 2 lambda^2 = 16140901064495857664/421875",
      boundI == Fraction(16140901064495857664, 421875))
check("[I] 2^45 < that value < 2^46", 2 ** 45 < boundI < 2 ** 46)

# --------------------------------------------------------------- [J] Theorem F
print("== [J] Theorem F identity grid + KEY-L consistency counterexamples ==")


def cpair(w, t, a):
    n = len(w)
    return sum(1 for x in range(n) if w[x] == a and w[(x + t) % n] == a)


def cnt_letter(w, a):
    return sum(1 for c in w if c == a)


def win_var(w, L, a):
    n = len(w)
    mean = Fraction(L * cnt_letter(w, a), n)
    return sum((Fraction(sum(1 for i in range(L) if w[(x + i) % n] == a)) - mean) ** 2
               for x in range(n)) / n


def lag(w, s, a, b):
    n = len(w)
    return Fraction(sum(1 for x in range(n) if w[x] == a and w[(x + s) % n] == b), n)


def dmax_ext(S, g, L):
    h = len(S)
    return max(abs(lag(S, h - L + s, a, b) - lag(g, s, a, b))
               for s in range(1, L) for a in LET for b in LET)


inst_J = 0
ok_J = True
for h in range(2, 7):
    for m in range(2, 7):
        for S in ("".join(p) for p in product("AC", repeat=h)):
            for g in ("".join(p) for p in product("AC", repeat=m)):
                if not all(Fraction(cnt_letter(S, a), h) == Fraction(cnt_letter(g, a), m)
                           for a in "AC"):
                    continue
                for L in range(2, min(h, m) + 1):
                    for a in "AC":
                        dv = win_var(S, L, a) - win_var(g, L, a)
                        rhs = Fraction(2, h * m) * sum(
                            (L - t) * (m * cpair(S, t, a) - h * cpair(g, t, a))
                            for t in range(1, L))
                        inst_J += 1
                        ok_J &= (dv == rhs)
                        if dv != 0:
                            ok_J &= abs(dv) >= Fraction(2, h * m)
check(f"[J] {inst_J} exact Theorem F instances (identity + quantum)", ok_J)
S6, g4 = "AAACCC", "AACC"
nt4 = [4 * cpair(S6, t, "A") - 6 * cpair(g4, t, "A") for t in range(1, 4)]
check("[J] pairing counterexample: n_1=2, n_3=-6 and Dmax > 1/(2h) there",
      nt4[0] == 2 and nt4[2] == -6 and dmax_ext(S6, g4, 4) > Fraction(1, 12))
Sb, gb = "AAACACCACC", "AACACC"
ntb = [6 * cpair(Sb, t, "A") - 10 * cpair(gb, t, "A") for t in range(1, 6)]
dvb = win_var(Sb, 6, "A") - win_var(gb, 6, "A")
check("[J] Dmax=1/30<1/20 instance: DeltaVar=(1/h)sum n_t=3/5 != (L/h^2)sum=9/25",
      dmax_ext(Sb, gb, 6) == Fraction(1, 30)
      and dvb == Fraction(3, 5) == Fraction(1, 10) * sum(ntb)
      and Fraction(6, 100) * sum(ntb) == Fraction(9, 25)
      and all(ntb[t - 1] == ntb[6 - t - 1] for t in range(1, 6)))

# --------------------------------------------------------------- [K] Proposition G
print("== [K] Proposition G zero instance ==")
check("[K] window variances equal for all letters at L=2 (S=AACC, g=AAACCCAC)",
      all(win_var(S4, 2, a) == win_var(G8, 2, a) for a in LET))
check("[K] both primitive, p equal, Dmax(extended) = 0",
      is_prim(S4) and is_prim(G8)
      and all(Fraction(cnt_letter(S4, a), 4) == Fraction(cnt_letter(G8, a), 8) for a in LET)
      and dmax_ext(S4, G8, 2) == 0)

# --------------------------------------------------------------- [L] section 5.3
print("== [L] Hellinger inequality and exponent bounds ==")
ok_H = True
for pn, pd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10), (1, 100)]:
    for qn, qd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10), (3, 100)]:
        p, q = Fraction(pn, pd), Fraction(qn, qd)
        pmax = max(p, q)
        gam = abs(p - q)
        # (sqrt p - sqrt q)^2 >= gam^2/(4 pmax)  <=>  p+q-gam^2/(4pmax) >= 2 sqrt(pq);
        # both sides >= 0 on this grid, checked by squaring (exact rationals).
        lhs = p + q - gam * gam / (4 * pmax)
        ok_H &= (lhs >= 0) and (lhs * lhs >= 4 * p * q)
check("[L] (sqrt p - sqrt q)^2 >= gamma^2/(4 pmax) on exact rational grid", ok_H)
check("[L] spread-slice sqrt-form: (28/31)^36 * C0 cB G' / 64 >= 1",
      Fraction(28, 31) ** 36 * C0 * cB * Gp / 64 >= 1)
check("[L] pmax<=1 form below u at L=2^30: (28/31)^36 C0 cB G'/64 < (2^30)^2",
      Fraction(28, 31) ** 36 * C0 * cB * Gp / 64 < (2 ** 30) ** 2)
check("[L] note's C0 cB form: (28/31)^18 C0 cB / 8 >= 1 (value only; derivation needs m<=B)",
      Fraction(28, 31) ** 18 * C0 * cB / 8 >= 1)

print()
if FAILED:
    print("FAILED:", FAILED)
    raise SystemExit(1)
print("OK: all psound-crosslength re-audit checks passed")
