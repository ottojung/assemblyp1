#!/usr/bin/env python3
"""Exact finite checks for the strong whole-read guard note (#506).

Standard library only; fractions.Fraction / integer arithmetic; no randomness;
no floating point in any decision.  Finite checks are evidence for the listed
instances only; all-parameter statements are proved in the companion note from
its labelled imports.  The rational bound ln2 < 7/10 used in the note is
re-checked here in block [A] by the atanh(1/3) series with a geometric tail
(the same imported bracket as the rw/wholeread verifiers).
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

fails = []

def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        fails.append(msg)

C0 = 2 ** 200          # strong-soundness constant (integer-exponent form)
CG = 2 ** 29           # completeness constant

# [A] ln2 bracket by atanh(1/3): ln2 = 2 * sum_{j>=0} (1/3)^(2j+1)/(2j+1)
N = 12
a = F(1, 3) ** (2 * N + 1)
partial = 2 * sum((F(1, 3) ** (2 * j + 1)) / (2 * j + 1) for j in range(N))
tail = 2 * (F(9, 8) * a) / (2 * N + 1)   # geometric tail, denominators >= 2N+1
ok(partial < F(7, 10) and partial + tail < F(7, 10),
   "[A] ln2 < 7/10 by atanh(1/3) partial sum + geometric tail (exact)")
ok(partial > F(69, 100), "[A] ln2 > 69/100 by the same partial sum (exact)")
LN2_HI = F(7, 10)

# [B] Constant / budget arithmetic
ok(2 ** 29 > 3 * 10 ** 7, "[B] C_G=2^29 dominates the wholeread gate constant 3*10^7")
ok(CG >= 14 * 10 ** 6, "[B] C_G=2^29 >= 14*10^6 (small-L exponent-shift absorption)")
ok(2 ** 28 * 25 <= C0, "[B] variance-test shift: 2^28 * 25 <= C0=2^200")
ok(2 ** 44 * 5 ** 17 <= C0, "[B] small-L shift: 2^44 * 5^17 <= 2^200 (X2'(c), shift 34)")
ok(25 * C0 <= 2 ** 205, "[B] general-delta constant 25*C0 <= 2^205")
ok(5 * 2 ** 205 <= 2 ** 208, "[B] tag mechanism constant 5*2^205 <= 2^208")
ok(125 * 2 ** 208 < 2 ** 4148, "[B] 125*2^208 < 2^4148 (composition budget, C=2^4149 unchanged)")
ok(2 ** 4148 + 1 <= 2 ** 4149, "[B] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1")
# Lemma CV is REFUTED for the contiguous-window read model (see
# lean-506-guard-random-audit-506.md): S=A^13 C^14, L=18, Var(C_A)=34/3.
ok(F(196, 225) * F(34, 3) > F(27, 100) * 18,
   "[B] Lemma CV refuted: (196/225)(34/3) = 6664/675 > 243/50 = (27/100)18")
ok(F(955, 3600) <= F(27, 100),
   "[B] historical: 955/3600 <= 27/100, conditional on the refuted hypergeometric Var(C_a)")

# [C] Ratio inequalities (worst-case monotonic bounds proved in the note;
#     each displayed bound is (bound)/C0 < 1, checked by cross-multiplication)
def ratio_lt(num, den_c0, msg):
    ok(F(num, den_c0) < C0, msg)

# BND: 4*tau_B^2/gap^2 <= (256*10000*52500 * 1/2) / C0 < 1,
# using ceil(log2(16L)) <= L and (u+4+L)/(Lu) <= 1/2 for u>=3, L>=18.
ratio_lt(256 * 10000 * 52500, 2, "[C] BND ratio 4*tau_B^2/gap^2 < 1 (coeff 256*10000*52500/2 < C0)")
# UM-small: 4*tau_UM^2/gamma_a^2 <= (230400*52500*2/49)/C0 < 1
ok(F(230400 * 52500 * 2, 49) < C0, "[C] UM-small ratio < 1 (coeff 230400*52500*2/49 < C0)")
# UM-pdiff: <= (2048000*52500*2/18)/C0 < 1
ratio_lt(2048000 * 52500 * 2, 18, "[C] UM-pdiff ratio < 1 (coeff 2048000*52500*2/18 < C0)")
# tau_Q < Wlet/4: 16*tau_Q^2/Wlet^2 <= (196000000*52500*5/3)/C0 < 1
ok(F(196000000 * 52500 * 5, 3) < C0, "[C] tau_Q < Wlet/4 (coeff 196000000*52500*5/3 < C0)")
# Q Chebyshev per group <= 1/8: ratio <= (2003000*52500*43/3)/C0 <= 1/8
ok(8 * F(2003000 * 52500 * 43, 3) < C0, "[C] Q-group Chebyshev ratio <= 1/8 (8*coeff < C0)")
# Q correction Bernstein exponent >= coeff * C0 > ln64 (ln64 = 6 ln2 < 42/10)
coeff_corr = F(3 * 18 * 3, 43 * 105000 * 16960)
ok(coeff_corr * C0 > F(42, 10), "[C] Q-correction Bernstein exponent > 42/10 > ln64 (coeff*C0)")

# UM uniform exponent: >= (19200/41)(u+3); need >= (u+5)*ln2, ln2<=7/10.
# The u=3 value is (19200/41)*6 >= 8*ln2 (R-6: the earlier *3 checked a
# smaller left-hand side and did not test the claimed boundary).
ok(F(19200, 41) > LN2_HI and F(19200, 41) * 6 >= LN2_HI * 8,
   "[C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3 value *6)")
# tau_B <= 1/500 above the gate
ok(F(128, 10 ** 7 * 18) < F(1, 250000), "[C] tau_B^2 <= 128/(10^7*18) < 1/500^2 (exact)")
ok(F(64, 9) > LN2_HI, "[C] 64/9 > ln2 upper bound 7/10 (BND exponent)")
# median step: G=6u+25, G/8 >= (u+2)ln2 via ln2<7/10 iff 60u+250 >= 56u+112
ok(F(60 - 56) * 3 + (250 - 112) >= 0 and F(64, 9) > 0,
   "[C] Q median: (6u+25)/8 >= (u+2)*7/10 for u>=3 (linear, checked at u=3 + slope)")
# G/u <= 43/3 for u>=3: 6u+25 <= (43/3)u iff 75 <= 25u
ok(75 <= 25 * 3, "[C] G/u <= 43/3 for u>=3 (75 <= 25u)")
# ceil(log2(16L)) <= L finite grid (induction 16L<=2^L, L>=8, is in the note)
grid_ok = all(16 * L <= 2 ** L for L in range(8, 5001))
ok(grid_ok, "[C] 16L <= 2^L for L=8..5000 (finite grid; induction in note)")

# Variance-of-Z* constants (Lemma Q0 in the note):
# constant part L/5 + L^2/100 + L^2/2 <= L^2 and (116/300)L <= L^2 for L>=18
ok(F(1, 5) * 18 + F(1, 100) * 18 * 18 + F(1, 2) * 18 * 18 <= 18 * 18,
   "[C] Var(Z*) constant part <= L^2 at L=18 (monotone in L)")
ok(F(116, 300) * 18 <= 18 * 18, "[C] Var(Z*) Wlet coefficient (116/300)L <= L^2 at L=18")

# [D] Finite binary population checks (evidence only):
# every primitive pair (S,g), L=2..6, L<h<2L: the exhaustive alternative
# (BND gap >= 1/(50h)) OR (p differs) OR (gamma_Let >= 1/(250 sqrt L))
# holds; equivalently no p-equal, gamma-small, Dmax<1/(50h) pair.
LAM2 = F(196, 225)

def primitive(w):
    n = len(w)
    return all(not (n % d == 0 and all(w[i] == w[i % d] for i in range(n)))
               for d in range(1, n))

def counts4(w):
    c = [0, 0, 0, 0]
    for x in w:
        c[x] += 1
    return tuple(c)

def wblock(S, L):
    h = len(S)
    cs = counts4(S)
    mean = [F(L * cs[a], h) for a in range(4)]
    tot = F(0)
    for r in range(h):
        wc = [0, 0, 0, 0]
        for i in range(L):
            wc[S[(r + i) % h]] += 1
        tot += sum((F(wc[a]) - mean[a]) ** 2 for a in range(4))
    return tot / h

def rmat(w):
    n = len(w)
    out = []
    for t in range(n):
        m = [[F(0)] * 2 for _ in range(2)]
        for i in range(n):
            m[w[i]][w[(i + t) % n]] += F(1, n)
        out.append(m)
    return out

pairs = 0
tiny_bad = 0
quantum_bad = 0
split_bad = 0
um_bad = 0
for L in range(2, 7):
    gs = [w for w in product((0, 1), repeat=L) if primitive(w)]
    gdata = []
    for g in gs:
        cg = counts4(g)
        pg = tuple(F(cg[a], L) for a in range(4))
        gdata.append((g, pg, rmat(g)))
    for h in range(L + 1, 2 * L):
        g0 = h - L
        for S in product((0, 1), repeat=h):
            if not primitive(S):
                continue
            WB = wblock(S, L)
            cs = counts4(S)
            pS = tuple(F(cs[a], h) for a in range(4))
            RS = rmat(S)
            for (g, pg, RG) in gdata:
                pairs += 1
                pdiff = sum((pS[a] - pg[a]) ** 2 for a in range(4))
                gamma = LAM2 * (WB + L * L * pdiff)
                dmax = F(0)
                for s in range(1, L):
                    for a in (0, 1):
                        for b in (0, 1):
                            d = abs(RS[(g0 + s) % h][b][a] - RG[s][b][a])
                            if d > dmax:
                                dmax = d
                peq = (pS == pg)
                gamma_small = (gamma * gamma * 62500 * L < 1)  # gamma < 1/(250 sqrt L)
                if peq and gamma_small and dmax < F(1, 50 * h):
                    tiny_bad += 1
                if not peq:
                    mind = min(abs(pS[a] - pg[a]) for a in range(4)
                               if pS[a] != pg[a])
                    if mind < F(1, L * h):
                        quantum_bad += 1
                # Lemma SPLIT in the repaired (R-1) case form:
                # (BND) or (UM) or (Q), the only residual being the tiny one.
                wlet = LAM2 * WB
                gammas = [LAM2 * (pS[a] - pg[a]) ** 2 for a in range(4)]
                bnd = dmax >= F(1, 50 * h)
                um = any(x >= F(49, 225 * L ** 4) or x >= F(1, 2000 * L ** 3)
                         for x in gammas)
                qcase = wlet * wlet * 250000 * L >= 1  # Wlet >= 1/(500 sqrt L)
                if not bnd and not um and not qcase and not (peq and gamma_small):
                    split_bad += 1
                if not peq and not um:
                    um_bad += 1
print(f"    NUMERIC-INT binary pairs checked={pairs} tiny_bad={tiny_bad} quantum_bad={quantum_bad} split_bad={split_bad} um_bad={um_bad}")
ok(tiny_bad == 0, "[D] finite binary: no p-equal gamma-small Dmax<1/(50h) pair (tiny instance)")
ok(quantum_bad == 0, "[D] finite binary: nonzero p-gap >= 1/(Lh) (quantum)")
ok(split_bad == 0, "[D] finite binary: Lemma SPLIT alternatives (BND) or (UM) or (Q) outside the tiny residual (R-1 case form)")
ok(um_bad == 0, "[D] finite binary: p differs implies the UM-small quantum (R-1)")
ok(pairs > 30000, "[D] finite binary pair count is the full enumerated range")

# [E] Group partition finite instance: sizes differ by at most 1 and
# min size >= n/(2G) whenever n >= 2G (algebra in the note).
part_ok = True
for n in range(0, 301):
    for G in (19, 25, 31, 37, 61, 91):
        sizes = [n // G + (1 if j < n % G else 0) for j in range(G)]
        if max(sizes) - min(sizes) > 1:
            part_ok = False
        if n >= 2 * G and min(sizes) * (2 * G) < n:
            part_ok = False
ok(part_ok, "[E] group partition finite grid: balanced sizes, min >= n/(2G) for n>=2G")

# [F] Lemma Q0 at the general centre muS (R-4): exact enumeration of every
# read window of the real 4-letter substitution channel on binary S, L=2..4.
# Checks E[Z*] = 29L/300 + Wlet and Var(Z*) <= L^2 (1 + 3 Wlet) exactly.
def krow(w):
    q = [F(1, 60)] * 4
    q[w] = F(19, 20)
    return q

def read_dist(qs):
    d = {(0, 0, 0, 0): F(1)}
    for q in qs:
        nd = defaultdict(F)
        for x, p in d.items():
            for a in range(4):
                if q[a]:
                    y = list(x)
                    y[a] += 1
                    nd[tuple(y)] += p * q[a]
        d = nd
    return d

q0_ok = True
q0_checked = 0
for L in range(2, 5):
    for h in range(L, 2 * L):
        for S in product((0, 1), repeat=h):
            cs = counts4(S)
            pS = [F(cs[a], h) for a in range(4)]
            muS = [F(14, 15) * L * pS[a] + F(L, 60) for a in range(4)]
            Wb = F(0)
            EZ = F(0)
            VZ = F(0)
            for r in range(h):
                wc = [0] * 4
                for i in range(L):
                    wc[S[(r + i) % h]] += 1
                Wb += sum((F(wc[a]) - L * pS[a]) ** 2 for a in range(4))
                dist = read_dist([krow(S[(r + i) % h]) for i in range(L)])
                ez = sum(p * sum((x[a] - muS[a]) ** 2 for a in range(4))
                         for x, p in dist.items())
                ez2 = sum(p * sum((x[a] - muS[a]) ** 2 for a in range(4)) ** 2
                          for x, p in dist.items())
                EZ += ez
                VZ += ez2 - ez * ez
            Wb /= h
            EZ /= h
            VZ /= h
            Wlet = LAM2 * Wb  # LAM2 = lambda^2 = 196/225
            q0_checked += 1
            if EZ != F(29 * L, 300) + Wlet or VZ > L * L * (1 + 3 * Wlet):
                q0_ok = False
ok(q0_ok, f"[F] Lemma Q0 exact at the general centre on {q0_checked} binary instances: E[Z*]=29L/300+Wlet, Var<=L^2(1+3Wlet)")

if fails:
    print(f"FAILED: {len(fails)} check(s)")
    raise SystemExit(1)
print("OK: all guard-strong checks passed")
