#!/usr/bin/env python3
"""Independent exact verifier for the audit of the strong whole-read guard note (#506).

Audits docs/research/full-read-bl-guard-strong-506.md and its shipped
verifier.  Standard library and fractions.Fraction only; exact integer and
Fraction arithmetic; no randomness; no floating point in any decision.

Blocks:
  [A] ln2 bracket by the alternating harmonic series (a different series from
      the shipped verifier's atanh(1/3)) with an exact alternating tail.
  [B] every absolute constant of the note (2^29, 2^200, 2^205, 2^208,
      2^4148/2^4149, the delta absorptions).
  [C] every ratio/exponent inequality of Sections 4-7 in worst-case form.
  [D] the deterministic three-way split, exhaustively and exactly, on binary
      L=2..6 and ternary L=2..4: the residual (no BND, no UM, no Q) is exactly
      the tiny case (p equal, gamma small, Dmax below 1/(50h)), which is empty
      in the enumerated range; a differing p always gives the UM quantum.
  [E] group partition arithmetic (balanced sizes, min >= n/(2G)) and G odd.
  [F] Lemma Q0 exactly for the real 4-letter substitution channel on binary S,
      L=2..4: E[Z*] = 29L/300 + Wlet and Var(Z*) <= L^2(1+3Wlet) by full
      multinomial enumeration of every read window.
  [G] the median step: exact binomial tail at p=1/4 is <= 2^{-(u+2)}.
  [H] the gate conversion and the general-delta completeness absorption,
      checked exactly from the rational ln2 bracket.

Finite checks are evidence for the listed instances only; the all-parameter
statements are the arguments of the audit note.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import comb

fails = []

def ok(cond, msg):
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        fails.append(msg)

C0 = 2 ** 200
CG = 2 ** 29

# ---------------------------------------------------------------- [A] ln2
# ln2 = sum_{k>=1} (-1)^{k+1}/k ; alternating partial sum S_N brackets ln2
# with |ln2 - S_N| <= 1/(N+1).
N = 1000
S_N = sum(F((-1) ** (k + 1), k) for k in range(1, N + 1))
tail = F(1, N + 1)
LN2_LO = S_N if N % 2 == 0 else S_N - tail   # exact lower bound
LN2_HI = S_N + tail if N % 2 == 0 else S_N   # exact upper bound
ok(LN2_LO > F(69, 100), "[A] ln2 > 69/100 by alternating harmonic series (exact)")
ok(LN2_HI < F(7, 10), "[A] ln2 < 7/10 by alternating harmonic series (exact)")

# ---------------------------------------------------------------- [B] constants
ok(CG >= 3 * 10 ** 7, "[B] C_G=2^29 >= 3*10^7 (gate conversion)")
ok(CG >= 14 * 10 ** 6, "[B] C_G=2^29 >= 14*10^6 (small-L shift absorption)")
ok(2 ** 28 * 25 <= C0, "[B] 2^28*25 <= 2^200 (variance test at u+2)")
ok(2 ** 44 * 5 ** 17 <= C0, "[B] 2^44*5^17 <= 2^200 (order-(L-1) at u+34)")
ok(25 * C0 <= 2 ** 205, "[B] 25*2^200 <= 2^205 (general delta)")
ok(5 * 2 ** 205 <= 2 ** 208, "[B] 5*2^205 <= 2^208 (tag mechanism)")
ok(125 * 2 ** 208 < 2 ** 4148, "[B] 125*2^208 < 2^4148 (composition budget)")
ok(2 ** 4148 + 1 <= 2 ** 4149, "[B] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1")
ok(2 ** 205 * F(1, 10 ** 8) >= 2 ** 30,
   "[B] general-delta completeness absorption: 2^205*10^-8 >= 2*2^29")

# ---------------------------------------------------------------- [C] inequalities
LN2_UB = F(7, 10)

def ratio_lt(num, den, msg):
    ok(F(num, den) < C0, msg)

# BND: 4 tau_B^2 / gap^2 <= (256*10000*52500/2)/C0, with
#   tau_B^2 = 64(u+4+ceil(log2 16L))/n, n >= C0 L^3 u / 52500,
#   ceil(log2 16L) <= L (L>=18), (u+4+L)/(Lu) <= 1/2 (u>=3,L>=18).
ratio_lt(256 * 10000 * 52500, 2,
         "[C] BND ratio: 256*10000*52500/2 < 2^200")
ok(3 * (18 - 2) >= 2 * 18 + 8,
   "[C] (u+4+L) <= Lu/2: u(L-2) >= 2L+8 holds at (u,L)=(3,18) and is monotone")
# UM small-letter: 4 tau_UM^2/gamma^2 <= (230400*52500*2/49)/C0
ok(F(230400 * 52500 * 2, 49) < C0,
   "[C] UM small-letter ratio: 230400*52500*2/49 < 2^200")
# UM Pdiff: 4 tau_UM^2/gamma^2 <= (2048000*52500*2/18)/C0
ratio_lt(2048000 * 52500 * 2, 18,
         "[C] UM Pdiff ratio: 2048000*52500*2/18 < 2^200")
# tau_Q < Wlet/4: 16 tau_Q^2/Wlet^2 <= (196000000*52500*5/3)/C0
ok(F(196000000 * 52500 * 5, 3) < C0,
   "[C] tau_Q < Wlet/4: 196000000*52500*5/3 < 2^200")
# Q Chebyshev per group <= 1/8: 8*(2003000*52500*43/3) < C0
ok(8 * F(2003000 * 52500 * 43, 3) < C0,
   "[C] Q-group Chebyshev <= 1/8: 8*2003000*52500*43/3 < 2^200")
# Q correction Bernstein exponent >= coeff*2^200 > 42/10 > 6 ln2
coeff_corr = F(3 * 18 * 3, 43 * 105000 * 16960)
ok(coeff_corr * C0 > F(42, 10),
   "[C] Q-correction exponent coeff*2^200 > 42/10 > ln64")
# UM exponent: (19200/41)(u+3) >= (u+5) ln2
ok(F(19200, 41) > LN2_UB and F(19200, 41) * 6 >= LN2_UB * 8,
   "[C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3 value)")
# tau_B <= 1/500 above the gate
ok(F(128, 10 ** 7 * 18) < F(1, 250000),
   "[C] tau_B^2 <= 128/(10^7*18) < 1/500^2")
# BND Bernstein exponent
ok(F(64, 9) > LN2_UB and F(64, 9) * (3 + 4 + 1) >= LN2_UB * (3 + 3 + 1),
   "[C] (64/9)(u+4+C) >= (u+3+C)ln2 (slope + u=3,C=1)")
# Q median step: G=6u+25, G/8 >= (u+2)ln2 (soundness) and >= (u+4)ln2 (completeness)
ok(F(6, 8) >= LN2_UB and F(6 * 3 + 25, 8) >= LN2_UB * (3 + 2),
   "[C] Q median: (6u+25)/8 >= (u+2)ln2 (slope + u=3)")
ok(F(6, 8) >= LN2_UB and F(6 * 3 + 25, 8) >= LN2_UB * (3 + 4),
   "[C] Q median at u+4: (6u+25)/8 >= (u+4)ln2 (slope + u=3)")
# G/u <= 43/3
ok(6 * 3 + 25 <= F(43, 3) * 3 and F(6, 1) <= F(43, 3),
   "[C] G/u <= 43/3 for u >= 3 (75 <= 25u)")
# 16L <= 2^L
ok(all(16 * L <= 2 ** L for L in range(8, 2001)),
   "[C] 16L <= 2^L for L=8..2000 (induction for all L>=8)")
# Var(Z*) constants
ok(F(1, 5) * 18 + F(1, 100) * 18 * 18 + F(1, 2) * 18 * 18 <= 18 * 18,
   "[C] Var(Z*) constant part <= L^2 at L=18 (monotone)")
ok(F(116, 300) * 18 + 2 * 18 * 18 <= 3 * 18 * 18,
   "[C] Var(Z*) Wlet coefficient (116/300)L + 2L^2 <= 3L^2 at L=18")
# union bound of Section 7
ok(3 * F(1, 2 ** 2) <= 1, "[C] 3*2^{-(u+2)} <= 2^-u")
# Lemma CV is refuted for the contiguous-window read model (2026-12-13).
ok(F(196, 225) * F(34, 3) > F(27, 100) * 18,
   "[C] Lemma CV refuted: (196/225)(34/3) = 6664/675 > 243/50 = (27/100)18")
ok(F(955, 3600) <= F(27, 100),
   "[C] historical: 955/3600 <= 27/100, conditional on the refuted hypergeometric Var(C_a)")

# ---------------------------------------------------------------- [D] split
def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and all(w[i] == w[i % d] for i in range(n)):
            return False
    return True

def counts(w, sigma):
    c = [0] * sigma
    for x in w:
        c[x] += 1
    return c

def lag_counts(w):
    """C[t][a][b] = #{i : w_i=a, w_{i+t}=b}, t=0..len(w)-1."""
    n = len(w)
    out = []
    for t in range(n):
        m = [[0] * 4 for _ in range(4)]
        for i in range(n):
            m[w[i]][w[(i + t) % n]] += 1
        out.append(m)
    return out

def wblock_numerator(S, L):
    """T = sum_r sum_a (h*wc_a - L*cs_a)^2 ; W_block = T/h^3."""
    h = len(S)
    cs = counts(S, 4)
    T = 0
    for r in range(h):
        wc = [0] * 4
        for i in range(L):
            wc[S[(r + i) % h]] += 1
        for a in range(4):
            T += (h * wc[a] - L * cs[a]) ** 2
    return T

binom_pairs = 0
ternary_pairs = 0
tiny_bad = 0
for sigma, Ls, label in ((2, range(2, 7), "binary"), (3, range(2, 5), "ternary")):
    pairs = 0
    tb = 0
    for L in Ls:
        gs = [w for w in product(range(sigma), repeat=L) if primitive(w)]
        gdata = []
        for g in gs:
            cg = counts(g, 4)
            gdata.append((g, cg, lag_counts(g)))
        for h in range(L + 1, 2 * L):
            g0 = h - L
            for S in product(range(sigma), repeat=h):
                if not primitive(S):
                    continue
                cs = counts(S, 4)
                T = wblock_numerator(S, L)
                RS = lag_counts(S)
                for (g, cg, RG) in gdata:
                    pairs += 1
                    # N_a = L*cs_a - h*cg_a
                    Nvec = [L * cs[a] - h * cg[a] for a in range(4)]
                    Nsq = sum(x * x for x in Nvec)
                    # BND: Dmax = max|m|/(Lh) >= 1/(50h) iff 50*max|m| >= L
                    mmax = 0
                    for s in range(1, L):
                        for a in range(sigma):
                            for b in range(sigma):
                                m = L * RS[(g0 + s) % h][b][a] - h * RG[s][b][a]
                                if abs(m) > mmax:
                                    mmax = abs(m)
                    BND = (50 * mmax >= L)
                    peq = all(x == 0 for x in Nvec)
                    UM_small = any(4 * x * x * L * L >= h * h for x in Nvec)
                    UM_pdiff = any(196 * 2000 * L * x * x >= 225 * h * h for x in Nvec)
                    Q = (250000 * L * 196 * 196 * T * T >= 225 * 225 * h ** 6)
                    gamma_small = (62500 * L * 196 * 196 * (T + Nsq * h) ** 2
                                   < 225 * 225 * h ** 6)
                    if not peq:
                        assert UM_small, (label, L, h, S, g)
                    if not (BND or UM_small or UM_pdiff or Q):
                        # exhaustiveness residual must be the tiny case
                        assert peq and gamma_small and not BND, (label, L, h, S, g)
                        if gamma_small:
                            tb += 1
    print(f"    NUMERIC-INT {label} pairs checked={pairs} tiny_bad={tb}")
    ok(tb == 0, f"[D] {label}: the split residual (p equal, gamma small, Dmax<1/(50h)) is empty")
    if sigma == 2:
        binom_pairs = pairs
    else:
        ternary_pairs = pairs
ok(binom_pairs == 241428, "[D] binary pair count reproduces the shipped enumeration 241428")
ok(ternary_pairs > 0, "[D] ternary enumeration nonempty")

# ---------------------------------------------------------------- [E] partition
part_ok = True
odd_ok = True
for u in range(3, 21):
    G = 6 * u + 25
    if G % 2 != 1:
        odd_ok = False
    for n in range(0, 501):
        sizes = [n // G + (1 if j < n % G else 0) for j in range(G)]
        if max(sizes) - min(sizes) > 1:
            part_ok = False
        if n >= 2 * G and min(sizes) * (2 * G) < n:
            part_ok = False
ok(part_ok, "[E] partition: balanced sizes and min >= n/(2G) for n>=2G")
ok(odd_ok, "[E] G_Q = 6u+25 is odd for u=3..20")

# ---------------------------------------------------------------- [F] Lemma Q0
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

LAM = F(14, 15)
q0_ok = True
q0_checked = 0
for L in range(2, 5):
    for h in range(L, 2 * L):
        for S in product(range(2), repeat=h):
            cs = counts(S, 4)
            pS = [F(cs[a], h) for a in range(4)]
            muS = [LAM * L * pS[a] + F(L, 60) for a in range(4)]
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
            Wlet = LAM * LAM * Wb
            q0_checked += 1
            if EZ != F(29 * L, 300) + Wlet or VZ > L * L * (1 + 3 * Wlet):
                q0_ok = False
ok(q0_ok, f"[F] Lemma Q0 exact on {q0_checked} binary instances: E[Z*]=29L/300+Wlet, Var<=L^2(1+3Wlet)")

# ---------------------------------------------------------------- [G] median
med_ok = True
for u in range(3, 31):
    G = 6 * u + 25
    tail = sum(comb(G, k) * F(1, 4) ** k * F(3, 4) ** (G - k)
               for k in range((G + 1) // 2, G + 1))
    if tail > F(1, 2 ** (u + 2)):
        med_ok = False
ok(med_ok, "[G] exact binomial tail at 1/4 <= 2^{-(u+2)} for u=3..30 (median step consequence)")

# ---------------------------------------------------------------- [H] gate
# ceil(log2 L) <= log2 L + 1 = lnL/ln2 + 1 <= (100/69) lnL + 1 ; then
# u + ceil + 3 <= 2u + (100/69)lnL + 4 <= 3u + 3lnL iff 4 <= 2u and 100/69 <= 3.
ok(F(100, 69) <= 3 and 4 <= 2 * 3,
   "[H] u+ceil(log2 L)+3 <= 3(u+lnL) from ln2>=69/100 (exact rationals)")

if fails:
    print(f"FAILED: {len(fails)} check(s)")
    raise SystemExit(1)
print("OK: all guard-strong audit checks passed")
