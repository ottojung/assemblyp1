#!/usr/bin/env python3
"""Independent verifier for the audit docs/research/near-periodic-align-audit-506.md.

Written from the definitions of the audited note's problem; it imports
neither the audited verifier nor any other shipped verifier.

Standard library only. Exact integer/Fraction arithmetic except the lines
labelled ``numeric`` (floating point corroboration only, never used in a
proof-style assertion).

Blocks:
  [A] the amplification repairs: u0 = min(u, 15L-2) is inside the imported
      base range, the single m convention, the exact read criterion and the
      Chernoff integer bound;
  [B] the (ALIGN) instance S = (AC)^500 (CA)^500, L = 2000, T = AC:
      primitivity by brute force over every shift, the h = L spectrum
      principle on a small analogue, h = 2 in range, flat g_K, the exact
      pair law, Paley-Zygmund, the per-read sign bound, the 96000-read
      bound, and the branch-side facts (fold statistics, decline);
  [C] the (NOBIAS*) instance: exact pair law and covariances, the p_0(W)
      Fourier bound, a rigorous p_1(W) lower bound, the corrected
      covariance expansion, and the exact arithmetic of the printed chain;
  [D] Lemma 3.2: the true-majority identity by exhaustive enumeration, the
      failure at a = V*_c, the empirical-V failure, and the failure of the
      claimed repair "condition on V_c = V*_c";
  [E] the Bernstein coefficient 49/450, the 1.73 h s margin, and
      C_0 = 331 * 10^8 with the block arithmetic;
  [F] labelled Monte Carlo corroboration at L = 200 (evidence only).
"""

import math
import random
from fractions import Fraction as F
from itertools import product


def ok(msg):
    print(f"[ok] {msg}")


K = lambda a, b: F(19, 20) if a == b else F(1, 60)


# ------------------------------------------------------------------ [A]
# Amplification repairs (audit sections 2.1-2.4 of the open-pieces audit).
for L in (2000, 4096, 10000, 12345):
    cap = 15 * L - 2
    # ln L <= L - 1 is elementary, so u0 = min(u, 15L-2) obeys
    # u0 + ln L <= 16L - 3 in every branch.
    assert cap + (L - 1) == 16 * L - 3
    assert cap >= 317
    for u in (3, 4, 100, cap, cap + 1, 2 * cap, 100 * cap):
        u0 = min(u, cap)
        m = 1 if u <= u0 else 3 * (-(-u // u0))
        if u > u0:
            assert u0 == cap
            # exact read criterion (u+u0)(16L-3) <= 3 u u0
            assert (u + u0) * (16 * L - 3) <= 3 * u * u0, (L, u)
            # m (u0-2) >= 2 (u+1)  ==>  m D(1/2||2^-u0) >= (u+1) ln 2
            assert m * (u0 - 2) >= 2 * (u + 1), (L, u)
        else:
            assert m == 1 and u0 == u
ok("[A] u0=min(u,15L-2) in base range (lnL<=L-1); single m convention; "
   "read criterion and Chernoff integer bound exact on the grid")
assert F(3150, 1) / F(1, 10 ** 8) == 315000000000
ok("[A] c_q = 3150/10^-8 = 315000000000 exact")


# ------------------------------------------------------------------ [B]
L, h = 2000, 2
S = [0, 1] * 500 + [1, 0] * 500
assert len(S) == L
# Primitivity: no circular period at all, checked for every shift q.
assert not any(all(S[x] == S[(x + q) % L] for x in range(L)) for q in range(1, L))
ok("[B] S=(AC)^500(CA)^500 is primitive (brute force over all 1999 shifts)")

# At |S| = L the own-length L-spectrum fibre is automatic: the multiset of
# L-windows of W is the rotation multiset of W, so equal multisets mean
# equal rotation classes.  Check the principle exhaustively on a small
# analogue (all 4^7 words of length 7).
Ls = 7
groups = {}
for W in product(range(4), repeat=Ls):
    rots = sorted(tuple(W[(i + t) % Ls] for t in range(Ls)) for i in range(Ls))
    groups.setdefault(tuple(rots), set()).add(rots[0])
assert all(len(g) == 1 for g in groups.values())
ok("[B] h=L spectrum principle: on all 4^7 length-7 words, equal L-window "
   "multisets <=> the same rotation class (S in C_506 at h=L)")

T = [0, 1]
M = [sum(1 for y in range(L) if S[y] == T[(y + u) % h]) for u in range(h)]
assert M == [1000, 1000]
g = [F(L, 60) + F(14, 15) * m for m in M]
assert g[0] == g[1] == F(2900, 3)
ok("[B] T=AC has minimal period h=2 and g_K is flat: M(0)=M(1)=1000, "
   "g=2900/3")
# h=2 <= Hmax at L=2000: 4 ln L <= L, and ln 2000 < 8 since
# e > 27/10 and (27/10)^8 > 2000.
assert F(27, 10) ** 8 > 2000
ok("[B] h=2 <= Hmax=sqrt(L/lnL) at L=2000 (ln2000<8 via (27/10)^8>2000)")

# Single matched summand X and pair Z = X + (-X').
Xdist = {1: F(19, 20), 0: F(1, 30), -1: F(1, 60)}
EX = sum(k * p for k, p in Xdist.items())
EX2 = sum(k * k * p for k, p in Xdist.items())
assert EX == F(14, 15) and EX2 == F(29, 30)
varX = EX2 - EX * EX
assert varX == F(43, 450)
Zdist = {}
for x, px in Xdist.items():
    for y, py in Xdist.items():
        Zdist[x - y] = Zdist.get(x - y, F(0)) + px * py
EZ2 = sum(z * z * p for z, p in Zdist.items())
assert Zdist[1] == F(29, 900) and Zdist[2] == F(19, 1200)
assert EZ2 == F(43, 225)
EZ4 = sum(z ** 4 * p for z, p in Zdist.items())
assert EZ4 <= 4 * EZ2
ok("[B] pair law exact: Var(X)=43/450, Z symmetric, Var(Z)=43/225, "
   "P(Z=1)=29/900, P(Z=2)=19/1200")

# Delta = 1000 iid Z (given any latent rotation); Paley-Zygmund at theta=1/4.
sig2 = 1000 * EZ2
E4ub = 1000 * EZ4 + 3 * 1000 * 999 * EZ2 ** 2
paley = F(9, 16) * sig2 ** 2 / E4ub
# With the coarser bound E Z^4 <= 4 E Z^2 one gets exactly the note's value.
paley_note = F(9, 16) * sig2 ** 2 / (1000 * 4 * EZ2 + 3 * 1000 * 999 * EZ2 ** 2)
assert paley_note == F(5375, 28838) and paley > paley_note > F(1, 6)
# symmetry: P(Delta>0) = P(Delta<0) >= P(|Delta|>sigma/2)/2 >= paley/2
assert paley / 2 > F(1, 12)
ok(f"[B] Paley-Zygmund exact: P(|Delta|>sigma/2) >= {paley} > 1/6; "
   "hence P(Delta>0), P(Delta<0) > 1/12")

# N = 16 L s at u=3; ln2000 > 7 since e < 2.8 and 2.8^7 < 2000.
assert F(28, 10) ** 7 < 2000
assert 16 * L * (3 + 7) > 96000
assert 1 + F(96000, 11) > 16          # (12/11)^96000 >= 1 + 96000/11
ok("[B] N=16Ls>96000 at u=3 and 2(11/12)^96000 < 1/8 = 2^-3 (Bernoulli, exact)")

# Branch-side facts.  S is not near-periodic and out_q declines on it.
# Hmax in (16,20): Hmax >= 16 because 256 ln2000 <= 2000 (ln2000 < 125/16,
# proved by e^{125/16} > (27/10)^{125/16} > 2000), and Hmax < 20 because
# 400 ln2000 > 400*7 > 2000.  The divisors of 2000 below 20 are the list.
assert 27 ** 125 > 2000 ** 16 * 10 ** 125       # (27/10)^{125/16} > 2000
assert F(28, 10) ** 7 < 2000                    # ln 2000 > 7
divs = [d for d in range(1, L) if L % d == 0]
Hdiv = [d for d in divs if d <= 16]
assert Hdiv == [1, 2, 4, 5, 8, 10, 16]
Dh = {d: sum(1 for x in range(L) if S[x] != S[(x + d) % L]) for d in Hdiv}
assert min(Dh.values()) == 4 and Dh[2] == 4 and all(Dh[d] > 4 for d in Hdiv if d != 2)
tops = {}
defects = {}
for d in Hdiv:
    Mh = L // d
    counts = []
    for c in range(d):
        cnt = [0] * 4
        for j in range(Mh):
            cnt[S[c + j * d]] += 1
        counts.append(cnt)
    tops[d] = max(F(max(cnt), Mh) for cnt in counts)
    defects[d] = sum(Mh - max(cnt) for cnt in counts)
assert all(v < F(3, 4) for v in tops.values())
assert all(v > 1 for v in defects.values())
ok("[B] branch-side: h=2 is the unique exact D-argmin (D_2=4); at every "
   "h in H_div the top frequency is < 3/4 and the folded total is > 1, so "
   "out_q declines and S is not in H_q (no wrong verified output)")


# ------------------------------------------------------------------ [C]
# Pair law of (B_k, Z_k): one A-clean and one C-clean even position,
# target A for class 0 and C for class 1.
law = {}
for y1 in range(4):
    for y2 in range(4):
        p = K(0, y1) * K(1, y2)
        d1 = (y1 == 0) - (y1 == 1)
        d2 = (y2 == 0) - (y2 == 1)
        b = (y1 == 1) + (y2 == 1)
        law[(d1 + d2, b)] = law.get((d1 + d2, b), F(0)) + p
assert sum(law.values()) == 1
EB = sum(b * p for (z, b), p in law.items())
assert EB == F(29, 30)
PZ = {z: sum(p for (zz, b), p in law.items() if zz == z) for z in (-2, -1, 0, 1, 2)}
assert PZ == {-2: F(19, 1200), -1: F(29, 900), 0: F(1627, 1800),
              1: F(29, 900), 2: F(19, 1200)}
cov = {}
for thr in (-2, -1, 0, 1, 2):
    e1 = sum(b * p for (z, b), p in law.items() if z >= thr)
    p1 = sum(p for (z, b), p in law.items() if z >= thr)
    cov[thr] = e1 - EB * p1
assert cov == {1: F(-5017, 108000), 2: F(-551, 36000),
               0: F(-1883, 108000), -1: F(-589, 36000), -2: F(0)}
assert all(v <= 0 for v in cov.values())
assert all(b == 0 for (z, b) in law if z >= 1)
ok("[C] pair covariances exact: Cov_1=-5017/108000, Cov_2=-551/36000, "
   "Cov_0=-1883/108000, Cov_-1=-589/36000 (all <= 0); B=0 on {Z>=1}")

# Fourier lower bound for p_0(W), W = sum of 999 iid Z.
p0Z, p1Z, p2Z = PZ[0], PZ[1], PZ[2]
sigW2 = 999 * EZ2
assert sigW2 < 196
integral = F(2, 14) - 98 * F(2, 3 * 14 ** 3)
assert integral == F(5, 42)
assert F(25, 1323) >= F(1, 55) and 25 * 55 >= 1323
ok("[C] Fourier p_0(W): sigma_W^2=42957/225<196, integral=5/42, "
   "p_0 >= 25/1323 >= 1/55 (pi<=63/20)")

# Rigorous p_1(W) lower bound.  With a_n=P(W_n=0), b_n=P(W_n=1),
# a_n >= 1/55 for every n <= 999 and b_n >= p0 b_{n-1} + (1/55) p1, so
# b_999 >= (1/55)(p1/(1-p0))(1-p0^999) >= (1/2)(1/55)(p1/(1-p0)).
assert p0Z < F(10, 11) and 2 * 10 ** 8 < 11 ** 8   # p0^999 < 1/2
b1_lb = F(1, 2) * F(1, 55) * p1Z / (1 - p0Z)
assert b1_lb == F(29, 9515)
ok("[C] rigorous p_1(W) >= 29/9515 (same nonnegative-CF integral, "
   "recursion b_n >= p0 b_{n-1} + p1/55)")

# Corrected covariance expansion:
# Cov(B,1[Delta>=0]) = sum_z Cov_z P(W=-z)
#                    <= Cov_0 p_0 + (Cov_1+Cov_-1) p_1   (drop z=+-2)
corrected = F(500, 108000) * (F(1883, 1) * F(1, 55) + F(5017 + 1767, 1) * b1_lb)
assert corrected > F(7, 30), corrected
ok(f"[C] corrected per-read bias bound >= {corrected} > 7/30 (exact)")

# The printed chain: 500 * Cov_1 * p_0 >= ... = 5017/11880.  It uses Cov_1
# for the z=0 increment, whose covariance is Cov_0 != Cov_1, so it is not
# the expansion it claims.  Check the arithmetic it does perform.
printed = 500 * F(5017, 108000) * F(1, 55)
assert printed == F(5017, 11880) and printed > F(7, 30)
assert cov[0] != cov[1]
ok("[C] printed chain: 500*(5017/108000)*(1/55) = 5017/11880, but it needs "
   "Cov_0=-1883/108000 at the z=0 increment; the printed step is invalid")

# numeric corroboration only: exact W law by floating-point DP (full range)
dist = [1.0]
for _ in range(999):
    new = [0.0] * (len(dist) + 4)
    for i, v in enumerate(dist):
        if v:
            new[i] += v * float(p2Z); new[i + 1] += v * float(p1Z)
            new[i + 2] += v * float(p0Z); new[i + 3] += v * float(p1Z)
            new[i + 4] += v * float(p2Z)
    dist = new
off = -2 * 999
getp = lambda z: dist[z - off]
num_cov = sum(float(cov[z]) * getp(-z) for z in cov)
print(f"   [numeric] P(W=0)={getp(0):.6f}; Cov(B,1[Delta>=0])={num_cov:.6f}; "
      f"per-read bias={500 * num_cov:.4f} (corroboration only)")


# ------------------------------------------------------------------ [D]
# True-majority identity, oracle shift u=0, latent rotation r=0.
S4, h4 = [0, 1, 0, 2], 2
M4 = len(S4) // h4
V4 = []
for c in range(h4):
    cnt = [sum(1 for j in range(M4) if S4[c + j * h4] == a) for a in range(4)]
    V4.append(max(range(4), key=lambda a: (cnt[a], -a)))
for c in range(h4):
    for a in range(4):
        if a == V4[c]:
            continue
        tot = F(0)
        for Y in product(range(4), repeat=len(S4)):
            w = F(1)
            for i in range(len(S4)):
                w *= K(S4[i], Y[i])
            tot += w * sum(1 for j in range(M4) if Y[(c + j * h4) % len(S4)] == a)
        nca = sum(1 for j in range(M4) if S4[c + j * h4] == a)
        assert tot - M4 * K(V4[c], a) == F(14, 15) * nca
ok("[D] true-majority identity E C[c][a] = M K(V*,a)+(14/15) n_{c,a} exact "
   "for a != V* (L=4,h=2, exhaustive)")
assert K(0, 0) + F(14, 15) > 1
ok("[D] identity false at a=V*: 19/20 + 14/15 > 1")

# Empirical-V failure (L=2,h=1,N=1,S=AC,a=C).
def enum_empirical():
    Sx = [0, 1]
    tot = F(0)
    for Y in product(range(4), repeat=2):
        w = F(0)
        for r in range(2):
            pr = F(1)
            for i in range(2):
                pr *= K(Sx[(i + r) % 2], Y[i])
            w += pr
        w /= 2
        cnt = [Y.count(a) for a in range(4)]
        Vc = max(range(4), key=lambda a: (cnt[a], -a))
        tot += w * (Y.count(1) - 2 * K(Vc, 1))
    return tot
assert enum_empirical() == F(11389, 13500)
ok("[D] empirical-V failure exact: E X = 11389/13500 != 14/15 "
   "(L=2,h=1,N=1,S=AC,a=C)")

# The note's claimed repair: "condition on V_c = V*_c".  Exact test.
joint = {}
for r in range(2):
    for Y in product(range(4), repeat=2):
        w = F(1, 2)
        for x in range(2):
            w *= K([0, 1][(x + r) % 2], Y[x])
        joint[(Y, r)] = joint.get((Y, r), F(0)) + w
assert sum(joint.values()) == 1
Vstar = 0
num = den = F(0)
for (Y, r), w in joint.items():
    cnt = [Y.count(a) for a in range(4)]
    if max(range(4), key=lambda a: (cnt[a], -a)) == Vstar:
        den += w
        num += w * (Y.count(1) - 2 * K(Vstar, 1))
assert den == F(1141, 1200)
assert num / den == F(10453, 11410) != F(14, 15)
ok("[D] the claimed repair FAILS: E[X | V_c=V*] = 10453/11410 != 14/15 "
   "(exact; conditioning on V_c does not restore the identity)")


# ------------------------------------------------------------------ [E]
assert F(49, 450) < F(11, 100)
assert F(392, 225) * F(118, 1) / (F(118, 1) + F(1, 3)) > F(173, 100)
ok("[E] Bernstein coefficient exact 49/450 < 0.11; (392/225)*M/(M+1/3) > "
   "1.73 already at M=118")

# Margin inequality: 1.73 h s >= (u+3) ln2 + ln6 + ln h + (1/2) ln L.
# Analytic bound with ln2<0.694, ln6<1.792, lnL>7, ln h <= (1/2) ln L:
# 1.73(u+lnL) - (u+3)0.694 - 1.792 - lnL = 1.036u + 0.73 lnL - 3.874 > 0.
for u in (3, 10, 100):
    assert F(1036, 1000) * u + F(73, 100) * 7 - F(3874, 1000) > 0
assert F(28, 10) ** 7 < 2000    # e < 2.8, so ln 2000 > 7
assert F(27, 10) ** 8 > 2000    # e > 2.7, so ln 2000 < 8
ok("[E] margin 1.73hs >= (u+3)ln2+ln6+ln h+(1/2)ln L analytic for u>=3, "
   "L>=2000 (using lnL>7 and ln h <= (1/2)lnL)")

# C0 and block arithmetic.
C0 = F(331, 1) / F(1, 10 ** 8)
assert C0 == 33100000000
assert 14000 ** 2 <= 314 ** 2 * 2000       # 14000 sqrt(L) <= 314 L at L=2000
assert 89 * 7000 <= 314 * 2000
# selection 314 L s + seeds (s+1) + consensus (16 L s + 1), i.e.
# 331 L s + D' + 2 <= 331 L s + 2 sqrt(L) + 2, which fits once the branch
# guard n >= 350 L s is active: 2 sqrt(2000)+2 < 92 <= 19*2000*3.
assert 45 * 45 > 2000 and 92 <= 19 * 2000 * 3
ok("[E] C0 = 331/10^8 = 33100000000; 14000 sqrt(L) <= 314 L at L=2000; "
   "331Ls+D'+2 <= 331Ls+2sqrt(L)+2 <= 350Ls (guard range)")


# ------------------------------------------------------------------ [F]
# Monte Carlo corroboration at L=200 (numeric, evidence only).
rng = random.Random(50650)
Lm = 200
Sm = [0, 1] * 50 + [1, 0] * 50
trials = 8000
npos = nneg = 0
bsum = bpos = npos_b = 0
for _ in range(trials):
    Y = []
    for x in range(Lm):
        a = Sm[x]
        if rng.random() < 19 / 20:
            Y.append(a)
        else:
            Y.append(rng.choice([b for b in range(4) if b != a]))
    d = 0
    be = 0
    for x in range(Lm):
        tx = x % 2
        d += (1 if Y[x] == tx else 0) - (1 if Y[x] == 1 - tx else 0)
        if x % 2 == 0 and Y[x] == 1:
            be += 1
    if d > 0:
        npos += 1
    elif d < 0:
        nneg += 1
    bsum += be
    if d >= 0:
        bpos += be
        npos_b += 1
eb = bsum / trials
ebc = bpos / max(npos_b, 1)
bias = ebc - eb
assert npos > 0 and nneg > 0 and bias < -0.233
print(f"   [MC numeric] L=200: P(Delta>0)={npos/trials:.3f} "
      f"P(Delta<0)={nneg/trials:.3f}; E[B]={eb:.2f} E[B|Delta>=0]={ebc:.2f} "
      f"bias={bias:+.2f} (threshold 7/30=0.233; corroboration only)")
ok("[F] Monte Carlo corroboration only: both Delta signs occur and the "
   "conditional bias is negative and exceeds 7/30 in the finite sample")

print("OK: all near-periodic align audit checks passed")
