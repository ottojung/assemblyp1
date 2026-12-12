#!/usr/bin/env python3
"""Exact verifier for docs/research/x9-word-soundness-506.md (#506 milestone 2).

Standard library only; exact integers and Fractions; no floating point,
no randomness. Checks the finite claims of Sec. 7 of the note; it does
not check any analytical proof step that is not listed there.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt

checks = 0


def ok(cond, label):
    global checks
    assert cond, label
    checks += 1


def ceil_sqrt(n):
    r = isqrt(n)
    return r if r * r == n else r + 1


def ceil_log2(n):
    b = 0
    while (1 << b) < n:
        b += 1
    return b


def windows(word, L):
    h = len(word)
    return [''.join(word[(s + i) % h] for i in range(L)) for s in range(h)]


def check_word(word, L, label):
    """Primitivity, window multiset shape, de Bruijn balance (exact)."""
    h = len(word)
    # primitive: exactly one C, so no nontrivial period can exist
    ok(word.count('C') == 1 and set(word) <= set('ACGT'), label + ' one-C primitive')
    ws = windows(word, L)
    cnt = Counter(ws)
    allA = 'A' * L
    ok(cnt[allA] == h - L, label + ' all-A window multiplicity')
    oneC = [w for w in ws if w.count('C') == 1]
    ok(len(oneC) == L and all(cnt[w] == 1 for w in oneC),
       label + ' one-C windows distinct')
    ok(len(cnt) == L + 1 and sum(cnt.values()) == h, label + ' window count')
    # balance of de Bruijn graph of order L-1, vertices = (L-1)-mers
    # implicit in loop-plus-path: multiplicities of suffix/prefix classes
    pre = Counter(w[:-1] for w in ws)
    suf = Counter(w[1:] for w in ws)
    ok(pre == suf, label + ' balance')
    # rotations differ in exactly 2 positions (single C moves)
    for s in range(1, h):
        d = sum(1 for i in range(h) if word[i] != word[(i + s) % h])
        ok(d == 2, label + f' D_{s}=2')
    # labelled pattern "C at offset 0" occurs exactly once
    ok(sum(1 for i in range(h) if word[i] == 'C') == 1, label + ' C-count 1')


# ---------------------------------------------------------------- A words
L = 400
S_gap = 'A' * 533 + 'C'          # h = 534, gap-marker witness
S_star = 'A' * 478 + 'C'         # h = 479, separated/bounded witness
check_word(S_gap, L, 'gap')
check_word(S_star, L, 'star')
ok(3 * 534 > 4 * 400, 'gap h off premise band 3h<4L')
ok(5 * 479 < 6 * 400, 'star in near-full band 5h<6L')
ok(534 >= 400 and 534 < 2 * 400, 'gap h in [L,2L)')

# ------------------------------------------------------- B gap-marker chain
u_exp = F(1, 16 * L)                       # discovery tolerance
win_lo, win_hi = F(11, 16 * L), F(5, 4 * L)
mass1 = F(1, 534)
margin_good = mass1 - win_lo               # = 263u/267 exactly
ok(margin_good == F(263, 267) * u_exp, 'gap good margin 263/267 u')
ok(mass1 + margin_good <= win_hi, 'gap good upper margin')
ok(F(2, 534) - F(263, 267) * u_exp > win_hi, 'gap c=0/c>=2 separation')
ok((263 * 263) * 2 >= 267 * 267, 'gap (263/267)^2 >= 1/2')
# discovery sum: p_j <= 2*2^{-(t+j+8)/2}, t=3; 2^{-1/2} <= 3/4, 2^{-11/2} <= 1/32
ok(F(3, 4) ** 2 >= F(1, 2), 'gap 2^{-1/2} <= 3/4')
s_max = 9 * L // 10
K_arms = 4 + 16 * s_max + 64 * comb(s_max, 2)
J = ceil_log2(K_arms)
ok((s_max, K_arms, J) == (360, 4141444, 22), 'gap K,J values')
disc_sum = F(1, 32) * sum(F(3, 4) ** j for j in range(J)) * 2
ok(disc_sum <= F(1, 4), 'gap sum p_j <= 1/4')
ok(3 * disc_sum <= F(3, 4), 'gap discovery failure <= 3/4')
# certification: Var <= V/L with V=5860, m=2^14 V L^3, Chebyshev 1/64
V_gap = 90 * 8 * 8 + 100
ok(V_gap == 5860, 'gap V=5860')
# 9R^2/q + 1/q^2 <= V/L for 40 <= q <= 400
for q in range(40, 401):
    ok(F(9 * 64, q) + F(1, q * q) <= F(V_gap, L), f'gap cert var q={q}')
ok(2 * L * L > 534 * 534, 'gap 2L^2 > h^2')
ok(F(1, 8) / (1 - F(1, 8 * 534)) < F(1, 2), 'gap reciprocal < 1/2')
ok(3 * 534 > 4 * L, 'gap round(h)=534 outside [L,4L/3)')
cert_maj = sum(F(comb(7, i), 64 ** i) for i in range(4, 8))
ok(cert_maj < F(1, 100), 'gap certification majority < 1/100')
# recovery: V^4 < 2, m_rec, margins, union over <=1600 queries
V = F(3307, 3136)
ok(V ** 4 < 2, 'gap V^4 < 2')
ok(F(59, 3136) < V, 'gap mismatch second moment < V')
m_rec = 512 * 16 ** 2 * L ** 2 * (3 + ceil_log2(8 * L) + 8)
ok(m_rec == 482344960000, 'gap m_rec value')
marg = F(1, 534) - F(1, 800)
ok(marg == F(133, 213600), 'gap recovery margin value')
ok(F(1, 800) > marg, 'gap wrong-letter margin larger')
rec_union = 1600 * V ** 4 / (m_rec * marg ** 2)
ok(rec_union < F(1, 20), 'gap recovery union < 1/20')
emit = (1 - F(3, 4)) * (1 - cert_maj) * (1 - rec_union)
ok(emit > F(1, 8), 'gap emission > 1/8 (refutes u=3)')
print('gap emission lower bound >', float(emit), '(exact Fraction checked)')

# ------------------------------------------- C separated defeat at L = 400
b400 = ceil_log2(400)
a400 = ceil_sqrt(16 * 400 * b400)
ok((b400, a400) == (9, 240), 'sep b,a at L=400')
thr = F(29, 300) * 400 + 2 * a400
ok(thr > 400, 'sep threshold > L (z=1 always)')
ok(F(29, 300) * 400 + 2 * a400 == F(1556, 3), 'sep threshold value 1556/3')
ah479 = ceil_sqrt(16 * 479 * ceil_log2(479))
ok(ah479 == 263 and 2 * 79 + 5 * ah479 > 2, 'sep premise fails (D=2)')
m_gen = 96 * ceil_log2(400)
g_h = -(-5 // ceil_log2(400))             # ceil((u+2)/b_hat), u=3
ok((m_gen, g_h) == (864, 1), 'sep generator m,g_h')
ok((m_gen + 1) * g_h * 400 == 346000, 'sep generator guard product')

# -------------------------------------------- D bounded at L = 400 abstains
A_near = [47, 51, 53, 56, 56, 57]
A_full = [26, 34, 46, 61, 80, 103]
for qi, Aq in enumerate(A_near, start=1):
    for hh in range(400, 480):
        ah = ceil_sqrt(Aq * hh * ceil_log2(hh))
        ok(2 * ah > hh, f'bdd near Q0={qi} h={hh} 2a_h>h')
    for hh in range(401, 480):
        ah = ceil_sqrt(Aq * hh * ceil_log2(hh))
        ok(2 * max(0, hh - 400) + 12 * (qi + 1) * ah > hh,
           f'bdd premise vacuous Q0={qi} h={hh}')
for qi, Aq in enumerate(A_full, start=1):
    af = ceil_sqrt(Aq * 400 * 9)
    ok(2 * af > 400, f'bdd full Q0={qi} 2a>L')
# length-stage minimizer on S_star (z=1): unique max c/h = Q0/400 at h=L
for Q0 in range(1, 7):
    best = max(F(c, hh) for c in range(1, Q0 + 1) for hh in range(400, 480))
    ok(best == F(Q0, 400), f'bdd minimizer Q0={Q0}')

# ------------------------------------------------------------- E X7' Q = 2
Q = 2
R_Q = 2 ** (2 * Q)
K_Q = 8 * Q * Q * R_Q * R_Q + 2
ok((R_Q, K_Q) == (16, 8194), 'X7 K_Q(2)=8194')
# minimal C with 12C - 56*2^14*K_Q >= 7
num = 7 + 56 * 2 ** 14 * K_Q
C_Q = -(-num // 12)
ok(C_Q == 626502316, 'X7 C_Q(2)=626502316')
ok(12 * C_Q - 56 * 2 ** 14 * K_Q == 16, 'X7 absorption slack 16')
ok(12 * (C_Q - 1) - 56 * 2 ** 14 * K_Q == 4, 'X7 minimality')
ok(F(C_Q, 9) >= 16384, 'X7 condition (i)')
ok(C_Q < 10 ** 9, 'X7 C_Q < G = 10^9')
C07 = C_Q * 52500
c7 = 2 * C_Q * 52500
ok((C07, c7) == (32891371590000, 65782743180000), 'X7 C_{0,7},c_7 values')
ok(125 * c7 < 2 ** 4148 and 125 * C07 < 2 ** 4148, 'X7 envelope < 2^4148')
ok(F(1, 128) + F(1, 16) < 1, 'X7 failure budget')
ok(F(256, 2 ** 14) == F(1, 64), 'X7 short-pattern per-group 1/64')
# W-inequality for (C2): 2*floor((L-2)/4) <= floor(L/2)-1
for LL in range(400, 5001):
    ok(2 * ((LL - 2) // 4) <= LL // 2 - 1, f'X7 W ineq L={LL}')
# variance: r^2 R^2/q + d^2/q^2 <= K_Q d^2/L for r<=4, q>=L/2, d>=1
for LL in (400, 401, 1000, 4001):
    for qq in range((LL + 1) // 2, LL + 1):
        for r in range(1, 5):
            for d in (1, 2, LL):
                ok(F(r * r * R_Q * R_Q, qq) + F(d * d, qq * qq)
                   <= F(K_Q * d * d, LL), 'X7 variance grid')

# ------------------------------------------------------- F composition delta
ok(125 * c7 < 2 ** 4148, 'comp bookkeeping for out_7^(2)')
ok(7 <= 16, 'comp k+1 <= 16 with k=5')

print(f'OK {checks} exact checks passed')
