#!/usr/bin/env python3
"""Independent audit verifier for the X9'/X7' word-soundness note (#506).

Audits the note `x9-word-soundness-506.md` at
`origin/research/506-s49-x9word-20261212` (commit d1cbde5). Standard library
only; exact integers and Fractions; no floating point in any assertion; no
randomness; does not import the audited branch's verifier or any shipped
verifier. Recomputes the load-bearing numerals from their definitions and
re-derives the finite inequalities independently.
"""
from collections import Counter, defaultdict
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
    return (n - 1).bit_length()


def windows(word, L):
    h = len(word)
    return [''.join(word[(s + i) % h] for i in range(L)) for s in range(h)]


def boyer_moore(items, fallback):
    cand, count = None, 0
    for x in items:
        if count == 0:
            cand, count = x, 1
        elif x == cand:
            count += 1
        else:
            count -= 1
    return cand if count > 0 else fallback


# ================================================== A. witness word structure
L = 400
S_star = 'A' * 478 + 'C'   # h = 479
S_gap = 'A' * 533 + 'C'    # h = 534


def check_witness(word, label):
    h = len(word)
    ok(set(word) <= set('ACGT') and word.count('C') == 1,
       label + ': one C implies primitive')
    ws = windows(word, L)
    cnt = Counter(ws)
    ok(len(ws) == h and sum(cnt.values()) == h, label + ': h windows')
    ok(cnt['A' * L] == h - L, label + ': all-A multiplicity h-L')
    oneC = [w for w in ws if w.count('C') == 1]
    ok(len(oneC) == L and all(cnt[w] == 1 for w in oneC),
       label + ': L distinct one-C windows')
    ok(len(cnt) == L + 1, label + ': L+1 distinct windows')
    # Eulerian de Bruijn graph of order L-1: balanced, one cycle + loops.
    outd, ind = Counter(), Counter()
    loops, nonloops = [], []
    for w, mult in cnt.items():
        u, v = w[:-1], w[1:]
        outd[u] += mult
        ind[v] += mult
        if u == v:
            loops.append((u, mult))
        else:
            for _ in range(mult):
                nonloops.append((u, v))
    ok(outd == ind, label + ': balanced spectrum graph')
    ok(len(loops) == 1 and loops[0][0] == 'A' * (L - 1)
       and loops[0][1] == h - L, label + ': loops only at A^{L-1}')
    ok(len(nonloops) == L, label + ': L non-loop edges')
    nxt = defaultdict(list)
    for u, v in nonloops:
        nxt[u].append(v)
    ok(all(len(v) == 1 for v in nxt.values()), label + ': non-loop out-degree 1')
    start = 'A' * (L - 1)
    seen, cur = [], start
    for _ in range(L):
        ok(cur in nxt and len(nxt[cur]) == 1, label + ': cycle continues')
        cur = nxt[cur][0]
        seen.append(cur)
    ok(cur == start and len(set(seen)) == L,
       label + ': non-loop edges form one L-cycle')
    # Cyclic edge sequence unique up to rotation: the single branching vertex
    # has only identical self-loops besides its one cycle edge, so every
    # Euler circuit spells the same cyclic word.
    branch = [v for v in outd if outd[v] > 1]
    ok(branch == ['A' * (L - 1)], label + ': single branching vertex')
    for s in range(1, h):
        d = sum(1 for i in range(h) if word[i] != word[(i + s) % h])
        ok(d == 2, label + f': D_{s} = 2')
    return h


h_star = check_witness(S_star, 'S*')
h_gap = check_witness(S_gap, 'S')
ok((h_star, h_gap) == (479, 534), 'witness lengths')
ok(5 * h_star < 6 * L, 'S* in near-full band 5h<6L')
ok(3 * h_gap > 4 * L, 'S off gap-marker premise band 3h<4L')

# Small-scale brute force: the same loop-plus-path spectrum has a singleton
# fibre.  Any word with the same window multiset uses only the letters in the
# windows, so enumerating over {A,C} is exhaustive for A^{h-1}C.
for LL in range(2, 6):
    for hh in range(LL + 1, min(LL + 7, 12)):
        w0 = 'A' * (hh - 1) + 'C'
        spec = Counter(windows(w0, LL))
        matches = []
        for tup in range(1 << hh):
            w = ''.join('C' if (tup >> i) & 1 else 'A' for i in range(hh))
            if Counter(windows(w, LL)) == spec:
                matches.append(w)
        rots = {w0[s:] + w0[:s] for s in range(hh)}
        ok(set(matches) == rots, f'fibre brute force L={LL} h={hh}')

# ======================================================= B. separated defeat
b400 = ceil_log2(400)
a400 = ceil_sqrt(16 * 400 * b400)
ok((b400, a400) == (9, 240), 'separated: b=9, a=240 at L=400')
thr = F(29, 300) * L + 2 * a400
ok(thr == F(1556, 3) and thr > L, 'separated: threshold 1556/3 > 400')
z = F(1)                       # every Hamming score <= L < threshold
ok(round(1 / z) == 1 and not (L <= 1 < F(6 * L, 5)),
   'separated: round(1/z)=1 outside [L,6L/5) -> group fallback L')
ok(boyer_moore([400] * 5, None) == 400, 'separated: majority of five 400s')
a_h479 = ceil_sqrt(16 * 479 * ceil_log2(479))
ok(a_h479 == 263, 'separated: a_h(479)=263')
ok(2 * (479 - L) + 5 * a_h479 == 1473 and 1473 > 2,
   'separated: premise needs 1473 > D=2')
H = 400
bH = ceil_log2(H)
m_gen = 96 * bH
g_gen = -(-5 // bH)            # t+2 = 5
ok((bH, m_gen, g_gen) == (9, 864, 1), 'separated: generator b,m,g_h')
ok((m_gen + 1) * g_gen * H == 346000, 'separated: work guard 346000')
n = 346000
ok(n * L >= (m_gen + 1) * g_gen * H * H, 'separated: nL pays generator work')
ok(n - n // 2 >= (m_gen + 1) * g_gen, 'separated: second half has the reads')

# ======================================================= C. gap-marker chain
h = 534
u = F(1, 16 * L)
win_lo, win_hi = F(11, 16 * L), F(5, 4 * L)
mass1 = F(1, h)
margin = mass1 - win_lo
ok(margin == F(263, 267) * u, 'gap: good margin = 263u/267')
ok(mass1 + margin < win_hi, 'gap: good arm inside upper edge')
ok(F(2, h) - F(263, 267) * u > win_hi, 'gap: c>=2 separated above window')
ok(F(263, 267) * u < win_lo, 'gap: c=0 separated below window')
ok(F(263 * 263, 267 * 267) >= F(1, 2), 'gap: (263/267)^2 >= 1/2')
s_max = 9 * L // 10
K_arms = 4 + 16 * s_max + 64 * comb(s_max, 2)
J = ceil_log2(K_arms)
ok((s_max, K_arms, J) == (360, 4141444, 22), 'gap: K=4141444, J=22')
# p_j <= 2*2^{-(t+j+8)/2} <= (1/16)(3/4)^j, t=3.  Squaring the equivalent
# 2^{-(1+j)/2} <= (3/4)^j gives 2^{-(1+j)} <= (9/16)^j, exact rationals.
for j in range(J):
    ok(F(1, 2 ** (1 + j)) <= F(9, 16) ** j, f'gap: p_j bound j={j}')
disc_sum = F(1, 16) * sum(F(3, 4) ** j for j in range(J))
ok(disc_sum <= F(1, 4), 'gap: sum p_j <= 1/4')
ok(3 * disc_sum <= F(3, 4), 'gap: discovery failure <= 3/4')
V_gap = 90 * 8 * 8 + 100
ok(V_gap == 5860, 'gap: V = 90R^2+100 = 5860')
for q in range(40, 401):
    ok(F(9 * 64, q) + F(1, q * q) <= F(V_gap, L), f'gap: variance q={q}')
ok(2 * L * L > h * h, 'gap: h^2 <= 2L^2')
ok(F(1, 8) / (1 - F(1, 8 * h)) < F(1, 2), 'gap: reciprocal error < 1/2')
ok(3 * h > 4 * L, 'gap: 534 outside [L, 4L/3)')
cert_maj = sum(F(comb(7, i), 64 ** i) for i in range(4, 8))
ok(cert_maj < F(1, 100), 'gap: certification majority failure < 1/100')
V = F(3307, 3136)
K_AA, K_AB = F(19, 20), F(1, 60)
M_AA, M_AB = F(59, 56), F(-1, 56)


def second_moment(clean, pattern):
    return sum((K_AA if yy == clean else K_AB) * (M_AA if yy == pattern else M_AB) ** 2
               for yy in 'ACGT')


ok(second_moment('A', 'A') == V, 'gap: matched-coordinate E[M^2] = V')
ok(second_moment('C', 'A') == F(59, 3136) and F(59, 3136) < V,
   'gap: mismatched-coordinate E[M^2] = 59/3136 < V')
ok(V ** 4 < 2, 'gap: V^4 < 2')
m_rec = 512 * 16 ** 2 * L ** 2 * (3 + ceil_log2(8 * L) + 8)
ok(m_rec == 482344960000, 'gap: m_rec = 482344960000')
marg = F(1, h) - F(1, 2 * L)
ok(marg == F(133, 213600), 'gap: recovery margin = 133/213600')
ok(F(1, 2 * L) > marg, 'gap: wrong-letter margin larger')
rec_union = 1600 * V ** 4 / (m_rec * marg ** 2)
ok(rec_union < F(1, 20), 'gap: recovery union < 1/20')
emit = (1 - F(3, 4)) * (1 - cert_maj) * (1 - rec_union)
ok(emit > F(1, 8), 'gap: emission probability > 1/8')
ok((1 - F(3, 4)) * (1 - F(1, 100)) * (1 - F(1, 20)) == F(1881, 8000),
   'gap: coarse product 1881/8000')

# ======================================================== D. bounded at L=400
A_near = [47, 51, 53, 56, 56, 57]
A_full = [26, 34, 46, 61, 80, 103]
for qi, Aq in enumerate(A_near, start=1):
    for hh in range(400, 480):
        ah = ceil_sqrt(Aq * hh * ceil_log2(hh))
        ok(2 * ah > hh, f'bdd: 2a_h>h Q0={qi} h={hh}')
        # tolerance > 1 forces N_j = Z_h for every read tuple
        ok(F(2 * ah, hh) > 1, f'bdd: tolerance>1 Q0={qi} h={hh}')
    for hh in range(401, 480):
        ah = ceil_sqrt(Aq * hh * ceil_log2(hh))
        ok(2 * (hh - 400) + 12 * (qi + 1) * ah > hh,
           f'bdd: premise vacuous Q0={qi} h={hh}')
for qi, Aq in enumerate(A_full, start=1):
    ok(2 * ceil_sqrt(Aq * 400 * 9) > 400, f'bdd: full-length 2a>400 Q0={qi}')
for Q0 in range(1, 7):
    best = max(F(c, hh) for c in range(1, Q0 + 1) for hh in range(400, 480))
    ok(best == F(Q0, 400), f'bdd: minimizer (Q0,400) Q0={Q0}')
    # the source's h >= L+1 enumeration would give (Q0,401), also in band
    best2 = max(F(c, hh) for c in range(1, Q0 + 1) for hh in range(401, 480))
    ok(best2 == F(Q0, 401) and 400 <= 401 < 480,
       f'bdd: minimizer (Q0,401) also in band Q0={Q0}')

# ============================================================= E. X7' Q = 2
Q = 2
R_Q = 2 ** (2 * Q)
K_Q = 8 * Q * Q * R_Q * R_Q + 2
ok((R_Q, K_Q) == (16, 8194), 'X7: R=16, K_Q=8194')
C_Q = -(-(7 + 56 * 2 ** 14 * K_Q) // 12)
ok(C_Q == 626502316, 'X7: C_Q(2)=626502316')
ok(12 * C_Q - 56 * 2 ** 14 * K_Q == 16, 'X7: slack 16')
ok(12 * (C_Q - 1) - 56 * 2 ** 14 * K_Q == 4, 'X7: minimality (C_Q-1 fails)')
ok(F(C_Q, 9) >= 16384, 'X7: condition (i) training guard')
ok(C_Q < 10 ** 9, 'X7: C_Q < G')
C07 = C_Q * 52500
c7 = 2 * C_Q * 52500
ok((C07, c7) == (32891371590000, 65782743180000), 'X7: C_{0,7}, c_7')
ok((125 * c7).bit_length() <= 4148 and (125 * C07).bit_length() <= 4148,
   'X7: 125 c_7, 125 C_{0,7} < 2^4148')
ok(F(1, 128) + F(1, 16) < 1, 'X7: failure budget')
ok(F(256, 2 ** 14) == F(1, 64), 'X7: short-pattern per-group 1/64')
# W inequality: 2*floor((L-2)/4) <= floor(L/2)-1, checked for a long range
for LL in range(400, 200001):
    ok(2 * ((LL - 2) // 4) <= LL // 2 - 1, f'X7: W inequality L={LL}')
# variance: r^2 R^2/q + d^2/q^2 <= K_Q d^2/L.  Worst case is d=1 because
# the left side divided by d^2 decreases in d; cross-multiplied at d=1.
for LL in range(400, 2001):
    for qq in range((LL + 1) // 2, LL + 1):
        for r in range(1, 5):
            ok(r * r * R_Q * R_Q * LL * qq + LL <= K_Q * qq * qq,
               f'X7: variance L={LL} q={qq} r={r}')
Q3 = 3
R3_ = 2 ** (2 * Q3)
K3 = 8 * Q3 * Q3 * R3_ * R3_ + 2
C3 = -(-(7 + 56 * 2 ** 14 * K3) // 12)
ok((K3, C3) == (294914, 22548731222) and C3 > 10 ** 9,
   'X7: Q=3 minimal constant exceeds G')

# ======================================================= F. composition delta
ok(2 ** 4148 + 1 <= 2 ** 4149, 'comp: ceiling to 2^4149')
k = 5
s = ceil_log2(k + 1)
ok(s == 3 and 2 ** s >= k + 1, 'comp: 2^s >= k+1')
ti = 3
u_ex = ti + s
ok((k + 1) * F(1, 2 ** u_ex) <= F(1, 2 ** ti), 'comp: union bound')
ok(125 * c7 < 2 ** 4148 and 125 * C07 < 2 ** 4148,
   'comp: Lemma 6.1 bookkeeping unchanged')
# N_7 <= C_{0,7} N*: y = C_Q B^4 u/L <= C_{0,7} N* by X5(2) and X integer.
ok(C07 == C_Q * 52500, 'comp: C_{0,7} = C_Q/c_B')
for BB in (400, 479, 10 ** 6):
    for uu in (3, 4, 17):
        NNstar = -(-(BB ** 4 * uu) // (52500 * 400))   # X5(2) lower bound
        y = F(C_Q * BB ** 4 * uu, 400)
        X = C07 * NNstar
        ok(y <= X and -(-y.numerator // y.denominator) <= X,
           f'comp: ceil(N_7) <= C_0,7 N* B={BB} u={uu}')

print(f'OK: {checks} independent audit checks passed')
