#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-massbound-506.md.

Packet: #506 milestone 2, exactly eps = 1/20, slice B = L, O5 / E23.

This file is written from the definitions by the auditor and shares no code
with the target verifier verify_506_x10_o5_massbound.py or with the notes it
loads.  Standard library only (fractions); no numpy; no randomness.

It checks, all with exact integer/Fraction arithmetic:

  [0] constants: p_loc closed form and exact fraction, s(400) bracket, the
      window-end bracket ordering, mu* arithmetic.
  [V] validation of the auditor's own engines against exhaustive enumeration
      on a small word of the same shape (C A^k T^m A) with window w = 2:
      the hit automaton against the literal window-union definition, the
      moment DP (moments 0..3) against direct enumeration, and the
      per-origin hit formula against direct enumeration.
  [M1] Lemma 2.1 (run criterion) against the literal window union on all
      17^3 run triples (runs 0..16, the cap is 15), with the mutation
      14 -> 15 caught.
  [M2] Lemma 2.2 (conditional mass mu*) counterexample: the exact per-origin
      hit probability at c = 100 exceeds mu*.
  [M3] Lemma 2.3 (|N(x) union N(y)| <= 60) counterexample, and the exact
      maxima of the close-origin counts used by T2, T3, T4.
  [U] mass table arithmetic from the audited displays, the T3 split text,
      and the fact that the conclusion (no closure) survives the repairs.
  [F] f-sum displays S_sum / S_far / S_near / FFFAR_sum / Triple_far from the
      auditor's own f(d) and far DP.
  [Q] order-k alternating identities and the B_k / Q_box / K_req algebra on
      exact atom models.
  [X] the cyclic trace DP at F1_140: p_loc exact, Sigma0 / S_2 against the
      audited values, S_3 and the order-3 window.
  [P] note pins and semantic mutations.
"""

import itertools
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg)


def dec_ok(disp, exact, direction='nearest'):
    """True iff the decimal display is a correct rounding of exact."""
    d = str(disp)
    if '.' not in d:
        return Fr(d) == exact
    k = len(d.split('.')[1])
    scale = 10 ** k
    v = Fr(d)
    lo = Fr(exact.numerator * scale // exact.denominator, scale)
    hi = Fr(exact.numerator * scale // exact.denominator + 1, scale)
    if direction == 'down':
        return v <= exact and exact - v < Fr(1, scale)
    if direction == 'up':
        return v >= exact and v - exact < Fr(1, scale)
    return lo <= v <= hi


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


# ------------------------------------------------------------------ engines
def step(a, t, req, rho, ch, w):
    """One letter of the hit automaton for a truth C A^k T^m A.

    a   = A-run ending at the previous position (capped w-1)
    t   = T-run immediately before that A-run (capped w-1)
    req = right A-run still required by the pending C (-1: none)
    rho = A-run already seen after the pending C
    """
    hit = False
    if ch == 'A':
        a = min(w - 1, a + 1)
        if req >= 0:
            rho += 1
            if rho >= req:
                hit, req = True, -1
    elif ch == 'T':
        t = 1 if a > 0 else min(w - 1, t + 1)
        a, req = 0, -1
    elif ch == 'G':
        a = t = 0
        req = -1
    else:  # C
        tpp = t if a == 1 else 0
        req = (w - 1) if a == 0 else max(0, (w - 2) - tpp)
        rho, a, t = 0, 0, 0
        if req == 0:
            hit, req = True, -1
    return a, t, req, rho, hit


def origins_def(Y, Z, w):
    """Literal definition: origin d hit iff some j in [0,w-1] matches."""
    L = len(Y)
    out = set()
    for d in range(L):
        for j in range(w):
            if all(Y[(d + u) % L] == Z[u % L] for u in range(-j, w - j)):
                out.add(d)
                break
    return out


def origins_auto(Y, w, rounds=2):
    """Hit set of the automaton over `rounds` periods, keeping the last."""
    L = len(Y)
    a = t = rho = 0
    req = -1
    out = set()
    for u in range(rounds * L):
        ch = Y[u % L]
        a, t, req, rho, hit = step(a, t, req, rho, ch, w)
        if hit and u >= (rounds - 1) * L:
            out.add(((u % L) - rho) % L if ch == 'A' else u % L)
    return out


def kap(Z, v, l):
    return Fr(19, 20) if Z[v % len(Z)] == l else Fr(1, 60)


def hit_prob_formula(Z, c, w):
    """Exact P[O_c] from the agreement-run form (R_- + R_+ >= w-1)."""
    L = len(Z)
    kc = kap(Z, c, 'C')

    def tails(direction):
        out = [Fr(1)]
        pr = Fr(1)
        for i in range(1, w):
            pr *= kap(Z, c + direction * i, Z[direction * i])
            out.append(pr)
        return out

    plus, minus = tails(+1), tails(-1)
    tot = Fr(0)
    for r in range(w):
        pr = plus[r] - plus[r + 1] if r < w - 1 else plus[w - 1]
        tot += pr * minus[w - 1 - r]
    return kc * tot


def brute_f(Z, w):
    """Exact P[O_c] for every c by enumeration (integer weights / 60^L)."""
    L = len(Z)
    tot = [0] * L
    for Y in itertools.product("ACGT", repeat=L):
        wgt = 1
        for i in range(L):
            wgt *= 57 if Y[i] == Z[i] else 1
        for c in origins_def(Y, Z, w):
            tot[c] += wgt
    return [Fr(x, 60 ** L) for x in tot]


def brute_moments(Z, w, kmax):
    """Exact E[C(N_A,k) 1_{O_0}] by enumeration."""
    L = len(Z)
    tot = [Fr(0)] * (kmax + 1)
    for Y in itertools.product("ACGT", repeat=L):
        wgt = Fr(1)
        for i in range(L):
            wgt *= Fr(19, 20) if Y[i] == Z[i] else Fr(1, 60)
        orig = origins_def(Y, Z, w)
        if 0 not in orig:
            continue
        m = len(orig) - 1
        for k in range(kmax + 1):
            c = 1
            for i in range(k):
                c = c * (m - i) // (i + 1)
            tot[k] += c * wgt
    return tot


def moment_dp(Z, w, kmax, warm=None):
    """Exact trace DP: (E[C(N_A,k) 1_{O_0}])_{k=0..kmax}."""
    L = len(Z)
    warm = warm if warm is not None else 3 * (w - 1) + 1
    sup = {(0, 0, -1, 0): 1}
    for u in range(-warm, 0):
        zt = Z[u % L]
        ndp = {}
        for (a, t, req, rho), c in sup.items():
            for ch in "ACGT":
                na, nt, nreq, nrho, _ = step(a, t, req, rho, ch, w)
                key = (na, nt, nreq, nrho if nreq >= 0 else 0)
                ndp[key] = ndp.get(key, 0) + c * (57 if ch == zt else 1)
        sup = ndp
    tot = [0] * (kmax + 1)
    for s0 in sorted(sup):
        cur = {s0 + (0,): (1,) + (0,) * kmax}
        for u in range(L):
            zt = Z[u]
            nxt = {}
            for (a, t, req, rho, flag), ms in cur.items():
                for ch in "ACGT":
                    na, nt, nreq, nrho, hit = step(a, t, req, rho, ch, w)
                    nms = list(ms)
                    nflag = flag
                    if hit:
                        origin = (u - nrho) % L if ch == 'A' else u
                        if origin == 0:
                            nflag = 1
                        else:
                            for k in range(kmax, 0, -1):
                                nms[k] += nms[k - 1]
                    key = (na, nt, nreq, nrho if nreq >= 0 else 0, nflag)
                    wgt = 57 if ch == zt else 1
                    prev = nxt.get(key)
                    if prev is None:
                        nxt[key] = tuple(x * wgt for x in nms)
                    else:
                        nxt[key] = tuple(prev[i] + nms[i] * wgt
                                         for i in range(kmax + 1))
            cur = nxt
        m = cur.get(s0 + (1,), (0,) * (kmax + 1))
        for k in range(kmax + 1):
            tot[k] += m[k]
    return [Fr(x, 60 ** L) for x in tot]


def far_sum_linear(values, kmax):
    """Sum of products over kmax-subsets of a linear array, pairwise gap >= 31."""
    n = len(values)
    # dp[c][dist] = sum of products for c chosen, capped distance since last
    # (start at 31 so that the first chosen position is unrestricted)
    dp = {(0, 31): Fr(1)}
    for pos in range(n):
        ndp = {}
        for (c, dist), val in dp.items():
            key = (c, min(31, dist + 1))
            ndp[key] = ndp.get(key, Fr(0)) + val
            if dist + 1 >= 31 and c < kmax:
                key = (c + 1, 0)
                ndp[key] = ndp.get(key, Fr(0)) + val * values[pos]
        dp = ndp
    return sum(v for (c, d), v in dp.items() if c == kmax)


# -------------------------------------------------------------------- main
def _binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def main():
    S = "A" + "C" + "A" * 140 + "G" + "T" * 257
    L = 400
    Z = "".join(S[(1 + v) % L] for v in range(L))
    W = 16
    assert len(S) == L and Z[0] == 'C'

    # ---------------------------------------------------------------- [0]
    p_loc = Fr(19, 20) ** 16 * Fr(7, 4)
    check(p_loc == Fr(2019089894973348173767, 2621440000000000000000),
          '[0] p_loc exact fraction')
    check(Fr(2019089894973348173767, 2621440000000000000000) == p_loc,
          '[0] p_loc fraction round trip')
    # s(400) = sqrt(ln 2 / 800), with a rational bracket for ln 2
    ln2_lo, ln2_hi = Fr(6931471805599453, 10 ** 16), Fr(6931471805599454, 10 ** 16)
    s = Fr('0.0294352505628868')
    check(ln2_lo - Fr(1, 10 ** 11) <= s * s * 800 <= ln2_hi + Fr(1, 10 ** 11),
          '[0] 800 s(400)^2 = ln2 to display precision')
    win_lo = Fr('0.0685823965707651')
    win_hi = Fr('0.0685823965707656')
    check(win_lo < win_hi and win_hi - win_lo < Fr(1, 10 ** 12),
          '[0] window-end bracket ordered and tight')
    mu_star = Fr(19, 20) ** 15 / 60
    check(mu_star == Fr(15181127029874798299, 1966080000000000000000),
          '[0] mu* exact fraction')
    check(dec_ok('0.007721520502', mu_star), '[0] mu* display')
    check(60 * mu_star == Fr(19, 20) ** 15, '[0] 60 mu* = (19/20)^15')
    check(dec_ok('0.463291230159', 60 * mu_star), '[0] 60 mu* display')
    check(60 * mu_star < 1, '[0] 60 mu* < 1')

    # ---------------------------------------------------------------- [V]
    # small word of the same shape, w = 2, exhaustive enumeration
    Zs = "CAATTTTA"
    ws, Ls = 2, len(Zs)
    bad_auto = 0
    for Y in itertools.product("ACGT", repeat=Ls):
        if origins_auto(Y, ws) != origins_def(Y, Zs, ws):
            bad_auto += 1
    check(bad_auto == 0, '[V] automaton = literal definition on all %d reads'
          % (4 ** Ls))
    bf = brute_f(Zs, ws)
    hf = [hit_prob_formula(Zs, c, ws) for c in range(Ls)]
    check(bf == hf, '[V] per-origin formula = enumeration, all c')
    bm = brute_moments(Zs, ws, 3)
    dm = moment_dp(Zs, ws, 3, warm=Ls + 3 * ws + 1)
    check(bm == dm, '[V] moment DP = enumeration, moments 0..3')
    check(any(hf[c] > Fr(19, 20) ** (ws - 1) / 60 for c in range(Ls)),
          '[V] the mu* pattern (max_j product) is already below some f(c) at w = 2')

    # --------------------------------------------------------------- [M1]
    # witness on 91 positions: C at 45, A-run a to the left, T-run t, A-run rho right
    D0 = 45

    def witness(a, t, rho):
        r = ['G'] * 91
        r[D0] = 'C'
        for i in range(a):
            r[D0 - 1 - i] = 'A'
        for i in range(t):
            r[D0 - 1 - a - i] = 'T'
        for i in range(rho):
            r[D0 + 1 + i] = 'A'
        return r

    def runs(r):
        a = 0
        while a < 40 and r[D0 - 1 - a] == 'A':
            a += 1
        t = 0
        while t < 40 and r[D0 - 2 - t] == 'T':
            t += 1
        rho = 0
        while rho < 40 and r[D0 + 1 + rho] == 'A':
            rho += 1
        return a, t, rho

    def literal(r):
        for j in range(16):
            pat = ("C" + "A" * 15) if j == 0 else ("T" * (j - 1) + "AC" + "A" * (15 - j))
            if all(r[D0 - j + i] == pat[i] for i in range(16)):
                return True
        return False

    def criterion(a, t, rho):
        return rho >= 15 or (a >= 1 and rho + min(15, t) >= 14)

    bad = 0
    for a in range(17):
        for t in range(17):
            for rho in range(17):
                r = witness(a, t, rho)
                ar, tr, rr = runs(r)
                if literal(r) != criterion(ar, tr, rr):
                    bad += 1
    check(bad == 0, '[M1] Lemma 2.1 holds on all 17^3 run triples')
    bad2 = sum(1 for a in range(17) for t in range(17) for rho in range(17)
               if literal(witness(a, t, rho))
               != (rho >= 15 or (a >= 1 and rho + min(15, t) >= 15)))
    check(bad2 > 0, '[M1] mutation 14 -> 15 caught')

    # --------------------------------------------------------------- [M2]
    c = 100
    f100 = hit_prob_formula(Z, c, W)
    check(Z[c] != 'C', '[M2] Z[c] != C at the counterexample')
    check(f100 == Fr(1526124681847463510519645953,
                     188073993830400000000000000000),
          '[M2] f(100) exact value')
    check(f100 > mu_star, '[M2] Lemma 2.2 fails: P[O_100] = %s > mu*'
          % float(f100))
    check(f100 / mu_star > 1 and dec_ok('1.050892857', f100 / mu_star),
          '[M2] ratio display 1.050892857')
    # the max_j product is attained by j = 0 and equals mu*
    maxj = Fr(0)
    for j in range(16):
        pr = Fr(1)
        for u in range(-j, 16 - j):
            if u == 0:
                continue
            pr *= kap(Z, c + u, Z[u])
        maxj = max(maxj, pr)
    check(maxj * kap(Z, c, 'C') == mu_star, '[M2] max_j product * kappa_C = mu*')

    # --------------------------------------------------------------- [M3]
    N = lambda x: {(x + d) % L for d in range(-30, 31)}
    u = N(100) | N(130)
    check(len(u) == 91, '[M3] |N(100) union N(130)| = 91 > 60')
    far_u = {x for x in u if cyc(x, 0, L) >= 31}
    check(len(far_u - {100, 130}) == 89,
          '[M3] far close origins for the pair (100,130) = 89')
    near = [d for d in range(1, 31)] + [d for d in range(L - 30, L)]
    FAR = {x for x in range(L) if cyc(x, 0, L) >= 31}
    mx2 = max(len((N(x) | N(y)) & FAR) for x in near for y in near if x != y)
    check(mx2 <= 60, '[M3] T2 close count <= 60 (max %d)' % mx2)
    mx3 = 0
    for a in near:
        for b in range(L):
            if b == a or cyc(b, 0, L) < 31 or cyc(b, a, L) > 30:
                continue
            cnt = len((N(a) | N(b)) & FAR - {a, b})
            mx3 = max(mx3, cnt)
    check(mx3 <= 60, '[M3] T3 close count <= 60 (max %d)' % mx3)
    mx4 = 0
    for b in range(L):
        if cyc(b, 0, L) < 31:
            continue
        for cc in range(b + 1, L):
            if cyc(cc, 0, L) < 31 or cyc(b, cc, L) > 30:
                continue
            cnt = len((N(b) | N(cc)) & FAR - {b, cc})
            mx4 = max(mx4, cnt)
    check(mx4 == 89, '[M3] T4 close count max = 89 (not 60), got %d' % mx4)

    # ---------------------------------------------------------------- [U]
    TRIPLE_FAR = Fr('0.006261562929628163581467861521')
    FFCLOSE = Fr('0.077316078224')
    FFFAR = Fr('0.163989460451')
    S_FAR = Fr('0.807772652171')
    NFCLOSE = Fr('0.017251918822')
    NNSUM = Fr('0.004772077715')
    T2D = Fr('0.002894131396569749')
    T1 = Fr('0.000011299202894421')
    SIG0N = Fr('0.168674284541')
    T2u = T2D + NNSUM * 60 * mu_star
    check(dec_ok('0.005104993151', T2u, 'down'), '[U] T2u display')
    T3prod = SIG0N * (FFFAR + FFCLOSE)
    T3u = T3prod + NFCLOSE * (S_FAR + 60 * mu_star)
    check(dec_ok('0.062630330007', T3u, 'down'), '[U] T3u display')
    check(dec_ok('0.040702039091', T3prod, 'down'), '[U] T3 product display')
    T4far = FFCLOSE * S_FAR
    T4u = FFCLOSE * (S_FAR + 60 * mu_star)
    check(dec_ok('0.098273674553', T4u, 'down'), '[U] T4u display')
    upper = TRIPLE_FAR + T1 + T2u + T3u + T4u
    check(dec_ok('0.172281859845', upper, 'down'), '[U] total upper display')
    check(upper > win_hi, '[U] upper above window end (no closure)')
    check(dec_ok('0.103699463274', upper - win_lo, 'down'), '[U] gap display')
    # the T3 text split omits NFCLOSE*S_far:
    split = T3prod + NFCLOSE * 60 * mu_star
    check(not dec_ok('0.062630330007', split, 'nearest'),
          '[U] the T3 split text (product + NFCLOSE 60 mu*) misses NFCLOSE S_far')
    # with the audited count 89 the upper bound is even larger
    T4u89 = FFCLOSE * (S_FAR + 89 * mu_star)
    check(T4u89 > win_hi, '[U] repaired T4 count alone already exceeds window end')

    # ---------------------------------------------------------------- [F]
    f = {d: hit_prob_formula(Z, d, W) for d in range(L)}
    check(f[0] == p_loc, '[F] f(0) = p_loc')
    S_sum = sum(f[d] for d in range(1, L))
    check(dec_ok('1.055170553', S_sum), '[F] S_sum display')
    S_far = sum(f[d] for d in range(L) if cyc(d, 0, L) >= 31)
    check(dec_ok('0.807772652171', S_far), '[F] S_far display')
    S_near = sum(f[d] for d in range(L) if 1 <= cyc(d, 0, L) <= 30)
    check(dec_ok('0.247397900', S_near), '[F] S_near display')
    far_arc = list(range(31, L - 30))
    FFFAR_sum = far_sum_linear([f[x] for x in far_arc], 2)
    check(dec_ok('0.163989460451', FFFAR_sum), '[F] FFFAR_sum display')
    far3 = far_sum_linear([f[x] for x in far_arc], 3)
    check(abs(p_loc * far3 - TRIPLE_FAR) < Fr(1, 10 ** 12),
          '[F] Triple_far agrees to 1e-12')
    check(p_loc * far3 != TRIPLE_FAR,
          '[F] Triple_far 27-digit display is not exact (diff %s)'
          % float(p_loc * far3 - TRIPLE_FAR))

    # ---------------------------------------------------------------- [Q]
    # exact atom models on {0,...,5}: check K = A_k + (-1)^{k+1} E'[C(N_A-1,k)]
    models = [
        [Fr(7, 100), Fr(3, 100), Fr(11, 100), Fr(19, 100), Fr(23, 100), Fr(37, 100)],
        [Fr(1, 100), Fr(2, 100), Fr(3, 100), Fr(9, 100), Fr(41, 100), Fr(44, 100)],
        [Fr(13, 100), Fr(17, 100), Fr(5, 100), Fr(29, 100), Fr(31, 100), Fr(5, 100)],
        [Fr(2, 100), Fr(5, 100), Fr(7, 100), Fr(11, 100), Fr(13, 100), Fr(17, 100)],
        [Fr(19, 100), Fr(23, 100), Fr(29, 100), Fr(31, 100), Fr(37, 100), Fr(41, 100)],
    ]
    for trial, masses in enumerate(models):
        for k in range(2, 6):
            K = sum(Fr(j - 1) * masses[j] for j in range(1, 6))
            A = Fr(0)
            for jn in range(2, k + 1):
                Sj = sum(Fr(_binom(j, jn)) * masses[j] for j in range(1, 6))
                A += (-1) ** jn * Sj
            Ek = sum(Fr(_binom(j - 1, k)) * masses[j] for j in range(1, 6))
            check(K == A + (-1) ** (k + 1) * Ek,
                  '[Q] alternating identity k=%d trial %d' % (k, trial))
    # B_k - Q_box = K_req - A_k, exact symbolic substitution
    Pq, Sig, s0, pl = Fr(3, 10), Fr(79, 100), Fr(1, 30), Fr(77, 100)
    A3 = Fr(26, 100)
    B3 = Pq - pl + Sig - A3
    Qbox = (Pq - Fr(1, 10) - s0) / 2
    Kreq = Sig + (Pq + Fr(1, 10) + s0 - 2 * pl) / 2
    check(B3 - Qbox == Kreq - A3, '[Q] B_k - Q_box = K_req - A_k')
    check(B3 < Qbox, '[Q] B_3 < Q_box in the model')

    # ---------------------------------------------------------------- [X]
    P_DISP = Fr('0.335228692430462')
    vals = moment_dp(Z, W, 3)
    check(vals[0] == p_loc, '[X] trace p_loc = p_loc exact')
    check(dec_ok('0.790838285790941', vals[1])
          and abs(vals[1] - Fr('0.790838285790941')) < Fr(1, 10 ** 15),
          '[X] trace Sigma0 = audited exact value')
    check(dec_ok('0.321530983717791', vals[2])
          and abs(vals[2] - Fr('0.321530983717791')) < Fr(1, 10 ** 15),
          '[X] trace S_2 = audited exact value')
    check(vals[3] >= TRIPLE_FAR and vals[3] <= vals[2], '[X] Triple_far <= S_3 <= S_2')
    check(vals[3] < win_lo, '[X] order-3 window holds at F1_140')
    check(dec_ok('0.066372967749', vals[3], 'down'), '[X] S_3 display')
    check(dec_ok('0.002209428821', win_lo - vals[3], 'down'),
          '[X] margin display')
    B3 = P_DISP - p_loc + vals[1] - vals[2] + vals[3]
    Qbox = (P_DISP - Fr(1, 10) - s) / 2
    check(B3 < Qbox, '[X] order-3 certificate Q <= B_3 < Q_box at F1_140')

    # ---------------------------------------------------------------- [P]
    note = os.path.join(HERE, 'x10-o5-massbound-506.md')
    if os.path.exists(note):
        text = open(note).read()
        for s in ['0.007721520502', '0.463291230159', '0.005104993151',
                  '0.062630330007', '0.098273674553', '0.172281859845',
                  '0.103699463274', '0.066372967749', '0.002209428821',
                  '0.042819713547', '0.016458704943', '0.009898243675',
                  '0.010201201999']:
            check(s in text, '[P] note contains %s' % s)
        check('O5 stays **OPEN**' in text, '[P] note keeps O5 OPEN')
        check('no milestone is completed' in text, '[P] no milestone claimed')
        check('eps = 1/20' in text, '[P] exactly eps = 1/20')
        # semantic mutations against the [X] values
        check(not dec_ok('0.066372967750', vals[3], 'down'), '[P] S_3 mutation caught')
        check(not dec_ok('0.007721520513', mu_star), '[P] mu* mutation caught')
        check(not dec_ok('0.172281859846', upper, 'down'), '[P] upper mutation caught')

    print('%d checks, %d failed' % (CHECKS, len(FAILS)))
    if FAILS:
        print('FAILED')
        return 1
    print('OK: x10-o5-massbound audit passed')
    return 0


if __name__ == '__main__':
    sys.exit(main())
