#!/usr/bin/env python3
"""Verifier for bl-balanced-spread-nearconstant-audit-506.md (#506, epsilon = 1/20).

Standard library only.  Run with  python3 -I verify_506_bl_balanced_spread_nearconstant_audit.py
Prints "OK: ..." and exits 0 on success; prints "FAIL: ..." and exits 1 otherwise.
--mutate changes two load-bearing choices (a batch constant and the anchor rule);
the run must then fail.

Sections (labels as in the note, section 10):
 [A] exact moments, ranges and linear identities of the feature estimators
 [B] unbiasedness, for every rotation separately (exact enumeration, small L)
 [C] Lemma VB (variance bound) against exact conditional variances
 [D] batch constants, Bernstein sufficiency, read and call totals, read constants
 [E] Lemma RC type N: reconstruction from exact statistics, brute force
 [F] Lemma RC type T: reconstruction from exact statistics, brute force
 [G] UD implies primitive; half-circle sets have UD; examples without UD
 [H] 3-decks: prime L complete, composite L counterexamples; Lemma NZ; colored lemma
 [I] Lemma MULT (exact read laws) and Proposition COP-RUNS
 [J] explicit members (SPREAD2, SPREAD-type sets, a 4-run word, an odd near square)
 [K] Proposition QS (quadratic statistics) identity
 [L] simulation of SNC-N at L = 401 with the theorem's batch sizes
"""

import sys, math, random
from fractions import Fraction as Fr
from itertools import product, combinations

MUTATE = '--mutate' in sys.argv
SIG = 'ACGT'
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


# ---------------------------------------------------------------- channel
def K(y, x):
    return Fr(19, 20) if y == x else Fr(1, 60)


def M(w, y):
    return Fr(59, 56) if y == w else Fr(-1, 56)


def chiN(a, y):
    return sum(M(b, y) for b in SIG if b != a)


def chiT(y, y2):
    return 1 - sum(M(b, y) * M(b, y2) for b in SIG)


def agr(y, y2):
    return sum(M(b, y) * M(b, y2) for b in SIG)


def tau3(y0, y1, y2):
    return sum(M(b, y0) * M(c, y1) * M(e, y2)
               for b in SIG for c in SIG for e in SIG if b != c and c != e)


def lab4(b0, b1, b2, b3):
    return lambda y0, y1, y2, y3: M(b0, y0) * M(b1, y1) * M(b2, y2) * M(b3, y3)


def mom(fn, truth):
    m1 = Fr(0); m2 = Fr(0)
    for ys in product(SIG, repeat=len(truth)):
        p = Fr(1)
        for y, x in zip(ys, truth):
            p *= K(y, x)
        v = fn(*ys)
        m1 += p * v; m2 += p * v * v
    return m1, m2


RHO = Fr(3307, 3136)
QOFF = Fr(59, 3136)


# ---------------------------------------------------------------- batch_K
def batch_K(e_bg, e_max, UU, touch_per_L, Rng, mu_per_L):
    """K with 2v + (2/3) M eps <= K L at eps = 1/2:  v <= UU (e_bg + touch e_max) L,
    M <= (Rng + mu) L."""
    v = UU * (e_bg + touch_per_L * e_max)
    Mr = Rng + mu_per_L
    return 2 * v + Mr / 3


# ---------------------------------------------------------------- [A]
def sec_A():
    s0 = mom(lambda y: chiN('A', y), 'A')
    s1 = mom(lambda y: chiN('A', y), 'C')
    check(s0 == (0, Fr(171, 3136)), '[A] chiN background moments')
    check(s1 == (1, Fr(3195, 3136)), '[A] chiN defect moments')
    check(mom(lambda y: M('C', y), 'C') == (1, RHO), '[A] M match')
    check(mom(lambda y: M('C', y), 'A') == (0, QOFF), '[A] M mismatch')
    t0 = mom(chiT, 'AA'); t1 = mom(chiT, 'AC')
    check(t0 == (0, Fr(70731, 614656)), '[A] chiT no-transition moments')
    check(t1 == (1, Fr(639915, 614656)), '[A] chiT transition moments')
    for x in product(SIG, repeat=2):
        m = mom(chiT, ''.join(x))
        check(m[0] == (1 if x[0] != x[1] else 0), '[A] chiT mean')
        check(m[1] <= Fr(639915, 614656), '[A] chiT second moment max')
        g = mom(agr, ''.join(x))
        check(g[0] == (1 if x[0] == x[1] else 0), '[A] agreement mean')
        check(g[1] <= Fr(685387, 614656), '[A] agreement second moment max')
    t3max = Fr(0); t3bg = None
    for x in product(SIG, repeat=3):
        m = mom(tau3, ''.join(x))
        check(m[0] == (1 if (x[0] != x[1] and x[1] != x[2]) else 0), '[A] tau3 mean')
        t3max = max(t3max, m[1])
        if x[0] == x[1] == x[2]:
            t3bg = m[1]
    check(t3max == Fr(1042053561, 963780608), '[A] tau3 max second moment')
    check(t3bg == Fr(57607497, 963780608), '[A] tau3 background second moment')
    # linear identities
    for y in SIG:
        check(chiN('A', y) == Fr(60 * (y != 'A') - 3, 56), '[A] chiN = (60 z - 3)/56')
        check(M('C', y) == Fr(60 * (y == 'C') - 1, 56), '[A] M = (60 y_b - 1)/56')
        for z in SIG:
            check(chiT(y, z) == Fr(3600 * (y != z) - 348, 3136), '[A] chiT = (3600 t - 348)/3136')
            check(agr(y, z) == Fr(3600 * (y == z) - 116, 3136), '[A] agr = (3600 eq - 116)/3136')
    # tau3 depends only on the equality pattern of its window
    pat = {}
    for x in product(SIG, repeat=3):
        key = (x[0] == x[1], x[1] == x[2], x[0] == x[2])
        v = tau3(*x)
        if key in pat:
            check(pat[key] == v, '[A] tau3 pattern-symmetric')
        pat[key] = v
    check(len(pat) == 5, '[A] tau3 takes 5 pattern values')
    rng = dict(chiN=max(abs(chiN('A', y)) for y in SIG),
               chiT=max(abs(chiT(y, z)) for y in SIG for z in SIG),
               agr=max(abs(agr(y, z)) for y in SIG for z in SIG),
               tau3=max(abs(tau3(*x)) for x in product(SIG, repeat=3)))
    check(rng == dict(chiN=Fr(57, 56), chiT=Fr(813, 784), agr=Fr(871, 784), tau3=Fr(11799, 10976)),
          '[A] ranges')
    return dict(s0=Fr(171, 3136), s1=Fr(3195, 3136), t0=t0[1], t1=t1[1],
                t3bg=t3bg, t3max=t3max, agrmax=Fr(685387, 614656), rng=rng)


# ---------------------------------------------------------------- statistics as functions of a read
def stat_sum(read, L, offs, fns):
    """X(Y) = sum_j prod_i fns[i](Y[j+offs[i]...]) where fns[i] = (width, f)."""
    tot = Fr(0)
    for j in range(L):
        p = Fr(1)
        for o, (w, f) in zip(offs, fns):
            p *= f(*[read[(j + o + t) % L] for t in range(w)])
        tot += p
    return tot


def exact_cond_moments(S, R, statfn):
    """Exact E[X | R] and Var[X | R] by enumerating all noise patterns."""
    L = len(S)
    truth = [S[(R + j) % L] for j in range(L)]
    m1 = Fr(0); m2 = Fr(0)
    for ys in product(SIG, repeat=L):
        p = Fr(1)
        for y, x in zip(ys, truth):
            p *= K(y, x)
            if p == 0:
                break
        v = statfn(ys)
        m1 += p * v; m2 += p * v * v
    return m1, m2 - m1 * m1


def defects(S, a):
    return [x for x in range(len(S)) if S[x] != a]


def cN(S, a, d):
    L = len(S); P = set(defects(S, a))
    return sum(1 for x in P if (x + d) % L in P)


def trans(S):
    L = len(S)
    return [x for x in range(L) if S[x] != S[(x + 1) % L]]


def cT(S, d):
    L = len(S); T = set(trans(S))
    return sum(1 for x in T if (x + d) % L in T)


# ---------------------------------------------------------------- [B] + [C] + [D]
# Integer-scaled estimators: Mi = 56 M, cNi = 56 chiN, cTi = 3136 chiT, t3i = 56^3 tau3.
def Mi(w, y):
    return 59 if y == w else -1


def cNi(y, a='A'):
    return 60 * (y != a) - 3


def cTi(y, y2):
    return 3600 * (y != y2) - 348


def t3i(y0, y1, y2):
    return sum(Mi(b, y0) * Mi(c, y1) * Mi(e, y2)
               for b in SIG for c in SIG for e in SIG if b != c and c != e)


T3TAB = {x: t3i(*x) for x in product(SIG, repeat=3)}


def VB_bound(L, Uset, e_bg, e_max, touch):
    UU = {(u - v) % L for u in Uset for v in Uset}
    return len(UU) * (L * e_bg + touch * e_max)


def run_stats(S, R, stats):
    """stats: list of (fn(ys) -> int, scale, want_mean, var_bound).  One exact enumeration of the
    4^L noise patterns of the read with rotation R; checks E[X|R] = want and Var[X|R] <= bound."""
    L = len(S)
    truth = [S[(R + j) % L] for j in range(L)]
    acc1 = [0] * len(stats); acc2 = [0] * len(stats)
    for ys in product(SIG, repeat=L):
        w = 1
        for y, x in zip(ys, truth):
            if y == x:
                w *= 57
        for i, st in enumerate(stats):
            v = st[0](ys)
            acc1[i] += w * v; acc2[i] += w * v * v
    tot = 60 ** L
    bad = 0
    for i, (fn, scale, want, bound) in enumerate(stats):
        mu = Fr(acc1[i], tot * scale)
        var = Fr(acc2[i], tot * scale * scale) - mu * mu
        if mu != want:
            bad += 1
        if var > bound:
            bad += 1
    return bad


LN2_LO = Fr(6931471805, 10 ** 10)
LN2_HI = Fr(6931471806, 10 ** 10)


def sec_BCD(cst):
    """Sections [B], [C], [D]: exact unbiasedness/variance, batch constants,
    Bernstein sufficiency, read and call totals, read constants.

    Returns (cases_count, dict_Ks_gam_rN_rT_readsN_readsT_cN_cT)."""
    bad = 0
    s0, s1 = cst['s0'], cst['s1']
    t0, t1, t3bg, t3max = cst['t0'], cst['t1'], cst['t3bg'], cst['t3max']
    rg = cst['rng']
    eighth = Fr(1, 8)
    cases = 0

    # ---- type N at L = 6
    for S in ('AACAAG', 'ACAAAC'):
        L = len(S); P = set(defects(S, 'A')); f = len(P); Ps = set(P)
        st = []
        for d in range(1, L):
            st.append((lambda ys, d=d: sum(cNi(ys[j]) * cNi(ys[(j + d) % L]) for j in range(L)), 56 ** 2,
                       cN(S, 'A', d), VB_bound(L, {0, d}, s0 * s0, s1 * s1, 2 * f)))
        st.append((lambda ys: sum(cNi(y) for y in ys), 56, f, VB_bound(L, {0}, s0, s1, f)))
        for d0 in range(1, L):
            for b in 'CGT':
                for d in range(L):
                    if d in (0, d0):
                        continue
                    want = sum(1 for x in P if (x + d0) % L in Ps and S[(x + d) % L] == b)
                    st.append((lambda ys, d0=d0, d=d, b=b: sum(cNi(ys[j]) * cNi(ys[(j + d0) % L]) *
                               Mi(b, ys[(j + d) % L]) for j in range(L)), 56 ** 3, want,
                               VB_bound(L, {0, d0, d}, s0 * s0 * QOFF, s1 * s1 * RHO, 3 * f)))
                for b2 in 'CGT':
                    want = sum(1 for x in range(L) if S[x] == b and S[(x + d0) % L] == b2)
                    st.append((lambda ys, d0=d0, b=b, b2=b2: sum(Mi(b, ys[j]) * Mi(b2, ys[(j + d0) % L])
                               for j in range(L)), 56 ** 2, want,
                               VB_bound(L, {0, d0}, QOFF * QOFF, RHO * RHO, 2 * f)))
        for R in (0, 1, 4):
            bad += run_stats(S, R, st); cases += len(st)
    # ---- type T at L = 6
    for S in ('AACCCA', 'ACAAGG', 'ACCAAG'):
        L = len(S); T = trans(S); r = len(T); Ts = set(T)
        st = []
        for d in range(2, L - 1):
            st.append((lambda ys, d=d: sum(cTi(ys[j], ys[(j + 1) % L]) * cTi(ys[(j + d) % L], ys[(j + d + 1) % L])
                       for j in range(L)), 3136 ** 2, cT(S, d),
                       VB_bound(L, {0, 1, d, d + 1}, t0 * t0, t1 * t1, 2 * r)))
        st.append((lambda ys: sum(T3TAB[(ys[j], ys[(j + 1) % L], ys[(j + 2) % L])] for j in range(L)),
                   56 ** 3, cT(S, 1), VB_bound(L, {0, 1, 2}, t3bg, t3max, 2 * r)))
        st.append((lambda ys: sum(cTi(ys[j], ys[(j + 1) % L]) for j in range(L)), 3136, r,
                   VB_bound(L, {0, 1}, t0, t1, r)))
        for d0 in range(1, L - 1):
            busy = {0, 1, 2} if d0 == 1 else {0, 1, d0 % L, (d0 + 1) % L}
            for d in range(L):
                if d in busy:
                    continue
                for b in SIG:
                    want = sum(1 for x in T if (x + d0) % L in Ts and S[(x + d) % L] == b)
                    if d0 == 1:
                        fn = (lambda ys, d=d, b=b: sum(T3TAB[(ys[j], ys[(j + 1) % L], ys[(j + 2) % L])] *
                              Mi(b, ys[(j + d) % L]) for j in range(L)))
                        sc = 56 ** 4; eb = t3bg * RHO; em = t3max * RHO
                    else:
                        fn = (lambda ys, d0=d0, d=d, b=b: sum(cTi(ys[j], ys[(j + 1) % L]) *
                              cTi(ys[(j + d0) % L], ys[(j + d0 + 1) % L]) * Mi(b, ys[(j + d) % L])
                              for j in range(L)))
                        sc = 3136 ** 2 * 56; eb = t0 * t0 * RHO; em = t1 * t1 * RHO
                    st.append((fn, sc, want, VB_bound(L, busy | {d}, eb, em, 2 * r)))
            if d0 == 1:
                for b0, b1, b2 in product(SIG, repeat=3):
                    if b0 == b1 or b1 == b2:
                        continue
                    want = sum(1 for x in range(L) if S[x] == b0 and S[(x + 1) % L] == b1 and S[(x + 2) % L] == b2)
                    fn = (lambda ys, b0=b0, b1=b1, b2=b2: sum(Mi(b0, ys[j]) * Mi(b1, ys[(j + 1) % L]) *
                          Mi(b2, ys[(j + 2) % L]) for j in range(L)))
                    st.append((fn, 56 ** 3, want, VB_bound(L, {0, 1, 2}, RHO ** 3, RHO ** 3, 0)))
            else:
                for b0, b1, b2, b3 in product(SIG, repeat=4):
                    if b0 == b1 or b2 == b3:
                        continue
                    want = sum(1 for x in range(L) if S[x] == b0 and S[(x + 1) % L] == b1 and
                                S[(x + d0) % L] == b2 and S[(x + d0 + 1) % L] == b3)
                    fn = (lambda ys, d0=d0, b0=b0, b1=b1, b2=b2, b3=b3: sum(
                        Mi(b0, ys[j]) * Mi(b1, ys[(j + 1) % L]) * Mi(b2, ys[(j + d0) % L]) *
                        Mi(b3, ys[(j + d0 + 1) % L]) for j in range(L)))
                    st.append((fn, 56 ** 4, want, VB_bound(L, {0, 1, d0 % L, (d0 + 1) % L}, RHO ** 4, RHO ** 4, 0)))
        for R in (0, 3):
            bad += run_stats(S, R, st); cases += len(st)
    # ---- stage 0 agreement (dense)
    for S in ('ACGAAC', 'AACCAG'):
        L = len(S); st = []
        for d in range(1, L):
            D = sum(1 for x in range(L) if S[x] != S[(x + d) % L])
            st.append((lambda ys, d=d: sum(3600 * (ys[j] == ys[(j + d) % L]) - 116 for j in range(L)), 3136,
                       L - D, VB_bound(L, {0, d}, cst['agrmax'], 0, 0)))
        bad += run_stats(S, 2, st); cases += len(st)
    check(bad == 0, '[B]/[C] %d exact mean/variance mismatches' % bad)

    # batch constants K
    K1N = max(batch_K(s0 * s0, s1 * s1, 3, 2 * eighth, rg['chiN'] ** 2, eighth),
              batch_K(s0, s1, 1, eighth, rg['chiN'], eighth))
    K2N = max(batch_K(s0 * s0 * QOFF, s1 * s1 * RHO, 7, 3 * eighth, rg['chiN'] ** 2 * Fr(59, 56), 0),
              batch_K(QOFF * QOFF, RHO * RHO, 3, 2 * eighth, Fr(59, 56) ** 2, 0))
    K1T = max(batch_K(t0 * t0, t1 * t1, 13, 2 * eighth, rg['chiT'] ** 2, eighth),
              batch_K(t3bg, t3max, 5, 2 * eighth, rg['tau3'], eighth),
              batch_K(t0, t1, 3, eighth, rg['chiT'], eighth))
    K2T = max(batch_K(t0 * t0 * RHO, t1 * t1 * RHO, 21, 2 * eighth, rg['chiT'] ** 2 * Fr(59, 56), 0),
              batch_K(t3bg * RHO, t3max * RHO, 13, 2 * eighth, rg['tau3'] * Fr(59, 56), 0),
              batch_K(RHO ** 4, RHO ** 4, 13, 0, Fr(59, 56) ** 4, 0))
    # stage 0 (agreement), dense: v <= 3 agrmax L, M <= (871/784 + 1) L
    K0 = batch_K(cst['agrmax'], 0, 3, 0, rg['agr'], 1)
    Ks = dict(K1N=K1N, K2N=K2N, K1T=K1T, K2T=K2T, K0=K0)
    # gamma = smallest integer >= 4 ln2 K  (Bernstein sufficiency, see note Lemma B)
    gam = {k: math.ceil(4 * LN2_HI * v) for k, v in Ks.items()}
    for k, v in Ks.items():
        check(gam[k] >= 4 * LN2_HI * v, '[D] gamma >= 4 ln2 K for ' + k)
    if MUTATE:
        gam['K1N'] = 1
        check(gam['K1N'] >= 4 * LN2_HI * Ks['K1N'], '[D] (mutated) gamma >= 4 ln2 K for K1N')
    # Q <= 2^(b+s): s per batch
    sv = dict(K1N=1, K2N=2, K1T=1, K2T=3, K0=0)
    for L in list(range(400, 5000)) + [10 ** 5, 262147, 10 ** 6, 10 ** 9, 2 ** 40]:
        b = (L - 1).bit_length()  # ceil(log2 L)
        check(L + 1 <= 2 ** (b + 1) and 3 * L + 9 <= 2 ** (b + 2) and 4 * L + 144 <= 2 ** (b + 3)
              and L - 1 <= 2 ** b, '[D] quantity counts Q <= 2^(b+s)')
    # call counts per read: N: B1 1 AC, B2 6 AC ; T: B1 1 AC, B2 20 AC ; stage 0: 4 AC
    callsN = (gam['K1N'], 1, sv['K1N']), (gam['K2N'], 6, sv['K2N'])
    callsT = (gam['K1T'], 1, sv['K1T']), (gam['K2T'], 20, sv['K2T'])
    calls0 = (gam['K0'], 4, sv['K0'])

    def ratio_sup(terms):
        # sup over u >= 3, L >= 400 of sum_i g_i c_i (u + b + s_i + 3) / (u + ln L)
        # Exhaustive for L=400..65536 (covers all b-breakpoints, including 2^{b-1}+1)
        # plus 2^k+1 for larger k and an analytic tail. (R-SNC-3: the old step-7 grid
        # missed the true maximum at small 2^{b-1}+1.)
        best = 0.0
        for L in range(400, 65537):
            b = (L - 1).bit_length()
            for u in (3, 4, 6, 10, 30, 100):
                val = sum(g * c * (u + b + s + 3) for g, c, s in terms) / (u + math.log(L))
                if val > best:
                    best = val
        for k in range(17, 64):
            L = 2 ** k + 1
            b = (L - 1).bit_length()
            for u in (3, 4, 6, 10, 30, 100):
                val = sum(g * c * (u + b + s + 3) for g, c, s in terms) / (u + math.log(L))
                if val > best:
                    best = val
        # analytic tail: b <= log2 L + 1 <= (100/69) ln L + 1, so the ratio is at most
        # sum g c * max(1, (u + (100/69) lnL + s + 4)/(u + lnL)) <= sum g c (100/69 + (s+4)/(3+ln 2^63))
        tail = sum(g * c * (100 / 69 + (s + 4) / (3 + 63 * math.log(2))) for g, c, s in terms)
        return max(best, tail)

    rN = ratio_sup(callsN); rT = ratio_sup(callsT + (calls0,))
    # subsampling ratio of note section 6: (u + b + 4)/(u + ln L) <= 2.1
    check(ratio_sup(((1, 1, 1),)) <= 2.1, '[D] (u + b + 4)/(u + ln L) <= 2.1')
    readsN = ratio_sup(((gam['K1N'], 1, 1), (gam['K2N'], 1, 2)))
    readsT = ratio_sup(((gam['K1T'], 1, 1), (gam['K2T'], 1, 3), (gam['K0'], 1, 0)))
    # read constants: c = 10^8 * ratio * Lambda (X5(3): N* >= 1e-8 L (u + ln L))
    cN_ = math.ceil(1e8 * rN / 1e9) * 1e9
    cT_ = math.ceil(1e8 * rT / 1e9) * 1e9
    check(1e8 * rN <= cN_ and 1e8 * rT <= cT_, '[D] read constants')
    return cases, dict(Ks={k: float(v) for k, v in Ks.items()}, gam=gam, rN=rN, rT=rT, readsN=readsN,
                    readsT=readsT, cN=cN_, cT=cT_)


# ---------------------------------------------------------------- [E] Lemma RC type N
def exact_stats_N(S, a):
    """The exact rotation-invariant statistics that SNC-N estimates (as integers)."""
    L = len(S)
    c = [cN(S, a, d) if d else None for d in range(L)]
    f = len(defects(S, a))
    return f, c


def recon_N(S, a, mutate=False):
    L = len(S)
    f, c = exact_stats_N(S, a)
    D = [d for d in range(1, L) if c[d] >= 1]
    ones = [d for d in D if c[d] == 1]
    if not ones:
        return None
    d0 = ones[0]
    if mutate:
        big = [d for d in D if c[d] >= 2]
        if big:
            d0 = big[0]
    P = set(defects(S, a))
    # anchored triple values g_b(d) and labeled pair h_bb'(d0), computed exactly from S
    W = [a] * L
    for b in SIG:
        if b == a:
            continue
        for b2 in SIG:
            if b2 == a:
                continue
            h = sum(1 for x in range(L) if S[x] == b and S[(x + d0) % L] == b2)
            if h == 1:
                W[0] = b; W[d0] = b2
    for d in D:
        if d == d0:
            continue
        for b in SIG:
            if b == a:
                continue
            g = sum(1 for x in P if (x + d0) % L in P and S[(x + d) % L] == b)
            if g == 1:
                W[d] = b
    return ''.join(W)


def is_rot(U, V):
    return len(U) == len(V) and U in V + V


def sec_E(alph_lens):
    n_in = 0
    for alph, Lmax in alph_lens:
        for L in range(2, Lmax + 1):
            for S in product(alph, repeat=L):
                S = ''.join(S)
                for a in alph:
                    P = defects(S, a)
                    if len(P) < 2 or len(P) >= L:
                        continue
                    if not any(cN(S, a, d) == 1 for d in range(1, L)):
                        continue
                    W = recon_N(S, a, mutate=MUTATE)
                    n_in += 1
                    if not check(W is not None and is_rot(W, S), '[E] RC-N fails on %s (a=%s)' % (S, a)):
                        return n_in
    return n_in


# ---------------------------------------------------------------- [F] Lemma RC type T
def recon_T(S):
    L = len(S)
    T = trans(S)
    c = [cT(S, d) if d else None for d in range(L)]
    ones = [d for d in range(1, L) if c[d] == 1]
    if not ones:
        return None
    d0 = ones[0]
    Ts = set(T)
    busy = {0, 1, 2} if d0 == 1 else {0, 1, d0 % L, (d0 + 1) % L}
    W = [None] * L
    # labeled letters at the busy offsets
    AL = sorted(set(S))
    if d0 == 1:
        for b0, b1, b2 in product(AL, repeat=3):
            if b0 != b1 and b1 != b2:
                cnt = sum(1 for x in range(L) if (S[x], S[(x + 1) % L], S[(x + 2) % L]) == (b0, b1, b2))
                if cnt == 1:
                    W[0], W[1], W[2] = b0, b1, b2
    else:
        for b0, b1, b2, b3 in product(AL, repeat=4):
            if b0 != b1 and b2 != b3:
                cnt = sum(1 for x in range(L) if (S[x], S[(x + 1) % L], S[(x + d0) % L],
                                                  S[(x + d0 + 1) % L]) == (b0, b1, b2, b3))
                if cnt == 1:
                    W[0], W[1], W[d0 % L], W[(d0 + 1) % L] = b0, b1, b2, b3
    for d in range(L):
        if d in busy:
            continue
        for b in AL:
            g = sum(1 for x in T if (x + d0) % L in Ts and S[(x + d) % L] == b)
            if g == 1:
                W[d] = b
    if any(w is None for w in W):
        return None
    return ''.join(W)


def sec_F(alph_lens):
    n_in = 0
    for alph, Lmax in alph_lens:
        for L in range(4, Lmax + 1):
            for S in product(alph, repeat=L):
                S = ''.join(S)
                if not any(cT(S, d) == 1 for d in range(1, L)):
                    continue
                W = recon_T(S)
                n_in += 1
                if not check(W is not None and is_rot(W, S), '[F] RC-T fails on %s' % S):
                    return n_in
    return n_in


# ---------------------------------------------------------------- [G]
def primitive(S):
    L = len(S)
    return all(S != S[p:] + S[:p] for p in range(1, L) if L % p == 0)


def has_UD(Pset, L):
    return any(sum(1 for x in Pset if (x + d) % L in Pset) == 1 for d in range(1, L))


def sec_G():
    # UD (of any letter's complement set) implies primitive: all binary/ternary words
    cnt = 0
    for alph, Lmax in (('AC', 14), ('ACG', 9)):
        for L in range(2, Lmax + 1):
            for S in product(alph, repeat=L):
                S = ''.join(S)
                for a in alph:
                    P = set(defects(S, a))
                    if has_UD(P, L):
                        cnt += 1
                        check(primitive(S), '[G] UD => primitive fails on ' + S)
                if any(cT(S, d) == 1 for d in range(1, L)):
                    check(primitive(S), '[G] UD(T) => primitive fails on ' + S)
    # sets inside an open half circle (max cyclic gap > L/2) with >= 2 points have UD
    hc = 0
    for L in range(3, 15):
        for k in range(2, L):
            for P in combinations(range(L), k):
                gaps = [(P[(i + 1) % k] - P[i]) % L for i in range(k)]
                if 2 * max(gaps) > L:
                    hc += 1
                    check(has_UD(set(P), L), '[G] half-circle => UD fails')
    # primitive (aperiodic) sets without UD exist; record the smallest example and the count at L=11
    noUD = None
    for L in range(3, 14):
        for k in range(2, L - 1):
            for P in combinations(range(L), k):
                Ps = set(P)
                if all({(x + p) % L for x in Ps} != Ps for p in range(1, L)) and not has_UD(Ps, L):
                    noUD = (L, P)
                    break
            if noUD:
                break
        if noUD:
            break
    check(noUD is not None, '[G] an aperiodic set without UD exists')
    # at prime L = 11 the quadratic residues form a (11, 5, 2) difference set: no UD, every
    # nonzero difference occurs exactly twice
    QR = {(x * x) % 11 for x in range(1, 11)}
    dc = diffcounts(sorted(QR), 11)
    check(len(QR) == 5 and set(dc.values()) == {2} and len(dc) == 10, '[G] QR(11) has no UD')
    return cnt, hc, noUD


# ---------------------------------------------------------------- [H] 3-decks
def deck3(Ps, L):
    return tuple(sum(1 for x in Ps if (x + d1) % L in Ps and (x + d2) % L in Ps)
                 for d1 in range(L) for d2 in range(L))


def canon(Ps, L):
    return min(tuple(sorted((x + t) % L for x in Ps)) for t in range(L))


def sec_H():
    res = {}
    for L in (5, 7, 11, 13):
        groups = {}
        for k in range(0, L + 1):
            for P in combinations(range(L), k):
                groups.setdefault(deck3(set(P), L), set()).add(canon(set(P), L))
        bad = sum(1 for v in groups.values() if len(v) > 1)
        check(bad == 0, '[H] prime L=%d: 3-deck not complete' % L)
        res[L] = bad
    comp = {}
    for L in (8, 9, 10, 12, 14):
        groups = {}
        for k in range(0, L + 1):
            for P in combinations(range(L), k):
                groups.setdefault(deck3(set(P), L), set()).add(canon(set(P), L))
        comp[L] = sum(1 for v in groups.values() if len(v) > 1)
    check(any(v > 0 for v in comp.values()), '[H] a composite-L 3-deck collision exists')
    # Lemma NZ: exact vanishing of sum_{x in P} zeta^{omega x} via divisibility by Phi_{L'}
    CY = {}

    def cyclo(n):
        # integer coefficients of Phi_n by division of x^n - 1
        if n in CY:
            return CY[n]
        poly = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                q = cyclo(d)
                poly = polydiv(poly, q)
        CY[n] = poly
        return poly

    def polydiv(a, b):
        a = a[:]; out = [0] * (len(a) - len(b) + 1)
        for i in range(len(a) - len(b), -1, -1):
            coef = a[i + len(b) - 1] // b[-1]
            out[i] = coef
            for j, bj in enumerate(b):
                a[i + j] -= coef * bj
        check(all(v == 0 for v in a[:len(b) - 1]), '[H] cyclotomic division exact')
        return out

    def polymod(a, b):
        a = a[:]
        while len(a) >= len(b):
            coef = a[-1] // b[-1]
            if a[-1] % b[-1]:
                raise ValueError
            sh = len(a) - len(b)
            for j, bj in enumerate(b):
                a[sh + j] -= coef * bj
            while a and a[-1] == 0:
                a.pop()
        return a

    def vanishes(P, L, w):
        g = math.gcd(w, L); Lp = L // g
        if Lp == 1:
            return False
        poly = [0] * Lp
        for x in P:
            poly[(w * x) % Lp] += 1
        while poly and poly[-1] == 0:
            poly.pop()
        return len(polymod(poly, cyclo(Lp))) == 0

    nzchk = 0
    for L in range(2, 31):
        spf = min(p for p in range(2, L + 1) if L % p == 0)
        if spf == L:
            continue  # primes are checked below
        for k in range(1, min(spf, 5)):
            for P in combinations(range(L), k):
                nzchk += 1
                check(not any(vanishes(P, L, w) for w in range(1, L)), '[H] Lemma NZ small sets')
        if L in (9, 15, 21, 25):
            P = list(range(0, L, L // spf))  # a coset of the order-spf subgroup: vanishes
            check(any(vanishes(P, L, w) for w in range(1, L)), '[H] NZ tight at |P| = spf')
    for L in (5, 7, 11, 13):
        for k in range(1, L):
            for P in combinations(range(L), k):
                if k <= 4 or L <= 7:
                    check(not any(vanishes(P, L, w) for w in range(1, L)), '[H] prime L: NZ')
    # colored lemma (anchor color with nowhere-vanishing transform): all ternary words at L = 7,
    # background A, colors C, G: colored 3-deck of the defect colors determines the rotation class
    L = 7; groups = {}
    for S in product('ACG', repeat=L):
        S = ''.join(S)
        if S.count('A') == L:
            continue
        key = []
        for c0 in 'CG':
            for c1 in 'CG':
                for c2 in 'CG':
                    key.append(tuple(sum(1 for x in range(L) if S[x] == c0 and S[(x + d1) % L] == c1
                                         and S[(x + d2) % L] == c2) for d1 in range(L) for d2 in range(L)))
        key = tuple(key)
        groups.setdefault(key, set()).add(min(S[i:] + S[:i] for i in range(L)))
    check(all(len(v) == 1 for v in groups.values()), '[H] colored 3-deck complete at L=7')
    # mirror: pair correlations never separate P from -P; count non-translate mirror pairs at L=11
    L = 11; mir = 0
    for k in range(3, 6):
        for P in combinations(range(L), k):
            Ps = set(P); Q = {(-x) % L for x in Ps}
            if canon(Ps, L) != canon(Q, L):
                mir += 1
                check(all(sum(1 for x in Ps if (x + d) % L in Ps) == sum(1 for x in Q if (x + d) % L in Q)
                      for d in range(L)), '[H] mirror homometric')
    return res, comp, nzchk, mir


# ---------------------------------------------------------------- [I]
def read_law(S):
    L = len(S); law = {}
    for R in range(L):
        truth = [S[(R + j) % L] for j in range(L)]
        for ys in product(SIG, repeat=L):
            p = Fr(1, L)
            for y, x in zip(ys, truth):
                p *= K(y, x)
            law[ys] = law.get(ys, 0) + p
    return law


def sec_I():
    for S in ('AACGA', 'ACCGT'):
        L = len(S)
        lawS = read_law(S)
        for g in range(1, L):
            if math.gcd(g, L) != 1:
                continue
            W = ''.join(S[(g * y) % L] for y in range(L))
            lawW = read_law(W)
            perm = {}
            for ys, p in lawS.items():
                yp = tuple(ys[(g * j) % L] for j in range(L))
                perm[yp] = perm.get(yp, 0) + p
            check(perm == lawW, '[I] Lemma MULT read laws')
    cnt = 0
    for L in range(2, 9):
        for S in product('ACG', repeat=L):
            S = ''.join(S)
            for g in range(1, L):
                e = math.gcd(g, L)
                D = sum(1 for x in range(L) if S[x] != S[(x + g) % L])
                # coset words W_i(y) = S(i + g y), y in Z_{L/e}; their breaks add up to D
                tot = 0
                for i in range(e):
                    Wi = [S[(i + g * y) % L] for y in range(L // e)]
                    tot += sum(1 for y in range(L // e) if Wi[y] != Wi[(y + 1) % (L // e)])
                check(tot == D, '[I] COP-RUNS / coset identity')
                cnt += 1
    return cnt


# ---------------------------------------------------------------- [J]
def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def klog(x):
    j = 0
    while 5 ** (j + 1) <= 4 ** (j + 1) * x:
        j += 1
    return j


def diffcounts(P, L):
    cnt = {}
    for x in P:
        for y in P:
            if x != y:
                d = (y - x) % L
                cnt[d] = cnt.get(d, 0) + 1
    return cnt


def sec_J():
    out = {}
    L = 262147; x1 = 131000
    check(is_prime(L) and klog(L) == 55, '[J] L = 262147 prime, klog = 55')
    P = [0, x1]
    dc = diffcounts(P, L)
    check(dc.get(x1) == 1 and 2 <= L // 8, '[J] SPREAD2 in H_N (UD at x1, f = 2 <= L/8)')
    # SPREAD2 under the multiplier g* = 131000 becomes C C A^{L-2}
    g = x1
    imgP = sorted((pow(g, -1, L) * x) % L for x in P)
    check(imgP == [0, 1], '[J] SPREAD2 o mu_{x1} = C C A^{L-2}')
    # D(SPREAD2, s) = 4 - 2 [s = +-x1]  (spread, f = 2): the least minimizing unit is 131000
    check(min(x1, L - x1) == 131000, '[J] g*(SPREAD2) = 131000')
    # SPREAD-type random sets with gaps >= klog L at L = 262147: UD frequency
    rng = random.Random(506)
    k = klog(L)
    freq = {}
    for f in (3, 10, 100, 1450):
        ok = 0; trials = 20 if f < 1000 else 3
        for _ in range(trials):
            while True:
                gaps = [k + int(rng.expovariate(1.0) * (L - f * k) / f) for _ in range(f)]
                s = sum(gaps)
                if s <= L:
                    gaps[-1] += L - s
                    break
            pos = [0]
            for gg in gaps[:-1]:
                pos.append(pos[-1] + gg)
            ud = any(v == 1 for v in diffcounts(pos, L).values())
            ok += ud
        freq[f] = (ok, trials)
        check(f <= L // 8, '[J] f <= L/8')
    check(freq[3][0] == freq[3][1] and freq[10][0] == freq[10][1], '[J] random spread sets have UD')
    out['spread_freq'] = freq
    # 4-run word at L = 401 (prime): A^x C^y A^z C^w with x, y, z, w = 150, 60, 120, 71
    L = 401
    W = 'A' * 150 + 'C' * 60 + 'A' * 120 + 'C' * 71
    check(len(W) == L and is_prime(L), '[J] 4-run word length')
    check(any(cT(W, d) == 1 for d in range(1, L)) and len(trans(W)) == 4, '[J] 4-run word in H_T')
    check(recon_T(W) is not None and is_rot(recon_T(W), W), '[J] RC-T on the 4-run word')
    # its image under mu_h, h = -2 mod L: an odd near square, near shift (L-1)/2
    h = (-2) % L
    S = ''.join(W[(h * x) % L] for x in range(L))
    Dv = [None] + [sum(1 for x in range(L) if S[x] != S[(x + s) % L]) for s in range(1, L)]
    check(Dv[(L - 1) // 2] == 4, '[J] odd near square: D(S, (L-1)/2) = 4')
    Du = min(Dv[1:]); gstar = min(s for s in range(1, L) if Dv[s] == Du)
    Wst = ''.join(S[(gstar * y) % L] for y in range(L))
    check(Du == 4 and (is_rot(Wst, W) or is_rot(Wst, W[::-1])), '[J] g* recovers the 4-run word')
    check(any(cT(Wst, d) == 1 for d in range(1, L)), '[J] odd near square in H_COP')
    tau0 = math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)
    check(tau0 == 90 and Dv[(L - 1) // 2] < tau0 and math.gcd((L - 1) // 2, L) == 1,
          '[J] odd near square: coprime near shift below tau_0(401) = 90 (so outside H_NP0 by COP)')
    out['tau0_401'] = tau0
    # it has no once-occurring klog-window (so FMARK's class misses it) and is not a near-constant word
    kk = klog(L)
    wins = {}
    for x in range(L):
        wv = ''.join(S[(x + i) % L] for i in range(kk))
        wins[wv] = wins.get(wv, 0) + 1
    out['nsq_once_windows'] = sum(1 for v in wins.values() if v == 1)
    out['nsq_gstar'] = gstar
    # 4-run word itself: every klog-window occurs at least twice
    wins = {}
    for x in range(L):
        wv = ''.join(W[(x + i) % L] for i in range(kk))
        wins[wv] = wins.get(wv, 0) + 1
    check(min(wins.values()) >= 2, '[J] 4-run word has no once-occurring klog-window')
    return out


# ---------------------------------------------------------------- [K]
def sec_K(cst):
    s0 = cst['s0']
    rng = random.Random(7)
    L = 5
    for trial in range(3):
        Kk = [Fr(rng.randint(-3, 3)) for _ in range(L)]
        Kk[0] = Fr(0)
        # null word a^L, statistic Q = sum_{j != j'} K(j' - j) chi_j chi_j'
        def Q(ys):
            ch = [chiN('A', y) for y in ys]
            return sum(Kk[(jp - j) % L] * ch[j] * ch[jp] for j in range(L) for jp in range(L) if j != jp)
        mu, var = exact_cond_moments('A' * L, 0, Q)
        Ks = [Kk[d] + Kk[(-d) % L] for d in range(L)]
        want = Fr(L) * s0 * s0 / 2 * sum(v * v for v in Ks[1:])
        check(mu == 0 and var == want, '[K] null variance of a quadratic statistic')
        # mean shift under a defect pair {0, d0} is K(d0) + K(-d0)
        for d0 in range(1, L):
            S = ['A'] * L; S[0] = 'C'; S[d0] = 'C'
            mu2, _ = exact_cond_moments(''.join(S), 0, Q)
            check(mu2 == Ks[d0], '[K] mean shift')
    return True


# ---------------------------------------------------------------- [L] simulation
def simulate_N(S, a, u, gam1, gam2, seed, m1_override=None):
    L = len(S); b_ = (L - 1).bit_length()
    m1 = m1_override or math.ceil(gam1 * L * (u + b_ + 1 + 3))
    m2 = math.ceil(gam2 * L * (u + b_ + 2 + 3))
    rng = random.Random(seed)
    others = {x: [y for y in SIG if y != x] for x in SIG}
    defs = [(x, S[x]) for x in range(L) if S[x] != a]
    lp = math.log(1 - 1 / 20)

    def read():
        R = rng.randrange(L)
        Y = {}
        # background noise: each a-position is wrong w.p. 1/20, uniformly among the other letters
        j = int(math.log(1 - rng.random()) / lp)
        dset = {(x - R) % L for x, _ in defs}
        while j < L:
            if j not in dset:
                Y[j] = rng.choice(others[a])
            j += 1 + int(math.log(1 - rng.random()) / lp)
        for x, bx in defs:
            jj = (x - R) % L
            if rng.random() < 19 / 20:
                Y[jj] = bx
            else:
                y = rng.choice(others[bx])
                if y != a:
                    Y[jj] = y
                else:
                    Y.pop(jj, None)
        return Y

    # batch B1 (background letter: by construction of the sampler it is a; the pooled-count step is
    # exercised separately below on 50 dense reads)
    sumN = [0] * L; sumZ = 0
    for _ in range(m1):
        Y = read(); Z = list(Y)
        sumZ += len(Z)
        for i in Z:
            for j in Z:
                if i != j:
                    sumN[(j - i) % L] += 1
    chat = [None] * L
    for d in range(1, L):
        A = Fr(3600 * sumN[d] - 360 * sumZ + 9 * L * m1, 3136 * m1)
        chat[d] = math.floor(A + Fr(1, 2))
    fhat = math.floor(Fr(60 * sumZ - 3 * L * m1, 56 * m1) + Fr(1, 2))
    D = [d for d in range(1, L) if chat[d] >= 1]
    ones = [d for d in D if chat[d] == 1]
    truthc = [None] + [cN(S, a, d) for d in range(1, L)]
    ok1 = all(chat[d] == truthc[d] for d in range(1, L)) and fhat == len(defs)
    if not ones:
        return dict(ok=False, ok1=ok1, m1=m1, m2=m2, falselags=sum(1 for d in range(1, L) if chat[d] != truthc[d]))
    d0 = ones[0]
    # batch B2, direct on D
    acc = {(b, d): 0 for b in SIG if b != a for d in D if d != d0}
    acch = {(b, b2): 0 for b in SIG if b != a for b2 in SIG if b2 != a}
    for _ in range(m2):
        Y = read(); Zs = set(Y); nZ = len(Zs)
        N0 = sum(1 for j in Zs if (j + d0) % L in Zs)
        cntb = {b: 0 for b in SIG if b != a}
        for j, y in Y.items():
            cntb[y] += 1
        for b in cntb:
            yb = {j for j, y in Y.items() if y == b}
            for d in D:
                if d == d0:
                    continue
                T3 = sum(1 for j in Zs if (j + d0) % L in Zs and (j + d) % L in yb)
                C1 = sum(1 for j in Zs if (j + d) % L in yb)
                C2 = sum(1 for j in Zs if (j + d - d0) % L in yb)
                acc[(b, d)] += 216000 * T3 - 3600 * N0 - 10800 * C1 - 10800 * C2 + 360 * nZ + 540 * cntb[b] - 9 * L
            for b2 in cntb:
                yb2 = {j for j, y in Y.items() if y == b2}
                P2 = sum(1 for j in yb if (j + d0) % L in yb2)
                acch[(b, b2)] += 3600 * P2 - 60 * cntb[b] - 60 * cntb[b2] + L
    Wl = [a] * L
    for (b, b2), v in acch.items():
        if math.floor(Fr(v, 3136 * m2) + Fr(1, 2)) == 1:
            Wl[0] = b; Wl[d0] = b2
    for (b, d), v in acc.items():
        if math.floor(Fr(v, 175616 * m2) + Fr(1, 2)) == 1:
            Wl[d] = b
    Wst = ''.join(Wl)
    return dict(ok=is_rot(Wst, S), ok1=ok1, m1=m1, m2=m2, d0=d0, D=len(D))


def sec_L(dres):
    g1 = dres['gam']['K1N']; g2 = dres['gam']['K2N']
    L = 401
    S2 = ['A'] * L; S2[0] = 'C'; S2[200] = 'C'
    S3 = ['A'] * L; S3[0] = 'C'; S3[97] = 'G'; S3[260] = 'T'
    res = {}
    for name, S, seed in (('f2', ''.join(S2), 1), ('f3', ''.join(S3), 2)):
        r = simulate_N(S, 'A', 3, g1, g2, seed)
        check(r['ok'] and r['ok1'], '[L] simulation %s at the theorem threshold' % name)
        res[name] = r
    return res


def undersample_demo(L=401, ms=(1, 2, 4, 8, 64), seed=5):
    """Stage-1 statistic only: number of misrounded lags with m reads (no B2)."""
    rng = random.Random(seed)
    S = ['A'] * L; S[0] = 'C'; S[200] = 'C'
    lp = math.log(1 - 1 / 20)
    out = {}
    for m in ms:
        sumN = [0] * L; sumZ = 0
        for _ in range(m):
            R = rng.randrange(L)
            Y = set()
            j = int(math.log(1 - rng.random()) / lp)
            while j < L:
                Y.add(j); j += 1 + int(math.log(1 - rng.random()) / lp)
            for x in (0, 200):
                jj = (x - R) % L
                if rng.random() < 59 / 60:
                    Y.add(jj)
                else:
                    Y.discard(jj)
            sumZ += len(Y)
            for i in Y:
                for jj in Y:
                    if i != jj:
                        sumN[(jj - i) % L] += 1
        wrong = 0
        for d in range(1, L):
            A = (3600 * sumN[d] - 360 * sumZ + 9 * L * m) / (3136 * m)
            want = 1 if d in (200, L - 200) else 0
            wrong += (math.floor(A + 0.5) != want)
        out[m] = wrong
    return out


def main():
    cst = sec_A()
    nBC, dres = sec_BCD(cst)
    nE = sec_E((('AC', 14), ('ACG', 9), ('ACGT', 7)))
    nF = sec_F((('AC', 14), ('ACG', 8), ('ACGT', 6)))
    g = sec_G()
    h = sec_H()
    nI = sec_I()
    j = sec_J()
    sec_K(cst)
    # background-letter step (pooled counts), dense reads, f = L/8 worst case, 50 reads at L = 400
    rng = random.Random(3)
    L = 400; S = ['A'] * L
    for x in range(0, L, 8):
        S[x] = 'C'
    cnt = {y: 0 for y in SIG}
    for _ in range(50):
        R = rng.randrange(L)
        for jj in range(L):
            x = S[(R + jj) % L]
            y = x if rng.random() < 19 / 20 else rng.choice([z for z in SIG if z != x])
            cnt[y] += 1
    check(max(cnt, key=cnt.get) == 'A', '[L] pooled-count background letter')
    sim = sec_L(dres)
    und = undersample_demo()
    if FAILS:
        for m in FAILS[:20]:
            print('FAIL:', m)
        print('FAIL: %d failed checks' % len(FAILS))
        sys.exit(1)
    print('OK: [A] moments/identities; [B]+[C] %d exact unbiasedness/variance cases' % nBC)
    print('OK: [D] K =', {k: round(v, 4) for k, v in dres['Ks'].items()}, 'gamma =', dres['gam'])
    print('OK: [D] reads/(L(u+lnL)) <= %.2f (N), %.2f (COP); AC calls/(L(u+lnL)) <= %.2f (N), %.2f (COP)'
          % (dres['readsN'], dres['readsT'], dres['rN'], dres['rT']))
    print('OK: [D] read constants c_N(Lambda) = %.3g Lambda, c_COP(Lambda) = %.3g Lambda'
          % (dres['cN'], dres['cT']))
    print('OK: [E] RC-N on %d (word, letter) cases; [F] RC-T on %d words' % (nE, nF))
    print('OK: [G] UD=>primitive on %d cases; half-circle=>UD on %d sets; aperiodic set without UD: L=%d %s'
          % (g[0], g[1], g[2][0], g[2][1]))
    print('OK: [H] prime 3-decks complete', h[0], '; composite collisions', h[1], '; NZ sets', h[2],
          '; mirror pairs at L=11', h[3])
    print('OK: [I] MULT laws exact; COP-RUNS identity on %d (word, g) cases' % nI)
    print('OK: [J] SPREAD2 in H_N and H_COP; spread UD freq', j['spread_freq'],
          '; odd near square g* =', j['nsq_gstar'], 'once-occurring windows', j['nsq_once_windows'])
    print('OK: [K] quadratic-statistic identity')
    print('OK: [L] simulation', {k: (v['ok'], v['m1'], v['m2']) for k, v in sim.items()},
          '; undersampled wrong lags', und)
    sys.exit(0)


if __name__ == '__main__':
    main()