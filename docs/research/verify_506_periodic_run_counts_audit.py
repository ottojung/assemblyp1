#!/usr/bin/env python3
"""Independent audit checker for two #506 targets (exactly epsilon = 1/20).

Target 1: docs/research/long-exact-repeat-proposer-506.md, section 4A (repair-time additions):
          Lemma FR, Proposition SC-U, Theorem XR' (XREP'), Corollary XR'-M.
Target 2: periodic-run-counts-506.md (XREP-R): Lemmas PC, ST, FL, GI, MK, SC, MONO,
          Propositions SC'', CONT, HI, Theorem RR, members M1-M3, witnesses MED, HIGH-P, DOM.

Standard library only; run with python3 -I.  No code is shared with either target's verifier;
the only shared inputs are the seeded constructions of the explicit words (taken from the
notes' stated constructions: Python's random.Random(seed), one rng.choice("ACGT") per letter).

  python3 -I verify_506_periodic_run_counts_audit.py            # prints OK: N checks passed
  python3 -I verify_506_periodic_run_counts_audit.py --mutate   # every block must fail; exit 1
  python3 -I verify_506_periodic_run_counts_audit.py --quick    # smaller sweeps

Blocks
  [T1F] Lemma FR: Farey gaps; exact reconstructions at extreme errors; the sharper denominator
        D = 4M + 2 (finding R-XU-1) and the threshold near 4M - 1.
  [T1U] Lemma UNIT by brute-force fibres; the S'^g witness; offset-0 certificate of a least-count
        k-mer under (KRmu) (Theorem XR' first reveal); XREP' decision margins.
  [T1C] Proposition SC-U and Corollary XR'-M: exact Need' on H < 12800 with the rounding term,
        own majorant on 42 <= k <= 400, term-expanded tail k > 400, the M-scaling.
  [T2A] Lemma PC (formula iff GAP; end and start counts per letter) by brute force.
  [T2B] Lemmas ST, FL, GI, MK and ST(4) (P <= h) on small words and planted words.
  [T2C] Lemma SC: exact margin, adversarial sign patterns, boundary instances, sharpness.
  [T2D] Proposition SC'': exact Need on H < 12800, majorant, term-expanded tail; W_blk as repaired
        (R-PR-2, with the rounding term 16 M (k + 2)^2 (4V + 1); changed at the merge of the note).
  [T2E] Independent XREP-R oracle: small members, near-boundary dominance members in adversarial
        winding modes, XREP' path (U-free words), work counters on members and non-members.
  [T2F] M1, M2, M3 at L = 1000: class facts (C_506 by compacted BEST, (R1)-(R6)), table values,
        (KRmu) failure; one oracle run each.
  [T2G] MED, HIGH-P, DOM.
"""
import sys
import math
import random
import itertools
import hashlib
from fractions import Fraction as Fr
from collections import Counter, defaultdict

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
LET = "ACGT"
N_OK = [0]
FAILS = []
INFO = {}


def check(blk, cond, msg):
    if cond:
        N_OK[0] += 1
    else:
        FAILS.append((blk, msg))


# ------------------------------------------------------------------ shared small tools
def klog(x):
    """floor(log_{5/4} x) for x >= 1, exactly."""
    k = 0
    while 5 ** (k + 1) <= x * 4 ** (k + 1):
        k += 1
    return k


def kS(h, L):
    return min(klog(h), L // 2)


def pR(L):
    return (L - 1 - L // 2) // 2


def pHi(L):
    return (L - 1) // 2


def cyc(S, x, n):
    h = len(S)
    x %= h
    if x + n <= h:
        return S[x:x + n]
    out = []
    for i in range(n):
        out.append(S[(x + i) % h])
    return "".join(out)


def spectrum(S, n):
    h = len(S)
    T = S * (n // h + 2)
    return Counter(T[x:x + n] for x in range(h))


def primitive(S):
    h = len(S)
    return all(S != S[d:] + S[:d] for d in range(1, h) if h % d == 0)


def least_rot(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def per_word(P, phi, n):
    p = len(P)
    return "".join(P[(phi + i) % p] for i in range(n))


def all_words(alpha, h):
    for t in itertools.product(alpha, repeat=h):
        yield "".join(t)


def necklaces(alpha, h):
    seen = set()
    for w in all_words(alpha, h):
        c = least_rot(w)
        if c not in seen:
            seen.add(c)
            yield c


def rword(rng, n):
    return "".join(rng.choice(LET) for _ in range(n))


def det_int(A):
    """integer determinant (Bareiss)."""
    n = len(A)
    if n == 0:
        return 1
    A = [row[:] for row in A]
    sign = 1
    prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def c506_best(S, L):
    """C_506(L) membership of a primitive S, h >= L, by the compacted BEST count (Corollary B1).
    Returns True/False; None if S is not primitive."""
    if not primitive(S):
        return None
    E = spectrum(S, L)
    outs = defaultdict(list)
    ins = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    verts = set(outs) | set(ins)
    branch = [v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1]
    if not branch:
        return True
    bset = set(branch)
    idx = {v: i for i, v in enumerate(branch)}
    U = []
    for b in branch:
        for e in outs[b]:
            m = E[e]
            v = e[1:]
            steps = 0
            while v not in bset:
                (e2,) = outs[v]
                if E[e2] != m:
                    raise AssertionError("unitig multiplicity not constant")
                v = e2[1:]
                steps += 1
            U.append((b, v, m))
    n = len(branch)
    Lap = [[0] * n for _ in range(n)]
    cnt = [0] * n
    for (a, b, m) in U:
        i, j = idx[a], idx[b]
        cnt[i] += m
        Lap[i][i] += m
        Lap[i][j] -= m
    minor = [row[1:] for row in Lap[1:]]
    t = det_int(minor)
    lhs = t
    for c in cnt:
        lhs *= math.factorial(c - 1)
    rhs = 1
    for (_, _, m) in U:
        rhs *= math.factorial(m)
    return lhs == rhs


def fibre_singleton_bf(S, L, alpha):
    """brute force: every word of length h over alpha with the L-spectrum of S is a rotation of S."""
    h = len(S)
    target = spectrum(S, L)
    rots = set(S[i:] + S[:i] for i in range(h))
    for w in all_words(alpha, h):
        if w not in rots and spectrum(w, L) == target:
            return False
    return True


# ------------------------------------------------------------------ Farey rounding (Lemma FR)
def fr_round(ratio, M):
    """nearest a/b, 1 <= a <= b <= M, to ratio (in (0, 1]); per denominator the nearest integer moved into
    [1, b]; ties to the smaller fraction."""
    best = None
    for b in range(1, M + 1):
        x = ratio * b
        a = math.floor(x + Fr(1, 2))
        if x - math.floor(x) == Fr(1, 2):
            a = math.floor(x)               # tie: the smaller fraction
        a = max(1, min(b, a))
        c = Fr(a, b)
        key = (abs(ratio - c), c)
        if best is None or key < best[0]:
            best = (key, c)
    return best[1]


def counts_from_estimates(ests, M):
    i0 = max(range(len(ests)), key=lambda i: (ests[i], -i))
    rs = [fr_round(Fr(x) / Fr(ests[i0]), M) for x in ests]
    den = 1
    for r in rs:
        den = den * r.denominator // math.gcd(den, r.denominator)
    vec = [int(r * den) for r in rs]
    g = 0
    for v in vec:
        g = math.gcd(g, v)
    return [v // g for v in vec]


def block_T1F():
    B = "T1F"
    # (1) Farey gaps and the note's margin with D_M = 4M(M-1)+2
    okgap = True
    for M in range(2, 13):
        F = sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))
        gap = min(b - a for a, b in zip(F, F[1:]))
        DM = 4 * M * (M - 1) + 2
        d = Fr(1, DM)
        okgap &= gap >= Fr(1, M * (M - 1)) and 2 * d / (1 - d) < Fr(1, 2 * M * (M - 1)) and DM >= 3
    check(B, okgap, "Farey gap >= 1/(M(M-1)) and 2 delta/(1 - delta) < 1/(2M(M-1)) at delta = 1/D_M, 2 <= M <= 12")
    # (2) exact reconstruction at extreme errors: every gcd-1 count vector of length <= 4 over [1, M]
    nrec = 0
    okrec = True
    Ms = (2, 3, 4) if QUICK else (2, 3, 4, 5)
    for M in Ms:
        DM = 4 * M * (M - 1) + 2
        for n in range(1, 5 if M <= 4 else 4):
            for cv in itertools.combinations_with_replacement(range(1, M + 1), n):
                g = 0
                for c in cv:
                    g = math.gcd(g, c)
                if g != 1:
                    continue
                for perm in set(itertools.permutations(cv)):
                    for h in (sum(perm), 97):
                        e = Fr(1, DM * h)
                        for sg in itertools.product((-1, 0, 1) if n <= 3 else (-1, 1), repeat=n):
                            ests = [Fr(c, h) + s * e for c, s in zip(perm, sg)]
                            nrec += 1
                            if counts_from_estimates(ests, M) != list(perm):
                                okrec = False
    check(B, okrec and nrec > 10000, "Lemma FR: %d reconstructions at extreme errors return the counts (D_M = 4M(M-1)+2)" % nrec)
    # (3) finding R-XU-1: the sharper denominator D = 4M + 2 already suffices.
    #     A ratio a/b in lowest terms has c_max >= b, so its error is <= 2 delta/(c_max - delta) <= 2 delta/(b - delta),
    #     and its nearest other member of F_M is >= 1/(bM) away.
    okD = True
    worst_margin = None
    for M in range(2, 13 if not QUICK else 9):
        D = 4 * M + 2
        F = sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))
        for c0 in range(1, M + 1):
            for ce in range(1, c0 + 1):
                r = Fr(ce, c0)
                for t in (Fr(1, 3), Fr(2, 3), Fr(1)):          # delta = t/D, t <= 1
                    d = t / D
                    for se, s0 in itertools.product((-1, 1), repeat=2):
                        rh = (ce + se * d) / (c0 + s0 * d)
                        if rh > 1:
                            continue                              # e0 is the largest estimate
                        if fr_round(rh, M) != r:
                            okD = False
                # analytic margin: 2 delta/(b - delta) < 1/(2 b M) at delta = 1/D
                b = r.denominator
                d = Fr(1, D)
                mg = Fr(1, 2 * b * M) - 2 * d / (b - d)
                okD &= mg > 0
                worst_margin = mg if worst_margin is None else min(worst_margin, mg)
    # and full vectors at M = 4 with D = 18
    nrec2 = 0
    M = 4
    D = 4 * M + 2
    for n in range(1, 5):
        for cv in itertools.product(range(1, M + 1), repeat=n):
            g = 0
            for c in cv:
                g = math.gcd(g, c)
            if g != 1:
                continue
            for h in (sum(cv), 61):
                e = Fr(1, D * h)
                for sg in itertools.product((-1, 1), repeat=n):
                    ests = [Fr(c, h) + s * e for c, s in zip(cv, sg)]
                    nrec2 += 1
                    if counts_from_estimates(ests, M) != list(cv):
                        okD = False
    check(B, okD, "sharper Lemma FR: D_M = 4M + 2 suffices for 2 <= M <= 12 (pairs at extreme errors; %d full vectors at M = 4)" % nrec2)
    # (4) and the threshold is about 4M - 1: equal counts 1, 1 at delta >= 1/(4M - 1) round to (M-1)/M
    okthr = True
    for M in range(2, 13):
        Dbad = 4 * M - 1 if not MUT else 4 * M + 2
        d = Fr(1, Dbad)
        rh = (1 - d) / (1 + d)
        okthr &= fr_round(rh, M) != 1 or rh == 1 - Fr(1, 2 * M)
    check(B, okthr, "at delta = 1/(4M - 1) the pair of equal counts 1, 1 is mis-rounded (necessity of D > 4M - 1, up to the tie)")
    # (5) note's D vs sharp D: the factor in samples
    fac = [(M, float((Fr(4 * M * (M - 1) + 2, 4 * M + 2)) ** 2)) for M in (4, 5, 8)]
    INFO["T1F"] = dict(reconstructions=nrec, sharp_full_vectors=nrec2, worst_sharp_margin=float(worst_margin), sample_factor=fac)


# ------------------------------------------------------------------ block T1U: Lemma UNIT, offset-0 certificate, margins
def block_T1U():
    B = "T1U"
    members = 0
    gbad = 0
    gwit = 0
    okU = True
    sweeps = [("AC", 11), ("ACG", 7)] if not QUICK else [("AC", 9), ("ACG", 6)]
    for alpha, hmax in sweeps:
        for h in range(2, hmax + 1):
            words = list(all_words(alpha, h))
            for L in range(2, h + 1):
                groups = defaultdict(list)
                for w in words:
                    groups[tuple(sorted(spectrum(w, L).items()))].append(w)
                for key, ws in groups.items():
                    for S in ws:
                        if S != least_rot(S) or not primitive(S):
                            continue
                        rots = set(S[i:] + S[:i] for i in range(h))
                        single = all(w in rots for w in ws)
                        g = 0
                        for _, m in key:
                            g = math.gcd(g, m)
                        if single:
                            members += 1
                            okU &= g == 1
                        if g > 1:
                            gbad += 1
                            # the witness S'^g: a non-primitive word in the own-length fibre
                            if any(not primitive(w) for w in ws):
                                gwit += 1
                            else:
                                okU = False
    if MUT:
        okU = okU and members == 0
    check(B, okU and members > 1000, "Lemma UNIT: %d C_506 members all have gcd 1; all %d primitive words with gcd > 1 have a non-primitive fibre member" % (members, gbad))
    # offset-0 certificate (Theorem XR' first reveal): under (KRmu) at cap k (every (L-1)-window's least k-mer
    # count equals its count) a least-count k-mer v has c_min = least window count and all its occurrences
    # start one and the same (L-1)-window.
    ncase = 0
    nviol = 0
    okC = True
    for h in range(4, 12 if not QUICK else 10):
        for S in necklaces("AC", h):
            if not primitive(S):
                continue
            for L in range(3, h + 1):
                lam = L - 1
                cF = spectrum(S, lam)
                for k in range(1, lam + 1):
                    ck = spectrum(S, k)
                    kr = True
                    for x in range(h):
                        F = cyc(S, x, lam)
                        mn = min(ck[F[s:s + k]] for s in range(lam - k + 1))
                        if mn != cF[F]:
                            kr = False
                            break
                    cmin = min(ck.values())
                    vs = [v for v, c in ck.items() if c == cmin]
                    same = True
                    for v in vs:
                        starts = set(cyc(S, y, lam) for y in range(h) if cyc(S, y, k) == v)
                        same &= len(starts) == 1
                    if kr:
                        ncase += 1
                        okC &= same and cmin == min(cF.values())
                    elif not same:
                        nviol += 1
    if MUT:
        okC = okC and nviol == 0
    check(B, okC and ncase > (2000 if not QUICK else 1000) and nviol > 0,
          "least-count k-mer starts one (L-1)-window under (KRmu) (%d cases); without (KRmu) it can fail (%d cases)" % (ncase, nviol))
    # XREP' decision margins, exact, for D in {50, 82, 226} and every h <= H at several H
    okm = True
    for D in (50, 82, 226):
        for H in (40, 400, 1600):
            ep = Fr(1, D * H)
            eT = Fr(1, 8 * H)
            for h in range(2, H + 1):
                u = Fr(1, h)
                okm &= u - ep > 2 * ep                         # present arrow above threshold; absent <= eps' < 2 eps'
                okm &= u > 4 * ep                              # minimiser window separates counts c and c + 1
                okm &= u - eT > 2 * eT                         # count test: occurring k-mers kept
                okm &= 4 * eT < u                              # selected v has the least count
                okm &= ep * h <= Fr(1, D)
    if MUT:
        okm = okm and Fr(1, 3) > 4 * Fr(1, 12)
    check(B, okm, "XREP' margins: threshold 2 eps', window 2 eps' (1/h > 4 eps'), count test, eps' h <= 1/D_M")
    # the U-free words of section 4A at L = 3 are in C_506(3) and have no count-1 window
    okw = True
    for S in ("ACACAGAG", "ACACGCGC", "AGAGCGCG", "ababbabb".replace("a", "A").replace("b", "C")):
        okw &= primitive(S) and fibre_singleton_bf(S, 3, sorted(set(S))) and min(spectrum(S, 2).values()) >= 2
    check(B, okw, "ACACAGAG, ACACGCGC, AGAGCGCG and ababbabb: primitive, C_506(3) by brute force, no count-1 2-window")
    INFO["T1U"] = dict(unit_members=members, gcd_gt1=gbad, offset0_cases=ncase, offset0_counterexamples=nviol)


# ------------------------------------------------------------------ constants (exact)
RHO = Fr(3307, 3136)
RR = Fr(59, 56)
QQ = Fr(20, 19)
LN2B = Fr(6932, 10000)
_pw = {}


def pw(b, k):
    key = (b, k)
    if key not in _pw:
        _pw[key] = b ** k
    return _pw[key]


def ceilF(x):
    return -((-x.numerator) // x.denominator)


def Bsz(r, e, X):
    return ceilF((2 * pw(RHO, r) + Fr(2, 3) * (pw(RR, r) + 1) * e) / (e * e) * LN2B * X.bit_length())


def params(L, H, D, variant, M=4):
    """variant: 'XR' (unit, D = 12), 'XRU' (XREP', with the rounding term), 'RR' (XREP-R, V = 2H)."""
    k = min(klog(H), L // 2)
    Nc = ceilF(Fr(76252, 10000) * H * pw(QQ, k))
    eT = Fr(1, 8 * H)
    e = Fr(1, D * H)
    mT = Bsz(k, eT, 4096 * Nc)
    mR = Bsz(k, e, 4096 * H)
    mE = Bsz(k + 1, e, 16384 * H * L)
    N = Nc + mT + mR + mE
    if variant == "RR":
        V = 2 * H
        W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + V + 1) * k * mR + (k + L + V * (k + 1)) * mE
             + 8 * (k + 2) ** 2 * (L + 2 * V + 1) + 24 * V * L + 2 * H * H + 64 * V)
        W += 16 * M * (k + 2) ** 2 * (4 * V + 1)      # repaired W_blk (R-PR-2): XREP''s rounding term on 4V arrows
    else:
        W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + H + 1) * k * mR + (k + L + H * (k + 1)) * mE
             + 8 * (k + 2) ** 2 * (L + H + 1) + 16 * H * L + 2 * H * H)
        if variant == "XRU":
            W += 16 * M * (k + 2) ** 2 * (4 * H + 1)
    return dict(k=k, Nc=Nc, mT=mT, mR=mR, mE=mE, N=N, W=W)


def need(L, j, D, variant, M=4):
    H = L * 2 ** j
    p = params(L, H, D, variant, M)
    hmin = L + 1 if j == 1 else L * 2 ** (j - 1) + 1
    return Fr(2 * 52500, 3) * max(p["W"], p["N"] * L) / Fr(hmin) ** 4, p


def exact_range(D, variant, M=4, step=1):
    best = (Fr(0), None)
    ok_nw = True
    for j in range(1, 6):
        L = 400
        while L * 2 ** j < 12800:
            v, p = need(L, j, D, variant, M)
            H = L * 2 ** j
            ok_nw &= p["N"] * L <= p["W"] and p["W"] >= H ** 3
            if v > best[0]:
                best = (v, (L, j, p["k"]))
            L += step
    return best, ok_nw


# Majorant, written as a polynomial in the monomials k^i u^j H^e q^(ak) rho^(bk) R^(ck), u = log2 H.
class Poly:
    def __init__(self, d=None):
        self.d = dict(d or {})

    @staticmethod
    def c(x):
        return Poly({(0, 0, 0, 0, 0, 0): Fr(x)}) if x else Poly()

    @staticmethod
    def mono(coef, i=0, j=0, e=0, a=0, b=0, c=0):
        return Poly({(i, j, e, a, b, c): Fr(coef)})

    def __add__(self, o):
        d = dict(self.d)
        for key, v in o.d.items():
            d[key] = d.get(key, 0) + v
        return Poly({kk: v for kk, v in d.items() if v != 0})

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = Poly.c(o)
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                key = tuple(x + y for x, y in zip(k1, k2))
                d[key] = d.get(key, 0) + v1 * v2
        return Poly(d)

    __rmul__ = __mul__

    def ev(self, k, H, u):
        """exact value at integer k, rational H and an upper bound u >= log2 H."""
        tot = Fr(0)
        for (i, j, e, a, b, c), v in self.d.items():
            tot += v * Fr(k) ** i * Fr(u) ** j * Fr(H) ** e * pw(QQ, a * k) * pw(RHO, b * k) * pw(RR, c * k)
        return tot


def majorant_poly(D, variant, M=4):
    """upper bound of max(W, N L) for L <= H/2, k <= klog(H), with u >= log2 H; nonnegative coefficients."""
    K = Poly.mono(1, i=1)
    Hm = Poly.mono(1, e=1)
    U = Poly.mono(1, j=1)
    one = Poly.c(1)
    q = Poly.mono(1, a=1)
    r = Poly.mono(1, b=1)
    Rk = Poly.mono(1, c=1)
    nc = Fr(76252, 10000) * Hm * q + one
    # bitlen(4096 Nc) <= 13 + log2 Nc <= 13 + u + log2(q) k + log2(7.6253) ; log2(20/19) <= 0.07401, log2 7.6253 <= 2.9309
    bT = Poly.c(Fr(159309, 10000)) + U + Fr(7401, 100000) * K
    bR = Poly.c(13) + U                           # bitlen(4096 H) <= 13 + log2 H
    bE = Poly.c(14) + 2 * U                       # bitlen(16384 H L) <= 15 + log2 H + log2 L, log2 L <= u - 1
    # m(r, e) <= (2 rho^r / e^2 + (2/3)(R^r + 1)/e) 0.6932 bitlen + 1 with 1/e = 8H or D H
    mT = (2 * r * (64 * Hm * Hm) + Fr(2, 3) * (Rk + one) * (8 * Hm)) * LN2B * bT + one
    mR = (2 * r * (D * D * Hm * Hm) + Fr(2, 3) * (Rk + one) * (D * Hm)) * LN2B * bR + one
    mE = (2 * RHO * r * (D * D * Hm * Hm) + Fr(2, 3) * (RR * Rk + one) * (D * Hm)) * LN2B * bE + one
    Lh = Fr(1, 2) * Hm
    if variant == "RR":
        V = 2 * Hm
        W = (K * nc * (one + mT) + 2 * (K + one) * (K + one) * nc + (Lh + V + one) * K * mR
             + (K + Lh + V * (K + one)) * mE + 8 * (K + 2 * one) * (K + 2 * one) * (Lh + 2 * V + one)
             + 24 * V * Lh + 2 * Hm * Hm + 64 * V)
        W = W + 16 * M * (K + 2 * one) * (K + 2 * one) * (4 * V + one)    # repaired W_blk (R-PR-2)
    else:
        W = (K * nc * (one + mT) + 2 * (K + one) * (K + one) * nc + (Lh + Hm + one) * K * mR
             + (K + Lh + Hm * (K + one)) * mE + 8 * (K + 2 * one) * (K + 2 * one) * (Lh + Hm + one)
             + 16 * Hm * Lh + 2 * Hm * Hm)
        if variant == "XRU":
            W = W + 16 * M * (K + 2 * one) * (K + 2 * one) * (4 * Hm + one)
    return W


def tail_check(Wp, start=400):
    """Need <= 560000 W/H^4 at H = (5/4)^k, u = 0.3219281 k: each monomial is c k^(i+j) theta^k with
    theta = q^a rho^b R^c (4/5)^(4-e); check theta (1 + 1/start)^deg < 1 (each term decreases for k >= start)
    and the sum at k = start below 1."""
    l2 = math.log2(1.25)
    tot = 0.0
    okdec = True
    worst = 0.0
    for (i, j, e, a, b, c), v in Wp.d.items():
        if e > 3 or j > 1 or v < 0:
            return False, None, None
        th = (20 / 19) ** a * (3307 / 3136) ** b * (59 / 56) ** c * 0.8 ** (4 - e)
        deg = i + j
        worst = max(worst, th * (1 + 1 / start) ** deg)
        okdec &= th * (1 + 1 / start) ** deg < 1
        lv = math.log(560000 * float(v)) + i * math.log(start) + j * math.log(0.3219281 * start) + start * math.log(th)
        tot += math.exp(lv)
    return okdec, tot, worst


def majorant_scan(Wp, kmax=400):
    """G(k) = 560000 W(k, H_k)/H_k^4 at H_k = max(12800, (5/4)^k), u = log2 upper bound; return max."""
    G = {}
    for k in range(42, kmax + 1):
        Hk = max(Fr(12800), Fr(5 ** k, 4 ** k))
        u = Fr(136439, 10000) if Hk == 12800 else Fr(3219281, 10 ** 7) * k
        G[k] = 560000 * Wp.ev(k, Hk, u) / Hk ** 4
    return G


def block_T1C():
    B = "T1C"
    step = 1 if not QUICK else 9
    # Proposition SC' (XREP, D = 12) as anchor of the exact computation
    bx, _ = exact_range(12, "XR", step=7 if not QUICK else 37)
    # Proposition SC-U: XREP' with D = 50 and the rounding term
    bu, oknw = exact_range(50, "XRU", step=step)
    v404, p404 = need(404, 1, 50, "XRU")
    v404n, _ = need(404, 1, 50, "XR")          # same D without the rounding term (the audit's earlier value)
    cap = 4 * 10 ** 10 if not MUT else 3 * 10 ** 10
    check(B, bu[0] < cap and bu[1][:2] == (404, 1) and abs(float(bu[0]) - 3.3043e10) < 1e6,
          "SC-U exact range: max Need' = %.6e at %s (< c = 4e10)" % (float(bu[0]), bu[1]))
    check(B, oknw, "N' L <= W' and W' >= H^3 on the exact range")
    rel = float((v404 - v404n) / v404n)
    check(B, 0 < rel < 1e-8, "rounding term changes the maximum by %.2e relative" % rel)
    # majorant on 42 <= k <= 400 and tail
    Wp = majorant_poly(50, "XRU")
    G = majorant_scan(Wp, 400 if not QUICK else 120)
    gmax_k = max(G, key=lambda k: G[k])
    dom_ok = True
    for (L, j) in ((6400, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 9), (10 ** 4, 2), (777, 6), (10 ** 5, 1)):
        H = L * 2 ** j
        v, p = need(L, j, 50, "XRU")
        kk = p["k"]
        u = Fr(math.ceil(math.log2(H) * 10 ** 6 + 1), 10 ** 6)
        dom_ok &= v <= 560000 * Wp.ev(kk, Fr(H), u) / Fr(H) ** 4
    check(B, dom_ok, "own majorant dominates the exact Need' at 9 points of the region H >= 12800")
    check(B, G[gmax_k] < cap and gmax_k == 42, "own majorant max on 42 <= k <= 400: %.4e at k = %d" % (float(G[gmax_k]), gmax_k))
    okdec, tot, worst = tail_check(Wp)
    check(B, okdec and tot < 1, "tail k > 400: every expanded term decreases (max theta (401/400)^deg = %.4f), sum at k = 400 is %.2e" % (worst, tot))
    # Corollary XR'-M
    okM = True
    rows = []
    for M in (5, 6, 8, 12):
        DM = 4 * M * (M - 1) + 2
        f = Fr(DM, 50) ** 2
        cM = 4 * 10 ** 10 * f
        for (L, j) in ((400, 1), (404, 1), (1000, 2), (3001, 1), (6399, 1), (799, 4)):
            v4, _ = need(L, j, 50, "XRU", 4)
            vM, _ = need(L, j, DM, "XRU", M)
            okM &= vM <= (1 + Fr(1, 10 ** 9)) * f * v4 and vM < cM
        GM = majorant_scan(majorant_poly(DM, "XRU", M), 60)
        okM &= max(GM.values()) < cM
        okdM, totM, _ = tail_check(majorant_poly(DM, "XRU", M))
        okM &= okdM and totM < 1
        rows.append((M, float(cM)))
    p400 = params(400, 800, 50, "XRU")
    okM &= p400["mR"] >= 10 ** 9 and p400["mE"] >= 10 ** 9
    okM &= abs(rows[0][1] - 1.076e11) / 1.076e11 < 1e-3 and abs(rows[2][1] - 8.172e11) / 8.172e11 < 1e-3
    okM &= all((4 * M * (M - 1) + 2) >= 50 and 2 * (4 * M * (M - 1) + 2) >= 25 * M for M in range(4, 2001))
    if MUT:
        okM = okM and need(404, 1, 82, "XRU", 5)[0] < need(404, 1, 50, "XRU", 4)[0]
    check(B, okM, "Corollary XR'-M: Need'_M <= (1 + 1e-9)(D_M/50)^2 Need'_4 < c(M) at sample points; majorant and tail for M = 5, 6, 8, 12")
    # what the sharper denominator of R-XU-1 would give (information only)
    bs, _ = exact_range(18, "XRU", step=7 if not QUICK else 37)
    INFO["T1C"] = dict(XR_sampled_every_7th_L=(float(bx[0]), bx[1]), XRU_exact=(float(bu[0]), bu[1]), XRU_no_round=float(v404n),
                       majorant_max=(float(G[gmax_k]), gmax_k), tail_sum=tot, cM=rows,
                       sharp_D18_sampled_every_7th_L=(float(bs[0]), bs[1]))


# ------------------------------------------------------------------ periodic machinery (Target 2)
def mlen(S, P, x, phi):
    """l_phi(x), or None if unbounded (cap h + p)."""
    h, p = len(S), len(P)
    i = 0
    while i < h + p and S[(x + i) % h] == P[(phi + i) % p]:
        i += 1
    return None if i >= h + p else i


def maximal_matches(S, P):
    """all maximal P-matches (start a, phase phi, length r) with r >= 1."""
    h, p = len(S), len(P)
    out = []
    for a in range(h):
        for phi in range(p):
            if S[a] == P[phi] and S[(a - 1) % h] != P[(phi - 1) % p]:
                r = mlen(S, P, a, phi)
                if r is not None:
                    out.append((a, phi, r))
    return out


def a_count(phi, psi, k, lam, p):
    return sum(1 for d in range(k, lam) if (d - (psi - phi)) % p == 0)


def a_closed(phi, psi, k, lam, p):
    dl = (psi - phi - k) % p
    return (lam - 1 - k - dl) // p + 1 if dl <= lam - 1 - k else 0


def block_T2A():
    B = "T2A"
    ncase = ngap = nlong = 0
    bad = 0
    nogap_exceeds = 0
    nogap = 0
    for h in range(4, 11 if not QUICK else 9):
        for S in necklaces("AC", h):
            if not primitive(S):
                continue
            spec = {n: spectrum(S, n) for n in range(1, h + 2)}
            for P in ("A", "C", "AC", "AAC", "ACC"):
                p = len(P)
                if p >= h:
                    continue
                ml = {}
                for x in range(h):
                    for phi in range(p):
                        v = mlen(S, P, x, phi)
                        ml[(x, phi)] = 10 ** 9 if v is None else v
                mm = maximal_matches(S, P)
                for L in range(3, h + 1):
                    lam = L - 1
                    cF = spec[lam]
                    EL = spec[L]
                    for k in range(1, lam):
                        ck = spec[k]
                        ck1 = spec[k + 1]
                        gap = not any(k <= r <= lam - 1 for (_, _, r) in mm)
                        T = Counter((phi + r) % p for (_, phi, r) in mm if r >= lam)
                        Ts = Counter(phi for (_, phi, r) in mm if r >= lam)
                        ncase += 1
                        exceeds = False
                        for phi in range(p):
                            N = ck[per_word(P, phi, k)]
                            Npos = sum(1 for x in range(h) if ml[(x, phi)] >= k)
                            cpos = sum(1 for x in range(h) if ml[(x, phi)] >= lam)
                            lhs = cF[per_word(P, phi, lam)]
                            if Npos != N or cpos != lhs:
                                bad += 1
                            for psi in range(p):
                                if a_closed(phi, psi, k, lam, p) != a_count(phi, psi, k, lam, p):
                                    bad += 1
                            rhs = N - sum(a_closed(phi, psi, k, lam, p) * T[psi] for psi in range(p))
                            if gap and rhs != lhs:
                                bad += 1
                            if not gap and rhs > lhs:
                                exceeds = True
                            if not gap and rhs < lhs:
                                bad += 1
                        if gap:
                            ngap += 1
                            nlong += bool(T)
                            for psi in range(p):
                                s1 = 0
                                for b in "AC":
                                    if b == P[psi % p]:
                                        continue
                                    x1 = ck1[per_word(P, psi - k, k) + b]
                                    x2 = EL[per_word(P, psi - lam, lam) + b]
                                    if x1 != x2:
                                        bad += 1
                                    s1 += x1
                                if s1 != T[psi]:
                                    bad += 1
                                s2 = sum(ck1[b + per_word(P, psi, k)] for b in "AC" if b != P[(psi - 1) % p])
                                if s2 != Ts[psi]:
                                    bad += 1
                        else:
                            nogap += 1
                            nogap_exceeds += exceeds
    if MUT:
        bad += 1 if nogap_exceeds == nogap else 0
    check(B, bad == 0 and ncase > (20000 if not QUICK else 4000) and nlong > (500 if not QUICK else 300),
          "Lemma PC (1), (2) closed form, (4) per letter: %d cases, %d under GAP, %d with a long match, no mismatch" % (ncase, ngap, nlong))
    check(B, nogap_exceeds == nogap and nogap > 1000, "Lemma PC (3): without GAP the right side exceeds c(F_phi) for some phi in all %d cases" % nogap)
    INFO["T2A"] = dict(cases=ncase, gap=ngap, long=nlong, nogap=nogap)


def smallest_period(F, thr):
    """smallest period p <= thr of F (None if none): candidates are the occurrences of a prefix of F."""
    n = len(F)
    thr = min(thr, n - 1)
    if thr < 1:
        return None
    m = max(1, min(16, n - thr))
    pre = F[:m]
    p = F.find(pre, 1)
    while p != -1 and p <= thr:
        if F[p:] == F[:n - p]:
            return p
        p = F.find(pre, p + 1)
    return None


def class_facts(S, L, thr, k, need_c506=True, M=4):
    """the class facts of S at run threshold thr and cap k (k = k_S(h) for the class)."""
    h = len(S)
    lam = L - 1
    T2 = S * ((L + 2) // h + 2)
    Fs = [T2[x:x + lam] for x in range(h)]
    cF = Counter(Fs)
    # smallest period <= thr per position, by agreement runs: F_x has period p iff S[y] = S[y-p] for x+p <= y < x+lam
    perpos = [None] * h
    for p in range(1, thr + 1):
        if lam - p < 1:
            break
        eq = [S[y] == S[(y - p) % h] for y in range(h)]
        # run[y] = number of consecutive True starting at y (cyclic, capped)
        need_len = lam - p
        run = [0] * (2 * h)
        ext = eq + eq
        for y in range(2 * h - 1, -1, -1):
            run[y] = (run[y + 1] + 1) if (ext[y] and y + 1 < 2 * h) else (1 if ext[y] else 0)
        for x in range(h):
            if perpos[x] is None and run[x + p] >= need_len:
                perpos[x] = p
    isrun = [perpos[x] is not None for x in range(h)]
    classes = {}
    for x in range(h):
        if isrun[x]:
            p = perpos[x]
            P = least_rot(Fs[x][:p])
            classes.setdefault(P, p)
    kw = [T2[x:x + k] for x in range(h)]
    ck = Counter(kw)
    info = dict(h=h, k=k, J=len(classes), classes={})
    gap = True
    longs = []
    G = {}
    for P, p in classes.items():
        mm = maximal_matches(S, P)
        rs = sorted(r for (_, _, r) in mm if r >= k)
        gP = not any(k <= r <= lam - 1 for r in rs)
        gap &= gP
        lg = [(a, phi, r) for (a, phi, r) in mm if r >= lam]
        Kset = set(per_word(P, phi, k) for phi in range(p))
        G[P] = sum(ck[x] for x in Kset)
        info["classes"][P] = dict(p=p, gap=gP, longs=len(lg), G=G[P], rs=rs[-3:], nK=len(Kset))
        for (a, phi, r) in lg:
            longs.append((P, a, min(r, h)))
    r6 = True
    for i in range(len(longs)):
        for j in range(i + 1, len(longs)):
            if longs[i][0] != longs[j][0]:
                (P1, a1, r1), (P2, a2, r2) = longs[i], longs[j]
                s1 = set((a1 + t) % h for t in range(r1))
                ov = sum(1 for t in range(r2) if (a2 + t) % h in s1)
                if ov >= k:
                    r6 = False
    Ptot = sum(classes.values())
    Dp = h - sum(G.values())
    Om = max((Fr(G[P] * Ptot, classes[P] * Dp) for P in classes), default=Fr(0)) if Dp > 0 else None
    dom = (Dp > 0 and Om + Fr(Ptot, 2 * Dp) <= 23) if classes else True
    # (R1), (R2) on non-run windows; (KRmu) on all windows
    r1 = True
    krmu = True
    cstar = None
    maxnr = 0
    kc = [ck[w] for w in kw]
    ext = kc + kc[:lam]
    win = lam - k + 1
    mins = [0] * h
    dq = []
    head = 0
    for i in range(h + win - 1):
        while len(dq) > head and ext[dq[-1]] >= ext[i]:
            dq.pop()
        dq.append(i)
        if dq[head] <= i - win:
            head += 1
        if i >= win - 1:
            mins[i - win + 1] = ext[dq[head]]
    for x in range(h):
        F = Fs[x]
        mn = mins[x]
        if mn != cF[F]:
            krmu = False
            if not isrun[x]:
                r1 = False
        if not isrun[x]:
            maxnr = max(maxnr, cF[F])
            cstar = cF[F] if cstar is None else min(cstar, cF[F])
    E = Counter(T2[x:x + L] for x in range(h))
    g = 0
    for x in range(h):
        if not (isrun[x] and isrun[(x + 1) % h]):
            g = math.gcd(g, E[T2[x:x + L]])
    r5 = (g == 1) if classes else True
    kh = L // 2
    ckh = Counter(T2[x:x + kh] for x in range(h))
    r7 = all(ckh[per_word(P, phi, kh)] > (cstar or 0) for P, p in classes.items() for phi in range(p))
    runk = set(per_word(P, phi, k) for P, p in classes.items() for phi in range(p))
    mk = (min(ck.values()) == (cstar if cstar is not None else -1)) and all(ck[x] > min(ck.values()) for x in runk)
    c5 = c506_best(S, L) if need_c506 else None
    info.update(gap=gap, r6=r6, P=Ptot, Dp=Dp, Omega=Om, dom=dom, r1=r1, r2=maxnr <= M, krmu=krmu, cstar=cstar,
                maxnr=maxnr, maxrun=max((cF[Fs[x]] for x in range(h) if isrun[x]), default=0), gcd_nc=g, r5=r5,
                r7=r7, mk=mk, c506=c5, U=min(cF.values()) == 1, isrun=isrun)
    info["member"] = (L < h and r1 and info["r2"] and gap and dom and r5 and r6 and c5 is not False)
    return info


def block_T2B():
    B = "T2B"
    bad = []
    ncase = 0
    ncls = 0
    st4 = 0
    for h in range(4, 12 if not QUICK else 10):
        for S in necklaces("AC", h):
            if not primitive(S):
                continue
            for L in range(3, h + 1):
                lam = L - 1
                for thr in sorted(set((pR(L), pHi(L)))):
                    if thr < 1:
                        continue
                    ncase += 1
                    T2 = S * 4
                    runw = {}
                    for x in range(h):
                        F = T2[x:x + lam]
                        runw[F] = smallest_period(F, thr)
                    # ST(1): L-window with tail and head run windows <=> it has a period <= thr
                    for x in range(h):
                        e = T2[x:x + L]
                        both = runw[e[:-1]] is not None and runw[e[1:]] is not None
                        if both != (smallest_period(e, thr) is not None):
                            bad.append(("ST1", S, L, thr))
                    # ST(2): breaking arrows have non-run heads, entering arrows non-run tails
                    for x in range(h):
                        e = T2[x:x + L]
                        t, hd = e[:-1], e[1:]
                        if runw[t] is not None and runw[hd] is None:
                            p = runw[t]
                            if e[-1] == e[-1 - p]:
                                bad.append(("ST2", S, L))
                        if runw[t] is None and runw[hd] is not None:
                            p = runw[hd]
                            if e[0] == e[p]:
                                bad.append(("ST2e", S, L))
                    # FL: per class c(F_phi) = alpha_phi + beta_phi and alpha_{phi+1} = alpha_phi + eps_{phi+1} - beta_{phi+1}
                    cls = {}
                    for F, p in runw.items():
                        if p:
                            cls.setdefault(least_rot(F[:p]), p)
                    ncls += len(cls)
                    E = spectrum(S, L)
                    cF = spectrum(S, lam)
                    for P, p in cls.items():
                        alpha = [E[per_word(P, f, L)] for f in range(p)]
                        beta = [sum(E[per_word(P, f, lam) + b] for b in "AC" if b != P[(f + lam) % p]) for f in range(p)]
                        epsn = [sum(E[b + per_word(P, f, lam)] for b in "AC" if b != P[(f - 1) % p]) for f in range(p)]
                        for f in range(p):
                            if cF[per_word(P, f, lam)] != alpha[f] + beta[f]:
                                bad.append(("FL1", S, L))
                            if alpha[(f + 1) % p] != alpha[f] + epsn[(f + 1) % p] - beta[(f + 1) % p]:
                                bad.append(("FL2", S, L))
                    # ST(4) and GI at k = k_S-like caps, only when GAP and R6 hold
                    for k in sorted(set((max(1, min(L // 2, L - 2)), max(1, L // 3)))):
                        info = class_facts(S, L, thr, k, need_c506=False)
                        if info["J"] == 0 or not (info["gap"] and info["r6"]):
                            continue
                        st4 += 1
                        if info["P"] > h:
                            bad.append(("ST4", S, L, k))
                        # GI(1): G_j = p w + sum Delta + R_j, i.e. G_j = sum of cycle alphas + R_j
                        ck = spectrum(S, k)
                        cyc_e = set(per_word(P, f, L) for P, p in cls.items() for f in range(p))
                        Ks = {P: set(per_word(P, f, k) for f in range(p)) for P, p in cls.items()}
                        allK = [x for P in Ks for x in Ks[P]]
                        if len(allK) != len(set(allK)):
                            bad.append(("GIdisj", S, L, k))
                        Hnc = sum(m for e, m in E.items() if e not in cyc_e)
                        Rsum = 0
                        for P, p in cls.items():
                            Gj = sum(ck[x] for x in Ks[P])
                            Rj = sum(m for e, m in E.items() if e not in cyc_e and e[:k] in Ks[P])
                            Rsum += Rj
                            if Gj != sum(E[per_word(P, f, L)] for f in range(p)) + (Rj if not MUT else 0):
                                bad.append(("GI1", S, L, k))
                        if info["Dp"] != Hnc - Rsum:
                            bad.append(("GI3", S, L, k))
    # planted words (larger, four letters), both thresholds; MK at the low threshold
    rng = random.Random(22506)
    nplant = 0
    nmk = 0
    ndup = 0
    for t in range(300 if not QUICK else 80):
        L = rng.choice([10, 12, 16, 20])
        thr = rng.choice([pR(L), pHi(L)])
        p = rng.randint(1, max(1, thr))
        P = rword(rng, p)
        if not primitive(P):
            continue
        r = rng.randint(L - 1, L + 3 * p + 6)
        S = rword(rng, rng.randint(L, 4 * L)) + per_word(P, 0, r)
        if rng.random() < 0.4:
            p2 = rng.randint(1, max(1, thr))
            Q = rword(rng, p2)
            if primitive(Q):
                S += rword(rng, rng.randint(1, L)) + per_word(Q, 0, rng.randint(L - 1, L + 8))
        if not primitive(S):
            continue
        h = len(S)
        k = kS(h, L)
        info = class_facts(S, L, thr, k, need_c506=False)
        if info["J"] == 0 or not (info["gap"] and info["r6"]):
            continue
        nplant += 1
        ndup += any(c["nK"] < c["p"] for c in info["classes"].values())
        if info["P"] > h:
            bad.append(("ST4p", S, L))
        if thr == pR(L) and info["r1"]:
            nmk += 1
            if not info["mk"]:
                bad.append(("MK", S, L))
    check(B, not bad, "Lemmas ST(1), ST(2), FL, GI(1), GI(3), disjointness, ST(4) (%d bad; first %s)" % (len(bad), bad[:2]))
    check(B, ncase > (2000 if not QUICK else 1000) and ncls > 500 and st4 > 300 and nplant > (50 if not QUICK else 20) and nmk > (20 if not QUICK else 10),
          "exercised: %d (word, L, threshold) cases, %d classes, %d GI cases, %d planted, %d MK cases" % (ncase, ncls, st4, nplant, nmk))
    INFO["T2B"] = dict(cases=ncase, classes=ncls, gi_cases=st4, planted=nplant, mk=nmk, planted_with_dup_phase_kmers=ndup)


# ------------------------------------------------------------------ Lemma SC
def sc_err(Gs, ps, Ks, Dp, errs):
    h = Dp + sum(Gs)
    gh = [Fr(G, h) + e for G, e in zip(Gs, errs)]
    Z = 1 - sum(gh)
    if Z <= 0:
        return None
    hh = Fr(Dp) / Z
    return [abs((g * hh - K) / p - Fr(G - K, p)) for g, K, p, G in zip(gh, Ks, ps, Gs)]


def block_T2C():
    B = "T2C"
    # exact chain: (Omega + 1)/(50(1 - x)) with Omega <= 23 - 25x  =>  <= (24 - 25x)/(50(1 - x)) <= 24/50
    lim = 23 if not MUT else 24
    okm = True
    for i in range(0, 1001):
        x = Fr(i, 1000) * Fr(lim, 25)
        Om = lim - 25 * x
        okm &= (Om + 1) / (50 * (1 - x)) <= Fr(24, 50) if x < 1 else False
    check(B, okm, "Lemma SC chain: (Omega + 1)/(50(1 - x)) <= 24/50 on the boundary Omega = 23 - 25x, 0 <= x <= 23/25")
    rng = random.Random(22507)
    worst = Fr(0)
    nt = 0
    okall = True
    for t in range(2500 if not QUICK else 400):
        J = rng.randint(1, 3)
        ps = [rng.choice([1, 2, 3, 7, 50, 99, 249]) for _ in range(J)]
        P = sum(ps)
        Dp = rng.randint(max(1, P // 20), 3000 + P)
        slack = 23 - Fr(P, 2 * Dp)
        if slack <= 0:
            continue
        # choose G_j near the boundary for one class
        Gs = []
        for idx, p in enumerate(ps):
            gmax = int(slack * p * Dp / P)
            Gs.append(gmax if idx == 0 else rng.randint(p, max(p, gmax)))
        if any(Fr(G * P, p * Dp) + Fr(P, 2 * Dp) > 23 or G < p for G, p in zip(Gs, ps)):
            continue
        w = [rng.randint(0, 40) for _ in ps]
        Ks = [G - p * wj for G, p, wj in zip(Gs, ps, w)]
        h = Dp + sum(Gs)
        e = Fr(1, 50 * h)                         # worst: H = h
        for signs in itertools.product((-1, 1), repeat=J):
            ers = sc_err(Gs, ps, Ks, Dp, [s * p * e for s, p in zip(signs, ps)])
            nt += 1
            if ers is None:
                okall = False
                continue
            for d in ers:
                worst = max(worst, d)
                okall &= d <= Fr(24, 50)
    check(B, okall and nt > (2000 if not QUICK else 300), "Lemma SC: %d near-boundary instances at every sign pattern, H = h: max error %.5f <= 24/50" % (nt, float(worst)))
    # sharpness: with Omega well above 23 the worst-case error passes 1/2 (one class, p = 1)
    sharp = []
    for Om in (30, 60, 105):
        Dp = 200
        G = Om * Dp
        h = Dp + G
        e = Fr(1, 50 * h)
        ers = sc_err([G], [1], [G - 5], Dp, [e])
        sharp.append(float(ers[0]))
    check(B, sharp[0] > 0.5 and sharp[1] > 1, "without (R4): worst-case errors %s at Omega = 30, 60, 105 (D' = 200, H = h)" % [round(x, 3) for x in sharp])
    INFO["T2C"] = dict(instances=nt, worst=float(worst), sharp=sharp)


def block_T2D():
    B = "T2D"
    step = 1 if not QUICK else 9
    br, oknw = exact_range(50, "RR", step=step)
    bu, _ = exact_range(50, "XRU", step=7 if not QUICK else 37)
    cap = 6 * 10 ** 10 if not MUT else 5 * 10 ** 10
    check(B, br[0] < cap and br[1][:2] == (404, 1) and abs(float(br[0]) - 5.338e10) < 1e7,
          "SC'': exact max Need = %.6e at %s (< c_RR = 6e10)" % (float(br[0]), br[1]))
    check(B, oknw, "N L <= W and W >= H^3 on the exact range (XREP-R)")
    ratio = float(br[0] / bu[0])
    check(B, 1.6 < ratio < 1.63, "XREP-R / XREP' (with its rounding term) at the worst point: %.4f" % ratio)
    Wp = majorant_poly(50, "RR")
    G = majorant_scan(Wp, 400 if not QUICK else 120)
    km = max(G, key=lambda k: G[k])
    dom_ok = True
    for (L, j) in ((6400, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (10 ** 4, 2), (777, 6)):
        H = L * 2 ** j
        v, p = need(L, j, 50, "RR")
        u = Fr(math.ceil(math.log2(H) * 10 ** 6 + 1), 10 ** 6)
        dom_ok &= v <= 560000 * Wp.ev(p["k"], Fr(H), u) / Fr(H) ** 4
    check(B, dom_ok, "own majorant dominates the exact Need at 7 points with H >= 12800")
    check(B, G[km] < cap, "own majorant on 42 <= k <= 400: max %.4e at k = %d" % (float(G[km]), km))
    okdec, tot, worst = tail_check(Wp)
    check(B, okdec and tot < 1, "tail k > 400 (term expansion, a proof, not a sample): max theta (401/400)^deg = %.4f, sum at 400 = %.2e" % (worst, tot))
    INFO["T2D"] = dict(exact=(float(br[0]), br[1]), xru_sampled_every_7th_L=(float(bu[0]), bu[1]), ratio=ratio, majorant=(float(G[km]), km), tail=tot)


# ------------------------------------------------------------------ independent XREP-R oracle
def hierholzer(adj, start, total):
    adj = {u: list(v) for u, v in adj.items()}
    stack = [start]
    path = []
    while stack:
        u = stack[-1]
        if adj.get(u):
            stack.append(adj[u].pop())
        else:
            path.append(stack.pop())
    path.reverse()
    return path if len(path) == total + 1 else None


def oracle_xrep_r(S, L, H, mode, thr, D=50, M=4, seed=0, extra_cands=8):
    """one block of XREP-R (or XREP' when no run windows occur) on exact-oracle estimates: every estimate is
    its pattern's frequency plus s * tolerance with s in [-1, 1] chosen by mode, one fixed value per pattern
    and sample.  Returns (word or None, reason, stats)."""
    h = len(S)
    lam = L - 1
    k = min(klog(H), L // 2)
    ep = Fr(1, D * H)
    eT = Fr(1, 8 * H)
    rng = random.Random(seed * 7919 + len(mode))
    T2 = S * ((L + 2) // h + 3)
    ck = Counter(T2[x:x + k] for x in range(h))
    occ = defaultdict(list)
    for x in range(h):
        occ[T2[x:x + k]].append(x)
    runk = set()          # filled when classes are discovered (for adversarial winding modes)
    memo = {}
    st = dict(relay=0, reveal_passes=0, vertices=0, arrows=0, literal_relay=0)
    from_run = set()

    def sgn(key):
        if mode == "exact":
            return 0
        if mode == "hi":
            return 1
        if mode == "lo":
            return -1
        if mode == "advw":                      # push class sums up, everything else down
            return 1 if (key[0] == "rl" and key[1] in runk) else -1
        if mode == "advw2":
            return -1 if (key[0] == "rl" and key[1] in runk) else 1
        rr = random.Random(int.from_bytes(hashlib.sha256(repr((seed, mode, key)).encode()).digest()[:8], "big"))
        if mode == "alt":
            return rr.choice((-1, 1))
        return Fr(rr.randint(-4, 4), 4)

    def est(key, cnt, tol):
        if key not in memo:
            memo[key] = Fr(cnt, h) + sgn(key) * tol
            if key[0] == "rl":
                st["relay"] += 1
        return memo[key]

    # (a) count test: candidates are the k-mers of S plus some absent k-mers
    cands = sorted(ck)
    for _ in range(extra_cands):
        cands.append(rword(rng, k))
    rng.shuffle(cands)
    z = [Fr(ck.get(v, 0), h) + sgn(("ct", v)) * eT for v in cands]
    A = [i for i in range(len(cands)) if z[i] > 2 * eT]
    if not A:
        return None, "empty", st
    zmin = min(z[i] for i in A)
    v = cands[min(i for i in A if z[i] <= zmin + 2 * eT)]
    # (c) first reveal on columns k..L-2
    Vw = list(v)
    for o in range(k, L - 1):
        best = None
        for b in LET:
            c = sum(1 for y in occ.get(v, ()) if T2[y + o] == b)
            e = est(("rv", v, o, b), c, ep)
            if best is None or e > best[0] or (e == best[0] and False):
                best = (e, b)
        Vw.append(best[1])
    st["reveal_passes"] += 1
    F0 = "".join(Vw)
    cap = 2 * H
    order = [F0]
    seen = {F0: 0}
    classes = {}
    arrows = []           # (tail, b, estimate, kind)
    over = False

    def insert(F):
        nonlocal over
        if F in seen:
            return
        if len(order) >= cap:
            over = True
            return
        seen[F] = len(order)
        order.append(F)

    i = 0
    while i < len(order) and not over:
        F = order[i]
        i += 1
        p = smallest_period(F, thr) if thr >= 1 else None
        if p:
            Pc = least_rot(F[:p])
            phi = (Pc + Pc).index(F[:p])
            if Pc not in classes:
                classes[Pc] = p
                for f in range(p):
                    runk.add(per_word(Pc, f, k))
                for f in range(p):
                    insert(per_word(Pc, f, lam))
            kap = per_word(Pc, phi + lam - k, k)
            nxt = Pc[(phi + lam) % p]
            for b in LET:
                if b == nxt:
                    continue
                c = sum(1 for y in occ.get(kap, ()) if T2[y + k] == b)
                x = est(("rv", kap, k, b), c, ep)
                if x > 2 * ep:
                    arrows.append((F, b, x, "brk"))
                    from_run.add(F[1:] + b)
                    insert(F[1:] + b)
            st["reveal_passes"] += 1
        else:
            r = [est(("rl", F[s:s + k]), ck.get(F[s:s + k], 0), ep) for s in range(L - k)]
            # relay passes of an implementation that copies the parent's array and has none for a run parent
            st["literal_relay"] += (L - k) if (F == F0 or F in from_run) else 1
            mn = min(r)
            q = next(s for s in range(L - k) if r[s] <= mn + 2 * ep)
            kap = F[q:q + k]
            o = L - 1 - q
            for b in LET:
                c = sum(1 for y in occ.get(kap, ()) if T2[y + o] == b)
                x = est(("rv", kap, o, b), c, ep)
                if x > 2 * ep:
                    arrows.append((F, b, x, "nr"))
                    insert(F[1:] + b)
            st["reveal_passes"] += 1
    st["vertices"] = len(order)
    st["arrows"] = len(arrows)
    st["k"] = k
    if over:
        return None, "vertex cap", st
    if not arrows:
        return None, "no arrows", st
    cnts = counts_from_estimates([a[2] for a in arrows], M)
    if max(cnts) > M:
        return None, "count above M", st
    mult = Counter()
    for (t, b, _, _), c in zip(arrows, cnts):
        mult[(t, t[1:] + b)] += c
    werr = []
    if classes:
        Hnc = sum(cnts)
        Rtot = 0
        data = {}
        for Pc, p in classes.items():
            verts = [per_word(Pc, f, lam) for f in range(p)]
            vix = {w: f for f, w in enumerate(verts)}
            beta = [0] * p
            epsn = [0] * p
            for (t, b, _, kind), c in zip(arrows, cnts):
                if kind == "brk" and t in vix:
                    beta[vix[t]] += c
                hd = t[1:] + b
                if kind == "nr" and hd in vix:
                    epsn[vix[hd]] += c
            if sum(beta) != sum(epsn):
                return None, "flow", st
            Dl = [0] * p
            for f in range(1, p):
                Dl[f] = Dl[f - 1] + epsn[f] - beta[f]
            Kj = set(per_word(Pc, f, k) for f in range(p))
            Rj = sum(c for (t, _, _, _), c in zip(arrows, cnts) if t[:k] in Kj)
            gj = sum(est(("rl", x), ck.get(x, 0), ep) for x in Kj)
            Rtot += Rj
            data[Pc] = (p, verts, Dl, Rj, gj)
        Dp = Hnc - Rtot
        Z = 1 - sum(d[4] for d in data.values())
        if Dp <= 0 or Z <= 0:
            return None, "D' or Z", st
        hh = Fr(Dp) / Z
        for Pc, (p, verts, Dl, Rj, gj) in data.items():
            wv = (gj * hh - sum(Dl) - Rj) / p
            w = math.floor(wv + Fr(1, 2))
            werr.append(abs(wv - w))
            for f in range(p):
                a = w + Dl[f]
                if a < 0:
                    return None, "negative", st
                if a > 0:
                    mult[(verts[f], verts[(f + 1) % p])] += a
    st["werr"] = max(werr) if werr else 0
    tot = sum(mult.values())
    if not (L < tot <= H):
        return None, "length", st
    indeg = Counter()
    outdeg = Counter()
    adj = defaultdict(list)
    for (t, hd), m in sorted(mult.items()):
        if m > 0:
            outdeg[t] += m
            indeg[hd] += m
            adj[t].extend([hd] * m)
    if any(indeg[x] != outdeg[x] for x in set(indeg) | set(outdeg)):
        return None, "unbalanced", st
    path = hierholzer(adj, F0, tot)
    if path is None:
        return None, "disconnected", st
    word = "".join(u[0] for u in path[:-1])
    return least_rot(word), "ok", st


def scales_for(h, L, n=2):
    H = 2 * L
    while H < h:
        H *= 2
    return [H * 2 ** i for i in range(n)]


def gen_member(rng, L, shape):
    base = rword(rng, rng.randint(5 * L, 9 * L))
    cut = rng.randint(L, 2 * L)
    pl = pR(L)
    if shape == 0:
        mid = "T" * (L + rng.randint(0, 5))
    elif shape == 1:
        mid = per_word("GT", 0, L + rng.randint(1, 7))
    elif shape == 2:
        mid = "C" * (L + rng.randint(10, 4 * L))                  # run windows far above M
    elif shape == 3:
        P = rword(rng, max(1, pl))
        mid = per_word(P, 0, L - 1 + rng.randint(pl, 3 * pl + 1))
    elif shape == 4:
        mid = "A" * (L + rng.randint(0, 3)) + rword(rng, L + 2) + per_word("CGT", 0, L + rng.randint(1, 6))
    elif shape == 5:
        R = base[:L + 3]
        mid = "G" * (L + 2) + rword(rng, L) + R                    # run next to an exact repeat
    else:
        mid = rword(rng, L) + base[:L + 5]                        # no run: XREP' path
    return base[:cut] + mid + base[cut:]


def dominant_member(rng, L, D_target):
    """a genome that is mostly one homopolymer run, with D' about D_target, Omega + 1/(2D') <= 23."""
    k_guess = None
    for _ in range(400):
        tail = rword(rng, D_target)
        if "AAA" in tail or tail[0] == "A" or tail[-1] == "A":
            continue
        # choose run length r with G = r - k + 1 and Omega = G/D' <= 23 - 1/(2D')
        for r in range(23 * D_target, 2 * L, -1):
            S = "A" * r + tail
            h = len(S)
            k = kS(h, L)
            G = r - k + 1
            Dp = h - G
            if Fr(G, Dp) + Fr(1, 2 * Dp) <= 23:
                return S
    return None


def adversarial_work(L, H, seed=1):
    """control flow of XREP-R's exploration on an input whose estimates (chosen by the input's reads) make every
    run vertex record its breaking arrows and walk each non-run vertex one letter towards the next period class.
    Returns (vertices, relay estimates with the per-class memo, relay passes when a run vertex's child has no
    array to copy)."""
    rng = random.Random(seed)
    k = min(klog(H), L // 2)
    lam = L - 1
    tau = pR(L)
    cap = 2 * H
    targets = []
    while len(targets) < 50:
        P = rword(rng, tau)
        if primitive(P):
            targets.append(P)
    F0 = rword(rng, lam)
    order = [F0]
    state = {F0: (0, 0)}               # vertex -> (target index, letters of the target already appended)
    seen = {F0}
    classes = {}
    memo_relay = lam - k + 1           # F_0's array
    literal = lam - k + 1
    from_run = set()
    i = 0
    while i < len(order) and len(order) < cap:
        F = order[i]
        i += 1
        p = smallest_period(F, tau)
        if p:
            Pc = least_rot(F[:p])
            phi = (Pc + Pc).index(F[:p])
            if Pc not in classes:
                classes[Pc] = True
                memo_relay += p                 # the class's phase k-mers, once
                for f in range(p):
                    w = per_word(Pc, f, lam)
                    if w not in seen:
                        seen.add(w)
                        order.append(w)
                first = True
            else:
                first = False
            nxt = Pc[(phi + lam) % p]
            for b in LET:
                if b == nxt:
                    continue
                c = F[1:] + b
                if c in seen:
                    continue
                seen.add(c)
                order.append(c)
                from_run.add(c)
                if first:
                    state[c] = (len(classes), 0)   # one child walks to the next class
                    first = False
                else:
                    state[c] = None                # the others record no arrow
        else:
            memo_relay += 1
            literal += (lam - k + 1) if F in from_run else 1
            stv = state.get(F)
            if stv is None:
                continue
            ti, n = stv
            T = targets[ti % len(targets)]
            b = T[n % len(T)]
            c = F[1:] + b
            if c not in seen:
                seen.add(c)
                order.append(c)
                state[c] = (ti, n + 1)
    return len(order), memo_relay, literal, len(classes)


def block_T2E():
    B = "T2E"
    rng = random.Random(22508)
    modes = ("exact", "hi", "lo", "alt", "rand", "advw", "advw2")
    runs = good = 0
    fails = []
    shapes = Counter()
    maxw = Fr(0)
    work_ok = True
    vmax = Fr(0)
    litmax = Fr(0)
    Ls = (16, 24, 32) if not QUICK else (16,)
    for L in Ls:
        for shape in range(7):
            got = tries = 0
            while got < (2 if not QUICK else 1) and tries < 150:
                tries += 1
                S = gen_member(rng, L, shape)
                if not primitive(S):
                    continue
                h = len(S)
                info = class_facts(S, L, pR(L), kS(h, L))
                if not info["member"] or (shape == 6) != (info["J"] == 0):
                    continue
                if shape == 2 and info["maxrun"] <= 4:
                    continue
                got += 1
                shapes[shape] += 1
                for H in scales_for(h, L):
                    for mode in modes:
                        out, why, st = oracle_xrep_r(S, L, H, mode, pR(L), seed=runs)
                        runs += 1
                        if out == least_rot(S):
                            good += 1
                        else:
                            fails.append((L, shape, H, mode, why))
                        maxw = max(maxw, st.get("werr", 0))
                        vmax = max(vmax, Fr(st["vertices"], h))
                        work_ok &= st["relay"] <= (L - st["k"]) + st["vertices"] and st["reveal_passes"] <= st["vertices"] + 1
                        litmax = max(litmax, Fr(st["literal_relay"], (L - st["k"]) + st["vertices"]))
    check(B, not fails and len(shapes) == 7, "independent XREP-R oracle on small members: %d/%d runs return canon(S), 7 modes incl. adversarial winding (first failure %s)" % (good, runs, fails[:1]))
    check(B, vmax <= 2 and work_ok, "members: discovered vertices <= 2h (max %.3f h); relay estimates <= (L - k) + vertices; reveal passes <= vertices + 1" % float(vmax))
    # near-boundary dominance members: Omega + 1/(2D') close to 23, adversarial winding modes at H >= h
    nb = 0
    nbgood = 0
    nbw = Fr(0)
    for (L, Dt) in ((12, 26), (12, 32), (16, 40)) if not QUICK else ((12, 26),):
        for _ in range(6):
            S = dominant_member(rng, L, Dt)
            if S is None or not primitive(S):
                continue
            h = len(S)
            info = class_facts(S, L, pR(L), kS(h, L))
            if not info["member"]:
                continue
            for H in scales_for(h, L, 1):
                for mode in ("advw", "advw2", "hi", "lo"):
                    out, why, st = oracle_xrep_r(S, L, H, mode, pR(L), seed=nb)
                    nb += 1
                    nbgood += out == least_rot(S)
                    nbw = max(nbw, st.get("werr", 0))
            break
    check(B, nb > 0 and nbgood == nb, "near-boundary dominance members (Omega + 1/(2D') <= 23 tight): %d/%d adversarial runs exact, max winding error %.3f" % (nbgood, nb, float(nbw)))
    # beyond the boundary the adversarial winding mode misreads
    L = 12
    S = "A" * 1400 + "CGTCAGCTGACGTTGCAGTC"
    h = len(S)
    info = class_facts(S, L, pR(L), kS(h, L))
    H = scales_for(h, L, 1)[0]
    out, why, st = oracle_xrep_r(S, L, H, "advw", pR(L))
    mis = (out != least_rot(S))
    if MUT:
        mis = not mis
    check(B, (not info["dom"]) and info["c506"] and mis, "a C_506 genome with Omega = %.1f (fails (R4)) is misread in the adversarial winding mode (%s, error %.2f)" % (float(info["Omega"] or 0), why, float(st.get("werr", 0))))
    # worst-case work (finding R-PR-1): relay passes per vertex when a run vertex's child has no array to copy
    advs = []
    okadv = True
    for (L, H) in ((400, 800), (1000, 2000)) if not QUICK else ((400, 800),):
        nv, mem, lit, ncl = adversarial_work(L, H)
        budget = L + 2 * H + 1
        advs.append((L, H, nv, ncl, mem, lit, round(lit / budget, 1)))
        okadv &= mem <= budget and (lit > 20 * budget if not MUT else lit <= budget)
    check(B, okadv, "worst-case relay work: with per-class memo within (L + V + 1); without it %s times the budget" % [a[-1] for a in advs])
    # XREP' path on the U-free words at L = 3 (code path only, below L >= 400)
    okU = True
    nU = 0
    for S in ("ACACAGAG", "ACACGCGC", "AGAGCGCG"):
        for H in (12, 24):
            for mode in ("exact", "hi", "lo", "alt", "rand"):
                out, why, st = oracle_xrep_r(S, 3, H, mode, pR(3), seed=nU)
                nU += 1
                okU &= out == least_rot(S)
                out2, _, _ = oracle_xrep_r(S, 3, H, mode, pR(3), D=4 * 4 + 2, seed=nU)
                okU &= out2 == least_rot(S)          # the sharper D = 18 also works here
    check(B, okU, "XREP' path: ACACAGAG, ACACGCGC, AGAGCGCG rebuilt in all %d runs (D = 50 and D = 18)" % nU)
    # non-members: caps and work counters hold on every input
    ncap = 0
    okcap = True
    reasons = Counter()
    for t in range(40 if not QUICK else 10):
        L = rng.choice((12, 16, 24))
        kind = t % 4
        if kind == 0:
            S = rword(rng, rng.randint(L + 2, 6 * L))
        elif kind == 1:
            S = "".join(rng.choice("AC") for _ in range(rng.randint(L + 2, 5 * L)))
        elif kind == 2:          # medium + long stretch of one class (GAP fails)
            S = rword(rng, 3 * L) + "A" * (L + 2) + rword(rng, 2 * L) + "A" * (L // 2 + 2) + rword(rng, L)
        else:                    # two long stretches of one class with equal left contexts
            ctx = rword(rng, L)
            S = ctx + "T" * (L + 1) + rword(rng, 2 * L) + ctx + "T" * (L + 3) + rword(rng, L)
        if not primitive(S):
            continue
        h = len(S)
        for H in scales_for(h, L, 1) + [max(2 * L, (h // 2 // L) * L)]:
            out, why, st = oracle_xrep_r(S, L, H, "rand", pR(L), seed=t)
            ncap += 1
            reasons[why] += 1
            okcap &= st["vertices"] <= 2 * H and st["relay"] <= (L - st.get("k", 0)) + st["vertices"] + 0 and st["reveal_passes"] <= st["vertices"] + 1
    check(B, okcap and ncap > 20, "non-members: %d runs within the vertex cap and the per-vertex work counters" % ncap)
    INFO["T2E"] = dict(adversarial_work=advs, literal_relay_over_budget_max=float(litmax), runs=runs, good=good, shapes=dict(shapes), max_werr=float(maxw), boundary_runs=nb, boundary_werr=float(nbw),
                       nonmember_reasons=dict(reasons))


# ------------------------------------------------------------------ members and witnesses at L = 1000
def words_L1000():
    rng = random.Random(50631)
    base = rword(rng, 4000)
    M1 = base[:2000] + "A" * 1002 + base[2000:]
    rng = random.Random(50632)
    base = rword(rng, 4800)
    M2 = base[:2400] + per_word("ACG", 0, 1200) + base[2400:]
    rng = random.Random(50633)
    base = rword(rng, 9950)
    while True:
        P = rword(rng, 150)
        if primitive(P):
            break
    M3 = base[:2000] + "A" * 1002 + base[2000:6000] + per_word(P, 0, 1050) + base[6000:]
    rng = random.Random(50641)
    base = rword(rng, 7000)
    MED = base[:2000] + "A" * 1002 + base[2000:5000] + "A" * 600 + base[5000:]
    rng = random.Random(50642)
    base = rword(rng, 4000)
    while True:
        P2 = rword(rng, 300)
        if primitive(P2):
            break
    HIGHP = base[:2000] + per_word(P2, 0, 1100) + base[2000:]
    rng = random.Random(50643)
    DOM = "A" * 4990 + "C" + rword(rng, 9)
    return dict(M1=M1, M2=M2, M3=M3, MED=MED, HIGHP=HIGHP, DOM=DOM)


def block_T2F(W):
    B = "T2F"
    L = 1000
    table = dict(M1=(5002, 38, 4036, 0.239, 5), M2=(6000, 38, 4836, 0.241, 68), M3=(12002, 42, 10032, 14.46, 4))
    rows = {}
    okall = True
    for name in ("M1", "M2", "M3"):
        S = W[name]
        h = len(S)
        k = kS(h, L)
        info = class_facts(S, L, pR(L), k)
        exp = table[name]
        okrow = (h == exp[0] and k == exp[1] and info["Dp"] == exp[2] and abs(float(info["Omega"]) - exp[3]) < 5e-3
                 and info["maxrun"] == exp[4])
        mem = info["member"] and info["c506"] is True and not info["krmu"]
        if MUT and name == "M2":
            mem = mem and info["maxrun"] <= 4
        check(B, mem, "%s: in H_RR(1000) (C_506 by compacted BEST; (R1)-(R6)) and fails (KRmu)" % name)
        check(B, okrow, "%s: table values h, k_S, D', Omega, largest run-window count" % name)
        rows[name] = dict(h=h, kS=k, J=info["J"], P=info["P"], Dp=info["Dp"], Omega=round(float(info["Omega"]), 4),
                          maxrun=info["maxrun"], cstar=info["cstar"], gcd_nc=info["gcd_nc"],
                          classes={P[:6]: (c["p"], c["longs"], c["G"]) for P, c in info["classes"].items()})
    if not QUICK:
        for name, mode in (("M1", "advw"), ("M2", "hi"), ("M3", "advw2")):
            S = W[name]
            h = len(S)
            H = scales_for(h, L, 1)[0]
            out, why, st = oracle_xrep_r(S, L, H, mode, pR(L), seed=3, extra_cands=2)
            ok1 = out == least_rot(S) and st["vertices"] <= 2 * h
            check(B, ok1, "%s: independent oracle (%s, H = %d) returns canon(S) [%s, %d vertices, winding error %.3f]" % (name, mode, H, why, st["vertices"], float(st.get("werr", 0))))
            rows[name]["oracle"] = (mode, why, st["vertices"], round(float(st.get("werr", 0)), 4))
    INFO["T2F"] = rows


def block_T2G(W):
    B = "T2G"
    L = 1000
    out = {}
    S = W["MED"]
    h = len(S)
    info = class_facts(S, L, pR(L), kS(h, L))
    check(B, info["c506"] is True and not info["gap"] and not info["member"], "MED: in C_506(1000), GAP fails, outside H_RR")
    H = scales_for(h, L, 1)[0]
    kalg = min(klog(H), L // 2)
    T2 = S + S[:L + 2]
    ends = sum(1 for x in range(h) if T2[x:x + kalg] == "A" * kalg and T2[x + kalg] != "A")
    E = spectrum(S, L)
    brk = sum(m for e, m in E.items() if e[:-1] == "A" * (L - 1) and e[-1] != "A")
    check(B, (ends, brk) == (2, 1) if not MUT else (ends, brk) == (1, 1), "MED: end pattern counts %d stretch ends, true breaking arrows %d" % (ends, brk))
    res = []
    if not QUICK:
        for mode in ("exact", "hi", "lo", "rand"):
            o, why, st = oracle_xrep_r(S, L, H, mode, pR(L), seed=5, extra_cands=2)
            res.append((mode, why, o is None))
    out["MED"] = (h, info["classes"]["A"]["rs"], res)
    check(B, all(r[2] for r in res), "MED: refused (no word) in every mode tried: %s" % res)
    S = W["HIGHP"]
    h = len(S)
    lo = class_facts(S, L, pR(L), kS(h, L))
    hi = class_facts(S, L, pHi(L), kS(h, L))
    check(B, lo["c506"] is True and not lo["r1"] and lo["J"] == 0 and hi["member"] and hi["r7"] and hi["J"] == 1,
          "HIGH-P: in C_506, fails (R1) at p_R with no run class; in H_RR+(1000) with (R7)")
    S = W["DOM"]
    h = len(S)
    info = class_facts(S, L, pR(L), kS(h, L))
    check(B, info["c506"] is True and info["gap"] and not info["dom"] and not info["member"] and abs(float(info["Omega"]) - 105.38) < 0.01,
          "DOM: in C_506, GAP holds, (R4) fails (Omega = %.2f), so outside H_RR: a wrong word there is allowed" % float(info["Omega"]))
    if not QUICK:
        o, why, st = oracle_xrep_r(S, L, scales_for(h, L, 1)[0], "advw", pR(L), seed=6, extra_cands=2)
        out["DOM"] = (why, o is not None and o != least_rot(S), round(float(st.get("werr", 0)), 3))
        check(B, o != least_rot(S), "DOM: misread at adversarial winding estimates (%s, wrong word %s)" % (why, out["DOM"][1]))
    INFO["T2G"] = out


def main():
    blocks = [("T1F", block_T1F), ("T1U", block_T1U), ("T1C", block_T1C), ("T2A", block_T2A), ("T2B", block_T2B),
              ("T2C", block_T2C), ("T2D", block_T2D), ("T2E", block_T2E)]
    W = words_L1000()
    blocks += [("T2F", lambda: block_T2F(W)), ("T2G", lambda: block_T2G(W))]
    caught = 0
    for name, fn in blocks:
        before = len(FAILS)
        try:
            fn()
        except Exception as ex:
            FAILS.append((name, "exception %r" % (ex,)))
        if len(FAILS) > before:
            caught += 1
        print("  [%s] done (%d checks so far)" % (name, N_OK[0]), flush=True)
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (caught, len(blocks)))
        for f in FAILS[:30]:
            print("   ", f[0], f[1][:200])
        sys.exit(1)
    if FAILS:
        for f in FAILS:
            print("FAIL [%s] %s" % f)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (N_OK[0], len(blocks), " ".join(n for n, _ in blocks)))
    for key in sorted(INFO):
        print("  %s: %s" % (key, str(INFO[key])[:900]))
    sys.exit(0)


if __name__ == "__main__":
    main()
