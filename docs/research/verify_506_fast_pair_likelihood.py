#!/usr/bin/env python3
"""Verifier for fast-pair-likelihood-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  Prints a line starting "OK:"
on success and exits 1 on any failure.  `--mutate` replaces four proved
claims by false (stronger) variants; the run must then print FAILED and
exit 1.

Sections (see the note, section 8):
  [A] identities and constants: the per-position Bhattacharyya coefficient
      beta = (1 + sqrt 57)/30 of two different letters through the channel;
      the per-position likelihood-ratio mean E_x[K(Y|z)/K(Y|x)] = 1 (exact);
      Lemma RC's arithmetic at M = 8 (rational bounds on e^{-4}, e^4, and
      the bracket <= e^{-D/2} for 0 < D <= 0.2 on a grid plus the
      closed-form argument); Theorem ELL(2)'s arithmetic with Lemma LC
      (rational lower bound on ln 2, 3 <= t < 400, k <= 16).
  [B] the block-collision law P_{l,e}(j) = Pr[Bin(l-j,1/20)+Bin(j,59/60)<=e]
      against brute-force enumeration of all 4^l block reads (exact
      Fractions, l <= 5, every j, e).
  [C] Lemma LOC (localization): exact probability over all 4^L reads
      (L = 4, 5) that the windows outside the rho-ball of the source carry
      more than eta times the source's own term, against the bound
      eta^{-1/2} sum sqrt(c_z/c_x) beta^{D(x,z)}, and the averaged form.
  [D] Lemma RC (robust clipped contest): E_S e^{-psi/2} against the bound
      sqrt(1+eta) BC + 2 H^2 e^{-M/2}/(1-e^{-M/2})^2 + e^{M/2} q_S(Bad) on
      random pairs of laws with random one-sided approximations.
  [E] Theorem ELL(1) (exactness): the pigeonhole block filter finds every
      window within distance s(e+1)-1 of the read (also on adversarial
      reads with planted mismatch patterns), and q_T/(1+eta) <= q~_T <= q_T
      in exact integer arithmetic on random, one-C, de Bruijn (Theorem P),
      cluster and tandem words, for reads from the truth, from the other
      word, and uniform reads (which mostly go to the exact fallback).
  [F] Theorem ELL(3) (cost certificate, numerical check of the formula):
      the computed certificate tau_T^U is at least the Monte Carlo mean of
      the operation count (with a statistical margin), and the
      deterministic cap holds on every read.  Repair R-FPL-7: 200 reads
      with a 4-standard-error margin cannot certify the formula (the
      fallback cost W L makes the spread heavy; in 8 of the 57 printed rows
      the mean exceeds tau).  The bound E ops <= tau is confirmed by exact
      enumeration over all 4^L reads in the audit checker
      verify_506_fast_pair_likelihood_audit.py, section [EXP].  This
      verifier finds the cluster lists by brute force and never builds the
      dictionary (P4); the audit checker's [EQ] and [EXP] cover it.
  [G] families: one-C pairs (tau <= 4L + 2s + 1 + fallback term, exact
      certificate), the cluster family (observed cost >= the lower bound
      (1 - err) (L - s_m) m of Proposition CL), and the ratios tau/L printed
      for random, de Bruijn and tandem words (numerical).
  Mutations (--mutate): completeness claimed at radius s(e+1) instead of
  s(e+1)-1 [E]; beta replaced by 1/10 in Lemma LOC [C]; Lemma RC without
  the sqrt(1+eta) factor and with e^{M/2} replaced by 1 [D]; the one-C
  certificate claimed as tau <= 2L [G].
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

MUTATE = "--mutate" in sys.argv[1:]
CHECKS = 0
FAILS = []
AL = "ACGT"
RNG = random.Random(506)


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)


def ham(a, b):
    return sum(1 for u, v in zip(a, b) if u != v)


def windows(w, L):
    h = len(w)
    ww = w + w[: L - 1] if L > 1 else w
    while len(ww) < h + L - 1:
        ww += w
    return [ww[i:i + L] for i in range(h)]


def counts(w, L):
    c = {}
    for x in windows(w, L):
        c[x] = c.get(x, 0) + 1
    return c


def noisy(x, rng):
    out = []
    for a in x:
        if rng.random() < 1 / 20:
            out.append(rng.choice([b for b in AL if b != a]))
        else:
            out.append(a)
    return "".join(out)


# ----------------------------------------------------------------- [A]
def section_A():
    # per-position Bhattacharyya of K(.|a), K(.|b), a != b
    Ka = {y: (Fr(57, 60) if y == "A" else Fr(1, 60)) for y in AL}
    Kb = {y: (Fr(57, 60) if y == "C" else Fr(1, 60)) for y in AL}
    bc = sum(math.sqrt(Ka[y] * Kb[y]) for y in AL)
    beta = (1 + math.sqrt(57)) / 30
    check(abs(bc - beta) < 1e-15, "[A] beta identity")
    # exact form: (30 beta - 1)^2 = 57 and sum sqrt = 2 sqrt(57)/60 + 2/60
    check(Fr(57, 60) * Fr(1, 60) * 4 == Fr(57, 900), "[A] beta exact form")
    # likelihood-ratio mean is exactly 1 per differing position
    m = sum(Ka[y] * (Kb[y] / Ka[y]) for y in AL)
    check(m == 1, "[A] ratio mean 1")
    # Lemma RC arithmetic at M = 8 with rational bounds on e^{-4}
    em4_hi = Fr(184, 10000)   # e^{-4} = 0.0183156...
    em4_lo = Fr(183, 10000)
    check(math.exp(-4) < float(em4_hi) and math.exp(-4) > float(em4_lo), "[A] e^-4 bracket")
    t2 = 2 * em4_hi / (1 - em4_hi) ** 2
    check(t2 <= Fr(383, 10000), "[A] RC clipping term <= 0.0383")
    e4_hi = Fr(546, 10)       # e^4 = 54.598...
    check(math.exp(4) < float(e4_hi), "[A] e^4 <= 54.6")
    # bracket (1 + D/4) e^{-D} + 0.038 D + 54.6 (D/500) <= e^{-D/2}, 0 < D <= 0.2
    for i in range(1, 2001):
        D = 0.2 * i / 2000
        lhs = (1 + D / 4) * math.exp(-D) + 0.0383 * D + 54.6 * D / 500
        check(lhs <= math.exp(-D / 2) - 1e-12 * 0, "[A] RC bracket D=%g" % D)
    # closed form: (1+D/4)(1-D+D^2/2) + 0.1472 D <= 1 - D/2  iff  D <= 0.2056 (for D>0)
    # coefficient check: (1+D/4)(1-D+D^2/2) = 1 - 3D/4 + (1/2 - 1/4) D^2 + D^3/8
    # so need (1/4) D^2 + D^3/8 <= (3/4 - 1/2 - 0.1472) D = 0.1028 D
    D = Fr(1, 5)
    check(Fr(1, 4) * D ** 2 + D ** 3 / 8 <= Fr(1025, 10000) * D, "[A] RC closed form at D=0.2")
    # Theorem ELL(2): e^{1/4} exp(-(3/4) n2 D) <= delta/(4k) using Lemma LC:
    # n2 D >= C (t-2) ln2 / 4 - D/2, D <= 1e-3; need (3/4) n2 D >= t ln2 + ln(4k) + 1/4
    ln2_lo = Fr(6931, 10000)
    ln2_hi = Fr(6932, 10000)
    ln64_hi = Fr(41590, 10000)  # ln 64 = 4.1588...
    check(math.log(64) < float(ln64_hi), "[A] ln 64 bound")
    C = Fr(3 * 10 ** 14)
    for t in range(3, 400):
        lhs = Fr(3, 4) * (C * (t - 2) * ln2_lo / 4 - Fr(1, 2000))
        rhs = t * ln2_hi + ln64_hi + Fr(1, 4)
        check(lhs >= rhs, "[A] ELL(2) arithmetic t=%d" % t)
    # Delta choice: |T| 57^{-(Delta+1)} <= eta with eta = (49/225)/lcm^2 gives
    # Delta + 1 <= log_57(|T| 225 lcm^2/49) + 1 <= log_57(4.6 B^5) + 1
    for B in [10 ** 3, 10 ** 9, 10 ** 30]:
        T = B
        eta = Fr(49, 225) / Fr(B) ** 4
        d = 0
        while Fr(T) / Fr(57) ** (d + 1) > eta:
            d += 1
        check(57 ** d <= Fr(46, 10) * B ** 5, "[A] Delta bound B=%d" % B)
    # Lemma LOC consequence: rho = ceil(5.58 ln B + 5.78) gives
    # sqrt(2/D_lb) * B * beta^(rho+1) <= D_lb/1000 with D_lb = (98/225)/B^4
    beta = (1 + math.sqrt(57)) / 30
    for k in range(1, 200):
        B = 2.0 ** k
        rho = math.ceil(5.58 * math.log(B) + 5.78)
        Dlb = (98 / 225) / B ** 4
        lhs = math.log(math.sqrt(2 / Dlb)) + math.log(B) + (rho + 1) * math.log(beta)
        check(lhs <= math.log(Dlb / 1000) - 1e-9, "[A] LOC radius B=2^%d" % k)
    # deterministic cap: 2L + 4WL + W <= 7WL for W, L >= 1
    for W in range(1, 30):
        for L in range(1, 30):
            check(2 * L + 4 * W * L + W <= 7 * W * L, "[A] cap arithmetic")
    # Lemma CAP use: (2 ln 2 - 1) * 4 / 14 >= 0.11 (mu_pair >= 4L, T_max <= 14 B L)
    check((2 * Fr(6931, 10000) - 1) * 4 / 14 >= Fr(11, 100), "[A] abort exponent constant")
    # abort term of Corollary M-ELL: 7 sqrt(2 kappa) <= 1e-3 with kappa < 3.164e-9
    check(49 * 2 * Fr(3164, 10 ** 12) <= Fr(1, 10 ** 6), "[A] 7 sqrt(2 kappa) <= 1e-3")
    # localization radius, analytic form: 7/ln(1/beta) <= 5.58 and
    # ln(1000 sqrt2 (225/98)^1.5)/ln(1/beta) <= 6.78
    lb = -math.log((1 + math.sqrt(57)) / 30)
    check(7 / lb <= 5.58 and math.log(1000 * math.sqrt(2) * (225 / 98) ** 1.5) / lb <= 6.78, "[A] LOC radius closed form")


# ----------------------------------------------------------------- [B]
def P_block(l, j, e):
    """Pr[Bin(l-j,1/20) + Bin(j,59/60) <= e] exactly."""
    p1 = Fr(1, 20)
    p2 = Fr(59, 60)
    a = [Fr(math.comb(l - j, i)) * p1 ** i * (1 - p1) ** (l - j - i) for i in range(l - j + 1)]
    b = [Fr(math.comb(j, i)) * p2 ** i * (1 - p2) ** (j - i) for i in range(j + 1)]
    tot = Fr(0)
    for i, ai in enumerate(a):
        for k, bk in enumerate(b):
            if i + k <= e:
                tot += ai * bk
    return tot


def section_B():
    for l in range(1, 6):
        x = "A" * l
        for j in range(l + 1):
            z = "C" * j + "A" * (l - j)
            for e in range(l + 1):
                tot = Fr(0)
                for y in itertools.product(AL, repeat=l):
                    pr = Fr(1)
                    for a, yy in zip(x, y):
                        pr *= Fr(57, 60) if yy == a else Fr(1, 60)
                    if ham(z, y) <= e:
                        tot += pr
                check(tot == P_block(l, j, e), "[B] P_block l=%d j=%d e=%d" % (l, j, e))
    for l in range(1, 21):
        for e in range(0, l + 1):
            prev = None
            for j in range(l + 1):
                p = P_block(l, j, e)
                if prev is not None:
                    check(p <= prev, "[B] monotone in j l=%d e=%d j=%d" % (l, e, j))
                prev = p
                if j >= e:
                    check(p <= Fr(math.comb(j, j - e)) / Fr(60) ** (j - e), "[B] union bound l=%d e=%d j=%d" % (l, e, j))


# ----------------------------------------------------------------- [C]
def section_C():
    beta = (1 + math.sqrt(57)) / 30
    if MUTATE:
        beta = 0.1
    words = []
    for _ in range(14):
        h = RNG.randint(5, 12)
        words.append("".join(RNG.choice("ACG") for _ in range(h)))
    words += ["A" * 9 + "C", "A" * 6 + "CA" * 3, "ACAACAAAC"]
    worst = 0.0
    etas = (0.5, 0.05, 1e-3)
    for L in (4, 5):
        reads = ["".join(y) for y in itertools.product(AL, repeat=L)]
        for w in words:
            if len(w) < L:
                continue
            c = counts(w, L)
            X = list(c)
            K = {y: {z: c[z] * 57.0 ** (L - ham(z, y)) / 60.0 ** L for z in X} for y in reads}
            for rho in range(0, L):
                for eta in etas:
                    avg_lhs = 0.0
                    avg_rhs = 0.0
                    for x in X:
                        far = [z for z in X if ham(x, z) > rho]
                        bound = eta ** -0.5 * sum(math.sqrt(c[z] / c[x]) * beta ** ham(x, z) for z in far)
                        prob = 0.0
                        for y in reads:
                            Ky = K[y]
                            kx = Ky[x] / c[x]
                            tail = sum(Ky[z] for z in far)
                            if tail > eta * c[x] * kx * (1 + 1e-12):
                                prob += kx
                        check(prob <= bound * (1 + 1e-9) + 1e-15, "[C] LOC %s L=%d rho=%d eta=%g" % (w, L, rho, eta))
                        if bound > 0:
                            worst = max(worst, prob / bound)
                        avg_lhs += c[x] / len(w) * prob
                        avg_rhs += c[x] / len(w) * bound
                    univ = eta ** -0.5 * len(X) * beta ** (rho + 1)
                    check(avg_lhs <= avg_rhs * (1 + 1e-9) + 1e-15, "[C] LOC averaged")
                    check(avg_rhs <= univ * (1 + 1e-9) + 1e-15, "[C] LOC universal form")
    return worst


# ----------------------------------------------------------------- [D]
def section_D():
    M = 8.0
    for trial in range(600):
        N = RNG.randint(4, 30)
        qS = [RNG.random() + 0.01 for _ in range(N)]
        s = sum(qS)
        qS = [v / s for v in qS]
        eps = RNG.choice([1e-1, 1e-2, 1e-3])
        qg = [v * math.exp(eps * RNG.uniform(-1, 1)) for v in qS]
        if RNG.random() < 0.3:      # a few points where q_g << q_S
            for i in RNG.sample(range(N), min(2, N)):
                qg[i] = qS[i] * RNG.choice([1e-6, 1e-3, 0.1])
        s = sum(qg)
        qg = [v / s for v in qg]
        eta = RNG.choice([0.0, 1e-4, 1e-2, 0.3])
        bad = set(RNG.sample(range(N), RNG.randint(0, max(0, N // 5))))
        qtS, qtg = [], []
        for i in range(N):
            if i in bad:
                qtS.append(qS[i] * RNG.choice([0.0, 1e-9, 0.2]))
            else:
                qtS.append(qS[i] * RNG.uniform(1 / (1 + eta), 1.0))
            qtg.append(qg[i] * RNG.choice([1.0, RNG.random(), 0.0]))
        lhs = 0.0
        for i in range(N):
            a, b = qtS[i], qtg[i]
            if a == 0 and b == 0:
                psi = 0.0
            elif b == 0:
                psi = M
            elif a == 0:
                psi = -M
            else:
                psi = max(-M, min(M, math.log(a / b)))
            lhs += qS[i] * math.exp(-psi / 2)
        BC = sum(math.sqrt(qS[i] * qg[i]) for i in range(N))
        H2 = 1 - BC
        qbad = sum(qS[i] for i in bad if qtS[i] < qS[i] / (1 + eta))
        if MUTATE:
            rhs = BC + 2 * H2 * math.exp(-M / 2) / (1 - math.exp(-M / 2)) ** 2 + 1.0 * qbad
        else:
            rhs = math.sqrt(1 + eta) * BC + 2 * H2 * math.exp(-M / 2) / (1 - math.exp(-M / 2)) ** 2 + math.exp(M / 2) * qbad
        check(lhs <= rhs * (1 + 1e-12) + 1e-15, "[D] RC trial %d" % trial)
    # Lemma EX: deterministic eta-accuracy, exact failure probability for n2 <= 4 reads
    for trial in range(150):
        N = RNG.randint(2, 6)
        qS = [RNG.random() + 0.05 for _ in range(N)]
        s = sum(qS)
        qS = [v / s for v in qS]
        qg = [v * math.exp(0.3 * RNG.uniform(-1, 1)) for v in qS]
        s = sum(qg)
        qg = [v / s for v in qg]
        eta = RNG.choice([0.0, 0.01, 0.1])
        # adversarial for truth S: shrink q~_S by the full factor, keep q~_g = q_g
        lr = [math.log(qS[i] / (1 + eta)) - math.log(qg[i]) for i in range(N)]
        BC = sum(math.sqrt(qS[i] * qg[i]) for i in range(N))
        D = -math.log(BC)
        for n2 in range(1, 5):
            fail = 0.0
            for seq in itertools.product(range(N), repeat=n2):
                tot = sum(lr[i] for i in seq)
                if tot <= 0:
                    p = 1.0
                    for i in seq:
                        p *= qS[i]
                    fail += p
            bound = math.exp(-n2 * D) * (1 + eta) ** (n2 / 2)
            check(fail <= bound * (1 + 1e-12) + 1e-15, "[D] EX n2=%d trial %d" % (n2, trial))


# ----------------------------------------------------------------- ELL
class Index:
    """Per-word ELL structure: distinct windows, clusters, block patterns."""

    def __init__(self, w, L, l, e, Rcl, Delta):
        self.w = w
        self.L = L
        self.l = l
        self.s = L // l
        self.e = e
        self.Rcert = self.s * (e + 1) - 1
        self.Delta = Delta
        self.c = counts(w, L)
        self.X = sorted(self.c, key=lambda z: (-self.c[z], z))
        self.W = len(self.X)
        self.T = len(w)
        # greedy clusters by decreasing count
        centers = []
        assign = {}
        for z in self.X:
            if z in assign:
                continue
            centers.append(z)
            assign[z] = z
            for v in self.X:
                if v not in assign and ham(z, v) <= Rcl:
                    assign[v] = z
        self.centers = centers
        self.members = {c0: [z for z in self.X if assign[z] == c0] for c0 in centers}
        self.mu = {c0: sum(1 + ham(c0, z) for z in self.members[c0]) for c0 in centers}
        self.pats = {c0: [sorted(set(z[b * l:(b + 1) * l] for z in self.members[c0])) for b in range(self.s)]
                     for c0 in centers}

    def lst(self, b, v):
        l = self.l
        return [c0 for c0 in self.centers if any(ham(u, v) <= self.e for u in self.pats[c0][b])]

    def evaluate(self, y, radius_override=None):
        """Return (Qtilde, ops, fallback, F_windows) with Q = sum c 57^{L-d}."""
        L, l = self.L, self.l
        ops = L + self.s
        F = []
        seen = set()
        for b in range(self.s):
            lb = self.lst(b, y[b * l:(b + 1) * l])
            ops += len(lb)
            for c0 in lb:
                if c0 not in seen:
                    seen.add(c0)
                    F.append(c0)
        found = []
        for c0 in F:
            ops += L + self.mu[c0]
            found += self.members[c0]
        R = self.Rcert if radius_override is None else radius_override
        if not found:
            dmin = None
        else:
            dmin = min(ham(z, y) for z in found)
        if dmin is None or dmin + self.Delta > R:
            ops += self.W * L
            Q = sum(self.c[z] * 57 ** (L - ham(z, y)) for z in self.X)
            return Q, ops, True, set(found)
        Q = sum(self.c[z] * 57 ** (L - ham(z, y)) for z in found)
        return Q, ops, False, set(found)

    def Qexact(self, y):
        return sum(self.c[z] * 57 ** (self.L - ham(z, y)) for z in self.X)

    def tmax(self):
        return self.L + self.s + self.s * len(self.centers) + len(self.centers) * self.L + \
            sum(self.mu.values()) + self.W * self.L


_PB = {}


def Pb(l, j, e):
    key = (l, j, e)
    if key not in _PB:
        _PB[key] = float(P_block(l, j, e))
    return _PB[key]


_TAIL = {}


def tail_gt(L, D, r):
    """Pr[Bin(L-D,1/20) + Bin(D,59/60) > r] (float)."""
    key = (L, D, r)
    if key not in _TAIL:
        if r < 0:
            _TAIL[key] = 1.0
        else:
            p1, p2 = 1 / 20, 59 / 60
            a = [math.comb(L - D, i) * p1 ** i * (1 - p1) ** (L - D - i) for i in range(L - D + 1)]
            b = [math.comb(D, i) * p2 ** i * (1 - p2) ** (D - i) for i in range(D + 1)]
            le = 0.0
            for i, ai in enumerate(a):
                for k, bk in enumerate(b):
                    if i + k <= r:
                        le += ai * bk
            _TAIL[key] = max(0.0, 1.0 - le)
    return _TAIL[key]


def certificate(IT, U_counts, U_len):
    """tau_T^U of Theorem ELL(3)."""
    L, l, s, e = IT.L, IT.l, IT.s, IT.e
    tau = L + s
    fb = 0.0
    for x, cx in U_counts.items():
        px = cx / U_len
        inner = 0.0
        for c0 in IT.centers:
            pib = []
            for b in range(s):
                xb = x[b * l:(b + 1) * l]
                v = sum(Pb(l, ham(xb, u), e) for u in IT.pats[c0][b])
                pib.append(min(1.0, v))
            pi = min(1.0, sum(pib))
            inner += sum(pib) + pi * (L + IT.mu[c0])
        tau += px * inner
        dnear = min(ham(x, z) for z in IT.X)
        fb += px * tail_gt(L, dnear, IT.Rcert - IT.Delta)
    tau += fb * IT.W * L
    return tau, fb


def debruijn_binary(r):
    # standard de Bruijn sequence B(2, r) over {A, C}
    a = [0] * 2 * r
    seq = []

    def db(t, p):
        if t > r:
            if r % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)
    db(1, 1)
    return "".join("AC"[v] for v in seq)


def cluster_word(m, h):
    pos = [2 ** j - 1 for j in range(m)]
    w = ["A"] * h
    for p in pos:
        w[p] = "C"
    return "".join(w)


def tandem_word(rng, nseg, P, reps, extra=0):
    out = []
    for i in range(nseg):
        bias = i / max(1, nseg - 1)
        probs = [0.4 - 0.3 * bias, 0.2, 0.2, 0.2 + 0.3 * bias]
        u = "".join(rng.choices(AL, weights=probs, k=P))
        r = reps + (extra if i == nseg // 2 else 0)
        out.append(u * r)
    return "".join(out)


def make_pairs():
    rng = random.Random(7)
    pairs = []
    # random words (pairs differ by one inserted letter)
    for h in (60, 120):
        w = "".join(rng.choice(AL) for _ in range(h))
        g = w[: h // 2] + rng.choice(AL) + w[h // 2:]
        pairs.append(("random h=%d" % h, w, g, 24, 6))
    # one-C pairs
    for h in (40, 80):
        pairs.append(("one-C h=%d" % h, "A" * (h - 1) + "C", "A" * h + "C", 24, 6))
    # Theorem P: de Bruijn order 4 (p=16), L=16
    u = debruijn_binary(4)
    S3 = "T" + (u * 3)[1:]
    S4 = "T" + (u * 4)[1:]
    pairs.append(("deBruijn r=4 k=3/4", S3, S4, 16, 4))
    # cluster family m = 3 (C at 0,1,3), L = 24
    pairs.append(("cluster m=3 h=80", cluster_word(3, 80), cluster_word(3, 81), 24, 6))
    # tandem of random units, g with one extra unit
    S = tandem_word(random.Random(11), 4, 9, 4)
    g = tandem_word(random.Random(11), 4, 9, 4, extra=1)
    pairs.append(("tandem P=9", S, g, 24, 6))
    return pairs


def params_for(L, l, T):
    """Choose e and Delta for the small tests: eta = 1e-6."""
    eta = Fr(1, 10 ** 6)
    Delta = 0
    while Fr(T) / Fr(57) ** (Delta + 1) > eta:
        Delta += 1
    s = L // l
    # radius target: Delta + a margin so the own-truth fallback is rare
    target = Delta + 4
    e = max(0, -(-(target + 1) // s) - 1)
    return e, Delta, eta


def section_E_F_G():
    pairs = make_pairs()
    rng = random.Random(99)
    ratios = []
    for name, S, g, L, l in pairs:
        T0 = max(len(S), len(g))
        e, Delta, eta = params_for(L, l, T0)
        for Rcl in ((1, 3) if ("one-C" in name or "cluster" in name) else (0, 2)):
            IS = Index(S, L, l, e, Rcl, Delta)
            Ig = Index(g, L, l, e, Rcl, Delta)
            cS = counts(S, L)
            cg = counts(g, L)
            for (IT, Tname) in ((IS, "S"), (Ig, "g")):
                # [E] exactness on reads from S, from g, and uniform reads
                srcs = [(windows(S, L), "fromS"), (windows(g, L), "fromg")]
                for wins, lab in srcs:
                    for _ in range(60):
                        x = rng.choice(wins)
                        y = noisy(x, rng)
                        Q, ops, fbk, F = IT.evaluate(y)
                        Qx = IT.Qexact(y)
                        check(Q <= Qx, "[E] upper %s %s" % (name, lab))
                        check(Q * (1 + eta) >= Qx, "[E] eta-accuracy %s %s %s" % (name, Tname, lab))
                        # completeness at radius s(e+1)-1
                        for z in IT.X:
                            if ham(z, y) <= IT.Rcert:
                                check(z in F, "[E] pigeonhole completeness %s" % name)
                        check(ops <= IT.tmax(), "[E] deterministic cap")
                for _ in range(15):
                    y = "".join(rng.choice(AL) for _ in range(L))
                    Q, ops, fbk, F = IT.evaluate(y)
                    check(Q * (1 + eta) >= IT.Qexact(y) and Q <= IT.Qexact(y), "[E] uniform read")
                # adversarial planted reads: exactly k mismatches per block vs some window
                for _ in range(10):
                    x = rng.choice(IT.X)
                    k = IT.e if not MUTATE else IT.e + 1
                    y = list(x)
                    for b in range(IT.s):
                        for p in rng.sample(range(b * l, (b + 1) * l), min(l, k)):
                            y[p] = rng.choice([a for a in AL if a != x[p]])
                    y = "".join(y)
                    Q, ops, fbk, F = IT.evaluate(y)
                    radius = IT.Rcert if not MUTATE else IT.s * (IT.e + 1)
                    if ham(x, y) <= radius:
                        check(x in F, "[E] planted completeness (radius %d) %s" % (radius, name))
            # [F] certificate vs Monte Carlo mean (numerical)
            for IT, (Uc, Ulen, Uw) in ((IS, (cS, len(S), S)), (Ig, (cS, len(S), S)), (Ig, (cg, len(g), g)), (IS, (cg, len(g), g))):
                tau, fb = certificate(IT, Uc, Ulen)
                wins = windows(Uw, L)
                N = 200
                tot = 0.0
                tot2 = 0.0
                for _ in range(N):
                    y = noisy(rng.choice(wins), rng)
                    _, ops, _, _ = IT.evaluate(y)
                    tot += ops
                    tot2 += ops * ops
                mean = tot / N
                var = max(0.0, tot2 / N - mean * mean)
                se = math.sqrt(var / N)
                check(mean <= tau + 4 * se + 1e-9, "[F] certificate %s Rcl=%d mean=%.1f tau=%.1f" % (name, Rcl, mean, tau))
                ratios.append((name, Rcl, tau / L, mean / L))
            # [G] one-C exact certificate bound tau <= 5L + 2s + 1 + fallback term
            if "one-C" in name and Rcl >= 1:
                for IT in (IS, Ig):
                    for (Uc, Ulen) in ((cS, len(S)), (cg, len(g))):
                        tau, fb = certificate(IT, Uc, Ulen)
                        bound = (2 * L if MUTATE else 4 * L) + 2 * IT.s + 1 + fb * IT.W * L
                        check(len(IT.centers) == 1, "[G] one-C single cluster")
                        check(tau <= bound + 1e-9, "[G] one-C certificate %s tau=%.1f" % (name, tau))
            # [G] cluster family lower bound on the cost: background-source reads find all
            # full C-windows; each costs >= m (center A^L) or L (own cluster)
            if "cluster" in name:
                m = 3
                sm = 2 ** (m - 1) - 1
                for IT in (IS,):
                    bg = "A" * L
                    low_cnt = 0
                    tot = 0
                    for _ in range(200):
                        y = noisy(bg, rng)
                        _, ops, fbk, F = IT.evaluate(y)
                        if not fbk:
                            tot += 1
                            if ops >= (L - sm) * m:
                                low_cnt += 1
                    check(tot > 0 and low_cnt == tot, "[G] cluster lower bound (L-s_m) m")
    return ratios


def scale_table():
    """--scale: the earlier numerical table of section 6 (slow; not part of OK).

    Repair R-FPL-2: the block lengths l in {12, 14, 16, 20} used here all
    exceed the menu grid cap l <= log_4(B^3) at B = h; the in-grid values
    of the table come from verify_506_fast_pair_likelihood_audit.py --grid.
    """
    def best_tau(name, S, L, RCL):
        h = len(S)
        eta = Fr(49, 225) / Fr(h) ** 4
        cS = counts(S, L)
        W = len(cS)
        Delta = 0
        while Fr(h) / Fr(57) ** (Delta + 1) > eta:
            Delta += 1
        best = None
        for l in (12, 14, 16, 20):
            s = L // l
            if s < 1:
                continue
            for e in range(0, l + 1):
                if tail_gt(L, 0, s * (e + 1) - 1 - Delta) <= 1 / (2 * W):
                    break
            else:
                continue
            V = sum(math.comb(l, j) * 3 ** j for j in range(e + 1))
            if s * W * V > h ** 3:
                continue
            for Rcl in RCL:
                IT = Index(S, L, l, e, Rcl, Delta)
                t, fb = certificate(IT, cS, h)
                if best is None or t < best[0]:
                    best = (t, l, e, Rcl, Delta, s)
        print("  %-18s L=%d h=%d W=%d  tau/L=%.2f  (l,e,R_cl,Delta,s)=%s" % (name, L, h, W, best[0] / L, best[1:]), flush=True)
    rng = random.Random(3)
    for L, h in ((96, 300), (96, 1000), (192, 1000)):
        best_tau("random", "".join(rng.choice(AL) for _ in range(h)), L, (0,))
    best_tau("tandem P=20", tandem_word(random.Random(5), 6, 20, 6), 96, (0, 2))
    u = debruijn_binary(7)
    best_tau("deBruijn r=7 k=3", "T" + (u * 3)[1:], 96, (0, 2))
    best_tau("one-C h=400", "A" * 399 + "C", 96, (1,))
    best_tau("cluster m=5 h=400", cluster_word(5, 400), 96, (0, 5))


def main():
    if "--scale" in sys.argv[1:]:
        scale_table()
        return
    section_A()
    section_B()
    worst = section_C()
    section_D()
    ratios = section_E_F_G()
    print("[C] largest observed prob/bound in Lemma LOC: %.4f" % worst)
    print("[F/G] certificate tau/L and Monte Carlo mean/L (numerical):")
    for name, Rcl, t, m in ratios:
        print("    %-22s R_cl=%d  tau/L=%7.2f  mean/L=%7.2f" % (name, Rcl, t, m))
    if FAILS:
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS))
        bysec = {}
        for f in FAILS:
            k = f.split(" ")[0]
            if k not in bysec:
                bysec[k] = [0, f]
            bysec[k][0] += 1
        for k in sorted(bysec):
            print("  %s: %d failures, first: %s" % (k, bysec[k][0], bysec[k][1]))
        sys.exit(1)
    print("OK: %d checks passed" % CHECKS)


if __name__ == "__main__":
    main()
