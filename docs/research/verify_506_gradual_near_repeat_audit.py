#!/usr/bin/env python3
"""Independent audit checker for gradual-near-repeat-506.md (#506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_gradual_near_repeat_audit.py [--mutate]

Written from the note's statements, not from its verifier (the only shared
input is the CPython random.Random(506) construction of E1, E3, E4, which is
re-implemented here and pinned by sha256).  Blocks:

  [A] channel algebra and Lemma S: K M = I, rho, |X_Q| <= R^r, and
      E[X_Q | s] = 1[Q at s], E[X_Q^2 | s] = prod (3307 or 59)/3136 <= rho^r
      by full noise enumeration for arbitrary (non-contiguous) point sets;
      Lemma LR exactly on small column sets.
  [B] parameters: k(L), Delta, ell(L) exhaustively 400..10^6 plus an analytic
      tail for ell/L; quoted table; decision margins reduced to h < 2L, h > L;
      N_c miss bound; Bernstein sizes (independent integer code); 19 events,
      19/2048; vote tails exactly.
  [C] read constant: exact max of (2/3) max(N_blk, ceil(W_blk/L))/(c_B L^3)
      over 400 <= L <= 20000 (with the ceiling); rigorous interval majorant
      20000 <= L <= 1e30; analytic tail beyond 1e30; per-L numbers at 1000.
  [D] Lemma K1 brute force (binary and ternary words) and its sharpness;
      SEEDR block with exact means and adversarial worst-sign perturbations
      inside the proved tolerances, candidates mixing markers, repeated
      k-mers and absent strings; a small real-noise run [numerical].
  [E] E1, E3, E4: every number quoted in §5.2 and §6 item 3, by an
      independent prefix-sum distance profile; tau_W(1000), tau_N(1000).
  [F] Proposition GP: competitors by full Hamming (not defect shortcuts);
      the margin identity and Lemma LR on exact enumeration with random
      nonnegative weights; first L = 1627; Hamming cut-offs at L = 1000 in
      exact integer arithmetic; the wrong expected vote at every context
      length j <= L - 1 (j <= L - 2 from L = 31; j = L - 1 from L = 1627).
  [G] Proposition AT on E3 [numerical, floating point]: every integer theta.
  [H] census of §6 (L = 4..7) [numerical].
  [I] audit findings: family count 40 + 1 = 41; near-power note now merged;
      N_c(1000) about 7.1e4 (not "a few hundred thousand").  Reads the
      near-power note and the repaired note from docs/research/ (its own
      folder once merged, else a clone next to it) and checks that the
      repaired note states k = 41, cites the near-power note as merged and
      quotes about 71,000 candidates (merge change, recorded in the note).

--mutate replaces one claimed value per block by a false one; every block must
then fail.  Exit 1 if all blocks catch it, 2 otherwise; "OK" is never printed.
"""
import hashlib
import math
import os
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations, product

MUT = "--mutate" in sys.argv
SIG = "ACGT"
J = 8
n_checks = 0
bad = {}


def chk(blk, cond, msg):
    global n_checks
    n_checks += 1
    if not cond:
        bad.setdefault(blk, []).append(msg)


def mv(true_value, false_value):
    return false_value if MUT else true_value


KK = lambda y, a: Fr(19, 20) if y == a else Fr(1, 60)
MM = lambda w, y: Fr(59, 56) if w == y else Fr(-1, 56)
RHO = Fr(3307, 3136)
RR = Fr(59, 56)


def iceil(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def k_of(L):
    k = 1
    while 5 ** (k + 1) <= 4 ** (k + 1) * L:
        k += 1
    assert 5 ** k <= 4 ** k * L
    return k


def params(L):
    k = k_of(L)
    D = -(-(L + k - 1) // J)
    ell = L - k + 1 - D
    Nc = iceil(Fr(76252, 10000) * 2 * L * Fr(20 ** k, 19 ** k))

    def B(r, e, X):
        return iceil((2 * RHO ** r + Fr(2, 3) * (RR ** r + 1) * e) / (e * e) * Fr(6932, 10000) * X.bit_length())
    e, eE = Fr(1, 8 * L), Fr(1, 4 * L)
    mT, mE, mR = B(k, e, 4096 * Nc), B(k + 1, eE, 32768 * L), B(k, e, 4096 * L)
    Nb = Nc + mT + (J + 1) * mE + J * mR
    W = k * Nc + k * Nc * mT + (J + 1) * mE * (2 * k + 8 * L) + J * k * ell * mR
    return dict(k=k, D=D, ell=ell, Nc=Nc, mT=mT, mE=mE, mR=mR, Nb=Nb, W=W, e=e, eE=eE)


# ------------------------------------------------------------------ [A]
def blk_A():
    b = "A"
    for a in SIG:
        for c in SIG:
            chk(b, sum(KK(y, c) * MM(a, y) for y in SIG) == (a == c), "K M = I")
    same = sum(KK(y, "G") * MM("G", y) ** 2 for y in SIG)
    diff = sum(KK(y, "T") * MM("G", y) ** 2 for y in SIG)
    chk(b, same == mv(Fr(3307, 3136), Fr(3307, 3137)) and diff == Fr(59, 3136), "second moments")
    chk(b, max(abs(MM("A", y)) for y in SIG) == RR, "|M| <= R")
    rng = random.Random(18001)
    inst = 0
    for t in range(60):
        h = rng.randint(5, 11)
        S = "".join(rng.choice(SIG[: 2 + t % 3]) for _ in range(h))
        r = rng.randint(1, 4)
        span = rng.randint(r, min(h - 1, 7))
        cols = sorted(rng.sample(range(span), r))
        w = [rng.choice(SIG) for _ in range(r)]
        cnt = 0
        tot1 = Fr(0)
        for s in range(h):
            tr = [S[(s + c) % h] for c in cols]
            e1 = e2 = Fr(0)
            mx = Fr(0)
            for ys in product(SIG, repeat=r):
                p = Fr(1)
                x = Fr(1)
                for yy, tt, ww in zip(ys, tr, w):
                    p *= KK(yy, tt)
                    x *= MM(ww, yy)
                e1 += p * x
                e2 += p * x * x
                mx = max(mx, abs(x))
            occ = int(tr == w)
            cnt += occ
            tot1 += e1
            pred2 = Fr(1)
            for tt, ww in zip(tr, w):
                pred2 *= Fr(3307, 3136) if tt == ww else Fr(59, 3136)
            chk(b, e1 == occ and e2 == pred2 and e2 <= RHO ** r and mx <= RR ** r, "Lemma S at s")
            inst += 1
        chk(b, tot1 / h == Fr(cnt, h), "E X_Q = c(Q)/h")
    # Lemma LR: P_W'(y) >= 57^-d P_W(y) on every y, small column sets
    for t in range(30):
        m = rng.randint(1, 4)
        Wd = [rng.choice(SIG) for _ in range(m)]
        Wp = [rng.choice(SIG) for _ in range(m)]
        d = sum(1 for x, y in zip(Wd, Wp) if x != y)
        for ys in product(SIG, repeat=m):
            pw = math.prod(KK(y, a) for y, a in zip(ys, Wd))
            pp = math.prod(KK(y, a) for y, a in zip(ys, Wp))
            chk(b, pp >= Fr(1, 57 ** d) * pw, "Lemma LR")
    return inst


# ------------------------------------------------------------------ [B]
def blk_B():
    b = "B"
    k = k_of(400)
    worst = (Fr(1), 0)
    for L in range(400, 10 ** 6 + 1):
        if 5 ** (k + 1) <= 4 ** (k + 1) * L:
            k += 1
        D = -(-(L + k - 1) // J)
        ell = L - k + 1 - D
        chk(b, J * D >= L + k - 1 and 1 <= ell <= L - k and L - k + 1 - ell == D >= 1, "relay geometry L=%d" % L)
        if Fr(ell, L) < worst[0]:
            worst = (Fr(ell, L), L)
    chk(b, k == k_of(10 ** 6), "incremental k")
    chk(b, worst[1] == 415 and worst[0] >= Fr(8024, 10000), "least ell/L at 415")
    # tail: ell >= (7L - 9k)/8 - 1 and k <= log_{1.25} L, so ell/L >= 0.8024 for L >= 10^6
    # ell >= (7L - 9k + 2)/8 and k <= ln L/ln 1.25; 0.5808 L - 9 ln L/ln 1.25 + 2 is increasing for L >= 10^6
    chk(b, 0.5808 * 1e6 - 9 * math.log(1e6) / math.log(1.25) + 2 > 0 and 0.5808 - 9 / (1e6 * math.log(1.25)) > 0, "ell/L tail")
    table = {400: (26, 321), 1000: (30, 842), 2000: (34, 1712), 10 ** 6: (61, 874932)}
    table[1000] = mv((30, 842), (30, 841))
    for L, (kk, ll) in table.items():
        p = params(L)
        chk(b, (p["k"], p["ell"]) == (kk, ll), "table L=%d" % L)
    # margins are monotone in h; worst cases h = 2L - 1 and h = L + 1
    for L in range(400, 100001, 7):
        e, eE = Fr(1, 8 * L), Fr(1, 4 * L)
        for h in (L + 1, 2 * L - 1):
            chk(b, e < Fr(1, 4 * L) < Fr(1, h) - e, "count 0/1")
            chk(b, Fr(2, h) - e > Fr(1, h) + 3 * e, "count 1/2")
            chk(b, Fr(1, h) - 2 * e > 2 * e and Fr(1, h) - eE > eE, "relay, reveal")
        # and the margins fail at h = 2L exactly (they really need h < 2L)
        chk(b, not (Fr(2, 2 * L) - e > Fr(1, 2 * L) + 3 * e), "needs h < 2L")
    chk(b, Fr(76252, 10000) > 11 * Fr(693147181, 10 ** 9) and math.exp(-7.6252) < 2 ** -11, "7.6252 > 11 ln 2")
    for L in (400, 414, 1000, 4096, 20000):
        p = params(L)
        k = p["k"]
        chk(b, p["Nc"] * Fr(19 ** k, 20 ** k) / (2 * L) >= Fr(76252, 10000), "N_c miss")
        for (m, r, e, X, q) in ((p["mT"], k, p["e"], 4096 * p["Nc"], p["Nc"]),
                                (p["mE"], k + 1, p["eE"], 32768 * L, 4 * (L - k)),
                                (p["mR"], k, p["e"], 4096 * L, p["ell"])):
            ex = float(m * e * e / (2 * RHO ** r + Fr(2, 3) * (RR ** r + 1) * e))
            chk(b, ex >= math.log(X) and q * 2 * math.exp(-ex) <= 2 ** -11, "Bernstein union L=%d" % L)
    ev = 1 + 1 + (J + 1) + J
    pb = Fr(ev, 2048)
    chk(b, ev == 19 and pb < Fr(1, 64), "19 events, 19/2048")
    for u in range(3, 81):
        g = -(-u // 2)
        tail = sum(math.comb(g, j) * pb ** j * (1 - pb) ** (g - j) for j in range(-(-g // 2), g + 1))
        chk(b, tail <= 2 ** g * pb ** (-(-g // 2)) and (2 ** g * pb ** (-(-g // 2))) ** 2 <= Fr(1, 16 ** g) and 4 ** g >= 2 ** u, "vote u=%d" % u)
    return float(worst[0]), worst[1]


# ------------------------------------------------------------------ [C]
CB_INV = 52500


def need_exact(L):
    p = params(L)
    w = -(-p["W"] // L)
    return Fr(2, 3) * max(p["Nb"], w) * CB_INV / Fr(L) ** 3, Fr(2, 3) * p["Nb"] * CB_INV / Fr(L) ** 3


def maj_parts(L):
    """upper bounds, increasing in L, for (N_blk, W_blk) at real L >= 400"""
    l125 = math.log(1.25)
    kap = math.log(L) / l125
    rho, R = 3307 / 3136, 59 / 56
    Nc = 15.2504 * L * (20 / 19) ** kap + 1

    def Bu(r, inv_e, X):
        return (2 * rho ** r + 2 * (R ** r + 1) / (3 * inv_e)) * inv_e ** 2 * 0.6932 * (math.log2(X) + 1) + 1
    mT = Bu(kap, 8 * L, 4096 * Nc)
    mE = Bu(kap + 1, 4 * L, 32768 * L)
    mR = Bu(kap, 8 * L, 4096 * L)
    Nb = Nc + mT + 9 * mE + 8 * mR
    W = kap * Nc + kap * Nc * mT + 9 * mE * (2 * kap + 8 * L) + 8 * kap * L * mR
    return Nb, W


def blk_C():
    b = "C"
    best = (Fr(0), 0)
    rbest = Fr(0)
    for L in range(400, 20001):
        nd, rd = need_exact(L)
        if nd > best[0]:
            best = (nd, L)
        rbest = max(rbest, rd)
    target = mv(16 * 10 ** 8, 152 * 10 ** 7)
    chk(b, best[1] == 414 and Fr(15264, 10) * 10 ** 6 <= best[0] <= Fr(15265, 10) * 10 ** 6, "max need at 414: %.6g" % float(best[0]))
    chk(b, best[0] <= target, "c_SR covers [400, 20000]")
    chk(b, Fr(792, 100) * 10 ** 6 < rbest <= Fr(793, 100) * 10 ** 6, "read term %.5g" % float(rbest))
    # majorant dominates exact values (sanity)
    for L in (400, 414, 1000, 20000):
        Nb, W = maj_parts(L)
        p = params(L)
        chk(b, Nb >= p["Nb"] and W >= p["W"], "majorant dominates L=%d" % L)
    # rigorous interval majorant on [2e4, 1e30]
    a = 20000.0
    steps = 0
    worst = 0.0
    while a < 1e30:
        c = a * 1.01
        Nb, W = maj_parts(c)
        val = (2 / 3) * CB_INV * max(Nb, W / a + 1) / a ** 3 * (1 + 1e-9)
        worst = max(worst, val)
        a = c
        steps += 1
    chk(b, worst <= target, "interval majorant on [2e4, 1e30]: %.4g" % worst)
    # analytic tail L >= L1 = 1e30: need <= sum c_i lam^p_i L^e_i, all e_i < 0,
    # each term decreasing for lam > p_i/|e_i|
    L1 = 1e30
    lam1 = math.log(L1)
    l125 = math.log(1.25)
    al = math.log(20 / 19) / l125
    be = math.log(3307 / 3136) / l125
    ga = math.log(59 / 56) / l125
    rho = 3307 / 3136
    n1 = 15.2504 + L1 ** -(1 + al)
    cT = (13 + math.log2(n1)) / lam1 + (1 + al) / math.log(2)
    cR = 13 / lam1 + 1 / math.log(2)
    cE = 16 / lam1 + 1 / math.log(2)
    slack = 1 + 1e-6
    tT = 0.6932 * cT * (128 + (16 / 3) * (L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    tR = 0.6932 * cR * (128 + (16 / 3) * (L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    tE = 0.6932 * cE * (32 * rho + (8 / 3) * (59 / 56 * L1 ** (ga - 1 - be) + L1 ** (-1 - be))) * slack
    terms = [  # (coefficient, power of lam, exponent of L) for max(Nb, W/L)/L^3
        (n1, 0, al - 2), (tT + 9 * tE + 8 * tR, 1, be - 1),
        (n1 / l125, 1, al - 3), (n1 * tT / l125, 2, al + be - 1),
        (18 * tE / l125, 2, be - 2), (72 * tE, 1, be - 1), (8 * tR / l125, 2, be - 1)]
    chk(b, all(e < 0 and lam1 > p / -e for _, p, e in terms), "tail terms decreasing")
    tail = (2 / 3) * CB_INV * sum(c * lam1 ** p * math.exp(e * lam1) for c, p, e in terms)
    chk(b, tail <= target, "tail beyond 1e30: %.3g" % tail)
    chk(b, al + be - 1 < -0.53, "exponent a + b - 1")
    p = params(1000)
    return float(best[0]), best[1], float(rbest), steps, worst, tail, p


# ------------------------------------------------------------------ [D]
def canon(S):
    return min(S[i:] + S[:i] for i in range(len(S)))


def kcount(S, k):
    h = len(S)
    T = S * (k // h + 2)
    c = {}
    for x in range(h):
        c[T[x:x + k]] = c.get(T[x:x + k], 0) + 1
    return c


def run_markerless(S, k):
    h = len(S)
    T = S * (k // h + 2)
    c = kcount(S, k)
    mk = [c[T[x:x + k]] == 1 for x in range(h)]
    if not any(mk):
        return h
    best = cur = 0
    for x in list(range(h)) * 2:
        cur = 0 if mk[x] else cur + 1
        best = max(best, cur)
    return best


def w1(S, L):
    h = len(S)
    T = S * 3
    return len({T[x:x + L - 1] for x in range(h)}) == h


def seedr_exact(S, L, k, ell, cands, rng):
    """one block, every estimate = mean + adversarial perturbation in (-tol, tol)"""
    h = len(S)
    e, eE = Fr(1, 8 * L), Fr(1, 4 * L)
    cnt = kcount(S, k)
    T = S * 6

    def pert(tol):
        return rng.choice((-1, 1)) * tol * Fr(999999, 1000000)

    z = [Fr(cnt.get(v, 0), h) + pert(e) for v in cands]
    A = [i for i in range(len(z)) if z[i] > Fr(1, 4 * L)]
    if not A:
        return None
    zmin = min(z[i] for i in A)
    i0 = min(i for i in A if z[i] <= zmin + 2 * e)
    v, zs = cands[i0], z[i0]
    if cnt.get(v, 0) != 1:
        return "picked non-marker"

    def reveal(anchor, offsets):
        oc = [x for x in range(h) if T[x:x + k] == anchor]
        out = {}
        for o in offsets:
            sc = {}
            for c in SIG:
                m = sum(1 for x in oc if T[x + o] == c)
                sc[c] = Fr(m, h) + pert(eE)
            out[o] = max(SIG, key=lambda c: (sc[c], -SIG.index(c)))
        return out
    V = {o: v[o] for o in range(k)}
    V.update(reveal(v, range(k, L)))
    hi = L - 1
    for t in range(J + 1):
        for o in range(1, hi - k + 2):
            if "".join(V[o + i] for i in range(k)) == v:
                return canon("".join(V[i] for i in range(o))) if L < o < 2 * L else None
        if t == J:
            return None
        us = []
        for y in range(hi - k + 2 - ell, hi - k + 2):
            w = "".join(V[y + i] for i in range(k))
            zy = Fr(cnt.get(w, 0), h) + pert(e)
            if abs(zy - zs) <= 2 * e:
                us.append(y)
        if not us:
            return None
        y = max(us)
        w = "".join(V[y + i] for i in range(k))
        new = reveal(w, range(hi + 1 - y, L))
        for o, c in new.items():
            V[y + o] = c
        hi = y + L - 1
    return None


def noisy(T, s, L, rng):
    out = []
    for c in T[s:s + L]:
        if rng.random() < 0.05:
            out.append(rng.choice([x for x in SIG if x != c]))
        else:
            out.append(c)
    return "".join(out)


def seedr_noisy(S, L, k, rng, Nc, m):
    h = len(S)
    T = S * 4
    ell = L - k + 1 - (-(-(L + k - 1) // J))
    e = 1 / (8 * L)

    def Xw(v, r):
        mm = sum(1 for a, c in zip(v, r) if a != c)
        return (59 / 56) ** (len(v) - mm) * (-1 / 56) ** mm

    def reads(n):
        return [noisy(T, rng.randrange(h), L, rng) for _ in range(n)]

    def ztest(vs):
        rs = reads(m)
        hist = {}
        for r in rs:
            hist[r[:k]] = hist.get(r[:k], 0) + 1
        return [sum(c * Xw(v, p) for p, c in hist.items()) / m for v in vs]

    def reveal(anchor, offs):
        rs = reads(m)
        acc = {o: dict.fromkeys(SIG, 0.0) for o in offs}
        tot = 0.0
        for r in rs:
            x = Xw(anchor, r[:k])
            tot += x
            for o in offs:
                acc[o][r[o]] += x
        sc = {o: {c: (60 / 56) * acc[o][c] - tot / 56 for c in SIG} for o in offs}
        return {o: max(SIG, key=lambda c: (sc[o][c], -SIG.index(c))) for o in offs}
    cands = [r[:k] for r in reads(Nc)]
    z = ztest(cands)
    A = [i for i in range(len(z)) if z[i] > 1 / (4 * L)]
    if not A:
        return None
    zmin = min(z[i] for i in A)
    i0 = min(i for i in A if z[i] <= zmin + 2 * e)
    v, zs = cands[i0], z[i0]
    V = {o: v[o] for o in range(k)}
    V.update(reveal(v, range(k, L)))
    hi = L - 1
    for t in range(J + 1):
        for o in range(1, hi - k + 2):
            if "".join(V[o + i] for i in range(k)) == v:
                return canon("".join(V[i] for i in range(o))) if L < o < 2 * L else None
        if t == J:
            return None
        ys = list(range(hi - k + 2 - ell, hi - k + 2))
        ws = ["".join(V[y + i] for i in range(k)) for y in ys]
        zy = ztest(ws)
        us = [y for y, q in zip(ys, zy) if abs(q - zs) <= 2 * e]
        if not us:
            return None
        y = max(us)
        new = reveal(ws[ys.index(y)], range(hi + 1 - y, L))
        for o, c in new.items():
            V[y + o] = c
        hi = y + L - 1
    return None


def blk_D():
    b = "D"
    cases = 0
    sharp = 0
    for alph, hmax in (("AC", 12), ("ACG", 8)):
        for h in range(3, hmax + 1):
            seen = set()
            for t in product(alph, repeat=h):
                S = "".join(t)
                c = canon(S)
                if c in seen:
                    continue
                seen.add(c)
                for L in range(h // 2 + 1, h):
                    ok_w1 = w1(S, L)
                    for k in range(1, L):
                        r = run_markerless(S, k)
                        for ell in range(1, L - k + 1):
                            if r < ell:
                                cases += 1
                                chk(b, ok_w1, "K1 %s L=%d k=%d ell=%d" % (S, L, k, ell))
                        if r < L - k + 1 and not ok_w1:
                            sharp += 1
    chk(b, sharp > 0, "K1 sharp at ell = L - k + 1")
    # exact-mean adversarial SEEDR
    rng = random.Random(18004)
    words = runs = 0
    while words < 40:
        L = rng.randint(20, 60)
        h = rng.randint(L + 1, 2 * L - 1)
        k = rng.randint(4, 8)
        ell = L - k + 1 - (-(-(L + k - 1) // J))
        if words % 3 == 0:     # near tandem: unit q, one change per copy
            q = rng.randint(3, 9)
            U = [rng.choice(SIG) for _ in range(q)]
            S = []
            while len(S) < h:
                S.extend(U)
                U[rng.randrange(q)] = rng.choice(SIG)
            S = "".join(S[:h])
        else:
            S = "".join(rng.choice(SIG[: rng.choice((2, 4))]) for _ in range(h))
        if run_markerless(S, k) >= ell:
            continue
        words += 1
        T = S * 3
        cnt = kcount(S, k)
        markers = [T[x:x + k] for x in range(h) if cnt[T[x:x + k]] == 1]
        repeats = [u for u, c in cnt.items() if c >= 2]
        for rep in range(6):
            cands = [rng.choice(markers)] + rng.sample(repeats, min(len(repeats), 5)) + \
                ["".join(rng.choice(SIG) for _ in range(k)) for _ in range(5)] + rng.sample(markers, min(3, len(markers)))
            rng.shuffle(cands)
            out = seedr_exact(S, L, k, ell, cands, rng)
            chk(b, out == canon(S), "exact SEEDR L=%d h=%d k=%d -> %s" % (L, h, k, out))
            runs += 1
    # count-2 candidates are never chosen even when they are the only low ones
    for L in (400, 1000, 4000):
        h = 2 * L - 1
        e = Fr(1, 8 * L)
        z1 = Fr(1, h) + e * Fr(999, 1000)       # marker pushed up
        z2 = Fr(2, h) - e * Fr(999, 1000)       # count-2 pushed down
        chk(b, z2 > min(z1, z2) + 2 * e, "selection rejects count 2")
    # small real-noise run [numerical]
    rng = random.Random(18005)
    sims = 0
    for (L, h, k) in mv(((20, 25, 4),), ((20, 25, 4),)):
        while True:
            S = "".join(rng.choice(SIG) for _ in range(h))
            ell = L - k + 1 - (-(-(L + k - 1) // J))
            if run_markerless(S, k) < ell and w1(S, L):
                break
        out = seedr_noisy(S, L, k, rng, Nc=200, m=40000)
        target = canon(S) if not MUT else canon(S)[::-1]
        chk(b, out == target, "noisy run L=%d h=%d" % (L, h))
        sims += out == canon(S)
    return cases, sharp, words, runs, sims


# ------------------------------------------------------------------ [E]
def tandem(h, q, rng, rate):
    U = [rng.choice(SIG) for _ in range(q)]
    out = []
    for c in range(h // q):
        out.extend(U)
        for _ in range(rate(c)):
            j = rng.randrange(q)
            U[j] = rng.choice([a for a in SIG if a != U[j]])
    return "".join(out)


def tie_fix(S, allowed=None):
    S = list(S)
    allowed = list(range(len(S))) if allowed is None else list(allowed)
    for it in range(10000):
        c = {a: S.count(a) for a in SIG}
        o = sorted(SIG, key=lambda a: (-c[a], a))
        if c[o[0]] == c[o[1]]:
            return "".join(S)
        tgt = o[1] if c[o[0]] - c[o[1]] >= 2 else o[3]
        idx = [i for i in allowed if S[i] == o[0]]
        S[idx[(it * 7919) % len(idx)]] = tgt
    raise RuntimeError


def words_E():
    E1 = tie_fix(tandem(1500, 10, random.Random(506), lambda c: 1))
    E3 = tie_fix(tandem(1500, 25, random.Random(506), lambda c: 1 if c < 40 else 4))
    r = random.Random(506)
    R = "".join(r.choice(SIG) for _ in range(900))
    X = "".join(r.choice(SIG) for _ in range(40))
    Y = "".join(r.choice(SIG) for _ in range(60))
    E4 = tie_fix(R + X + R + Y, list(range(900, 940)) + list(range(1840, 1900)))
    return E1, E3, E4


def profile(S, L):
    """for each shift s: (min_x d_s(x), max_x d_s(x)); and the set of all values,
    via cyclic prefix sums of the mismatch indicator"""
    h = len(S)
    rng_s = {}
    vals = set()
    for s in range(1, h):
        ind = [int(S[i] != S[(i + s) % h]) for i in range(h)] * 2
        pre = [0]
        for x in ind:
            pre.append(pre[-1] + x)
        ds = [pre[x + L] - pre[x] for x in range(h)]
        rng_s[s] = (min(ds), max(ds))
        vals.update(ds)
    return rng_s, vals


def least_D(ell, L):
    D = 1
    while 270000 * D * D < 6 * 7859 * ell * L + 180000 * ell * D:
        D += 1
    return D


def tauW(L):
    M = 2 * L * 7 * (384 * L * L).bit_length()
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    return -(-450 * least_D(ell, L) // 196)


def tauN(L):
    M = 2 * L * 51 * (4608 * L * L).bit_length()
    ell = -(-7 * (192 * M * M).bit_length() // 10)
    return -(-450 * least_D(ell, L) // 196)


PIN = {"E1": "189118dd888969ea2803650360a2d79848f9d4000abfd78095f33d3fbb3eb567",
       "E3": "951b9e694aecb24b4f1ea51916fecafbaa446b39213031984009443cd4d39cd2",
       "E4": "7ff53080079a93efc3e2837c751e2c110d61807b94b43856cfbdce024f39315b"}


def blk_E():
    b = "E"
    L = 1000
    tW, tN = tauW(L), tauN(L)
    chk(b, (tW, tN) == (200, 214), "tau_W, tau_N at 1000")
    p = params(L)
    k, ell = p["k"], p["ell"]
    E1, E3, E4 = words_E()
    claims = {"E1": dict(h=1500, run=0, dmin=102, dmax=866, full=False, K=True),
              "E3": dict(h=1500, run=13, dmin=65, dmax=864, full=True, K=True),
              "E4": dict(h=1900, run=mv(875, 874), dmin=61, dmax=801, full=True, K=False)}
    info = {}
    for name, S in (("E1", E1), ("E3", E3), ("E4", E4)):
        c = claims[name]
        chk(b, hashlib.sha256(S.encode()).hexdigest() == PIN[name], name + " pinned word")
        h = len(S)
        rs, vals = profile(S, L)
        dmin, dmax = min(vals), max(vals)
        full = set(range(dmin, dmax + 1)) <= vals
        run = run_markerless(S, k)
        cnts = sorted((S.count(a) for a in SIG), reverse=True)
        chk(b, h == c["h"] and L < h < 2 * L and 5 * h >= 6 * L and 3 * h >= 4 * L, name + " band, R2, h >= 4L/3")
        chk(b, run == c["run"] and (run < ell) == c["K"], name + " markerless run %d" % run)
        chk(b, (dmin, dmax, full) == (c["dmin"], c["dmax"], c["full"]), name + " spectrum %s" % ((dmin, dmax, full),))
        chk(b, w1(S, L), name + " (W1)")
        chk(b, dmin < tW and dmin < 13 * L / 50 - 1 and dmin < 29 * L / 100 - 1 and dmin < 2 * L / 5 - 1, name + " below WS, W_band, H_gamma3 tiers")
        chk(b, any(2 * tN <= d < 3 * tN for d in vals), name + " (G) fails")
        chk(b, cnts[0] == cnts[1] and min(cnts) > 0, name + " (H1) fails, all letters")
        info[name] = (h, run, dmin, dmax, full)
        if name == "E1":
            chk(b, rs[10] == (102, 117) and rs[20] == (189, 211), "E1 chain %s %s" % (rs[10], rs[20]))
        if name == "E3":
            chk(b, rs[50] == (106, 214) and rs[150] == (258, 450), "E3 sweeps %s %s" % (rs[50], rs[150]))
            chk(b, rs[50][0] < tW <= rs[50][1] and rs[150][0] < 2 * tN <= rs[150][1], "E3 sweeps across cut-offs")
        if name == "E4":
            chk(b, rs[940] == (61, 747), "E4 d_940 %s" % (rs[940],))
            chk(b, run >= ell + 0 and 900 >= ell + k - 1, "E4 exact repeat 900 >= ell + k - 1 = %d" % (ell + k - 1))
    return info


# ------------------------------------------------------------------ [F]
def gp(L):
    return "A" * (L - 2) + "C" + "A" * (L - 2) + "G"


def blk_F():
    b = "F"
    for L in list(range(3, 41)) + [300, 1627]:
        S = gp(L)
        h = len(S)
        T = S * 3
        chk(b, h == 2 * L - 2 and L < h < 2 * L and w1(S, L), "GP band, W1 L=%d" % L)
        for side in ("left", "right"):
            U = S if side == "left" else S[::-1]
            TU = U * 3
            pc = U.index("C")
            x0 = (pc - (L - 1)) % h
            w = TU[x0:x0 + L - 1]
            groups = {}
            for x in range(h):
                ctx = TU[x:x + L - 1]
                d = sum(1 for a, c in zip(ctx, w) if a != c)
                key = (d, TU[x + L - 1])
                groups[key] = groups.get(key, 0) + 1
            endA = {kk: v for kk, v in groups.items() if kk[1] == "A"}
            chk(b, endA == {(2, "A"): 2 * L - 4} and groups.get((0, "C")) == 1 and
                sum(v for kk, v in groups.items() if kk[1] == "C") == 1, "GP competitors L=%d %s" % (L, side))
    # every context length j <= L - 1 (audit extension R-GR-7): the read whose
    # column j is the C has context w = the j letters before C; windows with
    # column j = A have E_x f >= 57^-d_x alpha; sum_x 57^-d_x > 1 means the
    # expected vote is wrong for every nonnegative f of the first j columns
    worst_j = {}
    for L in (6, 31, 57, 300, 1627):
        S = gp(L)
        h = len(S)
        T = S * 3
        dpos = [i for i in range(h) if S[i] != "A"]
        lo = None
        for letter in "CG":
            pc = S.index(letter)
            for j in range(1, L):
                x0 = (pc - j) % h
                wdef = {(q - x0) % h for q in dpos if (q - x0) % h < j}
                tot = Fr(0)
                for x in range(h):
                    if T[x + j] != "A":
                        continue
                    xdef = {(q - x) % h for q in dpos if (q - x) % h < j}
                    d = sum(1 for i in wdef | xdef if T[x + i] != T[x0 + i])
                    tot += Fr(1, 57 ** d)
                lo = tot if lo is None else min(lo, tot)
                if L >= 1627:
                    chk(b, tot > 1, "wrong vote at context length j=%d L=%d" % (j, L))
                if j <= L - 2 and L >= 31:
                    chk(b, tot > 1, "wrong vote, short context j=%d L=%d" % (j, L))
        worst_j[L] = float(lo)
    chk(b, worst_j[1627] > 1 and worst_j[300] < 1, "GP all context lengths %s" % worst_j)
    Lstar = next(L for L in range(3, 10 ** 4) if 2 * L - 4 > 57 * 57)
    chk(b, Lstar == mv(1627, 1626), "first L with 2L - 4 > 3249")
    # margin identity and Lemma LR, exact, with random nonnegative weights
    rng = random.Random(18006)
    for L in (4, 5):
        S = gp(L)
        h = len(S)
        T = S * 3
        ctxs = ["".join(t) for t in product(SIG, repeat=L - 1)]
        for rep in range(3):
            f = {c: Fr(rng.randint(0, 9), 9) for c in ctxs}
            Ef = []
            for x in range(h):
                W = T[x:x + L - 1]
                Ef.append(sum(f[c] * math.prod(KK(y, a) for y, a in zip(c, W)) for c in ctxs))
            last = [T[x + L - 1] for x in range(h)]
            EV = {bb: sum(Ef[x] * KK(bb, last[x]) for x in range(h)) / h for bb in SIG}
            x0 = last.index("C")
            alpha = Ef[x0]
            rhs = Fr(14, 15) / h * (sum(Ef[x] for x in range(h) if last[x] == "A") - alpha)
            chk(b, EV["A"] - EV["C"] == rhs, "margin identity L=%d" % L)
            chk(b, all(Ef[x] >= alpha / 3249 for x in range(h) if last[x] == "A"), "LR floor competitors")
    # Hamming cut-offs at L = 1000, exact: (2L-4) P(H2 <= th) vs P(H0 <= th)
    L = 1000
    n0, n2 = L - 1, L - 3
    t0 = [3600 * math.comb(n0, i) * 19 ** (n0 - i) for i in range(n0 + 1)]       # x 20^999 * 3600
    a2 = [math.comb(n2, i) * 19 ** (n2 - i) for i in range(n2 + 1)]
    b2 = [1, 2 * 59, 59 * 59]                                                    # x 60^2
    t2 = [0] * (n0 + 1)
    for i, x in enumerate(a2):
        for j, y in enumerate(b2):
            t2[i + j] += 400 * x * y
    c0 = c2 = 0
    wrong = []
    for th in range(L - 1):
        c0 += t0[th]
        c2 += t2[th]
        wrong.append((2 * L - 4) * c2 > c0)
    chk(b, not wrong[0] and all(wrong[1:]), "cut-offs: theta = 0 right, every theta >= 1 wrong")
    acc0 = 0.95 ** 999
    chk(b, 5.55e-23 < acc0 < 5.65e-23, "exact-match acceptance %.3g" % acc0)
    return Lstar, sum(wrong), worst_j


# ------------------------------------------------------------------ [G]
def lbinpmf(n, p):
    lp, lq = math.log(p), math.log1p(-p)
    return [math.exp(math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * lp + (n - i) * lq)
            for i in range(n + 1)]


def blk_G():
    b = "G"
    L = 1000
    _, E3, _ = words_E()
    rs, vals = profile(E3, L)
    dmin, dmax = min(vals), max(vals)
    p0, q1, lam2 = 29 / 300, 871 / 900, 196 / 225
    memo = {}

    def cdf(d):
        if d not in memo:
            a, c = lbinpmf(L - d, p0), lbinpmf(d, q1)
            cz = [(j, y) for j, y in enumerate(c) if y > 1e-40]
            out = [0.0] * (L + 1)
            for i, x in enumerate(a):
                if x < 1e-40:
                    continue
                for j, y in cz:
                    out[i + j] += x * y
            s = 0.0
            for i in range(L + 1):
                s += out[i]
                out[i] = s
            memo[d] = out
        return memo[d]
    c0, cm = cdf(0), cdf(dmin)
    err, th = min((max(1 - c0[t], cm[t]), t) for t in range(L))
    chk(b, th == 126 and mv(1.146e-3, 1.147e-3) <= err < 1.1465e-3, "best threshold %d, error %.6g" % (th, err))
    lo = p0 * L + lam2 * dmin
    hi = p0 * L + lam2 * dmax
    worst = 1.0
    for t in range(math.ceil(lo), math.floor(hi) + 1):
        d = round((t - p0 * L) / lam2)
        jp = cdf(d)[t]
        chk(b, d in vals and 0.44 <= jp <= 0.56, "gray coin at theta %d" % t)
        worst = min(worst, jp, 1 - jp)
    chk(b, worst >= 0.446, "every integer theta: both outcomes >= 0.446 (%.5f)" % worst)
    return err, th, worst


# ------------------------------------------------------------------ [H]
def blk_H():
    b = "H"

    def least_marker(S, L):
        h = len(S)
        T = S * 3
        for r in range(1, L + 1):
            for rest in combinations(range(1, L), r - 1):
                offs = (0,) + rest
                c = {}
                for x in range(h):
                    key = tuple(T[x + o] for o in offs)
                    c[key] = c.get(key, 0) + 1
                if 1 in c.values():
                    return r

    def least_contig(S):
        for k in range(1, len(S) + 1):
            if 1 in kcount(S, k).values():
                return k
    res = {}
    for L in range(4, 8):
        bm = bc = 0
        for h in range(L + 1, min(2 * L - 1, 13) + 1):
            seen = set()
            for t in product("AC", repeat=h):
                S = "".join(t)
                c = canon(S)
                if c in seen:
                    continue
                seen.add(c)
                if w1(S, L):
                    bm = max(bm, least_marker(S, L))
                    bc = max(bc, least_contig(S))
        res[L] = (bm, bc)
    chk(b, res == {4: (2, 2), 5: (2, 3), 6: (3, 3), 7: mv((3, 4), (3, 3))}, "census %s" % res)
    chk(b, least_contig("AAAACAAC") == 4, "AAAACAAC needs a 4-mer")
    return res


# ------------------------------------------------------------------ [I]
def blk_I():
    b = "I"
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [here, os.path.join(here, "repo", "docs", "research")]
    root = next((c for c in cands if os.path.exists(os.path.join(c, "near-power-proposer-506.md"))), cands[-1])
    have = os.path.exists(os.path.join(root, "near-power-proposer-506.md"))
    chk(b, have, "near-power note merged in the clone")
    if have:
        txt = open(os.path.join(root, "near-power-proposer-506.md"), encoding="utf-8").read()
        chk(b, "`41 + 2 - 3 = 40`" in txt, "merged family is 40")
    fam = 41 + 2 - 3 + 1
    notep = os.path.join(root, "gradual-near-repeat-506.md")
    chk(b, os.path.exists(notep), "repaired note found")
    if os.path.exists(notep):
        nt = open(notep, encoding="utf-8").read()
        chk(b, "`k = %d <= 128`" % fam in nt and "family 42" not in nt and "`k = 42`" not in nt,
            "repaired note states k = 41")
        chk(b, "the merged, audited [near-power-proposer-506.md]" in nt and "unmerged" not in nt,
            "repaired note cites the near-power note as merged")
        chk(b, "about 71,000 at `L = 1000`" in nt and "a few hundred thousand" not in nt,
            "repaired note quotes about 71,000 candidates")
    chk(b, fam == mv(41, 42) and fam != 42 and fam != 36, "family with SEEDR is 41")
    Nc = params(1000)["Nc"]
    chk(b, 70000 < Nc < 72000, "N_c(1000) = %d" % Nc)
    return fam, Nc


def main():
    out = {}
    for nm, fn in (("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("E", blk_E),
                   ("F", blk_F), ("G", blk_G), ("H", blk_H), ("I", blk_I)):
        out[nm] = fn()
    names = "ABCDEFGHI"
    if MUT:
        caught = [x for x in names if x in bad]
        print("MUTATION: %d/%d blocks caught (%s)" % (len(caught), len(names), "".join(caught)))
        sys.exit(1 if len(caught) == len(names) else 2)
    if bad:
        for x, v in sorted(bad.items()):
            print("FAIL [%s] %d: %s" % (x, len(v), v[:3]))
        sys.exit(1)
    c = out["C"]
    print("OK: %d checks passed (A moments %d; B min ell/L %.5f at %d; C need %.6g at L=%d, read %.5g, "
          "interval steps %d max %.4g, tail %.3g; N_c, m_T, m_E, m_R, N_blk, W at 1000: %d %d %d %d %d %d; "
          "D K1 cases %d sharp %d, words %d runs %d, noisy %d; E %s; F %s; G %s; H %s; I %s)"
          % (n_checks, out["A"], out["B"][0], out["B"][1], c[0], c[1], c[2], c[3], c[4], c[5],
             c[6]["Nc"], c[6]["mT"], c[6]["mE"], c[6]["mR"], c[6]["Nb"], c[6]["W"],
             *out["D"], out["E"], out["F"], out["G"], out["H"], out["I"]))


if __name__ == "__main__":
    main()
