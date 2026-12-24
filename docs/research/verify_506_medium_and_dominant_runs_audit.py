#!/usr/bin/env python3
"""Independent audit checker for medium-and-dominant-runs-506.md (XREP-RM; #506, epsilon = 1/20).

Standard library only; run with `python3 -I`.  No code is shared with the target verifier.  The only shared
inputs are the seeded constructions of the nine L = 1000 words (Python's random.Random(seed), one
rng.choice("ACGT") per letter, in the order the target verifier draws them; the note does not fix the order).

Blocks
  [U1] Lemma TB by brute force (match-length tables, not string search), plus: a shadowed match has r < lambda - k;
       the old (k+1)-mer end pattern's excess equals the medium ends.
  [U2] Lemma HF (the other tails and the head are non-run at both thresholds), Lemma ST(1),(2), Lemma GI',
       Lemma MK', on all primitive binary words h <= 12 and planted words with medium stretches.
  [U3] Lemma LM: channel moments, mean/variance of the meter under the read law (exact), route identities,
       winding invariance, margins (route D at p <= h/4 and at p < h/2), the Bernstein sizes, a Monte Carlo check.
  [U4] Constants: exact Need of XREP-RM (and XREP-R) on the whole exact range, with and without the rounding
       term of R-PR-2; the new terms' own majorant for 42 <= k <= 4000; exact Need at large sample points.
  [U5] Independent oracle of one XREP-RM block (exploration with the R-PR-1 relay memo and work counters,
       two-block tests, Lemma FR on non-run tails, head flow, both branches) on small members.
  [U6] The five L = 1000 members: every class clause, C_506 (compacted BEST, validated against brute force
       fibres), table values, outside-row facts, oracle runs.
  [U7] The four obstruction witnesses, MED with XREP-R's end pattern, DOM through branch s.
--mutate swaps one claim per block for a false variant; every block must then fail (exit 1).
"""
import sys, math, random, itertools, time, hashlib
from fractions import Fraction as Fr
from collections import Counter, defaultdict

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
LET = "ACGT"
RES = []          # (block, ok, msg)


def check(blk, cond, msg):
    RES.append((blk, bool(cond), msg))
    print(("  ok   " if cond else "  FAIL ") + "[%s] %s" % (blk, msg), flush=True)


# ------------------------------------------------------------------ words
def is_prim(S):
    return (S + S).find(S, 1) == len(S)


def least_rot(S):
    """least rotation (Booth)."""
    n = len(S)
    T = S + S
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = T[j]
        i = f[j - k - 1]
        while i != -1 and sj != T[k + i + 1]:
            if sj < T[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != T[k + i + 1]:
            if sj < T[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return T[k:k + n]


def ext(S, n):
    return S + S * (n // len(S) + 1)


def cycnt(S, n):
    T = ext(S, n)
    return Counter(T[x:x + n] for x in range(len(S)))


def per(P, phi, n):
    p = len(P)
    return "".join(P[(phi + i) % p] for i in range(n))


def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kS(h, L):
    return min(klog(h), L // 2)


def pR(L):
    return (L - 1 - L // 2) // 2


def pHi(L):
    return (L - 1) // 2


def necklaces(alpha, h):
    out = []
    for t in itertools.product(alpha, repeat=h):
        S = "".join(t)
        if is_prim(S) and least_rot(S) == S:
            out.append(S)
    return out


def lyndon(alpha, pmax):
    out = []
    for p in range(1, pmax + 1):
        out += necklaces(alpha, p)
    return out


def rword(rng, n, alpha=LET):
    return "".join(rng.choice(alpha) for _ in range(n))


def smallest_period(F):
    n = len(F)
    pi = [0] * n
    for i in range(1, n):
        j = pi[i - 1]
        while j and F[i] != F[j]:
            j = pi[j - 1]
        if F[i] == F[j]:
            j += 1
        pi[i] = j
    return n - pi[-1]


# ------------------------------------------------------------------ match tables
def match_table(S, P):
    """l[phi][x] = match length of P at x with phase phi on the circle (capped at 3h)."""
    h, p = len(S), len(P)
    E = S * 3
    n = len(E)
    l = [[0] * (n + 1) for _ in range(p)]
    for i in range(n - 1, -1, -1):
        c = E[i]
        for phi in range(p):
            if c == P[phi]:
                l[phi][i] = 1 + l[(phi + 1) % p][i + 1]
    return [row[:h] for row in l]


def max_matches(S, P, l=None):
    """maximal P-matches: (start x, start phase phi, length r)."""
    h, p = len(S), len(P)
    if l is None:
        l = match_table(S, P)
    out = []
    for phi in range(p):
        for x in range(h):
            if l[phi][x] and S[(x - 1) % h] != P[(phi - 1) % p]:
                out.append((x, phi, l[phi][x]))
    return out


def is_shadowed(S, P, L, k, m):
    h, p = len(S), len(P)
    lam = L - 1
    x, phi, r = m
    e = x + r
    psi = (phi + r) % p
    return all(S[(e - lam + i) % h] == P[(psi - lam + i) % p] for i in range(k))


# ================================================================== [U1] Lemma TB
def block_U1():
    B = "U1"
    words = []
    for h in range(4, 13 if not QUICK else 10):
        words += [(S, "AC") for S in necklaces("AC", h)]
    for h in range(4, 8 if not QUICK else 7):
        words += [(S, "ACG") for S in necklaces("ACG", h)]
    rng = random.Random(23001)
    for t in range(90 if not QUICK else 25):
        P = rng.choice(["A", "AC", "ACG", "AAC", "ACGT"])
        S = rword(rng, rng.randint(2, 10))
        for _ in range(rng.randint(2, 3)):
            S += per(P, rng.randrange(len(P)), rng.randint(3, 24)) + rword(rng, rng.randint(1, 6))
        if is_prim(S) and len(S) <= 60:
            words.append((S, "ACGT"))
    st = Counter()
    bad = []
    for S, alpha in words:
        h = len(S)
        Ps = lyndon("AC", 4) if alpha == "AC" else (lyndon("ACG", 2) if alpha == "ACG" else
                                                    ["A", "C", "AC", "ACG", "AAC", "ACGT", "CG"])
        lets = sorted(set(S) | set("".join(Ps)))
        cnts = {}
        for P in Ps:
            p = len(P)
            if p >= h:
                continue
            l = match_table(S, P)
            mm = max_matches(S, P, l)
            if any(r >= 2 * h for (_, _, r) in mm):
                continue
            for L in range(3, h):
                lam = L - 1
                if L not in cnts:
                    cnts[L] = cycnt(S, L)
                cL = cnts[L]
                prev_iso = None
                for k in range(1, lam):
                    med = [m for m in mm if k <= m[2] <= lam - 1]
                    sh = [m for m in med if is_shadowed(S, P, L, k, m)]
                    for m in sh:
                        if not m[2] < lam - k:
                            bad.append(("r<lam-k", S, P, L, k, m))
                    sig = Counter(((m[1] + m[2]) % p, S[(m[0] + m[2]) % h]) for m in sh)
                    mend = Counter(((m[1] + m[2]) % p, S[(m[0] + m[2]) % h]) for m in med)
                    exact_all = True
                    for phi in range(p):
                        phr = (phi + lam - k) % p
                        for b in lets:
                            if b == P[(phi + lam) % p]:
                                continue
                            cB = 0
                            for x in range(h):
                                if (l[phi][x] >= k and l[phr][(x + lam - k) % h] >= k
                                        and S[(x + lam) % h] == b):
                                    cB += 1
                            cF = cL.get(per(P, phi, lam) + b, 0)
                            key = ((phi + lam) % p, b)
                            want = sig.get(key, 0) + (1 if MUT and phi == 0 and k == 1 else 0)
                            if cB - cF != want:
                                bad.append(("TB", S, P, L, k, phi, b, cB, cF))
                            if cB != cF:
                                exact_all = False
                            # XREP-R's end pattern kappa_{phi+lam-k} b, a (k+1)-mer
                            ko = sum(1 for x in range(h) if l[phr][x] >= k and S[(x + k) % h] == b)
                            if ko - cF != mend.get(key, 0):
                                bad.append(("old", S, P, L, k, phi, b))
                            st["pairs"] += 1
                            st["tb_over"] += cB > cF
                            st["old_over"] += ko > cF
                    iso = not sh
                    if iso != exact_all:
                        bad.append(("iff", S, P, L, k))
                    gap = not med
                    if gap and not iso:
                        bad.append(("gap", S, P, L, k))
                    if prev_iso is True and not iso:
                        bad.append(("mono", S, P, L, k))
                    prev_iso = iso
                    st["cases"] += 1
                    st["med_iso"] += bool(med) and iso
                    st["med_iso_long"] += bool(med) and iso and any(m[2] >= lam for m in mm)
    check(B, not bad, "Lemma TB on %d (S,P,L,k) cases, %d (phi,b) pairs: c(B) - c(F b) = shadowed count, iff, "
          "GAP => ISO, monotone, shadowed => r < lambda - k, end-pattern excess = medium ends (%d bad; %s)"
          % (st["cases"], st["pairs"], len(bad), bad[:1]))
    check(B, st["med_iso_long"] > 200 and st["tb_over"] > 0 and st["old_over"] > st["tb_over"],
          "exercised: %s" % dict(st))
    return st


# ================================================================== [U2] HF, ST, GI', MK'
def run_info(S, L, tau):
    """lambda-windows, run windows (smallest period <= tau), classes and phases."""
    h = len(S)
    lam = L - 1
    T = ext(S, L + 2)
    F = [T[x:x + lam] for x in range(h)]
    cF = Counter(F)
    runcls = {}
    for w in cF:
        p = smallest_period(w)
        if p <= tau:
            P = least_rot(w[:p])
            phi = (P + P).find(w[:p])
            runcls[w] = (P, phi)
    classes = sorted(set(P for (P, _) in runcls.values()))
    return F, cF, runcls, classes


def per_le(w, tau):
    return smallest_period(w) <= tau


def u2_word(S, L, tau, k, st, bad):
    h = len(S)
    lam = L - 1
    F, cF, runcls, classes = run_info(S, L, tau)
    if not classes:
        return
    cL = cycnt(S, L)
    ck = cycnt(S, k)
    # ST(1): cycle arrows (tail and head run windows) are exactly the L-windows with a period <= tau
    for e in cL:
        cyc = e[:-1] in runcls and e[1:] in runcls
        if cyc != per_le(e, tau):
            bad.append(("ST1", S, L, e))
    for P in classes:
        p = len(P)
        for phi in range(p):
            Fp = per(P, phi, lam)
            for b in LET:
                if b == P[(phi + lam) % p]:
                    continue
                Hd = Fp[1:] + b
                if per_le(Hd, tau):
                    bad.append(("head-run", S, L, P, phi, b))
                for x in LET:
                    if x != P[phi] and per_le(x + Hd[:-1], tau):
                        bad.append(("tail-run", S, L, P, phi, b, x))
                lhs = cL.get(Fp + b, 0)
                rhs = cF.get(Hd, 0) - sum(cL.get(x + Hd, 0) for x in LET if x != P[phi])
                if lhs != rhs or (MUT and lhs > 0 and h % 7 == 3):
                    bad.append(("HF", S, L, P, phi, b))
                st["hf"] += 1
                st["hf_shared"] += lhs > 0 and rhs != cF.get(Hd, 0)
    # matches of each class
    tabs = {P: match_table(S, P) for P in classes}
    mms = {P: max_matches(S, P, tabs[P]) for P in classes}
    kS_ = k
    longs = [(P, m) for P in classes for m in mms[P] if m[2] >= lam]

    def ov(m1, m2):
        a, r1 = m1[0], min(m1[2], h)
        b, r2 = m2[0], min(m2[2], h)
        s = 0
        for t in (-h, 0, h):
            s += max(0, min(a + r1, b + t + r2) - max(a, b + t))
        return min(s, r1, r2)
    r6p = all(ov(m1, m2) < kS_ for (P1, m1) in longs for P2 in classes if P2 != P1
              for m2 in mms[P2] if m2[2] >= kS_)
    st["words"] += 1
    if r6p:
        K = {P: set(per(P, phi, k) for phi in range(len(P))) for P in classes}
        allk = [x for P in classes for x in K[P]]
        if len(allk) != len(set(allk)):
            bad.append(("disjoint", S, L, k))
        cyc_arrows = set(e for e in cL if e[:-1] in runcls and e[1:] in runcls)
        Hnc = sum(m for e, m in cL.items() if e not in cyc_arrows)
        Rsum = 0
        Gsum = 0
        Tk0 = ext(S, k)
        for P in classes:
            p = len(P)
            alpha = sum(cL.get(per(P, phi, L), 0) for phi in range(p))
            Gj = sum(1 for x in range(h) if Tk0[x:x + k] in K[P])
            Rj = sum(m for e, m in cL.items() if e not in cyc_arrows and e[:k] in K[P])
            if Gj != alpha + Rj:
                bad.append(("GI1", S, L, P))
            Rsum += Rj
            Gsum += Gj
            st["gi"] += 1
            st["gi_med"] += any(k <= m[2] < lam for m in mms[P])
            st["dup"] += len(K[P]) < p
        if h - Gsum != Hnc - Rsum:
            bad.append(("GI3", S, L))
        Ptot = sum(len(P) for P in classes)
        if Ptot > h:
            bad.append(("ST4", S, L))
    if tau == pR(L):
        nonrun = [w for w in cF if w not in runcls]
        cstar = min(cF[w] for w in nonrun) if nonrun else None
        for P in classes:
            T1 = sum(1 for m in mms[P] if m[2] >= lam - 1)
            for phi in range(len(P)):
                c = ck.get(per(P, phi, k), 0)
                if c < 2 * T1 or (cstar is not None and c <= cstar):
                    bad.append(("MK", S, L, P, phi))
        # under (R1) at k: least k-mer count = c*, attained only off the phase k-mers
        Tk = ext(S, k)
        kmc = [ck[Tk[x:x + k]] for x in range(h)]
        r1 = all(min(kmc[(x + s) % h] for s in range(L - k)) == cF[F[x]] for x in range(h) if F[x] not in runcls)
        if r1 and cstar is not None:
            mn = min(ck.values())
            ph = set(per(P, phi, k) for P in classes for phi in range(len(P)))
            if mn != cstar or any(ck[x] == mn for x in ph):
                bad.append(("MKmin", S, L))
            st["mk_r1"] += 1
        st["mk"] += 1


def block_U2():
    B = "U2"
    bad = []
    st = Counter()
    for h in range(4, 13 if not QUICK else 10):
        for S in necklaces("AC", h):
            for L in range(3, h):
                for tau in sorted(set((pR(L), pHi(L)))):
                    if tau >= 1:
                        u2_word(S, L, tau, max(1, min(L // 2, L - 2)), st, bad)
    rng = random.Random(23002)
    for t in range(420 if not QUICK else 120):
        L = rng.choice([8, 10, 12, 16])
        tau = rng.choice([pR(L), pHi(L)])
        while True:
            P = rword(rng, rng.randint(1, max(1, tau)))
            if is_prim(P):
                break
        k = rng.randint(max(1, L // 4), L // 2)
        S = rword(rng, rng.randint(2, L)) + per(P, 0, rng.randint(L - 1, L + 2 * len(P) + 6))
        for _ in range(rng.randint(1, 3)):
            S += rword(rng, rng.randint(1, L + 2)) + per(P, rng.randrange(len(P)), rng.randint(k, L - 2))
        if rng.random() < 0.35:
            Q = rword(rng, rng.randint(1, max(1, tau)))
            if is_prim(Q) and least_rot(Q) != least_rot(P):
                S += rword(rng, rng.randint(1, L)) + per(Q, 0, rng.randint(L - 1, L + 6))
        S += rword(rng, rng.randint(1, L))
        if is_prim(S) and len(S) > L:
            u2_word(S, L, tau, k, st, bad)
            st["planted"] += 1
    check(B, not bad, "Lemma HF (head and other tails non-run, both thresholds), ST(1), GI' under (R6+), ST(4), "
          "MK' without GAP (%d bad; %s)" % (len(bad), bad[:1]))
    check(B, st["gi_med"] > 100 and st["hf_shared"] > 20 and st["mk_r1"] > 50, "exercised: %s" % dict(st))
    return st


# ================================================================== [U3] Lemma LM
KCH = lambda y, x: Fr(19, 20) if y == x else Fr(1, 60)
MINV = lambda w, y: Fr(59, 56) if y == w else Fr(-1, 56)
RHO = Fr(3307, 3136)
R59 = Fr(59, 56)


def meter_moments(S, b, Lp):
    """exact E Z_b and Var Z_b under the read law (uniform start, independent substitutions)."""
    h = len(S)
    T = ext(S, Lp + 1)
    mu = {x: sum(KCH(y, x) * MINV(b, y) for y in LET) for x in LET}
    v2 = {x: sum(KCH(y, x) * MINV(b, y) ** 2 for y in LET) - mu[x] ** 2 for x in LET}
    cond_mean = []
    cond_var = Fr(0)
    for s in range(h):
        w = T[s:s + Lp]
        cond_mean.append(sum(mu[x] for x in w) / Lp)
        cond_var += sum(v2[x] for x in w) / (Lp * Lp)
    m = sum(cond_mean) / h
    var = cond_var / h + sum((c - m) ** 2 for c in cond_mean) / h
    return m, var


def block_U3():
    B = "U3"
    bad = []
    st = Counter()
    # channel moments
    for x in LET:
        for w in LET:
            m1 = sum(KCH(y, x) * MINV(w, y) for y in LET)
            if m1 != (1 if x == w else 0):
                bad.append(("unbiased", x, w))
    vb = sum(KCH(y, "A") * MINV("A", y) ** 2 for y in LET) - 1
    vo = sum(KCH(y, "C") * MINV("A", y) ** 2 for y in LET)
    if vb != RHO - 1 or vo != Fr(59, 3136) or vb != Fr(171, 3136):
        bad.append(("var", vb, vo))
    rng = random.Random(23003)
    for t in range(260 if not QUICK else 70):
        L = rng.choice([8, 10, 12, 14])
        P = rng.choice(["A", "C", "AC", "ACG", "AAC", "ACGT", "AG"])
        p = len(P)
        if 4 * p > L:
            continue
        pre = rword(rng, rng.randint(1, 2 * L), rng.choice([LET, "AC", "ACG"]))
        post = rword(rng, rng.randint(1, 2 * L))
        r = rng.randint(L, 3 * L)
        S = pre + per(P, 0, r) + post
        S2 = pre + per(P, 0, r + p) + post
        if not (is_prim(S) and is_prim(S2)):
            continue
        h = len(S)
        Lp = p * (L // p)
        T = ext(S, L + 1)
        cL = cycnt(S, L)
        F, cF, runcls, classes = run_info(S, L, pR(L))
        for b in LET:
            nb = P.count(b)
            fb = S.count(b)
            d1 = p * fb - nb * h
            d2 = p * S2.count(b) - nb * len(S2)
            if d1 != d2:
                bad.append(("inv", S, b))
            ds = [Fr(T[s:s + Lp].count(b), Lp) - Fr(nb, p) for s in range(h)]
            if p * sum(ds) != d1:
                bad.append(("psum", S, b))
            m, var = meter_moments(S, b, Lp)
            if m != Fr(fb, h):
                bad.append(("mean", S, b))
            Vb = sum(d * d for d in ds) / h
            if var > (RHO - 1) / Lp + Vb:
                bad.append(("varbound", S, b))
            st["letters"] += 1
            # route A: absent letter (not in any run class)
            if classes and fb > 0 and all(b not in Q for Q in classes):
                cyc = set(e for e in cL if e[:-1] in runcls and e[1:] in runcls)
                fb_nc = sum(m_ for e, m_ in cL.items() if e not in cyc and e[0] == b)
                if fb_nc != fb:
                    bad.append(("routeA-id", S, b))
                mA, varA = meter_moments(S, b, L)
                if varA > (RHO - 1) / L + Fr(fb * fb, h * L):
                    bad.append(("routeA-var", S, b))
                st["routeA"] += 1
            # route D identity: delta = p F_b - n_b C with F_b, C from the graph without its winding
            if classes == [P]:
                cyc = set(e for e in cL if e[:-1] in runcls and e[1:] in runcls)
                Hnc = sum(m_ for e, m_ in cL.items() if e not in cyc)
                alpha = [cL.get(per(P, phi, L), 0) for phi in range(p)]
                Del = [alpha[phi] - alpha[0] for phi in range(p)]
                Fb = sum(m_ for e, m_ in cL.items() if e not in cyc and e[0] == b) + sum(
                    Del[phi] for phi in range(p) if P[phi] == b)
                C = Hnc + sum(Del)
                if p * Fb - nb * C != d1:
                    bad.append(("routeD-id", S, b))
                # S_b from the non-cycle arrows equals sum_s d_s^2; cycle windows have d_s = 0
                Sb = sum(m_ * (Fr(e[:Lp].count(b), Lp) - Fr(nb, p)) ** 2 for e, m_ in cL.items() if e not in cyc)
                if Sb != sum(d * d for d in ds):
                    bad.append(("Sb", S, b))
                if p == 1 and d1 != 0 and L * Vb > Fr(d1 * d1, h):
                    bad.append(("LM5", S, b))
                st["routeD"] += 1
    # margins.  route D: worst case is |u| = p/(3h) at the boundary
    worst = Fr(0)
    for t in range(3000 if not QUICK else 600):
        p = rng.choice([1, 2, 3, 4, 7, 99, 249])
        h = rng.randint(max(4 * p, 401), 10 ** 6)
        delta = rng.choice([-1, 1]) * rng.randint(1, 5 * h)
        e = Fr(abs(delta), 3 * h * h) * (3 if MUT else 1)
        for s in (-1, 1):
            den = Fr(delta, h) + p * s * e
            if den == 0 or (den > 0) != (delta > 0):
                bad.append(("signD", h, p))
                continue
            dv = abs(Fr(delta) / den - h)
            worst = max(worst, dv / p)
            if dv > Fr(4 * p, 11):
                bad.append(("marginD", h, p, delta, s))
    # analytic boundary: (p/3)/(1 - p/(3h)) at h = 4p is exactly 4p/11
    for p in (1, 7, 99, 249):
        if Fr(p, 3) / (1 - Fr(p, 3 * 4 * p)) != Fr(4 * p, 11):
            bad.append(("4/11", p))
    # Proposition HI': p < h/2 (no p <= h/4): the margin is 2p/5 < p/2, and 4p/11 can fail
    hi_ok = True
    exceed = False
    for p in (100, 300, 499):
        for h in range(2 * p + 1, 4 * p, max(1, p // 7)):
            m = Fr(p, 3) / (1 - Fr(p, 3 * h))
            hi_ok &= m <= Fr(2 * p, 5) < Fr(p, 2)
            exceed |= m > Fr(4 * p, 11)
    # route A margin (h >= 2)
    for t in range(2000 if not QUICK else 400):
        h = rng.randint(2, 10 ** 6)
        f = rng.randint(1, h)
        for s in (-1, 1):
            hh = Fr(f) / (Fr(f, h) + s * Fr(f, 3 * h * h))
            if abs(hh - h) >= Fr(1, 2):
                bad.append(("marginA", h, f))
    # Bernstein size: (2 s^2 + (2/3)(R+1)e)/e^2 <= 18 rho h^4/L' + 2(R+1)h^2, both routes, delta,f >= 1
    sz = True
    for h in (401, 999, 5000, 10 ** 5, 10 ** 7):
        for Lp in (201, 300, 750, 999, 4000):
            for d in (1, 2, 5, 31, h // 3, h):
                s2 = ((RHO - 1) + d * d) / Lp
                e = Fr(d, 3 * h * h)
                sz &= (2 * s2 + Fr(2, 3) * (R59 + 1) * e) / (e * e) <= 18 * RHO * Fr(h) ** 4 / Lp + 2 * (R59 + 1) * h * h
                s2A = (RHO - 1) / Lp + Fr(d * d, h * Lp)
                sz &= (2 * s2A + Fr(2, 3) * (R59 + 1) * e) / (e * e) <= 18 * RHO * Fr(h) ** 4 / Lp + 2 * (R59 + 1) * h * h
    # centred range of the meter is at most R (<= R + 1 as used)
    rng_ok = max(abs(Fr(59, 56) - 0), abs(Fr(-1, 56) - 1)) <= R59
    # m_D in reads ~ 369 H^4/L (36 rho * 0.6932 * 14)
    cD = 36 * RHO * Fr(6932, 10000) * 14
    # Monte Carlo: a DOM-like word, the empirical variance of Z agrees with the exact one
    S = "A" * 300 + "C" + "GTAGC"
    L = 40
    m, var = meter_moments(S, "C", L)
    mc = random.Random(23004)
    zs = []
    for _ in range(20000 if not QUICK else 5000):
        s = mc.randrange(len(S))
        z = 0
        for c in range(L):
            x = S[(s + c) % len(S)]
            u = mc.random()
            y = x if u < 0.95 else LET[(LET.index(x) + 1 + int((u - 0.95) * 60)) % 4]
            z += 59 if y == "C" else -1
        zs.append(Fr(z, 56 * L))
    em = sum(zs) / len(zs)
    ev = sum((z - em) ** 2 for z in zs) / (len(zs) - 1)
    mc_ok = abs(float(ev) / float(var) - 1) < 0.08 and abs(float(em - m)) < 4 * math.sqrt(float(var) / len(zs))
    check(B, not bad and sz and rng_ok, "Lemma LM: unbiased inverse channel, variances 171/3136 and 59/3136, mean f_b/h, "
          "Var <= (rho-1)/L' + V_b, route A identity and bound, route D identity (delta = p F_b - n_b C, S_b exact), "
          "winding invariance, LM(5), margins, Bernstein size (%d letters; %d bad; %s)" % (st["letters"], len(bad), bad[:1]))
    check(B, worst <= Fr(4, 11), "route D worst |h^-h|/p = %.4f <= 4/11 at p <= h/4" % float(worst))
    check(B, hi_ok and exceed != MUT, "Proposition HI' (p < h/2): margin <= 2p/5 < p/2 holds, but 4p/11 is exceeded "
          "for 2p < h < 4p (the note's 'p <= p_R(L) < h/4' is not available at tau+)")
    check(B, abs(float(cD) - 368.5) < 0.5 and mc_ok,
          "m_D constant 36 rho 0.6932 14 = %.2f (note: about 369); Monte Carlo Var(Z) / exact = %.3f"
          % (float(cD), float(ev) / float(var)))
    return st


# ================================================================== [U4] constants
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)
_pw = {}


def pw(b, k):
    if (b, k) not in _pw:
        _pw[(b, k)] = b ** k
    return _pw[(b, k)]


def cdiv(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def Bsz(r, e, X):
    return cdiv((2 * pw(RHO, r) + Fr(2, 3) * (pw(R59, r) + 1) * e) / (e * e) * LNB * int(X).bit_length())


def params(L, H, new=True, rnd=False, M=4):
    k = min(klog(H), L // 2)
    Nc = cdiv(Fr(76252, 10000) * H * pw(QQ, k))
    mT = Bsz(k, Fr(1, 8 * H), 4096 * Nc)
    mR = Bsz(k, Fr(1, 50 * H), 4096 * H)
    mE = Bsz(k + 1, Fr(1, 50 * H), 16384 * H * L)
    V = 2 * H
    N = Nc + mT + mR + mE
    W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + V + 1) * k * mR + (k + L + V * (k + 1)) * mE
         + 8 * (k + 2) ** 2 * (L + 2 * V + 1) + 24 * V * L + 2 * H * H + 64 * V)
    if rnd:
        W += 16 * M * (k + 2) ** 2 * (4 * V + 1)
    mB = mD = 0
    if new:
        mB = Bsz(2 * k + 1, Fr(1, 4 * H), 24576 * H)
        mD = cdiv((36 * RHO * Fr(H) ** 4 / L + 2 * (R59 + 1) * H * H) * LNB * 14)
        N += mB + mD
        W += 3 * V * ((2 * k + 1) * mB + (2 * k + 3) ** 2) + 4 * L * mD + 16 * V * L
    return k, N, W, mB, mD


def Need(L, j, **kw):
    H = L * 2 ** j
    k, N, W, mB, mD = params(L, H, **kw)
    hmin = H // 2 + 1
    return Fr(2, 3) * 52500 * max(W, N * L) / Fr(hmin) ** 4, k, N, W


def block_U4():
    B = "U4"
    best = (Fr(0), None)
    bestr = (Fr(0), None)
    nlw = True
    step = 1 if not QUICK else 9
    for j in range(1, 6):
        for L in sorted(set(range(400, 6400, step)) | {404}):
            if L * 2 ** j >= 12800:
                break
            v, k, N, W = Need(L, j, rnd=True)
            nlw &= N * L <= W
            if v > best[0]:
                best = (v, (L, j, k))
    v_nr, _, _, _ = Need(best[1][0], best[1][1], rnd=False)
    vR, _, _, _ = Need(best[1][0], best[1][1], new=False, rnd=True)
    vR0, _, _, _ = Need(best[1][0], best[1][1], new=False, rnd=False)
    c_RM = Fr(6 * 10 ** 10) if not MUT else best[0] * Fr(999, 1000)
    check(B, best[0] < c_RM and best[1] == (404, 1, 30) and nlw,
          "exact Need of XREP-RM on H < 12800 (with R-PR-2's rounding term): max %.6e at %s < 6e10; N L <= W"
          % (float(best[0]), best[1]))
    check(B, abs(float(best[0] / vR) - 1.0819) < 5e-4 and abs(float(best[0] - v_nr) / float(best[0])) < 1e-7,
          "ratio to XREP-R there %.5f (XREP-R %.6e with the term, %.6e without); the term changes XREP-RM by %.1e relative"
          % (float(best[0] / vR), float(vR), float(vR0), float((best[0] - v_nr) / best[0])))

    # new terms' own majorant: two-block + meter + 16VL, at fixed k, H >= max(12800, (5/4)^k), L <= H/2
    def new_major(k, H, lg):
        r = 2 * k + 1
        eB = Fr(1, 4 * H)
        mB = (2 * pw(RHO, r) + Fr(2, 3) * (pw(R59, r) + 1) * eB) / (eB * eB) * LNB * (16 + lg) + 1
        tb = 3 * 2 * H * (r * mB + (r + 2) ** 2)
        mdt = 4 * (36 * RHO * H ** 4 + (R59 + 1) * H ** 3) * LNB * 14 + 2 * H
        return Fr(2, 3) * 52500 * 16 * (tb + mdt + 16 * H * H) / H ** 4
    mx = Fr(0)
    mono = True
    prev = None
    const = Fr(2, 3) * 52500 * 16 * 4 * 36 * RHO * LNB * 14
    ks = list(range(42, 4001)) if not QUICK else list(range(42, 4001, 37))
    for k in ks:
        Hf = max(Fr(12800), Fr(5, 4) ** k)
        lg = Fr(math.ceil(math.log2(float(Hf)) * 1e6 + 1), 10 ** 6) if k < 900 else Fr(321929, 10 ** 6) * k + 1
        v = new_major(k, Hf, lg)
        if v > mx:
            mx = v
        if k > 60 and prev is not None and v > prev:
            mono = False
        prev = v
    # imported XREP-R majorant (audited, R-PR-2): 1.2514e10 at k = 42, decreasing
    tot = mx + Fr(12514, 1000) * 10 ** 9
    check(B, tot < 6 * 10 ** 10 and mono and abs(float(const) - 8.2527e8) < 1e5,
          "majorant region: new terms <= %.4e (k = 42), nonincreasing for k > 60, meter constant %.5e; with XREP-R's "
          "audited majorant 1.2514e10 the total %.4e < 6e10" % (float(mx), float(const), float(tot)))
    # exact Need at sample points in the majorant region
    smax = Fr(0)
    for (L, j) in ((6400, 1), (12800, 1), (400, 6), (400, 9), (1000, 7), (5000, 5), (10 ** 5, 1), (10 ** 5, 4),
                   (777, 8), (401, 12), (10 ** 6, 2)):
        v, k, N, W = Need(L, j, rnd=True)
        smax = max(smax, v)
    check(B, smax < best[0], "exact Need at 11 majorant-region points below the exact-range maximum (max %.4e)" % float(smax))
    k, N, W, mB, mD = params(404, 808)
    mE = Bsz(k + 1, Fr(1, 50 * 808), 16384 * 808 * 404)
    mR = Bsz(k, Fr(1, 50 * 808), 4096 * 808)
    Wr = (404 + 2 * 1616 + 1) * k * mR - (404 + 1616 + 1) * k * mR
    v1 = Fr(2, 3) * 52500 * (W + 16 * 4 * (k + 2) ** 2 * (4 * 1616 + 1) + Wr) / Fr(405) ** 4
    check(B, abs(float(mE / mB) - 42) < 1.5 and v1 > 6 * 10 ** 10,
          "m_E/m_B = %.1f at (404, 1) (note: about 42); sensitivity: with the relay budget (L + 2V + 1) instead of "
          "(L + V + 1) the exact Need there is %.4e > 6e10 (R-MD-1)" % (float(mE / mB), float(v1)))
    return dict(max=float(best[0]), at=best[1], xr=float(vR), newmaj=float(mx))


# ================================================================== class analysis (independent)
def run_windows_fast(S, L, tau):
    """for each position x: smallest period p <= tau of F_x (0 if none), via per-shift agreement runs."""
    h = len(S)
    lam = L - 1
    T = ext(S, L + tau + 2)
    best = [0] * h
    n = h + lam
    for p in range(1, tau + 1):
        run = [0] * (n + 1)
        for i in range(n - 1, -1, -1):
            run[i] = run[i + 1] + 1 if T[i] == T[i + p] else 0
        need = lam - p
        for x in range(h):
            if best[x] == 0 and run[x] >= need:
                best[x] = p
    return best


def det_frac(A):
    n = len(A)
    A = [[Fr(v) for v in row] for row in A]
    d = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            if A[r][c]:
                f = A[r][c] / A[c][c]
                for cc in range(c, n):
                    A[r][cc] -= f * A[c][cc]
    return d


def in_C506(S, L, cL=None):
    """compacted BEST (Corollary B1), own implementation."""
    if cL is None:
        cL = cycnt(S, L)
    outs = defaultdict(list)
    ins = defaultdict(list)
    cv = Counter()
    for e, m in cL.items():
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
        cv[e[:-1]] += m
    verts = set(outs) | set(ins)
    branch = [v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1]
    if not branch:
        return is_prim(S)
    bset = set(branch)
    idx = {v: i for i, v in enumerate(branch)}
    n = len(branch)
    Lap = [[0] * n for _ in range(n)]
    mprod = 1
    for v in branch:
        for e in outs[v]:
            m = cL[e]
            w = e[1:]
            while w not in bset:
                e2 = outs[w][0]
                if cL[e2] != m:
                    raise RuntimeError("unitig multiplicity")
                w = e2[1:]
            Lap[idx[v]][idx[v]] += m
            Lap[idx[v]][idx[w]] -= m
            mprod *= math.factorial(m)
    t = det_frac([row[1:] for row in Lap[1:]])
    lhs = t
    for v in branch:
        lhs *= math.factorial(cv[v] - 1)
    return lhs == mprod


def analyse(S, L, tau=None, k=None):
    """every clause of H_RMbase, H_RMs, H_RMm and H_RR for S at L (own implementation)."""
    h = len(S)
    lam = L - 1
    if tau is None:
        tau = pR(L)
    if k is None:
        k = kS(h, L)
    T = ext(S, L + 2)
    Fs = [T[x:x + lam] for x in range(h)]
    cF = Counter(Fs)
    pr = run_windows_fast(S, L, tau)
    isrun = {}
    cls_of = {}
    for x in range(h):
        F = Fs[x]
        if F not in isrun:
            isrun[F] = pr[x] > 0
            if pr[x]:
                cls_of[F] = least_rot(F[:pr[x]])
    classes = sorted(set(cls_of.values()))
    J = len(classes)
    I = dict(h=h, J=J, classes={}, k=k)
    tabs = {P: match_table(S, P) for P in classes}
    mms = {P: max_matches(S, P, tabs[P]) for P in classes}
    gap = iso = True
    for P in classes:
        med = [m for m in mms[P] if k <= m[2] <= lam - 1]
        lg = [m for m in mms[P] if m[2] >= lam]
        sh = [m for m in med if is_shadowed(S, P, L, k, m)]
        I["classes"][P] = dict(p=len(P), long=len(lg), med=len(med), shadow=sh)
        gap &= not med
        iso &= not sh
    I["gap"], I["iso"] = gap, iso

    def ov(m1, m2):
        a, r1 = m1[0], min(m1[2], h)
        b, r2 = m2[0], min(m2[2], h)
        s = 0
        for t in (-h, 0, h):
            s += max(0, min(a + r1, b + t + r2) - max(a, b + t))
        return min(s, r1, r2)
    r6p = r6 = True
    for P1 in classes:
        for m1 in mms[P1]:
            if m1[2] < lam:
                continue
            for P2 in classes:
                if P2 == P1:
                    continue
                for m2 in mms[P2]:
                    if m2[2] >= k and ov(m1, m2) >= k:
                        r6p = False
                        if m2[2] >= lam:
                            r6 = False
    I["r6p"], I["r6"] = r6p, r6
    # k-mer counts, G_j, D', Omega
    Tk = ext(S, k)
    km = [Tk[x:x + k] for x in range(h)]
    ck = Counter(km)
    Kset = {P: set(per(P, phi, k) for phi in range(len(P))) for P in classes}
    G = {P: sum(1 for x in range(h) if km[x] in Kset[P]) for P in classes}
    Ptot = sum(len(P) for P in classes)
    Dp = h - sum(G.values())
    I["G"], I["Dp"], I["P"] = G, Dp, Ptot
    I["Omega"] = max((Fr(G[P] * Ptot, len(P) * Dp) for P in classes), default=Fr(0)) if Dp > 0 else None
    I["r4"] = (Dp > 0 and I["Omega"] + Fr(Ptot, 2 * Dp) <= 23) if J else True
    # (R1), (R2): block minima of k-mer counts
    kc = [ck[x] for x in km]
    w = L - k                       # number of k-mer starts in a lambda-window
    ext_kc = kc + kc[:w]
    bsz = w
    nb_ = len(ext_kc)
    pre = [0] * nb_
    suf = [0] * nb_
    for i in range(nb_):
        pre[i] = ext_kc[i] if i % bsz == 0 else min(pre[i - 1], ext_kc[i])
    for i in range(nb_ - 1, -1, -1):
        suf[i] = ext_kc[i] if (i % bsz == bsz - 1 or i == nb_ - 1) else min(suf[i + 1], ext_kc[i])
    r1 = True
    r1_all = True
    first_bad = None
    maxnr = 0
    cstar = None
    for x in range(h):
        y = x + w - 1
        mn = min(suf[x], pre[y]) if x // bsz != y // bsz else min(ext_kc[x:y + 1])
        F = Fs[x]
        if mn != cF[F]:
            r1_all = False
            if not isrun[F]:
                r1 = False
                if first_bad is None:
                    first_bad = x
        if not isrun[F]:
            maxnr = max(maxnr, cF[F])
            cstar = cF[F] if cstar is None else min(cstar, cF[F])
    I["r1"], I["r1_all"], I["r1_first"], I["r2"], I["maxnr"], I["cstar"] = r1, r1_all, first_bad, maxnr <= 4, maxnr, cstar
    I["maxrun"] = max((cF[F] for F in cF if isrun[F]), default=0)
    cL = cycnt(S, L)
    g = 0
    for e, m in cL.items():
        if not (isrun.get(e[:-1]) and isrun.get(e[1:])):
            g = math.gcd(g, m)
    I["r5"] = (g == 1) if J else True
    I["c506"] = in_C506(S, L, cL)
    # meter
    inP = set("".join(classes))
    I["absent"] = [b for b in LET if b in S and b not in inP] if J else []
    I["lm_rows"] = {}
    lmD = False
    bstar = None
    if J == 1:
        P = classes[0]
        p = len(P)
        Lp = p * (L // p)
        TT = ext(S, Lp + 1)
        best = None
        for b in LET:
            nb = P.count(b)
            delta = p * S.count(b) - nb * h
            c = TT[:Lp].count(b)
            s1 = 0
            s2 = 0
            for s in range(h):
                v = p * c - nb * Lp          # = p L' d_s
                s1 += v
                s2 += v * v
                c += (TT[s + Lp] == b) - (TT[s] == b)
            assert s1 == delta * Lp
            # sum d_s^2 = s2/(p L')^2 ; condition L' V_b <= delta^2  <=>  L' s2 <= delta^2 h (p L')^2
            okb = delta != 0 and Lp * s2 <= delta * delta * h * (p * Lp) ** 2
            hstar = Fr(Lp * s2, (p * Lp) ** 2 * p * p) / Fr(s1, p * Lp) ** 2 if s1 else None
            I["lm_rows"][b] = dict(delta=delta, ok=okb, hstar=hstar)
            if delta:
                key = Fr(delta * delta * (p * Lp) ** 2, s2)
                if best is None or key > best[0]:
                    best = (key, b)
        if best:
            bstar = best[1]
            lmD = I["lm_rows"][bstar]["ok"]
    I["bstar"], I["lmD"] = bstar, lmD
    I["Lstar"] = bool(I["absent"]) or lmD
    base = (h > L and r1 and maxnr <= 4 and iso and I["r5"] and r6p and I["c506"])
    I["base"] = base
    I["mem_s"] = base and I["r4"]
    I["mem_m"] = base and (J == 0 or I["Lstar"])
    I["mem_rr"] = h > L and r1 and maxnr <= 4 and gap and I["r4"] and I["r5"] and r6 and I["c506"]
    return I


# ================================================================== the oracle
class Oracle:
    """one block of XREP-RM, every estimate replaced by its true value moved to (or inside) its tolerance.
    Frequencies are integers in units of 1/(200 H h): c/h = 200 H c;  eps' = 4h;  eps_T = 25h;  eps_B = 50h."""

    def __init__(self, S, L, H, mode, branch, seed=0, tolx=1, old_break=False, tau=None):
        self.S, self.L, self.H, self.mode, self.branch = S, L, H, mode, branch
        self.rng = random.Random(seed * 7919 + len(S))
        self.tolx = tolx
        self.old = old_break
        self.tau = pR(L) if tau is None else tau
        self.salt = random.Random(seed).getrandbits(30)

    def pert(self, key, tol):
        m = self.mode
        if m == "exact":
            return 0
        if m == "hi":
            return tol
        if m == "lo":
            return -tol
        r = random.Random(hashlib.sha256(repr((self.salt, key)).encode()).digest())
        if m == "alt":
            return tol if r.random() < 0.5 else -tol
        return r.randint(-tol, tol)

    def run(self):
        S, L, H = self.S, self.L, self.H
        h = len(S)
        lam = L - 1
        k = min(klog(H), L // 2)
        U = 200 * H
        eR, eT, eB = 4 * h * self.tolx, 25 * h * self.tolx, 50 * h * self.tolx
        T = ext(S, L + 2)
        ck = Counter(T[x:x + k] for x in range(h))
        occ = defaultdict(list)
        for x in range(h):
            occ[T[x:x + k]].append(x)
        work = Counter()
        relay_cache = {}

        def relay(km):                    # one relay estimate (counted when fresh)
            if km not in relay_cache:
                relay_cache[km] = ck.get(km, 0) * U + self.pert(("r", km), eR)
            work["relay"] += 1
            return relay_cache[km]

        # count test: the least-count k-mer (selection forced, Lemma MK')
        cand = sorted(ck)
        self.rng.shuffle(cand)
        z = {v: ck[v] * U + self.pert(("c", v), eT) for v in cand}
        A = [v for v in cand if z[v] > 2 * eT]
        zmin = min(z[v] for v in A)
        v0 = next(v for v in A if z[v] <= zmin + 2 * eT)
        # first reveal on columns k..L-2
        word = list(v0)
        for o in range(k, L - 1):
            bb = max(LET, key=lambda b: (sum(1 for y in occ[v0] if T[(y + o) % h] == b) * U
                                         + self.pert(("v", v0, o, b), eR), b))
            word.append(bb)
        F0 = "".join(word)
        work["reveal"] += 1
        V = 2 * H
        disc = {}
        order = []
        arr = {}                          # relay array of each unprocessed vertex
        classes = {}
        arrows = []                       # (tail, letter, estimate or None, kind)

        def insert(F, mk):
            if F in disc:
                return True
            if len(order) >= V:
                return False
            disc[F] = len(order)
            order.append(F)
            arr[F] = mk()
            work["inserted"] += 1
            return True
        insert(F0, lambda: [relay(F0[s:s + k]) for s in range(L - k)])
        i = 0
        while i < len(order):
            F = order[i]
            i += 1
            a = arr.pop(F)
            p = smallest_period(F)
            if p <= self.tau:
                P = least_rot(F[:p])
                phi = (P + P).find(F[:p])
                if P not in classes:
                    memo = {per(P, f, k): relay(per(P, f, k)) for f in range(p)}
                    classes[P] = dict(p=p, memo=memo)
                    for f in range(p):
                        Fv = per(P, f, lam)
                        if not insert(Fv, lambda f=f: [memo[per(P, f + s, k)] for s in range(L - k)]):
                            return None, "vertex cap", work
                for b in LET:
                    if b == P[(phi + lam) % p]:
                        continue
                    if self.old:
                        kap = per(P, phi + lam - k, k)
                        c = sum(1 for y in occ.get(kap, ()) if T[(y + k) % h] == b)
                        xh = c * U + self.pert(("v", kap, k, b), eR)
                        rec = xh > 2 * eR
                        kind = "nr"            # XREP-R counted it like the others
                    else:
                        left = per(P, phi, k)
                        right = per(P, phi + lam - k, k) + b
                        c = sum(1 for y in occ.get(left, ()) if T[(y + lam - k) % h:(y + lam - k) % h + k + 1] == right)
                        work["twoblock"] += 1
                        xh = None
                        rec = c * U + self.pert(("b", P, phi, b), eB) > 2 * eB
                        kind = "brk"
                    if rec:
                        arrows.append((F, b, xh, kind))
                        Hd = F[1:] + b
                        if not insert(Hd, lambda Hd=Hd: a[1:] + [relay(Hd[-k:])]):
                            return None, "vertex cap", work
            else:
                mn = min(a)
                q = next(s for s in range(L - k) if a[s] <= mn + 2 * eR)
                kap = F[q:q + k]
                o = L - 1 - q
                work["reveal"] += 1
                for b in LET:
                    c = sum(1 for y in occ.get(kap, ()) if T[(y + o) % h] == b)
                    xh = c * U + self.pert(("v", kap, o, b), eR)
                    if xh > 2 * eR:
                        arrows.append((F, b, xh, "nr"))
                        Hd = F[1:] + b
                        if not insert(Hd, lambda Hd=Hd: a[1:] + [relay(Hd[-k:])]):
                            return None, "vertex cap", work
        work["vertices"] = len(order)
        work["fresh_relay"] = len(relay_cache)
        # Lemma FR on the non-run-tail arrows
        nr = [t for t in range(len(arrows)) if arrows[t][3] == "nr"]
        if not nr:
            return None, "no arrows", work
        e0 = max(nr, key=lambda t: arrows[t][2])
        far = sorted(set(Fr(a_, b_) for b_ in range(1, 5) for a_ in range(1, b_ + 1)))
        rat = {}
        for t in nr:
            r = Fr(arrows[t][2], arrows[e0][2])
            rat[t] = min(far, key=lambda f: (abs(f - r), f))
        den = 1
        for f in rat.values():
            den = den * f.denominator // math.gcd(den, f.denominator)
        g = 0
        for t in nr:
            g = math.gcd(g, int(rat[t] * den))
        cnt = {t: int(rat[t] * den) // g for t in nr}
        if max(cnt.values()) > 4:
            return None, "count above M", work
        outc = Counter()
        innr = Counter()
        for t in nr:
            tl, b, _, _ = arrows[t]
            outc[tl] += cnt[t]
            innr[tl[1:] + b] += cnt[t]
        for t in range(len(arrows)):
            if arrows[t][3] == "brk":
                tl, b, _, _ = arrows[t]
                Hd = tl[1:] + b
                c = outc[Hd] - innr[Hd]
                if c <= 0:
                    return None, "head flow", work
                cnt[t] = c
        mult = Counter()
        for t, (tl, b, _, _) in enumerate(arrows):
            mult[tl + b] += cnt[t]
        info = dict(werr=[], route=None)
        if classes:
            Hnc = sum(cnt.values())
            Del, Rj, Gh = {}, {}, {}
            for P, cl in classes.items():
                p = cl["p"]
                vix = {per(P, f, lam): f for f in range(p)}
                beta = [0] * p
                eps = [0] * p
                for t, (tl, b, _, kind) in enumerate(arrows):
                    if tl in vix:
                        beta[vix[tl]] += cnt[t]
                    elif (tl[1:] + b) in vix:
                        eps[vix[tl[1:] + b]] += cnt[t]
                if sum(beta) != sum(eps):
                    return None, "flow", work
                D = [0] * p
                for f in range(1, p):
                    D[f] = D[f - 1] + eps[f] - beta[f]
                Del[P] = D
                Kj = set(cl["memo"])
                Rj[P] = sum(cnt[t] for t, (tl, b, _, _) in enumerate(arrows) if tl[:k] in Kj)
                Gh[P] = sum(cl["memo"][x] for x in sorted(Kj))
            C = Hnc + sum(sum(D) for D in Del.values())
            cLt = cycnt(S, L)
            wtrue = {P: cLt.get(per(P, 0, L), 0) for P in classes}
            info["wtrue"] = wtrue
            W = {}
            if self.branch == "s":
                Dp = Hnc - sum(Rj.values())
                Z = Fr(200 * H * h) - sum(Gh.values())        # in units: 1 <-> 200 H h
                if Dp <= 0 or Z <= 0:
                    return None, "D' or Z", work
                hh = Fr(Dp) * 200 * H * h / Z
                for P, cl in classes.items():
                    wj = (Fr(Gh[P], 200 * H * h) * hh - sum(Del[P]) - Rj[P]) / cl["p"]
                    W[P] = math.floor(wj + Fr(1, 2))
                    info["werr"].append(abs(wj - W[P]))
                    info.setdefault("wdev", []).append(abs(wj - wtrue[P]))
            else:
                inP = set("".join(classes))
                firsts = Counter()
                for t, (tl, b, _, _) in enumerate(arrows):
                    firsts[tl[0]] += cnt[t]
                absent = [b for b in LET if firsts[b] > 0 and b not in inP]
                if absent:
                    b = absent[0]
                    fb = firsts[b]
                    e = Fr(fb, 3 * h * h) * self.tolx
                    zt = Fr(S.count(b), h) + Fr(self.pert(("m", b), 1000), 1000) * e
                    if zt <= 0:
                        return None, "meter sign", work
                    hh = math.floor(Fr(fb) / zt + Fr(1, 2))
                    info["route"] = "A"
                    info["herr"] = abs(Fr(fb) / zt - h)
                    for P, cl in classes.items():
                        wj = (Fr(Gh[P], 200 * H * h) * hh - sum(Del[P]) - Rj[P]) / cl["p"]
                        W[P] = math.floor(wj + Fr(1, 2))
                        info["werr"].append(abs(wj - W[P]))
                elif len(classes) == 1:
                    P, cl = next(iter(classes.items()))
                    p = cl["p"]
                    Lp = p * (L // p)
                    best = None
                    rows = {}
                    for b in LET:
                        nb = P.count(b)
                        Fb = firsts[b] + sum(Del[P][f] for f in range(p) if P[f] == b)
                        delta = p * Fb - nb * C
                        Sb = sum(cnt[t] * (Fr((tl + bb)[:Lp].count(b), Lp) - Fr(nb, p)) ** 2
                                 for t, (tl, bb, _, _) in enumerate(arrows))
                        work["meter_sum"] += len(arrows)
                        rows[b] = (delta, nb)
                        if delta:
                            key = Fr(delta * delta) / Sb
                            if best is None or key > best[0]:
                                best = (key, b)
                    if best is None:
                        return None, "delta = 0", work
                    b = best[1]
                    delta, nb = rows[b]
                    e = Fr(abs(delta), 3 * h * h) * self.tolx
                    zt = Fr(S.count(b), h) + Fr(self.pert(("m", b), 1000), 1000) * e
                    den2 = p * zt - nb
                    if den2 == 0 or (den2 > 0) != (delta > 0):
                        return None, "meter sign", work
                    hh = Fr(delta) / den2
                    wj = (hh - C) / p
                    W[P] = math.floor(wj + Fr(1, 2))
                    info["werr"].append(abs(wj - W[P]))
                    info["route"] = "D"
                    info["bstar"] = b
                else:
                    return None, "meter: no route", work
            for P, cl in classes.items():
                p = cl["p"]
                for f in range(p):
                    af = W[P] + Del[P][f]
                    if af < 0:
                        return None, "negative cycle multiplicity", work
                    if af:
                        mult[per(P, f, L)] += af
        self.info = info
        tot = sum(mult.values())
        if not (L < tot <= H):
            return None, "length", work
        # balanced + weakly connected => Euler circuit exists; the word is S iff mult is the L-spectrum (C_506)
        bal = Counter()
        par = {}

        def fnd(x):
            while par.setdefault(x, x) != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for e, m in mult.items():
            if m:
                bal[e[:-1]] += m
                bal[e[1:]] -= m
                par[fnd(e[:-1])] = fnd(e[1:])
        if any(bal.values()):
            return None, "unbalanced", work
        if len(set(fnd(x) for x in list(par))) != 1:
            return None, "disconnected", work
        spec = +mult
        return spec, "word", work


def oracle_run(S, L, H, mode, branch, **kw):
    o = Oracle(S, L, H, mode, branch, **kw)
    spec, why, work = o.run()
    right = spec is not None and spec == cycnt(S, L)
    return right, spec, why, work, getattr(o, "info", {})


def work_ok(work, L, H, k):
    V = 2 * H
    return (work["vertices"] <= V and work["fresh_relay"] <= (L - k) + V and work["twoblock"] <= 3 * V
            and work["reveal"] <= V + 1)


# ================================================================== [U5] small members
def make(rng, L, shape):
    lam = L - 1
    base = rword(rng, rng.randint(5 * L, 8 * L))
    cut = rng.randint(L, 2 * L)
    if shape == "run":
        mid = "A" * (L + rng.randint(0, 4))
    elif shape == "per3":
        mid = per("ACG", 0, L + rng.randint(2, 9))
    elif shape == "run>M":
        mid = "A" * (L + rng.randint(10, 3 * L))
    elif shape == "norun":
        mid = rword(rng, L) + base[:L + 5]
    elif shape == "MED A":
        mid = "A" * (L + rng.randint(0, 5)) + rword(rng, rng.randint(L + 3, 2 * L)) + "A" * rng.randint(L // 2, L - 2)
    elif shape == "MED AC":
        mid = (per("AC", 0, L + rng.randint(1, 7)) + rword(rng, rng.randint(L + 3, 2 * L))
               + per("AC", rng.randrange(2), rng.randint(L // 2, L - 2)))
    elif shape == "MED ACG x2":
        mid = (per("ACG", 0, L + rng.randint(2, 9)) + rword(rng, rng.randint(L + 3, 2 * L))
               + per("ACG", 1, rng.randint(L // 2, L - 3)) + rword(rng, rng.randint(L + 3, 2 * L))
               + per("ACG", 2, rng.randint(L // 2, L - 3)))
    elif shape == "DOM A":
        return "A" * rng.randint(18 * L, 28 * L) + rword(rng, rng.randint(3, 8))
    elif shape == "DOM two":
        return ("A" * rng.randint(18 * L, 25 * L) + rword(rng, rng.randint(2, 4)) + "T"
                + per("CG", 0, rng.randint(2 * L, 3 * L)) + rword(rng, rng.randint(2, 5)))
    elif shape == "DOM ACGT":
        return per("ACGT", 0, rng.randint(20 * L, 30 * L)) + rword(rng, rng.randint(3, 9))
    elif shape == "DOM AC+G":
        return per("AC", 0, rng.randint(20 * L, 30 * L)) + rword(rng, rng.randint(3, 8), "ACG")
    return base[:cut] + mid + base[cut:]


SHAPES5 = ["run", "per3", "run>M", "norun", "MED A", "MED AC", "MED ACG x2", "DOM A", "DOM two", "DOM ACGT", "DOM AC+G"]


def scales(h, L):
    j = 1
    while L * 2 ** j < h:
        j += 1
    return [L * 2 ** j, L * 2 ** (j + 1)]


def block_U5():
    B = "U5"
    rng = random.Random(23005)
    modes = ("exact", "hi", "lo", "alt", "rand")
    st = Counter()
    fails = []
    werr = Counter()
    wbad = []
    for L in ((16, 24, 32) if not QUICK else (16, 24)):
        for shape in SHAPES5:
            if shape == "DOM ACGT" and pR(L) < 4:
                continue
            got = 0
            tries = 0
            while got < (3 if not QUICK else 1) and tries < 500:
                tries += 1
                S = make(rng, L, shape)
                if not is_prim(S) or len(S) <= L:
                    continue
                I = analyse(S, L)
                if shape.startswith("MED") and not (I["mem_s"] and not I["gap"]):
                    continue
                if shape.startswith("DOM") and not (I["mem_m"] and not I["r4"] and I["J"] >= 1):
                    continue
                if not shape.startswith(("MED", "DOM")) and not (I["mem_rr"] and (shape == "norun") == (I["J"] == 0)):
                    continue
                got += 1
                st["shape:" + shape] += 1
                for br, memb in (("s", I["mem_s"]), ("m", I["mem_m"])):
                    if not memb:
                        continue
                    for H in scales(len(S), L):
                        k = min(klog(H), L // 2)
                        for mode in modes:
                            right, spec, why, work, info = oracle_run(S, L, H, mode, br, seed=st["runs"],
                                                                      tolx=3 if MUT else 1)
                            st["runs"] += 1
                            if not right:
                                fails.append((L, shape, br, H, mode, why))
                            if not work_ok(work, L, H, k):
                                wbad.append((L, shape, H, dict(work)))
                            for x in info.get("werr", []):
                                werr[br] = max(werr[br], float(x))
                            if info.get("route"):
                                st["route" + info["route"]] += 1
    allshapes = all(st["shape:" + s] > 0 for s in SHAPES5)
    check(B, not fails, "independent oracle: %d member runs (both branches, 5 modes, 2 scales) give G_S exactly "
          "(%d failures; %s)" % (st["runs"], len(fails), fails[:1]))
    check(B, not wbad and allshapes and st["routeA"] > 0 and st["routeD"] > 0,
          "work counters within the budget with the R-PR-1 memo (vertices <= 2H, fresh relays <= L-k+V, two-block <= 3V, "
          "reveal passes <= V+1); shapes %s; routes A %d, D %d; worst winding error s %.3f, m %.3f"
          % ({s: st["shape:" + s] for s in SHAPES5}, st["routeA"], st["routeD"], werr["s"], werr["m"]))
    return st


# ================================================================== [U6], [U7] L = 1000 words
def words1000():
    W = {}
    rng = random.Random(50641)
    b = rword(rng, 7000)
    W["MED"] = b[:2000] + "A" * 1002 + b[2000:5000] + "A" * 600 + b[5000:]
    rng = random.Random(50651)
    b = rword(rng, 6000)
    W["MED3"] = b[:2000] + per("ACG", 0, 1002) + b[2000:4500] + per("ACG", 0, 600) + b[4500:]
    rng = random.Random(50643)
    W["DOM"] = "A" * 4990 + "C" + rword(rng, 9)
    rng = random.Random(50652)
    W["DOM2"] = "A" * 4000 + rword(rng, 30) + per("CG", 0, 1000) + rword(rng, 30)
    rng = random.Random(50653)
    W["DOM4"] = per("ACGT", 0, 4960) + rword(rng, 40)
    rng = random.Random(50654)
    b = rword(rng, 5000)
    W["SHADOW"] = b[:2000] + "A" * 1002 + "C" + "A" * 600 + b[2000:]
    rng = random.Random(50655)
    b = rword(rng, 6000)
    X = rword(rng, 60)
    W["SAMECTX"] = b[:2000] + "A" * 1002 + "C" + X + b[2000:4500] + "A" * 600 + "C" + X + b[4500:]
    rng = random.Random(50656)
    bal = list("A" * 25 + "C" * 25)
    rng.shuffle(bal)
    W["BAL"] = per("AC", 0, 4950) + "".join(bal)
    rng = random.Random(50657)
    W["TWO"] = "A" * 4500 + rword(rng, 150) + per("CGT", 0, 1200) + rword(rng, 150)
    return W


def bf_validate_best():
    """Corollary B1 (own implementation) against brute-force own-length fibres."""
    bad = 0
    n = 0
    for alpha, hmax in (("AC", 11 if not QUICK else 9), ("ACG", 7 if not QUICK else 6)):
        for h in range(3, hmax + 1):
            allw = ["".join(t) for t in itertools.product(alpha, repeat=h)]
            for L in range(2, h + 1):
                spec = defaultdict(set)
                for w in allw:
                    spec[tuple(sorted(cycnt(w, L).items()))].add(least_rot(w))
                for S in necklaces(alpha, h):
                    if len(set(S)) < len(alpha):
                        continue
                    truth = len(spec[tuple(sorted(cycnt(S, L).items()))]) == 1
                    n += 1
                    if in_C506(S, L) != truth:
                        bad += 1
    return n, bad


TABLE = dict(MED=(8602, 40, {"A": (1, 1, 1)}, 7078, 0.22, "s+m", "gap"),
             MED3=(7602, 40, {"ACG": (3, 1, 1)}, 6075, 0.25, "s+m", "gap"),
             DOM=(5000, 38, {"A": (1, 1, 0)}, 47, 105.4, "m", "r4"),
             DOM2=(5060, 38, {"A": (1, 1, 0), "CG": (2, 1, 0)}, 133, 89.4, "m", "r4"),
             DOM4=(5000, 38, {"ACGT": (4, 1, 0)}, 75, 65.7, "m", "r4"))


def block_U6(W, AN):
    B = "U6"
    n, bad = bf_validate_best()
    check(B, bad == 0 and n > 1000, "own compacted-BEST C_506 test agrees with brute-force fibres on %d cases" % n)
    L = 1000
    for name, (h, ks, cls, Dp, Om, br, why) in TABLE.items():
        S = W[name]
        I = AN[name]
        got_cls = {P: (c["p"], c["long"], c["med"]) for P, c in I["classes"].items()}
        tab = (len(S) == h and I["k"] == ks and got_cls == cls and I["Dp"] == Dp
               and abs(float(I["Omega"]) - Om) < 0.051)
        memb = (I["mem_s"] and I["mem_m"]) if br == "s+m" else (I["mem_m"] and not I["mem_s"])
        if MUT and name == "DOM":
            memb = I["mem_s"]
        outrr = not I["mem_rr"] and (not I["gap"] if why == "gap" else not I["r4"])
        cl = I["c506"] and I["r1"] and I["r2"] and I["iso"] and I["r5"] and I["r6p"]
        two = max(cycnt(S, L).values()) >= 2 or max(cycnt(S, L - 1).values()) >= 2
        side = (two and is_prim(S) and 2 * L <= len(S) and not I["r1_all"]
                and not (len(set(S)) == 2 and min(Counter(S).values()) == 1))
        check(B, tab and memb and outrr and cl and side,
              "%s: h %d, k_S %d, classes %s, D' %d, Omega %.2f, absent %s, b* %s, largest run-window count %d; C_506, (R1),(R2),(R3M),(R5),(R6+); "
              "branch %s; outside H_RR (%s fails); (KRmu) fails; dmin <= 1; 2L <= h"
              % (name, len(S), I["k"], got_cls, I["Dp"], float(I["Omega"]), I["absent"], I["bstar"], I["maxrun"], br, why))
    # DOM4: route D threshold
    I = AN["DOM4"]
    hs = [float(r["hstar"]) for r in I["lm_rows"].values() if r["delta"] != 0]
    check(B, I["lmD"] and not I["absent"] and max(hs) <= 0.078 + 1e-9,
          "DOM4: no absent letter, route D condition holds for b* = %s; h*_b over delta != 0: max %.4f (note: <= 0.078)"
          % (I["bstar"], max(hs)))
    # oracle runs at H_0
    plan = dict(MED=[("s", "hi"), ("m", "lo"), ("s", "alt")], MED3=[("s", "alt"), ("m", "hi")],
                DOM=[("m", "hi"), ("m", "alt"), ("m", "lo")], DOM2=[("m", "lo"), ("m", "hi")],
                DOM4=[("m", "hi"), ("m", "lo"), ("m", "rand")])
    if QUICK:
        plan = dict(MED=[("s", "hi")], DOM=[("m", "hi")], DOM4=[("m", "lo")])
    for name, runs in plan.items():
        S = W[name]
        H = scales(len(S), L)[0]
        k = min(klog(H), L // 2)
        for br, mode in runs:
            t0 = time.time()
            right, spec, why, work, info = oracle_run(S, L, H, mode, br, seed=17, tolx=3 if MUT else 1)
            check(B, right and work_ok(work, L, H, k),
                  "%s: oracle branch %s (%s, H = %d) rebuilds G_S [%s]; vertices %d, fresh relays %d <= %d (R-PR-1 wording: %d), two-block %d; "
                  "route %s, winding error %.4f (%.0fs)"
                  % (name, br, mode, H, why, work["vertices"], work["fresh_relay"], L - k + 2 * H, work["relay"], work["twoblock"],
                     info.get("route"), max([float(x) for x in info.get("werr", [0])] or [0]), time.time() - t0))


def block_U7(W, AN):
    B = "U7"
    L = 1000
    # SHADOW
    S = W["SHADOW"]
    I = AN["SHADOW"]
    sh = I["classes"]["A"]["shadow"]
    H = scales(len(S), L)[0]
    k = min(klog(H), L // 2)
    x, phi, r = sh[0]
    bend = S[(x + r) % len(S)]
    cF = cycnt(S, L).get("A" * (L - 1) + bend, 0)
    T = ext(S, L + 2)
    cB = sum(1 for y in range(len(S)) if T[y:y + k] == "A" * k and T[y + L - 1 - k:y + L] == "A" * k + bend)
    res = [oracle_run(S, L, H, m, "s", seed=31) for m in ("exact", "hi", "alt")]
    check(B, I["c506"] and not I["iso"] and (cB == cF + 1) != MUT and len(S) == 6603 and not I["r1"]
          and all(not rr[0] and rr[1] is None for rr in res),
          "SHADOW: h %d, in C_506, ISO fails (%d shadowed), c(B) = %d vs c(A^999 %s) = %d, (R1) fails; oracle refuses in "
          "3 modes (%s)" % (len(S), len(sh), cB, bend, cF, [rr[2] for rr in res]))
    S = W["SAMECTX"]
    I = AN["SAMECTX"]
    check(B, I["c506"] and I["iso"] and not I["r1"] and len(S) == 7724,
          "SAMECTX: h %d, in C_506, ISO holds, (R1) fails (first uncertified non-run window at %s)" % (len(S), I["r1_first"]))
    S = W["BAL"]
    I = AN["BAL"]
    H = scales(len(S), L)[0]
    rm = oracle_run(S, L, H, "exact", "m", seed=32)
    rs = oracle_run(S, L, H, "hi", "s", seed=32)
    rsl = oracle_run(S, L, H, "lo", "s", seed=32)
    check(B, I["c506"] and I["J"] == 1 and all(v["delta"] == 0 for v in I["lm_rows"].values()) and not I["absent"]
          and not I["r4"] and not I["mem_s"] and not I["mem_m"] and rm[1] is None and not rs[0] and rs[1] is not None,
          "BAL: in C_506, J = 1, delta_b = 0 for all b, no absent letter, (R4) fails (Omega %.1f); branch m refuses (%s); "
          "branch s at hi returns a wrong word (%s), at lo: %s; base clauses hold: %s"
          % (float(I["Omega"]), rm[2], rs[2], rsl[2], I["base"]))
    S = W["TWO"]
    I = AN["TWO"]
    H = scales(len(S), L)[0]
    rm = oracle_run(S, L, H, "exact", "m", seed=33)
    rs = oracle_run(S, L, H, "lo", "s", seed=33)
    check(B, I["c506"] and I["J"] == 2 and not I["absent"] and not I["r4"] and not I["mem_m"] and rm[2] == "meter: no route"
          and not rs[0],
          "TWO: in C_506, J = 2, no absent letter, (R4) fails (Omega %.1f); branch m: %s; branch s at lo: %s (%s); "
          "base clauses hold: %s" % (float(I["Omega"]), rm[2], "wrong word" if rs[1] is not None else "refused", rs[2], I["base"]))
    S = W["MED"]
    H = scales(len(S), L)[0]
    ro = [oracle_run(S, L, H, m, "s", seed=34, old_break=True) for m in ("exact", "hi")]
    check(B, all(rr[1] is None for rr in ro), "MED with XREP-R's end pattern: refused (%s)" % [rr[2] for rr in ro])
    S = W["DOM"]
    H = scales(len(S), L)[0]
    rd = oracle_run(S, L, H, "hi", "s", seed=35)
    check(B, (not rd[0] and rd[1] is not None) != MUT,
          "DOM through branch s at worst-case estimates: wrong word (%s), winding off by %.2f laps (note: 1.33 worst case)"
          % (rd[2], max([float(x) for x in rd[4].get("wdev", [0])] or [0])))


# ================================================================== main
def main():
    t0 = time.time()
    print("[U1] Lemma TB"); block_U1()
    print("[U2] Lemmas HF, ST, GI', MK'"); block_U2()
    print("[U3] Lemma LM"); block_U3()
    print("[U4] constants"); block_U4()
    print("[U5] oracle on small members"); block_U5()
    print("[U6] L = 1000 members")
    W = words1000()
    AN = {}
    for name in ("MED", "MED3", "DOM", "DOM2", "DOM4", "SHADOW", "SAMECTX", "BAL", "TWO"):
        AN[name] = analyse(W[name], 1000)
    block_U6(W, AN)
    print("[U7] obstruction witnesses"); block_U7(W, AN)
    blocks = sorted(set(b for b, _, _ in RES))
    failed = sorted(set(b for b, okk, _ in RES if not okk))
    print("time %.0fs" % (time.time() - t0))
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (len(failed), len(blocks)))
        sys.exit(1 if len(failed) == len(blocks) else 2)
    if failed:
        print("FAIL: %d of %d checks failed (blocks %s)" % (sum(1 for r in RES if not r[1]), len(RES), failed))
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (len(RES), len(blocks), " ".join(blocks)))


if __name__ == "__main__":
    main()
