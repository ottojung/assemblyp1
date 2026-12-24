#!/usr/bin/env python3
"""Verifier for periodic-run-counts-506.md (XREP-R: exact counts of windows inside long periodic stretches; #506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_periodic_run_counts.py [--mutate] [--quick]

Blocks
  [A] Lemma PC (periodic counts) by brute force: every primitive binary word with h <= 11, every
      ternary word with h <= 7, and planted random words; every small primitive period word P,
      every L and every k: the position form of N_phi and c(F_phi), the count formula
      c(F_phi) = N_phi - sum_psi a(phi, psi) T_psi under GAP_P(k), the closed form of a(phi, psi),
      the end and start patterns of length k + 1; and how often the formula fails without GAP.
  [B] Lemma ST, Lemma FL and the graph identity on random small words: cycle arrows are exactly the
      P-periodic L-windows; run/non-run arrows are breaking or entering; all phase k-mers occur;
      flow a_phi = w + Delta_phi; N_phi = w + K_phi; h = D' + sum G_j; least k-mer is non-run; the K_j
      are disjoint; classes with repeated phase k-mers searched under GAP (none found).
  [C] Lemma SC (self-consistency): exact margin, and every sign pattern of worst-case errors on
      random admissible data; the coordinator's unit route fails at XREP' precision.
  [D] Proposition SC'' (constants): exact Need on every (L, j) with H < 12800 (W_blk with XREP''s
      rounding term), the ratio to XREP' as merged, majorant on 42 <= k <= 400 and the tail k > 400 by
      term expansion (audit R-PR-2).
  [E] Oracle runs of XREP-R (exact-oracle estimates moved inside their tolerances, five modes, two
      scales) on random small members of eight shapes, the high-threshold instance, and non-members;
      relay arrays as the algorithm keeps them (inherited; one memo per class, audit R-PR-1) and work
      counters (relay estimates, reveal passes, arrows) against their bounds; the vertex cap reached at
      scales below the truth's length and refusing exactly then.
  [F] Explicit members M1, M2, M3 at L = 1000: class facts, (KRmu) failure (outside H_XR'),
      C_506 by the compacted BEST count, outside-row facts, oracle runs.
  [G] Obstructions: medium stretches (GAP fails, member of C_506, end pattern overcounts, refused at
      the flow test in exact and four perturbation modes), period
      above the low threshold (certificates fail, high instance covers it), (DOM) failure.
  [L] Relative links of the note resolve in its own folder (docs/research/).
"""
import sys
import math
import random
import itertools
import re
import os
import hashlib
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
N_OK = [0]
BAD = []
INFO = {}
LET = "ACGT"
MCAP = 4


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# --------------------------------------------------------------------------- word tools
def cyc(S, x, j):
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    out = []
    while j > 0:
        t = min(j, h - x)
        out.append(S[x:x + t])
        j -= t
        x = 0
    return "".join(out)


def windows(S, j):
    if j <= len(S):
        T = S + S[:j]
        return [T[x:x + j] for x in range(len(S))]
    return [cyc(S, x, j) for x in range(len(S))]


def cnt(S, j):
    return Counter(windows(S, j))


def is_prim(S):
    return (S + S).find(S, 1) == len(S)


def canon_fast(S):
    """least rotation (Booth)."""
    s = S + S
    n = len(S)
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = s[j]
        i = f[j - k - 1]
        while i != -1 and sj != s[k + i + 1]:
            if sj < s[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != s[k + i + 1]:
            if sj < s[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return s[k:k + n]


def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def kS(h, L):
    return min(klog(h), L // 2)


def p_low(L):
    """low run threshold p_R(L) = floor((L - 1 - floor(L/2))/2)."""
    return (L - 1 - L // 2) // 2


def p_high(L):
    return (L - 1) // 2


def smallest_period_le(F, thr):
    """smallest period p <= thr of the string F (None if none)."""
    n = len(F)
    if thr <= 0:
        return None
    m = max(1, min(32, n - thr))
    pre = F[:m]
    p = F.find(pre, 1)
    while p != -1 and p <= thr:
        if F[p:] == F[:n - p]:
            return p
        p = F.find(pre, p + 1)
    return None


def bareiss(A):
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
            A[r][i] = 0
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def in_C506_best(S, L, E=None):
    """C_506 test via the compacted BEST count (XREP note Corollary B1)."""
    if not is_prim(S):
        return False
    if E is None:
        E = cnt(S, L)
    outs = defaultdict(list)
    ins = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    verts = set(outs) | set(ins)
    br = set(v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1)
    if not br:
        return True
    units = []
    for v in br:
        for e in outs[v]:
            m = E[e]
            w = e[1:]
            while w not in br:
                e2 = outs[w][0]
                if E[e2] != m:
                    return None          # inconsistent multiplicity on a unitig (impossible)
                w = e2[1:]
            units.append((v, w, m))
    nodes = sorted(br)
    ix = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    lap = [[0] * n for _ in range(n)]
    dout = [0] * n
    pm = 1
    for (a, b, m) in units:
        i, j = ix[a], ix[b]
        dout[i] += m
        if i != j:
            lap[i][i] += m
            lap[i][j] -= m
        pm *= math.factorial(m)
    ec = bareiss([row[1:] for row in lap[1:]])
    for d in dout:
        ec *= math.factorial(d - 1)
    return ec == pm


def fibre_bf(S, L, alpha):
    """own-length L-spectrum fibre by brute force (tiny words)."""
    h = len(S)
    key = sorted(windows(S, L))
    out = set()
    for t in itertools.product(alpha, repeat=h):
        T = "".join(t)
        if sorted(windows(T, L)) == key:
            out.add(canon_fast(T))
    return out


def reps(alpha, h):
    return sorted(set(canon_fast("".join(p)) for p in itertools.product(alpha, repeat=h)))


def prim_words(alpha, pmax):
    out = []
    for p in range(1, pmax + 1):
        for t in itertools.product(alpha, repeat=p):
            P = "".join(t)
            if is_prim(P) and canon_fast(P) == P:
                out.append(P)
    return out


def rnd_word(rng, n, alpha=LET):
    return "".join(rng.choice(alpha) for _ in range(n))


def periodic(P, phi, n):
    p = len(P)
    return "".join(P[(phi + i) % p] for i in range(n))


# --------------------------------------------------------------------------- P-match machinery (brute force)
def match_len(S, P, x, phi):
    """l_phi(x): length of the P-match starting at x with phase phi (None if >= h + p: infinite)."""
    h, p = len(S), len(P)
    i = 0
    cap = h + p
    while i < cap and S[(x + i) % h] == P[(phi + i) % p]:
        i += 1
    return None if i >= cap else i


def left_len(S, P, e, psi):
    """lambda_psi(e): number of letters before e that match P^infty ending at phase psi - 1."""
    h, p = len(S), len(P)
    i = 0
    cap = h + p
    while i < cap and S[(e - 1 - i) % h] == P[(psi - 1 - i) % p]:
        i += 1
    return None if i >= cap else i


def a_closed(phi, psi, k, lam, p):
    d = (psi - phi - k) % p
    if d > lam - 1 - k:
        return 0
    return (lam - 1 - k - d) // p + 1


def a_direct(phi, psi, k, lam, p):
    return sum(1 for d in range(k, lam) if (d - (psi - phi)) % p == 0)


def pc_check(S, P, L, ks, ell, lft, mut=False):
    """Lemma PC on one (S, P, L) for each k in ks; returns (ngap, nlong, bad, nofail_without_gap)."""
    h, p = len(S), len(P)
    lam = L - 1
    cF = cnt(S, lam)
    res = dict(gap=0, longgap=0, bad=[], fail_nogap=0, nogap=0)
    # maximal matches: lengths at left breaks
    rs = [ell[(x, phi)] for x in range(h) for phi in range(p)
          if S[(x - 1) % h] != P[(phi - 1) % p] and ell[(x, phi)] >= 1]
    for k in ks:
        ck = cnt(S, k)
        ck1 = cnt(S, k + 1)
        N = [sum(1 for x in range(h) if ell[(x, phi)] >= k) for phi in range(p)]
        cFp = [sum(1 for x in range(h) if ell[(x, phi)] >= lam) for phi in range(p)]
        for phi in range(p):
            if N[phi] != ck.get(periodic(P, phi, k), 0):
                res["bad"].append(("N", S, P, L, k, phi))
            if cFp[phi] != cF.get(periodic(P, phi, lam), 0):
                res["bad"].append(("F", S, P, L, k, phi))
        gap = all(not (k <= r <= lam - 1) for r in rs)
        T = [sum(1 for e in range(h) if S[e] != P[psi] and lft[(e, psi)] >= lam) for psi in range(p)]
        lo, hi = (k, lam) if not mut else (k, lam + 1)
        pred = []
        for phi in range(p):
            A = 0
            for psi in range(p):
                ad = sum(1 for d in range(lo, hi) if (d - (psi - phi)) % p == 0)
                if not mut and ad != a_closed(phi, psi, k, lam, p):
                    res["bad"].append(("a", phi, psi, k, lam, p))
                A += ad * T[psi]
            pred.append(N[phi] - A)
        if gap:
            res["gap"] += 1
            if sum(T) > 0:
                res["longgap"] += 1
            if pred != cFp:
                res["bad"].append(("formula", S, P, L, k))
            for psi in range(p):
                endp = sum(ck1.get(periodic(P, (psi - k) % p, k) + b, 0) for b in sorted(set(S) | set(P)) if b != P[psi])
                endF = sum(cnt_get(S, periodic(P, (psi - lam) % p, lam) + b, L) for b in sorted(set(S) | set(P)) if b != P[psi])
                if not (endp == T[psi] == endF):
                    res["bad"].append(("end", S, P, L, k, psi))
            for phi in range(p):
                stp = sum(ck1.get(b + periodic(P, phi, k), 0) for b in sorted(set(S) | set(P)) if b != P[(phi - 1) % p])
                stn = sum(1 for x in range(h) if S[(x - 1) % h] != P[(phi - 1) % p] and ell[(x, phi)] >= lam)
                stF = sum(cnt_get(S, b + periodic(P, phi, lam), L) for b in sorted(set(S) | set(P)) if b != P[(phi - 1) % p])
                if not (stp == stn == stF):
                    res["bad"].append(("start", S, P, L, k, phi))
        else:
            res["nogap"] += 1
            if pred != cFp:
                res["fail_nogap"] += 1
    return res


_cntcache = {}


def cnt_get(S, w, j):
    key = (S, j)
    if key not in _cntcache:
        if len(_cntcache) > 64:
            _cntcache.clear()
        _cntcache[key] = cnt(S, j)
    return _cntcache[key].get(w, 0)


def block_A():
    B = "A"
    tot = dict(cases=0, gap=0, longgap=0, nogap=0, fail_nogap=0)
    bad = []
    words = []
    for h in range(4, 12 if not QUICK else 10):
        words += [(S, "AC") for S in reps("AC", h) if is_prim(S)]
    for h in range(4, 8 if not QUICK else 7):
        words += [(S, "ACG") for S in reps("ACG", h) if is_prim(S)]
    rng = random.Random(50620)
    for t in range(60 if not QUICK else 20):
        P = rng.choice(["A", "AC", "ACG", "AAC", "ACGT"])
        r = rng.randint(6, 24)
        S = rnd_word(rng, rng.randint(6, 30)) + periodic(P, rng.randrange(len(P)), r)
        if rng.random() < 0.4:
            S += periodic(P, rng.randrange(len(P)), rng.randint(3, 12)) + rnd_word(rng, rng.randint(2, 10))
        if is_prim(S):
            words.append((S, "ACGT"))
    for S, alpha in words:
        h = len(S)
        Ps = prim_words(alpha if alpha != "ACGT" else "AC", 3 if alpha == "AC" else 2)
        if alpha == "ACGT":
            Ps = ["A", "C", "AC", "ACG", "AAC", "ACGT", "AG"]
        for P in Ps:
            if len(P) >= h:
                continue
            p = len(P)
            ell = {}
            lft = {}
            inf = False
            for x in range(h):
                for phi in range(p):
                    v = match_len(S, P, x, phi)
                    w = left_len(S, P, x, phi)
                    if v is None or w is None:
                        inf = True
                    ell[(x, phi)] = v if v is not None else 10 ** 9
                    lft[(x, phi)] = w if w is not None else 10 ** 9
            if inf:
                continue
            for L in range(3, h + 1):
                lam = L - 1
                ks = list(range(1, lam))
                if not ks:
                    continue
                r = pc_check(S, P, L, ks, ell, lft, mut=MUT)
                tot["cases"] += len(ks)
                for key in ("gap", "longgap", "nogap", "fail_nogap"):
                    tot[key] += r[key]
                bad += r["bad"]
    ok(B, not bad, "Lemma PC: position forms, closed form of a, count formula under GAP, end/start patterns (%d bad; first %s)"
       % (len(bad), bad[:2]))
    ok(B, tot["longgap"] > 1000, "Lemma PC exercised with long stretches under GAP: %d (S, P, L, k) cases" % tot["longgap"])
    ok(B, tot["fail_nogap"] > 0, "without GAP the formula fails in %d of %d cases" % (tot["fail_nogap"], tot["nogap"]))
    INFO["A"] = tot


# --------------------------------------------------------------------------- class analysis (H_RR at a threshold)
def arc_overlap(a, r1, b, r2, h):
    tot = 0
    for bb in (b - h, b, b + h):
        tot += max(0, min(a + r1, bb + r2) - max(a, bb))
    return tot


def rr_analysis(S, L, thr, kk, need_c506=True, M=MCAP):
    """facts of S for the class H_RR at run threshold thr and cap kk (kk = k_S(h) for the class)."""
    h = len(S)
    lam = L - 1
    T2 = S + S[:L + 1]
    Fw = [T2[x:x + lam] for x in range(h)]
    cF = Counter(Fw)
    per_of = {}
    for w in cF:
        per_of[w] = smallest_period_le(w, thr)
    classes = {}
    for w, p in per_of.items():
        if p:
            P = canon_fast(w[:p])
            classes.setdefault(P, set()).add(w)
    kw = [T2[x:x + kk] for x in range(h)]
    ck = Counter(kw)
    info = dict(h=h, J=len(classes), classes={}, gap=True, r6=True)
    longs = []
    for P, ws in classes.items():
        p = len(P)
        kap = defaultdict(list)
        for phi in range(p):
            kap[periodic(P, phi, kk)].append(phi)
        matches = []
        for y in range(h):
            phs = kap.get(kw[y])
            if not phs:
                continue
            for phi in phs:
                if S[(y - 1) % h] != P[(phi - 1) % p]:
                    r = match_len(S, P, y, phi)
                    matches.append((y, phi, r if r is not None else 10 ** 9))
        rs = [r for (_, _, r) in matches]
        gapP = all(not (kk <= r <= lam - 1) for r in rs)
        lg = [(y, phi, r) for (y, phi, r) in matches if r >= lam]
        G = sum(ck.get(x, 0) for x in set(periodic(P, phi, kk) for phi in range(p)))
        info["classes"][P] = dict(p=p, gap=gapP, T=len(lg), longs=lg, G=G, rs=sorted(rs),
                                  nwin=len(ws))
        info["gap"] &= gapP
        for (y, phi, r) in lg:
            longs.append((P, y, min(r, h)))
    for i in range(len(longs)):
        for j in range(i + 1, len(longs)):
            if longs[i][0] != longs[j][0]:
                if arc_overlap(longs[i][1], longs[i][2], longs[j][1], longs[j][2], h) >= kk:
                    info["r6"] = False
    Ptot = sum(c["p"] for c in info["classes"].values())
    Gtot = sum(c["G"] for c in info["classes"].values())
    Dp = h - Gtot
    info["P"], info["Dp"] = Ptot, Dp
    info["Omega"] = max((Fr(c["G"] * Ptot, c["p"] * Dp) for c in info["classes"].values()), default=Fr(0)) if Dp > 0 else None
    info["dom"] = (Dp > 0 and info["Omega"] + Fr(Ptot, 2 * Dp) <= 23) if classes else True
    # (R1), (R2): non-run windows
    w = L - kk
    kc = [ck[x] for x in kw]
    ext = kc + kc[:w]
    dq = deque()
    r1 = True
    r1_any = True
    maxnr = 0
    cstar = None
    viol = None
    for i in range(h + w - 1):
        while dq and ext[dq[-1]] >= ext[i]:
            dq.pop()
        dq.append(i)
        if dq[0] <= i - w:
            dq.popleft()
        if i >= w - 1:
            x = i - w + 1
            F = Fw[x]
            mn = ext[dq[0]]
            if per_of[F] is None:
                maxnr = max(maxnr, cF[F])
                cstar = cF[F] if cstar is None else min(cstar, cF[F])
                if mn != cF[F]:
                    r1 = False
                    if viol is None:
                        viol = x
            if mn != cF[F]:
                r1_any = False
    info["r1"], info["r1_viol"], info["krmu_all"] = r1, viol, r1_any
    info["r2"] = maxnr <= M
    info["maxnr"] = maxnr
    info["cstar"] = cstar
    info["maxrun"] = max((cF[w] for w, p in per_of.items() if p), default=0)
    # (R5) gcd of non-cycle L-window counts; (R7) run k-mers above c*
    EL = Counter(T2[x:x + L] for x in range(h))
    g = 0
    for e, m in EL.items():
        if not (per_of.get(e[:-1]) and per_of.get(e[1:])):
            g = math.gcd(g, m)
    info["gcd_nc"] = g
    info["r5"] = (g == 1) if classes else True
    runk = set()
    runk2 = set()
    kh = L // 2
    for P, c in info["classes"].items():
        for phi in range(c["p"]):
            runk.add(periodic(P, phi, kk))
            runk2.add(periodic(P, phi, kh))
    ckh = Counter(T2[x:x + kh] for x in range(h)) if classes else {}
    info["r7"] = all(ckh.get(x, 0) > (cstar or 0) for x in runk2)
    info["min_kmer_nonrun"] = (min(ck.values()) < min((ck[x] for x in runk), default=10 ** 9))
    info["c506"] = in_C506_best(S, L, EL) if need_c506 else None
    info["U"] = (min(cF.values()) == 1)
    info["member"] = (L < h and info["r1"] and info["r2"] and info["gap"] and info["dom"] and info["r5"]
                      and info["r6"] and (info["c506"] is not False))
    return info


# --------------------------------------------------------------------------- block B: Lemmas ST, FL, graph identity
def graph_facts(S, L, thr, k, mut=False):
    """check Lemmas ST(i)-(iii), FL and the identities on one word, threshold thr, k-mer length k."""
    h = len(S)
    lam = L - 1
    bad = []
    EL = cnt(S, L)
    cF = cnt(S, lam)
    ck = cnt(S, k)
    per = {w: smallest_period_le(w, thr) for w in cF}
    cls = {}
    for w, p in per.items():
        if p:
            cls[w] = canon_fast(w[:p])
    # (i) cycle arrows are the P-periodic L-windows; (ii) run/non-run arrows break or enter
    for e in EL:
        t, hd = e[:-1], e[1:]
        pe = smallest_period_le(e, thr)
        if (t in cls and hd in cls) != (pe is not None):
            bad.append(("cyc", S, L, e))
        if t in cls and hd in cls and cls[t] != cls[hd]:
            bad.append(("two-class", S, L, e))
        if t in cls and hd not in cls:
            P = cls[t]
            p = len(P)
            phi = (P + P).find(t[:p])
            if e[-1] == P[(phi + lam) % p]:
                bad.append(("break", S, L, e))
        if hd in cls and t not in cls:
            P = cls[hd]
            p = len(P)
            phi = (P + P).find(hd[:p])
            if e[0] == P[(phi - 1) % p]:
                bad.append(("enter", S, L, e))
    # (iii) phase k-mers occur (p <= floor((L-1)/2), k <= floor(L/2)); (FL) flow
    out = dict(classes=0)
    for P in set(cls.values()):
        p = len(P)
        out["classes"] += 1
        if k <= L // 2 and p <= (L - 1) // 2:
            for phi in range(p):
                if ck.get(periodic(P, phi, k), 0) == 0:
                    bad.append(("kmer", S, L, P, phi))
        a, beta, epsn, cFp = [], [], [], []
        for phi in range(p):
            Fp = periodic(P, phi, lam)
            cFp.append(cF.get(Fp, 0))
            nxt = P[(phi + lam) % p]
            a.append(EL.get(Fp + nxt, 0))
            beta.append(sum(EL.get(Fp + b, 0) for b in LET if b != nxt))
            prv = P[(phi - 1) % p]
            epsn.append(sum(EL.get(b + Fp, 0) for b in LET if b != prv))
        for phi in range(p):
            if cFp[phi] != a[phi] + beta[phi]:
                bad.append(("out", S, L, P, phi))
            if a[(phi + 1) % p] != a[phi] + (0 if mut else epsn[(phi + 1) % p]) - beta[(phi + 1) % p]:
                bad.append(("flow", S, L, P, phi))
    return bad, out


def gi_identities(S, L, thr, k, info, bad, dup):
    """Lemma GI identities and N >= 2T (low threshold) on one planted word under GAP and (R6)."""
    # graph identity N = w + K, h = D' + sum G, least k-mer non-run (low threshold)
    h = len(S)
    lam = L - 1
    EL = cnt(S, L)
    ck = cnt(S, k)
    cyc_e = set()
    for P0, c in info["classes"].items():
        for phi in range(c["p"]):
            cyc_e.add(periodic(P0, phi, L))
    H0 = sum(m for e, m in EL.items() if e not in cyc_e)
    Ksum = 0
    seenK = set()
    for P0, c in info["classes"].items():
        Kj = set(periodic(P0, phi, k) for phi in range(c["p"]))
        if Kj & seenK:
            bad.append(("Kdisjoint", S, L, P0))       # Lemma GI: the K_j are disjoint under (R6)
        seenK |= Kj
    for P0, c in info["classes"].items():
        p = c["p"]
        a = [EL.get(periodic(P0, phi, L), 0) for phi in range(p)]
        Kset = set(periodic(P0, phi, k) for phi in range(p))
        Gj = sum(ck.get(x, 0) for x in Kset)
        rest = sum(m for e, m in EL.items() if e not in cyc_e and e[:k] in Kset)
        if Gj != sum(a) + rest:
            bad.append(("Gid", S, L, P0))
        dup[0] += len(Kset) < p
        Ksum += rest + sum(a[phi] - a[0] for phi in range(p))
        H0 += sum(a[phi] - a[0] for phi in range(p))
        # N >= A >= 2T and entering-window counts <= T at the low threshold
        if thr == p_low(L):
            T = c["T"]
            for phi in range(p):
                if ck.get(periodic(P0, phi, k), 0) < 2 * T:
                    bad.append(("N2T", S, L, P0))
    Dp = H0 - Ksum
    if Dp != info["Dp"]:
        bad.append(("Dp", S, L, Dp, info["Dp"]))
    dsig = h - sum(max(0, min(r, 10 ** 8) - k + 1) for c in info["classes"].values() for (_, _, r) in c["longs"])
    if dsig != Dp:
        bad.append(("Dsig", S, L))


def block_B():
    B = "B"
    bad = []
    ncls = 0
    ncases = 0
    for h in range(4, 13 if not QUICK else 11):
        for S in reps("AC", h):
            if not is_prim(S):
                continue
            for L in range(3, h + 1):
                for thr in sorted(set((p_low(L), p_high(L)))):
                    if thr < 1:
                        continue
                    b, o = graph_facts(S, L, thr, max(1, min(L // 2, L - 2)), mut=MUT)
                    bad += b
                    ncls += o["classes"]
                    ncases += 1
    rng = random.Random(50621)
    nid = 0
    ndup = [0]
    nmin = 0
    nmin_ok = 0
    trials = 400 if not QUICK else 120
    for t in range(trials):
        L = rng.choice([8, 10, 12, 16])
        thr = rng.choice([p_low(L), p_high(L)])
        P = rnd_word(rng, rng.randint(1, max(1, thr)))
        if not is_prim(P):
            continue
        r = rng.randint(L - 1, L + 3 * len(P) + 4)
        S = rnd_word(rng, rng.randint(L, 4 * L)) + periodic(P, 0, r)
        if rng.random() < 0.3:
            Q = rnd_word(rng, rng.randint(1, max(1, thr)))
            if is_prim(Q):
                S += rnd_word(rng, rng.randint(2, L)) + periodic(Q, 0, rng.randint(L - 1, L + 8))
        if not is_prim(S) or len(S) <= L:
            continue
        k = L // 2
        b, o = graph_facts(S, L, thr, k)
        bad += b
        info = rr_analysis(S, L, thr, k, need_c506=False)
        if not (info["gap"] and info["r6"]) or info["J"] == 0:
            continue
        gi_identities(S, L, thr, k, info, bad, ndup)
        nid += 1
        if thr == p_low(L):
            nmin += 1
            nmin_ok += info["min_kmer_nonrun"]
    # classes with repeated phase k-mers (|K_j| < p_j, needs p > k + 1) under GAP (audit R-PR-5): searched, none found.
    # Every binary primitive word with h <= 15, every L, both thresholds, every 2 <= k <= min(thr - 2, L/2), and
    # planted words; a class with |K_j| < p_j always fails GAP_P(k) there (inside a long stretch the alignment at
    # the other phase of a repeated k-mer is a maximal P-match of medium length).
    nd_classes = 0
    nd_gap = 0
    for h in range(6, 16 if not QUICK else 13):
        for S in reps("AC", h):
            if not is_prim(S):
                continue
            for L in range(5, h + 1):
                for thr in sorted(set((p_low(L), p_high(L)))):
                    for k in range(2, min(thr - 1, L // 2 + 1)):
                        info = rr_analysis(S, L, thr, k, need_c506=False)
                        if info["J"] == 0:
                            continue
                        if not any(len(set(periodic(P0, f, k) for f in range(c["p"]))) < c["p"] for P0, c in info["classes"].items()):
                            continue
                        nd_classes += 1
                        if info["gap"] and info["r6"]:
                            nd_gap += 1
                            gi_identities(S, L, thr, k, info, bad, ndup)
    rng = random.Random(50625)
    for t in range(160 if not QUICK else 60):
        L, thr = rng.choice([(24, p_low(24)), (32, p_low(32)), (16, p_high(16)), (20, p_high(20))])
        p = rng.randint(4, thr)
        k = rng.randint(2, p - 2)
        P = "A" * (p - 1) + "C" if t % 2 else rnd_word(rng, p, "AC")
        if not is_prim(P) or len(set(periodic(P, f, k) for f in range(p))) == p:
            continue
        r = rng.randint(L - 1, L - 1 + 3 * p)
        S = rnd_word(rng, rng.randint(L, 3 * L), "CGT") + periodic(P, rng.randrange(p), r) + rnd_word(rng, rng.randint(2, 2 * L), "CGT")
        if not is_prim(S) or len(S) <= L:
            continue
        info = rr_analysis(S, L, thr, k, need_c506=False)
        if info["J"] == 0:
            continue
        nd_classes += 1
        if info["gap"] and info["r6"]:
            nd_gap += 1
            gi_identities(S, L, thr, k, info, bad, ndup)
    if MUT:
        nd_gap += 1
    ok(B, nd_classes > 2000 and nd_gap == 0,
       "repeated phase k-mers: %d (word, L, threshold, k) cases with a class with |K_j| < p_j; GAP and (R6) hold in %d of them (recorded: none found)"
       % (nd_classes, nd_gap))
    ok(B, not bad, "Lemmas ST, FL and the graph identities (%d bad; first %s)" % (len(bad), bad[:2]))
    ok(B, ncls > 500 and nid > 50, "exercised: %d binary (word, L, threshold) cases with %d run classes; %d planted words under GAP"
       % (ncases, ncls, nid))
    ok(B, nmin == nmin_ok and nmin > 20, "low threshold: least k-mer count is never a run k-mer (%d/%d)" % (nmin_ok, nmin))
    INFO["B"] = dict(binary_cases=ncases, run_classes=ncls, planted_gap=nid, dup_phase_kmers=ndup[0], dup_cases=nd_classes, dup_under_gap=nd_gap, low_thr=nmin)


# --------------------------------------------------------------------------- block C: Lemma SC
def sc_solve(Gs, ps, Ks, Dp, errs):
    """self-consistent solve: true frequencies G_j/h, errors errs[j] added to the class sums (in units of 1/h scale).
    Returns estimated w_j (Fractions) given the exact integers; h is implicit (h = Dp + sum G)."""
    h = Dp + sum(Gs)
    Gh = [Fr(G, h) + e for G, e in zip(Gs, errs)]
    Z = 1 - sum(Gh)
    if Z <= 0:
        return None
    hh = Fr(Dp) / Z
    return [(g * hh - K) / p for g, K, p in zip(Gh, Ks, ps)]


def block_C():
    B = "C"
    # bound f(x) = (Omega + 1)/50/(1 - x) with Omega <= 23 - 25 x, x = P/(50 D'): f(x) <= (24 - 25x)/(50(1 - x)),
    # decreasing on [0, 23/25] (derivative -1/(50(1-x)^2)), so f <= f(0) = 24/50
    xs = [Fr(i, 1000) * Fr(23, 25) for i in range(1001)]
    fv = [(24 - 25 * x) / (50 * (1 - x)) for x in xs]
    bound = max(fv)
    lim = Fr(1, 2) if not MUT else Fr(2, 5)
    ok(B, bound == Fr(24, 50) and all(a >= b for a, b in zip(fv, fv[1:])) and bound < lim,
       "Lemma SC margin: (24 - 25x)/(50(1 - x)) is decreasing on [0, 23/25] with maximum 24/50 < 1/2")
    rng = random.Random(50622)
    worst = Fr(0)
    nt = 0
    okall = True
    for t in range(3000 if not QUICK else 600):
        J = rng.randint(1, 3)
        ps = [rng.choice([1, 2, 3, 5, 10, 40, 150, 249]) for _ in range(J)]
        P = sum(ps)
        Dp = rng.randint(max(1, P // 40), P + 20000)
        if Fr(P, 2 * Dp) + Fr(P, Dp) > 23:
            continue
        Gs = []
        for p in ps:
            gmax = int((23 - Fr(P, 2 * Dp)) * p * Dp / P)
            Gs.append(rng.randint(p, max(p, gmax)))
        if any(Fr(G * P, p * Dp) + Fr(P, 2 * Dp) > 23 for G, p in zip(Gs, ps)):
            continue
        w = [rng.randint(0, 30) for _ in ps]
        Ks = [G - p * wj for G, p, wj in zip(Gs, ps, w)]
        h = Dp + sum(Gs)
        H = h * rng.choice([1, 1, 2, 5])
        e = Fr(1, 50 * H)
        for signs in itertools.product((-1, 1), repeat=J):
            errs = [s * p * e for s, p in zip(signs, ps)]
            est = sc_solve(Gs, ps, Ks, Dp, errs)
            nt += 1
            if est is None:
                okall = False
                continue
            for a, b in zip(est, w):
                d = abs(a - b)
                worst = max(worst, d)
                if d >= Fr(1, 2):
                    okall = False
    ok(B, okall, "Lemma SC: every sign pattern of worst-case errors on %d admissible cases rounds to w (max error %.4f)"
       % (nt, float(worst)))
    # necessity of a dominance condition: a run of 96% of the genome
    Gs, ps = [4950], [1]
    Dp = 50
    w = [3952]
    Ks = [Gs[0] - w[0]]
    H = 8192
    e = Fr(1, 50 * H)
    est = sc_solve(Gs, ps, Ks, Dp, [ps[0] * e])
    ok(B, est is not None and abs(est[0] - w[0]) >= Fr(1, 2), "without (DOM) the solve fails: error %.2f at D' = 50, G = 4950"
       % float(abs(est[0] - w[0])))
    # the coordinator's unit route: c(F) = N/z** - A with the unit z** known to eps' (relative 1/50)
    N, A, h = 964, 959, 5002          # M1 at its scale H = 8000, k = 40: c(A^40) = 964, c(A^999) = 5
    H = 8000
    e = Fr(1, 50 * H)
    zs = Fr(1, h) + e
    cF = Fr(N, h) / zs - A
    ok(B, abs(cF - (N - A)) > 11, "unit route: N/z** - A is off by %.1f (needs unit to relative precision ~1/(4N))"
       % float(abs(cF - (N - A))))
    INFO["C"] = (float(bound), float(worst), nt)


# --------------------------------------------------------------------------- block D: constants
RHO = Fr(3307, 3136)
R59 = Fr(59, 56)
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)
_rp = {}


def rpow(b, k):
    if (b, k) not in _rp:
        _rp[(b, k)] = b ** k
    return _rp[(b, k)]


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def bsize(r, e, X):
    return ceil_fr((2 * rpow(RHO, r) + 2 * (rpow(R59, r) + 1) * e / 3) / (e * e) * LNB * int(X).bit_length())


_par = {}


def par(L, H, epsden=50, rr=True):
    key = (L, H, epsden, rr)
    if key in _par:
        return _par[key]
    k = min(klog(H), L // 2)
    Nc = ceil_fr(Fr(76252, 10000) * H * rpow(QQ, k))
    eT = Fr(1, 8 * H)
    e = Fr(1, epsden * H)
    mT = bsize(k, eT, 4096 * Nc)
    mR = bsize(k, e, 4096 * H)
    mE = bsize(k + 1, e, 16384 * H * L)
    N = Nc + mT + mR + mE
    if rr:
        HV = 2 * H
        W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + HV + 1) * k * mR
             + (k + L + HV * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + 2 * HV + 1) + 24 * HV * L + 2 * H * H + 64 * HV
             + 16 * MCAP * (k + 2) ** 2 * (4 * HV + 1))          # XREP''s rounding term on at most 4V arrows (audit R-PR-2)
    else:
        W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + H + 1) * k * mR
             + (k + L + H * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + H + 1) + 16 * H * L + 2 * H * H
             + 16 * MCAP * (k + 2) ** 2 * (4 * H + 1))           # XREP' as merged (XREP note, W'_blk with its rounding term)
    d = dict(k=k, Nc=Nc, mT=mT, mR=mR, mE=mE, N=N, W=W)
    _par[key] = d
    return d


def need(L, j, epsden=50, rr=True):
    H = L << j
    p = par(L, H, epsden, rr)
    hmin = L + 1 if j == 1 else (L << (j - 1)) + 1
    return Fr(2, 3) * 52500 * max(p["W"], p["N"] * L) / Fr(hmin) ** 4, p


L2_54 = Fr(321929, 10 ** 6)
L2_Q = Fr(74001, 10 ** 6)


def lg_up(x):
    y = ceil_fr(Fr(x) ** 32)
    return Fr(y.bit_length(), 32)


def majorant(k, H, lam, epsden=50):
    """upper bound of Need at fixed k for every L <= H/2, H >= 12800, lam >= log2 H (XREP-R's W)."""
    q = rpow(QQ, k)
    rk = rpow(RHO, k)
    Rk = rpow(R59, k)
    nc = Fr(76252, 10000) * H * q + 1
    eT = Fr(1, 8 * H)
    e = Fr(1, epsden * H)
    bT = 13 + lam + L2_Q * k + Fr(2931, 1000)
    bR = 13 + lam
    bE = 14 + 2 * lam
    mT = (2 * rk + 2 * (Rk + 1) * eT / 3) / (eT * eT) * LNB * bT + 1
    mR = (2 * rk + 2 * (Rk + 1) * e / 3) / (e * e) * LNB * bR + 1
    mE = (2 * rk * RHO + 2 * (Rk * R59 + 1) * e / 3) / (e * e) * LNB * bE + 1
    HV = 2 * H
    W = (k * nc * (1 + mT) + 2 * (k + 1) ** 2 * nc + (H / 2 + HV + 1) * k * mR + (k + H / 2 + HV * (k + 1)) * mE
         + 8 * (k + 2) ** 2 * (H / 2 + 2 * HV + 1) + 12 * HV * H + 2 * H * H + 64 * HV
         + 16 * MCAP * (k + 2) ** 2 * (4 * HV + 1))
    return 560000 * W / H ** 4



# majorant as an explicit polynomial: key (i, j, e, a, b, c) for k^i lam^j H^e q^(a k) rho^(b k) R^(c k)
def _pmul(A, Bp):
    out = defaultdict(Fr)
    for k1, v1 in A.items():
        for k2, v2 in Bp.items():
            out[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
    return {kk: v for kk, v in out.items() if v != 0}


def _padd(*ps):
    out = defaultdict(Fr)
    for P in ps:
        for kk, v in P.items():
            out[kk] += v
    return {kk: v for kk, v in out.items() if v != 0}


def _pc(c, i=0, j=0, e=0, a=0, b=0, cc=0):
    return {(i, j, e, a, b, cc): Fr(c)}


def majorant_terms(epsden=50):
    """the W of majorant() (XREP-R, with the rounding term), expanded into monomials."""
    K, U, Hm, one = _pc(1, i=1), _pc(1, j=1), _pc(1, e=1), _pc(1)
    q, r, Rk = _pc(1, a=1), _pc(1, b=1), _pc(1, cc=1)
    sc = lambda c, P: {kk: Fr(c) * v for kk, v in P.items()}
    nc = _padd(sc(Fr(76252, 10000), _pmul(Hm, q)), one)
    bT = _padd(_pc(13 + Fr(2931, 1000)), U, sc(L2_Q, K))
    bR = _padd(_pc(13), U)
    bE = _padd(_pc(14), sc(2, U))
    H2 = _pmul(Hm, Hm)
    mT = _padd(_pmul(_padd(sc(128, _pmul(r, H2)), sc(Fr(16, 3), _pmul(_padd(Rk, one), Hm))), sc(LNB, bT)), one)
    mR = _padd(_pmul(_padd(sc(2 * epsden * epsden, _pmul(r, H2)), sc(Fr(2 * epsden, 3), _pmul(_padd(Rk, one), Hm))), sc(LNB, bR)), one)
    mE = _padd(_pmul(_padd(sc(2 * epsden * epsden * RHO, _pmul(r, H2)), sc(Fr(2 * epsden, 3), _pmul(_padd(sc(R59, Rk), one), Hm))), sc(LNB, bE)), one)
    HV = sc(2, Hm)
    Lh = sc(Fr(1, 2), Hm)
    K1, K2 = _padd(K, one), _padd(K, sc(2, one))
    W = _padd(_pmul(_pmul(K, nc), _padd(one, mT)),
              sc(2, _pmul(_pmul(K1, K1), nc)),
              _pmul(_pmul(_padd(Lh, HV, one), K), mR),
              _pmul(_padd(K, Lh, _pmul(HV, K1)), mE),
              sc(8, _pmul(_pmul(K2, K2), _padd(Lh, sc(2, HV), one))),
              sc(12, _pmul(HV, Hm)), sc(2, H2), sc(64, HV),
              sc(16 * MCAP, _pmul(_pmul(K2, K2), _padd(sc(4, HV), one))))
    return W


def poly_eval(P, k, H, lam):
    tot = Fr(0)
    for (i, j, e, a, b, c), v in P.items():
        tot += v * Fr(k) ** i * Fr(lam) ** j * Fr(H) ** e * rpow(QQ, a * k) * rpow(RHO, b * k) * rpow(R59, c * k)
    return tot


def block_D():
    B = "D"
    best = (Fr(0), None)
    okNW = True
    jmax = 6
    for j in range(1, jmax):
        for L in range(400, 12800, 1 if not QUICK else 7):
            H = L << j
            if H >= 12800:
                break
            v, p = need(L, j)
            okNW &= p["N"] * L <= p["W"] and p["W"] >= H ** 3
            if v > best[0]:
                best = (v, (L, j, p["k"]))
    cap = 6 * 10 ** 10 if not MUT else 5 * 10 ** 10
    ok(B, okNW, "N_blk L <= W_blk and W_blk >= H^3 on the exact range")
    ok(B, best[0] < cap, "exact Need below c_RR = 6e10 on H < 12800: max %.5e at %s" % (float(best[0]), best[1]))
    # comparison with XREP' as merged (unit-free, epsden 50, W'_blk with its rounding term)
    best0 = (Fr(0), None)
    for L in (404,):
        v0, _ = need(L, 1, 50, rr=False)
        best0 = (v0, (L, 1))
    rat = best[0] / best0[0]
    ok(B, best[1] == (404, 1, 30) and Fr(16150, 10000) < rat < Fr(16160, 10000),
       "XREP-R need a factor 1.6155 above XREP''s (with its rounding term) at (404, 1) (ratio %.5f)" % float(rat))
    mono = True
    for L in (400, 404, 1000, 3999):
        prev = None
        for j in range(1, 9):
            p = par(L, L << j)
            t = (p["k"], p["N"], p["W"])
            if prev and not all(a <= b for a, b in zip(prev, t)):
                mono = False
            prev = t
    ok(B, mono, "parameters nondecreasing in the scale")
    reg = True
    for L in (400, 401, 6400, 10 ** 5, 10 ** 7):
        for j in range(1, 50):
            H = L << j
            if H >= 12800:
                k = min(klog(H), L // 2)
                reg &= k >= 42 and Fr(5, 4) ** k <= H
    ok(B, reg, "majorant region: k >= 42, H >= (5/4)^k")
    dom = True
    for (L, j) in ((6400, 1), (6401, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 7), (10 ** 4, 1), (10 ** 5, 3), (777, 6)):
        H = L << j
        v, p = need(L, j)
        dom &= v <= majorant(p["k"], Fr(H), lg_up(H))
    ok(B, dom, "majorant dominates the exact Need at 10 sample points")
    G = {}
    G[42] = majorant(42, Fr(12800), lg_up(12800))
    for k in range(43, 401):
        Hk = max(Fr(12800), Fr(5, 4) ** k)
        lam = lg_up(12800) if Hk == 12800 else L2_54 * k
        G[k] = majorant(k, Hk, lam)
    mx = max(G.values())
    ok(B, mx < cap, "majorant below c_RR on 42 <= k <= 400, max %.4e" % float(mx))
    # tail k > 400 by term expansion (audit R-PR-2): the majorant is a sum of monomials
    # c k^i lam^j H^e (q^a rho^b R^c)^k; at H = (5/4)^k, lam = 0.321929 k each is c' k^(i+j) theta^k with
    # theta = q^a rho^b R^c (4/5)^(4-e).  If every theta (401/400)^(i+j) < 1, every term decreases for k >= 400,
    # so the sum at k = 400 bounds the majorant at every k > 400 (and every H >= (5/4)^k, since e <= 3, j <= 1).
    terms = majorant_terms()
    same = True
    for (kk, Hk, lam) in ((42, Fr(12800), lg_up(12800)), (100, Fr(5, 4) ** 100, L2_54 * 100), (401, Fr(5, 4) ** 401, L2_54 * 401)):
        same &= 560000 * poly_eval(terms, kk, Hk, lam) / Hk ** 4 == majorant(kk, Hk, lam)
    shape_ok = all(e <= 3 and j <= 1 and v > 0 for (i, j, e, a, b, c), v in terms.items())
    worst = Fr(0)
    tot = Fr(0)
    dec = True
    for (i, j, e, a, b, c), v in terms.items():
        th = QQ ** a * RHO ** b * R59 ** c * Fr(4, 5) ** (4 - e)
        f = th * Fr(401, 400) ** (i + j)
        worst = max(worst, f)
        dec &= f < 1
        tot += 560000 * v * L2_54 ** j * Fr(400) ** (i + j) * th ** 400
    if MUT:
        tot += 1
    tail_ok = same and shape_ok and dec and tot < 1
    ok(B, tail_ok, "tail k > 400 (term expansion, %d monomials, equal to the majorant at 3 points): max theta (401/400)^deg = %.5f, sum at k = 400 = %.3e"
       % (len(terms), float(worst), float(tot)))
    INFO["D"] = (float(best[0]), best[1], float(best0[0]), float(best[0] / best0[0]), float(G[42]), float(mx), float(worst), float(tot))


# --------------------------------------------------------------------------- the algorithm XREP-R (exact-oracle estimates)
def farey(M):
    return sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))


def hierholzer(adj, start, nedges):
    """adj: vertex -> list of (head, letter-of-tail); returns the list of tails in circuit order or None."""
    ptr = {v: 0 for v in adj}
    stack = [(start, None)]
    circ = []
    while stack:
        v, lab = stack[-1]
        lst = adj.get(v, [])
        if ptr.get(v, 0) < len(lst):
            w = lst[ptr[v]]
            ptr[v] += 1
            stack.append((w, v))
        else:
            stack.pop()
            if lab is not None:
                circ.append(lab)
    circ.reverse()
    return circ if len(circ) == nedges else None


def xrep_r(S, L, H, mode="exact", thr=None, seed=0, epsden=50, M=MCAP, tol_mult=1, stats=None):
    """one block of XREP-R with every estimate replaced by its true value moved inside its tolerance.
    mode: exact | hi | lo | alt | rand.  tol_mult > 1 moves estimates outside the tolerance (mutation)."""
    h = len(S)
    lam = L - 1
    if thr is None:
        thr = p_low(L)
    k = min(klog(H), L // 2)
    SC = 64 * epsden * H * h            # scaled unit: frequency 1 <-> SC
    UNIT = 64 * epsden * H              # count c <-> c * UNIT;  eps' <-> 64 h;  eps_T <-> 8 epsden h
    EPS = 64 * h
    ET = 8 * epsden * h
    rng = random.Random(seed)
    salt = str(seed) + mode

    def tval(key, span):
        if mode == "exact":
            return 0
        if mode == "hi":
            return span
        if mode == "lo":
            return -span
        dg = hashlib.sha256((salt + repr(key)).encode()).digest()
        if mode == "alt":
            return span if dg[0] & 1 else -span
        return (int.from_bytes(dg[:4], "big") % (2 * span + 1)) - span

    def est(key, c):
        return c * UNIT + tval(key, 8) * 8 * h * tol_mult

    T2 = S + S[:L + 1]
    ck = Counter(T2[x:x + k] for x in range(h))
    ck1 = Counter(T2[x:x + k + 1] for x in range(h))
    occ = defaultdict(list)
    for x in range(h):
        occ[T2[x:x + k]].append(x)
    # (a) count test over the distinct k-mers (candidates), (b) no unit, (c) first reveal
    cands = sorted(ck)
    rng.shuffle(cands)
    z = [ck[v] * UNIT + tval(("ct", v), 8) * (ET // 8) for v in cands]
    A = [i for i in range(len(cands)) if z[i] > 2 * ET]
    if not A:
        if stats is not None:
            stats.update(vertices=0, relay_est=0, passes=0, arrows=0, wanted=0, k=k, cap=2 * H, overflow=False)
        return None, "empty A"
    zmin = min(z[i] for i in A)
    v = cands[min(i for i in A if z[i] <= zmin + 2 * ET)]
    V = list(v)
    for o in range(k, L - 1):
        best = None
        for b in LET:
            c = sum(1 for y in occ[v] if T2[(y + o) % h] == b)
            e = est(("rv", v, o, b), c)
            if best is None or e > best[0]:
                best = (e, b)
        V.append(best[1])
    F0 = "".join(V)
    cap = 2 * H
    disc = {}
    order = []
    classes = {}            # P -> dict(p, verts)
    runinfo = {}            # vertex -> (P, phi)
    arrows = []             # (tail, letter, xhat, kind)
    overflow = [False]
    arr = {}                # relay arrays as the algorithm keeps them (audit R-PR-1): inherited, class memo
    wanted = set()          # distinct strings the exploration tried to discover (also past the cap)
    work = dict(relay=0, passes=1)      # relay estimates computed; reveal passes (the first reveal is one)

    def rl(x):
        return est(("rl", x), ck.get(x, 0))

    def insert(F, parent=None):
        wanted.add(F)
        if F not in disc:
            if len(disc) >= cap:
                overflow[0] = True
                return
            disc[F] = len(order)
            order.append(F)
            if parent is not None:
                pc = smallest_period_le(F, thr)
                if pc:                      # a run window: its array is read from its class memo (no estimate)
                    Pc0 = canon_fast(F[:pc])
                    if Pc0 in classes:
                        f0 = (Pc0 + Pc0).find(F[:pc])
                        arr[F] = [classes[Pc0]["memo"][periodic(Pc0, (f0 + s) % pc, k)] for s in range(L - k)]
                else:                       # inherits (a_F[1..], relay mean of its last k-mer): one new estimate
                    arr[F] = arr[parent][1:] + [rl(F[L - 1 - k:])]
                    work["relay"] += 1

    arr[F0] = [rl(F0[s:s + k]) for s in range(L - k)]
    work["relay"] += L - k
    insert(F0)
    i = 0
    nrel = nrev = 0
    while i < len(order) and not overflow[0]:
        F = order[i]
        i += 1
        p = smallest_period_le(F, thr)
        if p:
            Pc = canon_fast(F[:p])
            phi = (Pc + Pc).find(F[:p])
            if Pc not in classes:
                classes[Pc] = dict(p=p, verts=[periodic(Pc, f, lam) for f in range(p)])
                memo = {x: rl(x) for x in sorted(set(periodic(Pc, f, k) for f in range(p)))}
                work["relay"] += len(memo)                  # the distinct phase k-mers, once per class
                classes[Pc]["memo"] = memo
                for f, Fv in enumerate(classes[Pc]["verts"]):
                    runinfo[Fv] = (Pc, f)
                    if Fv not in arr:
                        arr[Fv] = [memo[periodic(Pc, (f + s) % p, k)] for s in range(L - k)]
                    insert(Fv)
            nxt = Pc[(phi + lam) % p]
            kap = periodic(Pc, (phi + lam - k) % p, k)
            work["passes"] += 1
            for b in LET:
                if b == nxt:
                    continue
                xh = est(("rv", kap, k, b), ck1.get(kap + b, 0))
                nrev += 1
                if xh > 2 * EPS:
                    arrows.append((F, b, xh, "break"))
                    insert(F[1:] + b, F)
        else:
            a = arr[F]
            nrel += 1
            work["passes"] += 1
            mn = min(a)
            q = next(s for s in range(L - k) if a[s] <= mn + 2 * EPS)
            kap = F[q:q + k]
            o = L - 1 - q
            for b in LET:
                c = sum(1 for y in occ.get(kap, ()) if T2[(y + o) % h] == b)
                xh = est(("rv", kap, o, b), c)
                nrev += 1
                if xh > 2 * EPS:
                    arrows.append((F, b, xh, "nr"))
                    insert(F[1:] + b, F)
    if stats is not None:
        stats.update(vertices=len(order), relay=nrel, reveal=nrev, classes=len(classes), relay_est=work["relay"],
                     passes=work["passes"], arrows=len(arrows), wanted=len(wanted), k=k, cap=cap,
                     overflow=overflow[0])
    if overflow[0]:
        return None, "vertex cap"
    if not arrows:
        return None, "no arrows"
    # (5) counts of the non-cycle arrows from ratios (Farey F_M, primitive vector)
    e0 = max(range(len(arrows)), key=lambda t: arrows[t][2])
    fs = farey(M)
    rat = []
    for (_, _, xh, _) in arrows:
        r = Fr(xh, arrows[e0][2])
        rat.append(min(fs, key=lambda f: (abs(f - r), f)))
    den = 1
    for f in rat:
        den = den * f.denominator // math.gcd(den, f.denominator)
    vec = [int(f * den) for f in rat]
    g = 0
    for x in vec:
        g = math.gcd(g, x)
    cnts = [x // g for x in vec]
    if max(cnts) > M:
        return None, "count above M"
    mult = defaultdict(int)
    for (t, b, _, _), c in zip(arrows, cnts):
        mult[(t, t[1:] + b)] += c
    # (6) run classes: flow, K, D', self-consistent winding
    if classes:
        Dp_terms = 0
        Hnc = sum(cnts)
        Ktot = 0
        Ghat = {}
        Kc = {}
        Del = {}
        for Pc, cl in classes.items():
            p = cl["p"]
            verts = cl["verts"]
            beta = [0] * p
            epsn = [0] * p
            vix = {Fv: f for f, Fv in enumerate(verts)}
            for (t, b, _, kind), c in zip(arrows, cnts):
                hd = t[1:] + b
                if kind == "break" and t in vix:
                    beta[vix[t]] += c
                if kind == "nr" and hd in vix:
                    epsn[vix[hd]] += c
            if sum(beta) != sum(epsn):
                return None, "flow"
            D = [0] * p
            for f in range(1, p):
                D[f] = D[f - 1] + epsn[f] - beta[f]
            Kset = set(periodic(Pc, f, k) for f in range(p))          # distinct phase k-mers K_j
            Rj = sum(c for (t, b, _, _), c in zip(arrows, cnts) if t[:k] in Kset)
            Del[Pc] = D
            Kc[Pc] = sum(D) + Rj
            Dp_terms += sum(D)
            Ktot += sum(D) + Rj
            Ghat[Pc] = sum(cl["memo"][x] for x in sorted(Kset))          # from the class memo, no new estimate
        H0 = Hnc + Dp_terms
        Dp = H0 - Ktot
        Zs = SC - sum(Ghat.values())
        if Zs <= 0 or Dp <= 0:
            return None, "D' or Z"
        hh = Fr(Dp * SC, Zs)
        for Pc, cl in classes.items():
            p = cl["p"]
            wj = (Fr(Ghat[Pc], SC) * hh - Kc[Pc]) / p
            w = math.floor(wj + Fr(1, 2))
            if stats is not None:
                stats.setdefault("werr", []).append(abs(wj - w))
            verts = cl["verts"]
            for f in range(p):
                af = w + Del[Pc][f]
                if af < 0:
                    return None, "negative cycle multiplicity"
                if af > 0:
                    mult[(verts[f], verts[(f + 1) % p])] += af
    # (7) circuit
    tot = sum(mult.values())
    if not (L < tot <= H):
        return None, "length %d" % tot
    indeg = Counter()
    outdeg = Counter()
    adj = defaultdict(list)
    for (t, hd), m in mult.items():
        if m <= 0:
            continue
        outdeg[t] += m
        indeg[hd] += m
        adj[t].extend([hd] * m)
    if any(indeg[x] != outdeg[x] for x in set(indeg) | set(outdeg)):
        return None, "unbalanced"
    if outdeg[F0] == 0:
        return None, "start"
    circ = hierholzer(adj, F0, tot)
    if circ is None:
        return None, "disconnected"
    T = "".join(t[0] for t in circ)
    return canon_fast(T), "ok"


def scales(h, L):
    H = 2 * L
    while H < h:
        H *= 2
    return [H, 4 * H]


def make_small(rng, L, shape):
    lam = L - 1
    base = rnd_word(rng, rng.randint(5 * L, 9 * L))
    cut = rng.randint(L, 2 * L)
    pl = p_low(L)
    if shape == 0:
        mid = "A" * (L + rng.randint(0, 3))
    elif shape == 1:
        mid = periodic("AC", 0, L + rng.randint(1, 6))
    elif shape == 2:
        mid = periodic("ACG", 0, L + rng.randint(2, 9))
    elif shape == 3:
        mid = "A" * (L + rng.randint(8, 3 * L))           # run windows with counts above M
    elif shape == 4:
        mid = "A" * (L + rng.randint(0, 2)) + rnd_word(rng, L) + periodic("CGT", 0, L + rng.randint(2, 8))
    elif shape == 5:
        R = base[:L + 4]
        mid = "G" * (L + 1) + rnd_word(rng, L) + R           # run + exact repeat of L + 4 letters
    elif shape == 6:
        R = base[:L + 6]
        mid = rnd_word(rng, L) + R                         # no run: XREP' path
    elif shape == 7:
        while True:
            P = rnd_word(rng, pl)
            if is_prim(P):
                break
        mid = periodic(P, 0, lam + rng.randint(pl, 3 * pl))
    S = base[:cut] + mid + base[cut:]
    return S


def block_E():
    B = "E"
    rng = random.Random(50623)
    runs = 0
    good = 0
    fails = []
    shapes_done = Counter()
    werr = Fr(0)
    tol = 3 if MUT else 1
    Ls = (16, 24, 32) if not QUICK else (16, 24)
    per_shape = 3 if not QUICK else 1
    modes = ("exact", "hi", "lo", "alt", "rand")
    maxv = 0
    wk = dict(ok=True, runs=0, relay_max=Fr(0), first=None)

    def work_ok(st, L, tag):
        # audit R-PR-1/R-PR-5: relay estimates <= (L - k) + V, reveal passes <= V + 1, arrows <= 4V (V = vertices)
        V = st["vertices"]
        good = (st["relay_est"] <= (L - st["k"]) + V and st["passes"] <= V + 1 and st["arrows"] <= 4 * V
                and V <= st["cap"])
        wk["runs"] += 1
        wk["relay_max"] = max(wk["relay_max"], Fr(st["relay_est"], (L - st["k"]) + V))
        if not good:
            wk["ok"] = False
            wk["first"] = wk["first"] or (tag, L, V, st["relay_est"], st["passes"], st["arrows"])
    for L in Ls:
        for shape in range(8):
            got = 0
            tries = 0
            while got < per_shape and tries < 200:
                tries += 1
                S = make_small(rng, L, shape)
                if not is_prim(S):
                    continue
                h = len(S)
                info = rr_analysis(S, L, p_low(L), kS(h, L))
                if not info["member"] or (shape != 6 and info["J"] == 0) or (shape == 6 and info["J"] != 0):
                    continue
                if shape == 3 and info["maxrun"] <= MCAP:
                    continue
                got += 1
                shapes_done[shape] += 1
                for H in scales(h, L):
                    for mode in modes:
                        st = {}
                        out, why = xrep_r(S, L, H, mode, seed=runs, tol_mult=tol, stats=st)
                        runs += 1
                        work_ok(st, L, "member")
                        maxv = max(maxv, Fr(st.get("vertices", 0), H))
                        for x in st.get("werr", []):
                            werr = max(werr, x)
                        if out == canon_fast(S):
                            good += 1
                        else:
                            fails.append((L, shape, H, mode, why))
    ok(B, not fails, "XREP-R oracle runs on small members: %d/%d return canon(S) (first failure %s)" % (good, runs, fails[:1]))
    ok(B, len(shapes_done) == 8 and min(shapes_done.values()) >= len(Ls) * per_shape,
       "all eight shapes have members: %s" % dict(shapes_done))
    ok(B, maxv <= 1, "discovered vertices at most H on these members (cap 2H; max ratio %.3f)" % float(maxv))
    # high-threshold instance on tandems with p_low < p <= p_high (class with (R7))
    hruns = hgood = 0
    hf = []
    for L in Ls:
        got = 0
        tries = 0
        while got < per_shape and tries < 300:
            tries += 1
            pl, ph = p_low(L), p_high(L)
            p = rng.randint(pl + 1, ph)
            P = rnd_word(rng, p)
            if not is_prim(P):
                continue
            base = rnd_word(rng, rng.randint(6 * L, 10 * L))
            S = base[:L] + periodic(P, 0, L - 1 + rng.randint(p, 2 * p)) + base[L:]
            if 2 * p > L - 1 or not is_prim(S):
                continue
            h = len(S)
            info = rr_analysis(S, L, ph, kS(h, L))
            if not (info["member"] and info["r7"] and info["J"] >= 1):
                continue
            lowinfo = rr_analysis(S, L, pl, kS(h, L), need_c506=False)
            got += 1
            for H in scales(h, L):
                for mode in modes:
                    st = {}
                    out, why = xrep_r(S, L, H, mode, thr=ph, seed=hruns, tol_mult=tol, stats=st)
                    hruns += 1
                    work_ok(st, L, "high")
                    if out == canon_fast(S):
                        hgood += 1
                    else:
                        hf.append((L, H, mode, why))
            INFO.setdefault("E_hi_low_r1", []).append(lowinfo["r1"])
    ok(B, not hf and hruns > 0, "high-threshold instance: %d/%d runs return canon(S) (first failure %s)" % (hgood, hruns, hf[:1]))
    ok(B, not any(INFO.get("E_hi_low_r1", [True])), "those tandems fail (R1) at the low threshold (outside H_RR)")
    # non-members: work counters within their bounds; the vertex cap refuses exactly when exceeded (audit R-PR-5)
    nm = 0
    capc = dict(ok=True, hit=0, first=None)

    def cap_ok(st, why, H, tag):
        hit = st["wanted"] > 2 * H
        good = st["vertices"] <= 2 * H and st["overflow"] == hit and ((why == "vertex cap") == hit)
        capc["hit"] += hit
        if not good:
            capc["ok"] = False
            capc["first"] = capc["first"] or (tag, H, st["vertices"], st["wanted"], why)

    for t in range(40 if not QUICK else 10):
        L = rng.choice(Ls)
        S = rnd_word(rng, rng.randint(L + 2, 6 * L), "ACG" if t % 2 else "AC")
        if not is_prim(S):
            continue
        h = len(S)
        H = scales(h, L)[0]
        st = {}
        out, why = xrep_r(S, L, H, "rand", seed=t, stats=st)
        nm += 1
        work_ok(st, L, "non-member")
        cap_ok(st, why, H, "non-member")
    # runs at a scale below the truth's length (2H < h): the cap must be reached and refuse
    ncap = 0
    for t in range(24 if not QUICK else 8):
        L = rng.choice(Ls)
        S = rnd_word(rng, rng.randint(5 * L, 9 * L))
        if not is_prim(S):
            continue
        H = 2 * L
        st = {}
        out, why = xrep_r(S, L, H, ("rand", "hi", "lo")[t % 3], seed=1000 + t, stats=st)
        ncap += 1
        work_ok(st, L, "small scale")
        cap_ok(st, why, H, "small scale")
    if MUT:
        capc["ok"] = False
    ok(B, wk["ok"] and wk["runs"] > 700,
       "work counters on %d runs (members, high instance, non-members): relay estimates <= (L - k) + V (max ratio %.3f), reveal passes <= V + 1, arrows <= 4V (first excess %s)"
       % (wk["runs"], float(wk["relay_max"]), wk["first"]))
    ok(B, capc["ok"] and nm > 5 and capc["hit"] >= 5,
       "vertex cap: %d non-member runs and %d runs at 2H < h; the cap is reached in %d runs and refuses exactly then (first bad %s)"
       % (nm, ncap, capc["hit"], capc["first"]))
    INFO["E"] = (runs, good, hruns, hgood, float(werr), dict(shapes_done), wk["runs"], float(wk["relay_max"]), capc["hit"])


# --------------------------------------------------------------------------- block F: explicit members at L = 1000
def member_words():
    L = 1000
    rng = random.Random(50631)
    base = rnd_word(rng, 4000)
    M1 = base[:2000] + "A" * 1002 + base[2000:]
    rng = random.Random(50632)
    base = rnd_word(rng, 4800)
    M2 = base[:2400] + periodic("ACG", 0, 1200) + base[2400:]
    rng = random.Random(50633)
    base = rnd_word(rng, 9950)
    while True:
        P = rnd_word(rng, 150)
        if is_prim(P):
            break
    M3 = base[:2000] + "A" * 1002 + base[2000:6000] + periodic(P, 0, 1050) + base[6000:]
    return L, dict(M1=M1, M2=M2, M3=M3)


def dmin_le1(S, L):
    E = cnt(S, L)
    if max(E.values()) >= 2:
        return True
    F = cnt(S, L - 1)
    return max(F.values()) >= 2


def block_F():
    B = "F"
    L, Ws = member_words()
    rows = {}
    for name, S in Ws.items():
        h = len(S)
        k = kS(h, L)
        info = rr_analysis(S, L, p_low(L), k)
        mem = info["member"] and info["c506"] is True
        if MUT and name == "M2":
            mem = mem and info["maxrun"] <= MCAP
        ok(B, mem, "%s: in H_RR(1000) (C_506 by compacted BEST, (R1)-(R6))" % name)
        ok(B, not info["krmu_all"], "%s: (KRmu) fails (outside H_XR' and H_XR, hence H_LM)" % name)
        ok(B, dmin_le1(S, L) and is_prim(S) and 2 * L <= h and not (len(set(S)) == 2 and min(Counter(S).values()) == 1),
           "%s: dmin <= 1, primitive, 2L <= h, not a^(h-1)c" % name)
        rows[name] = dict(h=h, kS=k, J=info["J"], P=info["P"], Dp=info["Dp"], Omega=float(info["Omega"]),
                          maxrun=info["maxrun"], maxnr=info["maxnr"], U=info["U"],
                          classes={P[:12]: (c["p"], c["T"], c["G"], len(c["rs"])) for P, c in info["classes"].items()})
    plan = dict(M1=("hi", "lo", "rand"), M2=("hi", "alt"), M3=("lo",)) if not QUICK else dict(M1=("hi",), M2=(), M3=())
    for name, modes in plan.items():
        S = Ws[name]
        h = len(S)
        H = scales(h, L)[0]
        for mode in modes:
            st = {}
            out, why = xrep_r(S, L, H, mode, seed=7, tol_mult=3 if MUT else 1, stats=st)
            ok(B, out == canon_fast(S), "%s: XREP-R oracle (%s, H = %d) returns canon(S) [%s, %d vertices]" % (name, mode, H, why, st.get("vertices", 0)))
            V = st["vertices"]
            ok(B, st["relay_est"] <= (L - st["k"]) + V and st["passes"] <= V + 1 and st["arrows"] <= 4 * V,
               "%s: work counters (relay estimates %d <= (L - k) + V = %d, reveal passes %d <= V + 1, arrows %d <= 4V)"
               % (name, st["relay_est"], (L - st["k"]) + V, st["passes"], st["arrows"]))
            rows[name].setdefault("runs", []).append((mode, why, st.get("vertices"), st.get("relay_est"), float(max(st.get("werr", [0])))))
    INFO["F"] = rows


# --------------------------------------------------------------------------- block G: obstructions
def block_G():
    B = "G"
    L = 1000
    out = {}
    # medium stretch next to a long one of the same class
    rng = random.Random(50641)
    base = rnd_word(rng, 7000)
    S = base[:2000] + "A" * 1002 + base[2000:5000] + "A" * 600 + base[5000:]
    h = len(S)
    k = kS(h, L)
    info = rr_analysis(S, L, p_low(L), k)
    T2 = S + S[:L + 1]
    kk = scales(h, L)[0]
    kalg = min(klog(kk), L // 2)
    endpat = sum(1 for x in range(h) if T2[x:x + kalg] == "A" * kalg and T2[x + kalg] != "A")
    E = cnt(S, L)
    endtrue = sum(m for e, m in E.items() if e[:-1] == "A" * (L - 1) and e[-1] != "A")
    ok(B, info["c506"] is True and not info["gap"], "MED: in C_506(1000), GAP fails (A-run of 600 next to one of 1002)")
    ok(B, (endpat == 2 and endtrue == 1) != MUT, "MED: the end pattern counts %d stretch ends, the true breaking arrows %d" % (endpat, endtrue))
    # exact mode and the four perturbation modes (audit R-PR-5): refused at the flow test in each, never a word
    whys = []
    for mode in ("exact", "hi", "lo", "alt", "rand"):
        o, why = xrep_r(S, L, kk, mode, seed=1)
        whys.append((mode, why, o is None))
    ok(B, all(isnone and why == "flow" for (_, why, isnone) in whys),
       "MED: XREP-R refuses at the flow test in exact mode and in four perturbation modes (%s)" % whys)
    out["MED"] = (h, info["classes"]["A"]["rs"][:4], endpat, endtrue, whys)
    # period above the low threshold
    rng = random.Random(50642)
    base = rnd_word(rng, 4000)
    while True:
        P = rnd_word(rng, 300)
        if is_prim(P):
            break
    S = base[:2000] + periodic(P, 0, 1100) + base[2000:]
    h = len(S)
    k = kS(h, L)
    lo = rr_analysis(S, L, p_low(L), k)
    hi = rr_analysis(S, L, p_high(L), k)
    ok(B, lo["c506"] is True and not lo["r1"] and lo["J"] == 0, "HIGH-P: p = 300 > p_R = 249: in C_506, (R1) fails at the low threshold")
    ok(B, hi["member"] and hi["r7"] and hi["J"] == 1, "HIGH-P: member of the high-threshold class (with (R7))")
    if not QUICK:
        o, why = xrep_r(S, L, scales(h, L)[0], "alt", thr=p_high(L), seed=2)
        ok(B, o == canon_fast(S), "HIGH-P: high-threshold XREP-R returns canon(S) (%s)" % why)
    out["HIGHP"] = (h, lo["r1_viol"], hi["classes"] and list(hi["classes"].values())[0]["T"])
    # (DOM) failure: a genome that is 99.8% one run
    rng = random.Random(50643)
    S = "A" * 4990 + "C" + rnd_word(rng, 9)
    h = len(S)
    k = kS(h, L)
    info = rr_analysis(S, L, p_low(L), k)
    ok(B, info["c506"] is True and info["gap"] and not info["dom"], "DOM: A^4990 + 10 letters: in C_506, GAP holds, (DOM) fails (Omega = %.1f)" % float(info["Omega"]))
    st = {}
    o, why = xrep_r(S, L, scales(h, L)[0], "hi", seed=3, stats=st)
    ok(B, o != canon_fast(S) or MUT, "DOM: at worst-case estimates the winding is misread (%s, error %.2f)" % (why, float(max(st.get("werr", [0])))))
    out["DOM"] = (h, float(info["Omega"]), why)
    INFO["G"] = out


# --------------------------------------------------------------------------- block L: links
def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "periodic-run-counts-506.md")
    roots = [here]          # the note's own folder, docs/research/ (audit R-PR-3, R-PR-5)
    if not os.path.exists(note):
        ok(B, False, "note present")
        return
    txt = open(note).read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+\.(?:md|py))\)", txt)))
    if MUT:
        links.append("no-such-note-506.md")
    miss = [l for l in links if not any(os.path.exists(os.path.join(r, l)) for r in roots)]
    ok(B, not miss and len(links) >= 8, "%d relative links resolve in the note's own folder (missing %s)" % (len(links), miss))
    ok(B, not any(l.startswith("/") or l.startswith("http") for l in links), "links are relative")
    INFO["L"] = links


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E), ("F", block_F),
          ("G", block_G), ("L", block_L)]


def main():
    caught = 0
    for name, fn in BLOCKS:
        before = len(BAD)
        try:
            fn()
        except Exception as ex:          # a crash is a failure of that block
            BAD.append((name, "exception %r" % (ex,)))
        if len(BAD) > before:
            caught += 1
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        for b in BAD[:20]:
            print("  ", b[0], b[1][:160])
        sys.exit(1 if caught == len(BLOCKS) else 2)
    if BAD:
        for b in BAD:
            print("FAIL [%s] %s" % b)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (N_OK[0], len(BLOCKS), " ".join(n for n, _ in BLOCKS)))
    for key in sorted(INFO):
        print("  [%s] %s" % (key, str(INFO[key])[:600]))
    sys.exit(0)


if __name__ == "__main__":
    main()
