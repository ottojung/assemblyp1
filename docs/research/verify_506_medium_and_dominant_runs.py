#!/usr/bin/env python3
"""Verifier for medium-and-dominant-runs-506.md (XREP-RM: medium periodic stretches next to long ones,
and genomes that are almost one run; #506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_medium_and_dominant_runs.py [--mutate] [--quick]
Prints "OK: ..." and exits 0 on success; exits 1 on failure.  --mutate replaces one claim in every block
by a false variant; then every block must fail (exit 1; exit 2 if some block misses its mutation).

Blocks
  [A] Lemma TB (two-block breaking count) by brute force: c(B_phi,b) - c(F_phi b) equals the number of
      'shadowed' medium matches, so the two counts agree for all phi, b iff ISO_P(k); ISO is monotone in k;
      GAP implies ISO; the old (k+1)-mer end pattern overcounts in every case with a medium end.
  [B] Lemmas MK', GI', HF without GAP: least k-mer count is attained off the phase k-mers, the class-sum
      identity G_j = p_j w_j + sum Delta + R_j, and the head-flow identity for breaking arrows together with its
      content: the head and every other tail of a breaking arrow are non-run windows, at both thresholds
      (audit R-MD-5); on every primitive binary word with h <= 12 and on planted words with medium stretches.
  [C] Lemma LM (letter meter): delta_b = p f_b - n_b h is invariant under winding and equals p sum_s d_s; the
      exact variance of the column average under the read law is at most (rho-1)/L' + V_b; the rounding margin
      for every error within |delta|/(3h^2), also at p < h/2 (Proposition HI', margin 2p/5, audit R-MD-2);
      h* <= 1 for every homopolymer class (Lemma LM(5), not used by the algorithm, R-MD-4); the SC route fails on DOM.
  [D] Proposition SC-RM (constants): exact Need on every (L, j) with H < 12800 with XREP-R's rounding term
      (R-PR-2), majorant on 42 <= k <= 400, the tail k > 400 by term expansion and its value at k = 400
      (audit R-MD-3), and the letter-meter term bounded uniformly.
  [E] Exact-oracle runs of XREP-RM (both winding branches) on small members: the eight shapes of XREP-R
      (containment), medium stretches next to long ones (MED analogues), dominant runs (DOM analogues).  Relay
      arrays are kept as the algorithm keeps them (k-mer memo, phase windows from the class memo, inheritance
      otherwise), and the work counters are checked on members and non-members (audit R-MD-1, R-MD-5).
  [F] Explicit members at L = 1000 outside every existing row (MED, MED3, DOM, DOM2): class facts,
      C_506 by the compacted BEST count, outside-row facts, oracle runs of the right branch.
  [G] Obstructions: shadowed medium stretch (ISO fails), same end context (R1 fails), balanced composition
      (delta = 0), two classes with one dominant; SHADOW and MED with XREP-R's end pattern in four modes.
  [L] Relative links of the note resolve in the note's own folder; periodic-run-counts-506.md is linked.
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
C_RM = 6 * 10 ** 10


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


_cntcache = {}


def cnt_get(S, w, j):
    key = (S, j)
    if key not in _cntcache:
        if len(_cntcache) > 64:
            _cntcache.clear()
        _cntcache[key] = cnt(S, j)
    return _cntcache[key].get(w, 0)


def arc_overlap(a, r1, b, r2, h):
    tot = 0
    for bb in (b - h, b, b + h):
        tot += max(0, min(a + r1, bb + r2) - max(a, bb))
    return tot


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




RHO = Fr(3307, 3136)
R59 = Fr(59, 56)
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)


# --------------------------------------------------------------------------- maximal matches
def maximal_matches(S, P, kk):
    """all maximal P-matches of length >= kk: list of (start y, start phase phi, length r); r = 10**9 if infinite."""
    h, p = len(S), len(P)
    T2 = S + S[:kk]
    kap = defaultdict(list)
    for phi in range(p):
        kap[periodic(P, phi, kk)].append(phi)
    out = []
    for y in range(h):
        phs = kap.get(T2[y:y + kk])
        if not phs:
            continue
        for phi in phs:
            if S[(y - 1) % h] != P[(phi - 1) % p]:
                r = match_len(S, P, y, phi)
                out.append((y, phi, r if r is not None else 10 ** 9))
    return out


def shadowed(S, P, L, kk, ms=None):
    """medium matches (length in [kk, L-2]) whose frame matches on the kk positions starting lambda before their end:
    the configurations that ISO_P(kk) forbids.  Returns the list of (end e, end phase psi, end letter)."""
    h, p = len(S), len(P)
    lam = L - 1
    if ms is None:
        ms = maximal_matches(S, P, kk)
    out = []
    for (y, phi, r) in ms:
        if kk <= r <= lam - 1:
            e = y + r
            psi = (phi + r) % p
            if all(S[(e - lam + i) % h] == P[(psi - lam + i) % p] for i in range(kk)):
                out.append((e % h, psi, S[e % h]))
    return out


def two_block_count(S, P, L, k, phi, b):
    """c(B_{phi,b}): kappa_phi at columns 0..k-1 and kappa_{phi+lambda-k} b at columns lambda-k..lambda."""
    h, p = len(S), len(P)
    lam = L - 1
    T2 = S + S[:L + 1]
    left = periodic(P, phi, k)
    right = periodic(P, (phi + lam - k) % p, k) + b
    n = 0
    x = T2.find(left)
    while x != -1 and x < h:
        if T2[x + lam - k:x + lam + 1] == right:
            n += 1
        x = T2.find(left, x + 1)
    return n


# --------------------------------------------------------------------------- class analysis for H_RM
def rm_analysis(S, L, thr, kk, need_c506=True, M=MCAP):
    """facts of S for the classes of XREP-RM at run threshold thr and cap kk (kk = k_S(h))."""
    h = len(S)
    lam = L - 1
    T2 = S + S[:L + 1]
    Fw = [T2[x:x + lam] for x in range(h)]
    cF = Counter(Fw)
    per_of = {w: smallest_period_le(w, thr) for w in cF}
    classes = {}
    for w, p in per_of.items():
        if p:
            classes.setdefault(canon_fast(w[:p]), set()).add(w)
    kw = [T2[x:x + kk] for x in range(h)]
    ck = Counter(kw)
    info = dict(h=h, J=len(classes), classes={}, gap=True, iso=True, r6=True, r6p=True)
    longs, allm = [], []
    for P, ws in classes.items():
        p = len(P)
        ms = maximal_matches(S, P, kk)
        rs = [r for (_, _, r) in ms]
        gapP = all(not (kk <= r <= lam - 1) for r in rs)
        sh = shadowed(S, P, L, kk, ms)
        lg = [(y, phi, r) for (y, phi, r) in ms if r >= lam]
        G = sum(ck.get(x, 0) for x in set(periodic(P, phi, kk) for phi in range(p)))
        info["classes"][P] = dict(p=p, gap=gapP, iso=not sh, shadow=sh, T=len(lg), longs=lg, G=G, rs=sorted(rs),
                                  nmed=sum(1 for r in rs if kk <= r <= lam - 1))
        info["gap"] &= gapP
        info["iso"] &= not sh
        for (y, phi, r) in lg:
            longs.append((P, y, min(r, h)))
        for (y, phi, r) in ms:
            allm.append((P, y, min(r, h)))
    for (P1, y1, r1) in longs:
        for (P2, y2, r2) in allm:
            if P1 != P2 and arc_overlap(y1, r1, y2, r2, h) >= kk:
                info["r6p"] = False
                if r2 >= lam:
                    info["r6"] = False
    Ptot = sum(c["p"] for c in info["classes"].values())
    Gtot = sum(c["G"] for c in info["classes"].values())
    Dp = h - Gtot
    info["P"], info["Dp"] = Ptot, Dp
    info["Omega"] = (max((Fr(c["G"] * Ptot, c["p"] * Dp) for c in info["classes"].values()), default=Fr(0))
                     if Dp > 0 else None)
    info["dom"] = (Dp > 0 and info["Omega"] + Fr(Ptot, 2 * Dp) <= 23) if classes else True
    # (R1), (R2) on non-run windows (sliding minimum of k-mer counts)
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
    EL = Counter(T2[x:x + L] for x in range(h))
    g = 0
    for e, m in EL.items():
        if not (per_of.get(e[:-1]) and per_of.get(e[1:])):
            g = math.gcd(g, m)
    info["gcd_nc"] = g
    info["r5"] = (g == 1) if classes else True
    info["c506"] = in_C506_best(S, L, EL) if need_c506 else None
    info["U"] = (min(cF.values()) == 1)
    # letter meter (J = 1): delta_b, sum d^2, threshold h*_b, condition (L1)
    info["lm"] = False
    info["lm_rows"] = {}
    if len(classes) == 1:
        P = next(iter(classes))
        p = len(P)
        Lp = p * (L // p)
        best = None
        for b in LET:
            nb = P.count(b)
            fb = S.count(b)
            delta = p * fb - nb * h
            # d_s = cnt_b(S[s, s + L'))/L' - n_b/p over all s
            run = sum(1 for i in range(Lp) if T2[i] == b)
            sd = Fr(0)
            sd2 = Fr(0)
            for s in range(h):
                d = Fr(run, Lp) - Fr(nb, p)
                sd += d
                sd2 += d * d
                run += (T2[s + Lp] == b) - (T2[s] == b)
            hstar = (Lp * sd2 / (p * p * sd * sd)) if sd != 0 else None
            okb = delta != 0 and Lp * sd2 <= delta * delta * h
            info["lm_rows"][b] = dict(delta=delta, sd=sd, sd2=sd2, hstar=hstar, ok=okb)
            if delta != 0:
                key = Fr(delta * delta) / sd2
                if best is None or key > best[0]:
                    best = (key, b)
        info["lm_b"] = best[1] if best else None
        info["lm"] = best is not None and info["lm_rows"][best[1]]["ok"]
        info["lm_any"] = any(r["ok"] for r in info["lm_rows"].values())
    inP = set("".join(classes))
    info["absent"] = [b for b in LET if b not in inP and b in S] if classes else []
    info["meter"] = (len(classes) == 0) or bool(info["absent"]) or info["lm"]
    base = (L < h and L >= 16 and info["r1"] and info["r2"] and info["iso"] and info["r5"] and info["r6p"]
            and (info["c506"] is not False))
    info["member_s"] = base and info["dom"]
    info["member_l"] = base and info["meter"]
    info["member"] = info["member_s"] or info["member_l"]
    info["member_rr"] = (L < h and info["r1"] and info["r2"] and info["gap"] and info["dom"] and info["r5"]
                         and info["r6"] and (info["c506"] is not False))
    return info


def farey(M):
    return sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))


# --------------------------------------------------------------------------- the algorithm XREP-RM (exact oracle)
def xrep_rm(S, L, H, mode="exact", branch="sc", thr=None, seed=0, epsden=50, M=MCAP, tol_mult=1, stats=None,
            old_break=False):
    """one block of XREP-RM with every estimate replaced by its true value moved inside its tolerance.
    branch: 'sc' (self-consistent winding, Lemma SC) or 'lm' (letter meter, Lemma LM; J = 1 only).
    mode: exact | hi | lo | alt | rand.  tol_mult > 1 moves estimates outside their tolerances (mutation).
    old_break=True uses XREP-R's (k+1)-mer end pattern for breaking arrows instead of the two-block test."""
    h = len(S)
    lam = L - 1
    if thr is None:
        thr = p_low(L)
    k = min(klog(H), L // 2)
    SC = 64 * epsden * H * h            # frequency 1 <-> SC
    UNIT = 64 * epsden * H              # count c <-> c * UNIT;  eps' <-> 64 h;  eps_T <-> 8 epsden h
    EPS = 64 * h
    ET = 8 * epsden * h
    EB = 16 * epsden * h                # two-block tolerance 1/(4H)
    salt = str(seed) + mode + branch
    rng = random.Random(seed)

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

    def est(key, c):                    # within eps' = 1/(50H) of c/h
        return c * UNIT + tval(key, 8) * 8 * h * tol_mult

    T2 = S + S[:L + 1]
    ck = Counter(T2[x:x + k] for x in range(h))
    ck1 = Counter(T2[x:x + k + 1] for x in range(h))
    occ = defaultdict(list)
    for x in range(h):
        occ[T2[x:x + k]].append(x)
    cands = sorted(ck)
    rng.shuffle(cands)
    z = [ck[v] * UNIT + tval(("ct", v), 8) * (ET // 8) for v in cands]
    A = [i for i in range(len(cands)) if z[i] > 2 * ET]
    if not A:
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
    classes = {}
    arrows = []             # (tail, letter, xhat, kind)   kind: nr | break
    overflow = [False]
    parent = {}
    memo = {}               # relay estimates keyed by k-mer: each computed at most once per block (R-MD-1)
    arr = {}                # relay arrays as the algorithm keeps them
    work = Counter()

    def relay(x):
        if x not in memo:
            memo[x] = est(("rl", x), ck.get(x, 0))
            work["relay"] += 1
        return memo[x]

    def insert(F, par=None):
        if F not in disc:
            if len(disc) >= cap:
                overflow[0] = True
                return
            disc[F] = len(order)
            order.append(F)
            parent[F] = par

    insert(F0)
    work["reveal"] += 1                              # the first reveal
    i = 0
    n2b = 0
    while i < len(order) and not overflow[0]:
        F = order[i]
        i += 1
        p = smallest_period_le(F, thr)
        if p:
            Pc = canon_fast(F[:p])
            phi = (Pc + Pc).find(F[:p])
            if Pc not in classes:
                classes[Pc] = dict(p=p, verts=[periodic(Pc, f, lam) for f in range(p)])
                for Fv in classes[Pc]["verts"]:
                    insert(Fv)
                for f in range(p):                   # the class memo: distinct phase k-mers, once
                    relay(periodic(Pc, f, k))
            if parent.get(F) is not None:
                work["phase_first_as_child"] += 1
            # a phase window reads its array from the class memo (never inherited)
            arr[F] = [memo[periodic(Pc, (phi + s) % p, k)] for s in range(L - k)]
            nxt = Pc[(phi + lam) % p]
            for b in LET:
                if b == nxt:
                    continue
                if old_break:
                    kap = periodic(Pc, (phi + lam - k) % p, k)
                    xh = est(("rv", kap, k, b), ck1.get(kap + b, 0))
                    if xh > 2 * EPS:
                        arrows.append((F, b, xh, "brk_old"))
                        insert(F[1:] + b, F)
                    continue
                c2 = two_block_count(S, Pc, L, k, phi, b)
                n2b += 1
                yb = c2 * UNIT + tval(("2b", Pc, phi, b), 8) * (EB // 8) * tol_mult
                if yb > 2 * EB:                    # existence test: threshold 1/(2H)
                    arrows.append((F, b, None, "break"))
                    insert(F[1:] + b, F)
        else:
            pa = parent.get(F)
            if pa is None:                           # F_0: L - k relay estimates
                a = [relay(F[s:s + k]) for s in range(L - k)]
            else:                                    # inherit (a_F[1..], relay of the last k-mer), also from a run vertex
                a = arr[pa][1:] + [relay(F[L - 1 - k:L - 1])]
                if smallest_period_le(pa, thr):
                    work["inherit_from_run"] += 1
            if a != [est(("rl", F[s:s + k]), ck.get(F[s:s + k], 0)) for s in range(L - k)]:
                return None, "relay array mismatch"
            arr[F] = a
            work["reveal"] += 1
            mn = min(a)
            q = next(s for s in range(L - k) if a[s] <= mn + 2 * EPS)
            kap = F[q:q + k]
            o = L - 1 - q
            for b in LET:
                c = sum(1 for y in occ.get(kap, ()) if T2[(y + o) % h] == b)
                xh = est(("rv", kap, o, b), c)
                if xh > 2 * EPS:
                    arrows.append((F, b, xh, "nr"))
                    insert(F[1:] + b, F)
    work["twoblock"] = n2b
    if stats is not None:
        stats.update(vertices=len(order), classes=len(classes), twoblock=n2b, work=dict(work), k=k, cap=cap)
    if overflow[0]:
        return None, "vertex cap"
    far = [t for t in range(len(arrows)) if arrows[t][3] in ("nr", "brk_old")]
    if not far:
        return None, "no arrows"
    e0 = max(far, key=lambda t: arrows[t][2])
    fs = farey(M)
    cnts = [None] * len(arrows)
    rat = {}
    for t in far:
        r = Fr(arrows[t][2], arrows[e0][2])
        rat[t] = min(fs, key=lambda f: (abs(f - r), f))
    den = 1
    for f in rat.values():
        den = den * f.denominator // math.gcd(den, f.denominator)
    g = 0
    for t in far:
        g = math.gcd(g, int(rat[t] * den))
    for t in far:
        cnts[t] = int(rat[t] * den) // g
    if max(cnts[t] for t in far) > M:
        return None, "count above M"
    # breaking arrows: count by flow at the head (Lemma HF)
    outc = Counter()
    inc_nr = Counter()
    for t in far:
        tl, b, _, _ = arrows[t]
        outc[tl] += cnts[t]
        inc_nr[tl[1:] + b] += cnts[t]
    for t in range(len(arrows)):
        if arrows[t][3] == "break":
            tl, b, _, _ = arrows[t]
            hd = tl[1:] + b
            c = outc[hd] - inc_nr[hd]
            if c <= 0:
                return None, "head flow"
            cnts[t] = c
    mult = defaultdict(int)
    for (tl, b, _, _), c in zip(arrows, cnts):
        mult[(tl, tl[1:] + b)] += c
    werr = []
    if classes:
        Hnc = sum(cnts)
        Del, Kc, Ghat = {}, {}, {}
        Dsum = 0
        Ktot = 0
        for Pc, cl in classes.items():
            p = cl["p"]
            verts = cl["verts"]
            vix = {Fv: f for f, Fv in enumerate(verts)}
            beta = [0] * p
            epsn = [0] * p
            for (tl, b, _, kind), c in zip(arrows, cnts):
                hd = tl[1:] + b
                if kind in ("break", "brk_old") and tl in vix:
                    beta[vix[tl]] += c
                if kind == "nr" and hd in vix:
                    epsn[vix[hd]] += c
            if sum(beta) != sum(epsn):
                return None, "flow"
            D = [0] * p
            for f in range(1, p):
                D[f] = D[f - 1] + epsn[f] - beta[f]
            Kset = set(periodic(Pc, f, k) for f in range(p))
            Rj = sum(c for (tl, b, _, _), c in zip(arrows, cnts) if tl[:k] in Kset)
            Del[Pc] = D
            Kc[Pc] = sum(D) + Rj
            Dsum += sum(D)
            Ktot += sum(D) + Rj
            Ghat[Pc] = sum(est(("rl", x), ck.get(x, 0)) for x in sorted(Kset))
        Cc = Hnc + Dsum                                   # h = C + sum_j p_j w_j
        W = {}
        if branch == "sc":
            Dp = Cc - Ktot
            Zs = SC - sum(Ghat.values())
            if Zs <= 0 or Dp <= 0:
                return None, "D' or Z"
            hh = Fr(Dp * SC, Zs)
            for Pc, cl in classes.items():
                wj = (Fr(Ghat[Pc], SC) * hh - Kc[Pc]) / cl["p"]
                W[Pc] = math.floor(wj + Fr(1, 2))
                werr.append(abs(wj - W[Pc]))
        else:
            inP = set("".join(classes))
            absent = [b for b in LET if b not in inP
                      and sum(c for (tl, bb, _, _), c in zip(arrows, cnts) if tl[0] == b) > 0]
            if absent:                                    # route A: a letter in no period word
                b = absent[0]
                fb_known = sum(c for (tl, bb, _, _), c in zip(arrows, cnts) if tl[0] == b)
                if fb_known != S.count(b):
                    return None, "absent-letter identity"
                e = Fr(fb_known, 3 * h * h)
                zt = Fr(fb_known, h) + Fr(tval(("lmA", b), 8), 8) * e * tol_mult
                if zt <= 0:
                    return None, "meter sign"
                hh = Fr(fb_known) / zt
                hR = math.floor(hh + Fr(1, 2))
                for Pc, cl in classes.items():
                    wj = (Fr(Ghat[Pc], SC) * hR - Kc[Pc]) / cl["p"]
                    W[Pc] = math.floor(wj + Fr(1, 2))
                    werr.append(abs(wj - W[Pc]))
                if stats is not None:
                    stats.update(lm_route="A", lm_b=b, lm_herr=float(abs(hh - h)))
            elif len(classes) == 1:                       # route D: one class, composition defect
                Pc, cl = next(iter(classes.items()))
                p = cl["p"]
                Lp = p * (L // p)
                best = None
                rows = {}
                for b in LET:
                    nb = Pc.count(b)
                    Fb = sum(c for (tl, bb, _, _), c in zip(arrows, cnts) if tl[0] == b)
                    Fb += sum(Del[Pc][f] for f in range(p) if Pc[f] == b)
                    delta = p * Fb - nb * Cc
                    sd = Fr(0)
                    sd2 = Fr(0)
                    for (tl, bb, _, _), c in zip(arrows, cnts):
                        d = Fr((tl + bb)[:Lp].count(b), Lp) - Fr(nb, p)
                        sd += c * d
                        sd2 += c * d * d
                    if p * sd != delta:
                        return None, "delta identity"
                    rows[b] = (delta, sd2, nb)
                    if delta != 0:
                        key = Fr(delta * delta) / sd2
                        if best is None or key > best[0]:
                            best = (key, b)
                if best is None:
                    return None, "delta = 0"
                b = best[1]
                delta, sd2, nb = rows[b]
                e = Fr(abs(delta), 3 * h * h)
                zt = Fr(S.count(b), h) + Fr(tval(("lmD", b), 8), 8) * e * tol_mult
                den2 = p * zt - nb
                if den2 == 0 or (den2 > 0) != (delta > 0):
                    return None, "meter sign"
                hh = Fr(delta) / den2
                wj = (hh - Cc) / p
                W[Pc] = math.floor(wj + Fr(1, 2))
                werr.append(abs(wj - W[Pc]))
                if stats is not None:
                    stats.update(lm_route="D", lm_b=b, lm_delta=delta, lm_hstar=float(Lp * sd2 / (delta * delta)),
                                 lm_herr=float(abs(hh - h)))
            else:
                return None, "meter: no route"
        for Pc, cl in classes.items():
            verts = cl["verts"]
            p = cl["p"]
            for f in range(p):
                af = W[Pc] + Del[Pc][f]
                if af < 0:
                    return None, "negative cycle multiplicity"
                if af > 0:
                    mult[(verts[f], verts[(f + 1) % p])] += af
    if stats is not None:
        stats["werr"] = werr
    tot = sum(mult.values())
    if not (L < tot <= H):
        return None, "length %d" % tot
    indeg = Counter()
    outdeg = Counter()
    adj = defaultdict(list)
    for (tl, hd), m in mult.items():
        if m <= 0:
            continue
        outdeg[tl] += m
        indeg[hd] += m
        adj[tl].extend([hd] * m)
    if any(indeg[x] != outdeg[x] for x in set(indeg) | set(outdeg)):
        return None, "unbalanced"
    if outdeg[F0] == 0:
        return None, "start"
    circ = hierholzer(adj, F0, tot)
    if circ is None:
        return None, "disconnected"
    return canon_fast("".join(t[0] for t in circ)), "ok"


def work_ok(stt, L):
    """the work counters of one oracle block against the algorithm's bounds (R-MD-1): fresh relay estimates
    <= (L - k) + #vertices <= (L - k) + V, two-block tests <= 3 #vertices <= 3V, reveal passes <= #vertices + 1."""
    if "work" not in stt:
        return True
    w, nv, k, V = stt["work"], stt["vertices"], stt["k"], stt["cap"]
    return (w.get("relay", 0) <= (L - k) + min(nv, V) and w.get("twoblock", 0) <= 3 * min(nv, V)
            and w.get("reveal", 0) <= min(nv, V) + 1)


def scales(h, L):
    H = 2 * L
    while H < h:
        H *= 2
    return [H, 4 * H]


# =========================================================================== block A: Lemma TB
def block_A():
    B = "A"
    words = []
    for h in range(4, 12 if not QUICK else 10):
        words += [(S, "AC") for S in reps("AC", h) if is_prim(S)]
    for h in range(4, 8 if not QUICK else 7):
        words += [(S, "ACG") for S in reps("ACG", h) if is_prim(S)]
    rng = random.Random(50660)
    for t in range(80 if not QUICK else 25):
        P = rng.choice(["A", "AC", "ACG", "AAC"])
        S = rnd_word(rng, rng.randint(3, 14))
        for _ in range(rng.randint(1, 3)):
            S += periodic(P, rng.randrange(len(P)), rng.randint(4, 22)) + rnd_word(rng, rng.randint(1, 9))
        if is_prim(S):
            words.append((S, "ACGT"))
    st = Counter()
    bad = []
    for S, alpha in words:
        h = len(S)
        if alpha == "AC":
            Ps = prim_words("AC", 3)
        elif alpha == "ACG":
            Ps = prim_words("ACG", 2)
        else:
            Ps = ["A", "C", "AC", "ACG", "AAC", "AG"]
        lets = sorted(set(alpha) | set("".join(Ps)))
        for P in Ps:
            p = len(P)
            if p >= h:
                continue
            ms1 = maximal_matches(S, P, 1)
            if any(r >= 10 ** 9 for (_, _, r) in ms1):
                continue
            for L in range(3, h):
                lam = L - 1
                cL = cnt(S, L)
                isos = []
                for k in range(1, lam):
                    msk = [m for m in ms1 if m[2] >= k]
                    sh = shadowed(S, P, L, k, msk)
                    shc = Counter((psi, b) for (_, psi, b) in sh)
                    med_end = Counter(((phi + r) % p, S[(y + r) % h]) for (y, phi, r) in msk if r <= lam - 1)
                    allok = True
                    for phi in range(p):
                        for b in lets:
                            if b == P[(phi + lam) % p]:
                                continue
                            c2 = two_block_count(S, P, L, k, phi, b)
                            cfb = cL.get(periodic(P, phi, lam) + b, 0)
                            key = ((phi + lam) % p, b)
                            extra = shc.get(key, 0) if not MUT else 0
                            if c2 - cfb != extra:
                                bad.append(("TB", S, P, L, k, phi, b, c2, cfb, shc.get(key, 0)))
                            if c2 != cfb:
                                allok = False
                            # the (k+1)-mer end pattern of XREP-R counts every end of a match of length >= k
                            kap = periodic(P, (phi + lam - k) % p, k)
                            old = sum(1 for x in range(h) if cyc(S, x, k + 1) == kap + b)
                            if old - cfb != med_end.get(key, 0):
                                bad.append(("old", S, P, L, k, phi, b))
                            st["pairs"] += 1
                            st["old_over"] += old > cfb
                            st["tb_over"] += c2 > cfb
                    iso = not sh
                    if iso != allok:
                        bad.append(("iff", S, P, L, k))
                    gap = all(not (k <= r <= lam - 1) for (_, _, r) in msk)
                    if gap and not iso:
                        bad.append(("gap=>iso", S, P, L, k))
                    st["cases"] += 1
                    st["gap"] += gap
                    st["iso_not_gap"] += iso and not gap
                    st["iso_not_gap_long"] += iso and not gap and any(r >= lam for (_, _, r) in msk)
                    isos.append(iso)
                if any(a and not b for a, b in zip(isos, isos[1:])):
                    bad.append(("mono", S, P, L))
    ok(B, not bad, "Lemma TB: c(B) - c(F b) = number of shadowed medium matches; ISO iff exact; GAP => ISO; "
                   "monotone in k (%d bad; first %s)" % (len(bad), bad[:1]))
    ok(B, st["iso_not_gap_long"] > 300, "exercised: %d (S,P,L,k) cases, %d with a medium match where ISO still holds, "
       "%d of them with a long match too" % (st["cases"], st["iso_not_gap"], st["iso_not_gap_long"]))
    ok(B, st["old_over"] > st["tb_over"], "the (k+1)-mer end pattern overcounts in %d (phi,b) cases, the two-block "
       "pattern in %d (shadowed only)" % (st["old_over"], st["tb_over"]))
    INFO["A"] = dict(st)


# =========================================================================== block B: Lemmas MK', GI', HF
def gi_hf_mk(S, L, thr, k, mut=False):
    """returns (bad list, stats) for Lemmas GI', HF, MK' on one word; kk = k."""
    h = len(S)
    lam = L - 1
    bad = []
    stx = Counter()
    info = rm_analysis(S, L, thr, k, need_c506=False)
    if info["J"] == 0:
        return bad, stx
    EL = cnt(S, L)
    EF = cnt(S, lam)
    ck = cnt(S, k)
    cyc_e = set()
    for P0, c in info["classes"].items():
        for phi in range(c["p"]):
            cyc_e.add(periodic(P0, phi, L))
    # HF: breaking arrow count by flow at its head (no condition needed)
    for P0, c in info["classes"].items():
        p = c["p"]
        for phi in range(p):
            Fp = periodic(P0, phi, lam)
            for b in LET:
                if b == P0[(phi + lam) % p]:
                    continue
                Hd = Fp[1:] + b
                oth = [x for x in LET if x != (P0[phi] if not mut else "#")]
                others = sum(EL.get(x + Hd, 0) for x in oth)
                if EL.get(Fp + b, 0) != EF.get(Hd, 0) - others:
                    bad.append(("HF", S, L, P0, phi, b))
                # the content of Lemma HF (R-MD-5): the head and every other tail x Hd[0, lam - 1) are non-run
                if smallest_period_le(Hd, thr):
                    bad.append(("HFhead", S, L, P0, phi, b))
                if any(smallest_period_le(x + Hd[:lam - 1], thr) for x in oth):
                    bad.append(("HFtail", S, L, P0, phi, b))
                stx["hf_nonrun"] += 1
                stx["hf"] += 1
                if EL.get(Fp + b, 0) > 0 and others > 0:
                    stx["hf_shared"] += 1
    if info["r6p"]:
        Ks = {}
        for P0, c in info["classes"].items():
            Ks[P0] = set(periodic(P0, phi, k) for phi in range(c["p"]))
        allK = [x for s in Ks.values() for x in s]
        if len(allK) != len(set(allK)):
            bad.append(("disjoint", S, L))
        H0 = sum(m for e, m in EL.items() if e not in cyc_e)
        Rs = 0
        for P0, c in info["classes"].items():
            p = c["p"]
            a = [EL.get(periodic(P0, phi, L), 0) for phi in range(p)]
            Gj = sum(ck.get(x, 0) for x in Ks[P0])
            rest = sum(m for e, m in EL.items() if e not in cyc_e and e[:k] in Ks[P0])
            if Gj != sum(a) + rest:
                bad.append(("GI", S, L, P0))
            if Gj != c["G"]:
                bad.append(("G", S, L, P0))
            Rs += rest
            stx["gi"] += 1
            stx["gi_med"] += c["nmed"] > 0
        if info["Dp"] != H0 - Rs:
            bad.append(("Dp", S, L))
    if thr == p_low(L):
        # MK': every phase k-mer count >= 2 #(matches of length >= lam - 1) > c*
        for P0, c in info["classes"].items():
            ms = maximal_matches(S, P0, k)
            T1 = sum(1 for (_, _, r) in ms if r >= lam - 1)
            for phi in range(c["p"]):
                if ck.get(periodic(P0, phi, k), 0) < 2 * T1:
                    bad.append(("MK2T", S, L, P0))
                if info["cstar"] is not None and ck.get(periodic(P0, phi, k), 0) <= info["cstar"]:
                    bad.append(("MKc", S, L, P0))
        runk = set(periodic(P0, phi, k) for P0, c in info["classes"].items() for phi in range(c["p"]))
        mn = min(ck.values())
        if info["r1"] and any(ck[x] == mn for x in runk):
            bad.append(("MKmin", S, L))
        stx["mk"] += 1
    return bad, stx


def block_B():
    B = "B"
    bad = []
    st = Counter()
    for h in range(4, 13 if not QUICK else 11):
        for S in reps("AC", h):
            if not is_prim(S):
                continue
            for L in range(3, h):
                for thr in sorted(set((p_low(L), p_high(L)))):
                    if thr < 1:
                        continue
                    b, s2 = gi_hf_mk(S, L, thr, max(1, min(L // 2, L - 2)), mut=MUT)
                    bad += b
                    st.update(s2)
                    st["binary"] += 1
    rng = random.Random(50661)
    for t in range(500 if not QUICK else 150):
        L = rng.choice([8, 10, 12, 16])
        thr = rng.choice([p_low(L), p_high(L)])
        P = rnd_word(rng, rng.randint(1, max(1, thr)))
        if not is_prim(P):
            continue
        k = L // 2
        S = rnd_word(rng, rng.randint(L, 3 * L)) + periodic(P, 0, rng.randint(L - 1, L + 3 * len(P) + 4))
        for _ in range(rng.randint(1, 2)):
            S += rnd_word(rng, rng.randint(1, L)) + periodic(P, rng.randrange(len(P)), rng.randint(k, L - 2))
        if rng.random() < 0.3:
            Q = rnd_word(rng, rng.randint(1, max(1, thr)))
            if is_prim(Q):
                S += rnd_word(rng, rng.randint(2, L)) + periodic(Q, 0, rng.randint(L - 1, L + 8))
        S += rnd_word(rng, rng.randint(1, L))
        if not is_prim(S) or len(S) <= L:
            continue
        b, s2 = gi_hf_mk(S, L, thr, k, mut=MUT)
        bad += b
        st.update(s2)
        st["planted"] += 1
    ok(B, not bad, "Lemmas HF (identity; head and other tails non-run at the threshold used), GI', MK' without GAP "
                   "(%d bad; first %s)" % (len(bad), bad[:1]))
    ok(B, st["gi_med"] > 100 and st["hf_shared"] > 20 and st["mk"] > 200,
       "exercised: %s" % dict(st))
    INFO["B"] = dict(st)


# =========================================================================== block C: Lemma LM (length meter)
KCH = lambda y, x: Fr(19, 20) if y == x else Fr(1, 60)
MINV = lambda w, y: Fr(59, 56) if y == w else Fr(-1, 56)


def meter_exact(S, b, Lp):
    """exact mean and variance of Z = (1/L') sum_{j<L'} M(b, Y_j) for a uniformly placed noisy read of S."""
    h = len(S)
    T2 = S * (Lp // h + 2)
    m1 = {x: sum(KCH(y, x) * MINV(b, y) for y in LET) for x in LET}
    m2 = {x: sum(KCH(y, x) * MINV(b, y) ** 2 for y in LET) for x in LET}
    cm, cv = [], []
    for s in range(h):
        col = T2[s:s + Lp]
        cm.append(sum(m1[x] for x in col) / Lp)
        cv.append(sum(m2[x] - m1[x] ** 2 for x in col) / (Lp * Lp))
    mean = sum(cm) / h
    var = sum(cv) / h + sum((c - mean) ** 2 for c in cm) / h
    return mean, var


def meter_round_D(h, p, delta, err):
    """route D: estimated z = f/h + err, h^ = delta/(p z - n); returns |h^ - h| (n_b is irrelevant: p z - n = delta/h)."""
    den = Fr(delta, h) + p * err
    if den == 0 or (den > 0) != (delta > 0):
        return None
    return abs(Fr(delta) / den - h)


def block_C():
    B = "C"
    bad = []
    rng = random.Random(50662)
    st = Counter()
    # (i) invariance of delta under winding, delta = p sum d_s, exact variance bound, route-A variance bound
    for t in range(160 if not QUICK else 50):
        L = rng.choice([6, 8, 10, 12])
        P = rng.choice(["A", "C", "AC", "ACG", "AAC", "ACGT"])
        p = len(P)
        if 4 * p > L:
            continue
        pre = rnd_word(rng, rng.randint(1, 3 * L))
        post = rnd_word(rng, rng.randint(1, 2 * L))
        r = rng.randint(L, 3 * L)
        S = pre + periodic(P, 0, r) + post
        S2 = pre + periodic(P, 0, r + p) + post            # one more winding
        if not (is_prim(S) and is_prim(S2)):
            continue
        Lp = p * (L // p)
        for b in LET:
            nb = P.count(b)
            d1 = p * S.count(b) - nb * len(S)
            d2 = p * S2.count(b) - nb * len(S2)
            if d1 != d2:
                bad.append(("inv", S, P, b))
            h = len(S)
            T2 = S * 3
            ds = [Fr(T2[s:s + Lp].count(b), Lp) - Fr(nb, p) for s in range(h)]
            if p * sum(ds) != d1:
                bad.append(("psum", S, P, b))
            Vb = sum(d * d for d in ds) / h
            mean, var = meter_exact(S, b, Lp)
            if mean != Fr(S.count(b), h):
                bad.append(("mean", S, b))
            lim = (RHO - 1) / Lp + Vb if not MUT else (RHO - 1) / Lp
            if var > lim:
                bad.append(("var", S, P, b, float(var), float(lim)))
            if nb == 0 and S.count(b) > 0 and not MUT:
                fb = S.count(b)
                if Vb > Fr(fb * fb, h * Lp):
                    bad.append(("Vabsent", S, b))
            if p == 1 and d1 != 0:
                hstar = Lp * sum(d * d for d in ds) / (p * p * sum(ds) ** 2)
                st["p1"] += 1
                if hstar > 1:
                    bad.append(("hstar<=1", S, b, float(hstar)))
            st["words"] += 1
    # (ii) margins: every error within |delta|/(3h^2) (route D), f/(3h^2) (route A)
    worstD = Fr(0)
    worstA = Fr(0)
    for t in range(4000 if not QUICK else 1000):
        p = rng.choice([1, 2, 3, 4, 7, 50, 249])
        h = rng.randint(max(4 * p, 401), 10 ** 6)
        delta = rng.choice([-1, 1]) * rng.randint(1, 3 * h)
        e = Fr(abs(delta), 3 * h * h) if not MUT else Fr(abs(delta), h * h)
        for s in (-1, 1):
            dv = meter_round_D(h, p, delta, s * e)
            if dv is None or dv >= Fr(p, 2):
                bad.append(("marginD", h, p, delta, s))
            else:
                worstD = max(worstD, dv / p)
        f = rng.randint(1, h)
        eA = Fr(f, 3 * h * h) if not MUT else Fr(f, h * h)
        for s in (-1, 1):
            hh = Fr(f) / (Fr(f, h) + s * eA)
            worstA = max(worstA, abs(hh - h))
            if abs(hh - h) >= Fr(1, 2):
                bad.append(("marginA", h, f, s))
    # (ii') Proposition HI' (R-MD-2): at p < h/2 only, |u| <= p/(3h) < 1/6 and |h^ - h| <= 2p/5 < p/2;
    # the margin 4p/11 of p <= h/4 is exceeded there
    worstHI = Fr(0)
    for t in range(3000 if not QUICK else 800):
        p = rng.choice([1, 2, 3, 7, 50, 249, 499])
        h = rng.randint(2 * p + 1, 4 * p) if rng.random() < 0.8 else 2 * p + 1
        delta = rng.choice([-1, 1]) * rng.randint(1, 3 * h)
        e = Fr(abs(delta), 3 * h * h) if not MUT else Fr(abs(delta), h * h)
        for s in (-1, 1):
            dv = meter_round_D(h, p, delta, s * e)
            if dv is None or dv > Fr(2 * p, 5) or dv >= Fr(p, 2):
                bad.append(("marginHI", h, p, delta, s))
            else:
                worstHI = max(worstHI, dv / p)
    # (iii) the sample-size inequality used for m_D, on a grid
    sz_ok = True
    for h in (401, 1000, 5000, 10 ** 5):
        for Lp in (300, 400, 999):
            for delta in (1, 2, 7, 100, h):
                sig = ((RHO - 1) + delta * delta) / Lp
                e = Fr(delta, 3 * h * h)
                need_ = (2 * sig + Fr(2, 3) * (R59 + 1) * e) / (e * e)
                sz_ok &= need_ <= 18 * RHO * Fr(h) ** 4 / Lp + 2 * (R59 + 1) * h * h
                sigA = (RHO - 1) / Lp + Fr(delta * delta, h * Lp)
                eA = Fr(delta, 3 * h * h)
                needA = (2 * sigA + Fr(2, 3) * (R59 + 1) * eA) / (eA * eA)
                sz_ok &= needA <= 18 * RHO * Fr(h) ** 4 / Lp + 2 * (R59 + 1) * h * h
    ok(B, not bad, "Lemma LM: invariance, delta = p sum d_s, exact variance <= (rho-1)/L' + V_b, absent-letter bound, "
                   "h* <= 1 for p = 1 (Lemma LM(5); not used by the algorithm, R-MD-4), margins at p <= h/4 and at "
                   "p < h/2 (%d bad; first %s)" % (len(bad), bad[:1]))
    ok(B, sz_ok, "Bernstein size for the meter is at most 18 rho h^4/L' + 2(R+1) h^2 (both routes, grid)")
    ok(B, worstD < Fr(4, 11) + Fr(1, 10 ** 6) and worstA < Fr(1, 2),
       "worst rounding margins: route D |h^-h|/p = %.4f <= 4/11, route A |h^-h| = %.4f < 1/2" % (float(worstD), float(worstA)))
    ok(B, Fr(4, 11) < worstHI <= Fr(2, 5),
       "Proposition HI' (p < h/2): worst |h^-h|/p = %.4f, above 4/11 and at most 2/5 < 1/2 (R-MD-2)" % float(worstHI))
    # (iv) the SC route on DOM's numbers fails, the meter does not: D' = 47, G = 4953, h = 5000, p = 1
    Dp, G, h = 47, 4953, 5000
    H = 8000
    e = Fr(1, 50 * H)
    Z = 1 - (Fr(G, h) + e)
    hh = Dp / Z
    werr = abs((Fr(G, h) + e) * hh - G)
    ok(B, (werr > Fr(1, 2)) != MUT, "SC route at DOM's numbers is off by %.2f windings; Lemma SC's bound needs Omega <= 23, here %.1f"
       % (float(werr), G / Dp))
    INFO["C"] = dict(st, worstD=float(worstD), worstA=float(worstA), worstHI=float(worstHI), sc_err_dom=float(werr))


# =========================================================================== block D: constants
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


XB_MULT = 24576          # two-block event: at most 3h patterns, 3h * 2/(24576 H) <= 2^-12
XD = 8192                # meter event: one statistic, 2/8192 = 2^-12
_par = {}


def par(L, H, new=True):
    """parameters of XREP-R (new=False) or XREP-RM (new=True) at scale H."""
    key = (L, H, new)
    if key in _par:
        return _par[key]
    k = min(klog(H), L // 2)
    Nc = ceil_fr(Fr(76252, 10000) * H * rpow(QQ, k))
    eT = Fr(1, 8 * H)
    e = Fr(1, 50 * H)
    mT = bsize(k, eT, 4096 * Nc)
    mR = bsize(k, e, 4096 * H)
    mE = bsize(k + 1, e, 16384 * H * L)
    N = Nc + mT + mR + mE
    HV = 2 * H
    W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + HV + 1) * k * mR
         + (k + L + HV * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + 2 * HV + 1) + 24 * HV * L + 2 * H * H + 64 * HV
         + 16 * MCAP * (k + 2) ** 2 * (4 * HV + 1))         # XREP-R's W_blk with its rounding term (R-PR-2)
    d = dict(k=k, Nc=Nc, mT=mT, mR=mR, mE=mE, N=N, W=W)
    if new:
        mB = bsize(2 * k + 1, Fr(1, 4 * H), XB_MULT * H)
        mD = ceil_fr((36 * RHO * Fr(H) ** 4 / L + 2 * (R59 + 1) * H * H) * LNB * XD.bit_length())
        d.update(mB=mB, mD=mD, N=N + mB + mD,
                 W=W + 3 * HV * ((2 * k + 1) * mB + (2 * k + 3) ** 2) + 4 * L * mD + 16 * HV * L)
    _par[key] = d
    return d


def need(L, j, new=True):
    H = L << j
    p = par(L, H, new)
    hmin = L + 1 if j == 1 else (L << (j - 1)) + 1
    return Fr(2, 3) * 52500 * max(p["W"], p["N"] * L) / Fr(hmin) ** 4, p


L2_54 = Fr(321929, 10 ** 6)      # >= log2(5/4)
L2_Q = Fr(74001, 10 ** 6)        # >= log2(20/19)


def lg_up(x):
    y = ceil_fr(Fr(x) ** 32)
    return Fr(y.bit_length(), 32)


def majorant(k, H, lam, new=True):
    """upper bound of Need at fixed k for every L <= H/2, H >= 12800, lam >= log2 H (XREP-RM's W)."""
    q = rpow(QQ, k)
    rk = rpow(RHO, k)
    Rk = rpow(R59, k)
    nc = Fr(76252, 10000) * H * q + 1
    eT = Fr(1, 8 * H)
    e = Fr(1, 50 * H)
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
    if new:
        eB = Fr(1, 4 * H)
        bB = 16 + lam                                       # bitlen(24576 H) <= log2(24576) + log2 H + 1 < 16 + lam
        r2 = 2 * k + 1
        mB = (2 * rk * rk * RHO + 2 * (Rk * Rk * R59 + 1) * eB / 3) / (eB * eB) * LNB * bB + 1
        # 4 L m_D <= 4 (36 rho H^4 + 2(R+1) H^2 L) LNB 14 + 4L,  L <= H/2
        mDterm = 4 * (36 * RHO * H ** 4 + 2 * (R59 + 1) * H * H * (H / 2)) * LNB * 14 + 2 * H
        W += 3 * HV * (r2 * mB + (r2 + 2) ** 2) + mDterm + 8 * HV * H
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


def majorant_terms():
    """the W of majorant() split into XREP-R's part (with the rounding term) and the new terms, as monomials."""
    K, U, Hm, one = _pc(1, i=1), _pc(1, j=1), _pc(1, e=1), _pc(1)
    q, r, Rk = _pc(1, a=1), _pc(1, b=1), _pc(1, cc=1)
    sc = lambda c, P: {kk: Fr(c) * v for kk, v in P.items()}
    nc = _padd(sc(Fr(76252, 10000), _pmul(Hm, q)), one)
    bT = _padd(_pc(13 + Fr(2931, 1000)), U, sc(L2_Q, K))
    bR = _padd(_pc(13), U)
    bE = _padd(_pc(14), sc(2, U))
    H2 = _pmul(Hm, Hm)
    mT = _padd(_pmul(_padd(sc(128, _pmul(r, H2)), sc(Fr(16, 3), _pmul(_padd(Rk, one), Hm))), sc(LNB, bT)), one)
    mR = _padd(_pmul(_padd(sc(5000, _pmul(r, H2)), sc(Fr(100, 3), _pmul(_padd(Rk, one), Hm))), sc(LNB, bR)), one)
    mE = _padd(_pmul(_padd(sc(5000 * RHO, _pmul(r, H2)), sc(Fr(100, 3), _pmul(_padd(sc(R59, Rk), one), Hm))),
                     sc(LNB, bE)), one)
    HV = sc(2, Hm)
    Lh = sc(Fr(1, 2), Hm)
    K1, K2 = _padd(K, one), _padd(K, sc(2, one))
    base = _padd(_pmul(_pmul(K, nc), _padd(one, mT)),
                 sc(2, _pmul(_pmul(K1, K1), nc)),
                 _pmul(_pmul(_padd(Lh, HV, one), K), mR),
                 _pmul(_padd(K, Lh, _pmul(HV, K1)), mE),
                 sc(8, _pmul(_pmul(K2, K2), _padd(Lh, sc(2, HV), one))),
                 sc(12, _pmul(HV, Hm)), sc(2, H2), sc(64, HV),
                 sc(16 * MCAP, _pmul(_pmul(K2, K2), _padd(sc(4, HV), one))))
    r2 = _padd(sc(2, K), one)
    r2p = _padd(sc(2, K), sc(3, one))
    rr = _pmul(r, r)
    RR = _pmul(Rk, Rk)
    mB = _padd(_pmul(_padd(sc(32 * RHO, _pmul(rr, H2)), sc(Fr(8, 3), _pmul(_padd(sc(R59, RR), one), Hm))),
                     sc(LNB, _padd(_pc(16), U))), one)
    two = sc(3, _pmul(HV, _padd(_pmul(r2, mB), _pmul(r2p, r2p))))
    H3 = _pmul(H2, Hm)
    meter = _padd(sc(4 * 36 * RHO * LNB * 14, _pmul(H2, H2)), sc(4 * 2 * (R59 + 1) * LNB * 14 / 2, H3), sc(2, Hm))
    rest = sc(8, _pmul(HV, Hm))
    return base, two, meter, rest


def poly_eval(P, k, H, lam):
    tot = Fr(0)
    for (i, j, e, a, b, c), v in P.items():
        tot += v * Fr(k) ** i * Fr(lam) ** j * Fr(H) ** e * rpow(QQ, a * k) * rpow(RHO, b * k) * rpow(R59, c * k)
    return tot


def block_D():
    B = "D"
    best = (Fr(0), None)
    okNW = True
    for j in range(1, 6):
        for L in range(400, 12800, 1 if not QUICK else 7):
            H = L << j
            if H >= 12800:
                break
            v, p = need(L, j)
            okNW &= p["N"] * L <= p["W"] and p["W"] >= H ** 3
            if v > best[0]:
                best = (v, (L, j, p["k"]))
    cap = C_RM if not MUT else best[0] * Fr(99, 100)
    ok(B, okNW, "N_blk L <= W_blk and W_blk >= H^3 on the exact range")
    ok(B, best[0] < cap, "exact Need below c_RM = %.1e on H < 12800: max %.5e at (L, j, k) = %s" % (float(C_RM), float(best[0]), best[1]))
    v0, _ = need(best[1][0], best[1][1], new=False)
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
    ok(B, reg, "majorant region: k >= 42 and H >= (5/4)^k")
    dom = True
    for (L, j) in ((6400, 1), (6401, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 7), (10 ** 4, 1), (10 ** 5, 3), (777, 6)):
        H = L << j
        v, p = need(L, j)
        dom &= v <= majorant(p["k"], Fr(H), lg_up(H))
    ok(B, dom, "majorant dominates the exact Need at 10 sample points")
    G = {}
    for k in range(42, 401):
        Hk = max(Fr(12800), Fr(5, 4) ** k)
        lam = lg_up(12800) if Hk == 12800 else L2_54 * k
        G[k] = majorant(k, Hk, lam)
    mx = max(G.values())
    ok(B, mx < cap, "majorant below c_RM on 42 <= k <= 400, max %.4e at k = %d" % (float(mx), max(G, key=G.get)))
    # tail k > 400: the H-independent meter term plus terms P(k) theta^k with theta <= rho^2 R... < 0.89
    # tail k > 400 by term expansion (audit R-MD-3, as R-PR-2 for XREP-R): the majorant is the constant meter term
    # plus monomials c k^i lam^j H^e (q^a rho^b R^c)^k; at H = (5/4)^k, lam = 0.321929 k each is c' k^(i+j) theta^k
    # with theta = q^a rho^b R^c (4/5)^(4-e).  If every theta (401/400)^(i+j) < 1, every term decreases for k >= 400,
    # so the sum at k = 400 bounds the non-constant part at every k > 400 (and every H >= (5/4)^k, since e <= 3, j <= 1).
    const_term = 560000 * 4 * 36 * RHO * LNB * 14
    base, two, meter, rest = majorant_terms()
    ckey = (0, 0, 4, 0, 0, 0)
    allt = _padd(base, two, meter, rest)
    same = 560000 * allt.get(ckey, 0) == const_term
    for (kk, Hk, lam) in ((42, Fr(12800), lg_up(12800)), (100, Fr(5, 4) ** 100, L2_54 * 100),
                          (401, Fr(5, 4) ** 401, L2_54 * 401)):
        same &= 560000 * poly_eval(allt, kk, Hk, lam) / Hk ** 4 == majorant(kk, Hk, lam)
    worst = Fr(0)
    dec = True
    shape_ok = True
    parts = {}
    for name, P in (("base", base), ("two-block", two), ("meter", meter), ("16VL", rest)):
        tot = Fr(0)
        for key, v in P.items():
            if key == ckey:
                continue
            i, j, e, a, b, c = key
            shape_ok &= e <= 3 and j <= 1 and v > 0
            th = QQ ** a * RHO ** b * R59 ** c * Fr(4, 5) ** (4 - e)
            f = th * Fr(401, 400) ** (i + j)
            worst = max(worst, f)
            dec &= f < 1
            tot += 560000 * v * L2_54 ** j * Fr(400) ** (i + j) * th ** 400
        parts[name] = tot
    tsum = sum(parts.values()) + (1 if MUT else 0)
    ok(B, same and shape_ok and dec and tsum < Fr(2, 10 ** 7),
       "tail k > 400 (term expansion, %d monomials, equal to the majorant at 3 points; constant meter term %.5e): "
       "max theta (401/400)^deg = %.5f < 1, non-constant sum at k = 400 = %.3e < 2e-7 (two-block %.2e, XREP-R part %.2e, "
       "meter rest %.2e, 16VL %.2e)" % (len(allt), float(const_term), float(worst), float(tsum), float(parts["two-block"]),
                                       float(parts["base"]), float(parts["meter"]), float(parts["16VL"])))
    INFO["D"] = dict(max_exact=float(best[0]), at=best[1], xrep_r_there=float(v0), ratio=float(best[0] / v0),
                     G42=float(G[42]), maj_max=float(mx), meter_const=float(const_term), tail_theta=float(worst),
                     tail400=float(tsum), tail_parts={x: float(y) for x, y in parts.items()})


# =========================================================================== block E: oracle runs on small members
SHAPES = ["run", "per2", "per3", "run>M", "two classes", "run+repeat", "no run", "p=p_R",
          "MED A", "MED AC", "DOM A", "DOM two+absent", "DOM ACGT"]


def make_small(rng, L, shape):
    lam = L - 1
    kq = L // 2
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
        mid = "A" * (L + rng.randint(8, 3 * L))
    elif shape == 4:
        mid = "A" * (L + rng.randint(0, 2)) + rnd_word(rng, L) + periodic("CGT", 0, L + rng.randint(2, 8))
    elif shape == 5:
        mid = "G" * (L + 1) + rnd_word(rng, L) + base[:L + 4]
    elif shape == 6:
        mid = rnd_word(rng, L) + base[:L + 6]
    elif shape == 7:
        while True:
            P = rnd_word(rng, pl)
            if is_prim(P):
                break
        mid = periodic(P, 0, lam + rng.randint(pl, 3 * pl))
    elif shape == 8:
        mid = "A" * (L + rng.randint(0, 4)) + rnd_word(rng, rng.randint(L + 2, 2 * L)) + "A" * rng.randint(kq, L - 2)
    elif shape == 9:
        mid = (periodic("AC", 0, L + rng.randint(1, 6)) + rnd_word(rng, rng.randint(L + 2, 2 * L))
               + periodic("AC", rng.randrange(2), rng.randint(kq, L - 2)))
    elif shape == 10:
        return "A" * rng.randint(20 * L, 30 * L) + rnd_word(rng, rng.randint(3, 7))
    elif shape == 11:
        return ("A" * rng.randint(20 * L, 30 * L) + rnd_word(rng, rng.randint(2, 4), "ACT") + "T"
                + periodic("CG", 0, rng.randint(2 * L, 3 * L)) + rnd_word(rng, rng.randint(2, 4), "ACGT"))
    elif shape == 12:
        return periodic("ACGT", 0, rng.randint(25 * L, 35 * L)) + rnd_word(rng, rng.randint(3, 8))
    return base[:cut] + mid + base[cut:]


def want(shape, info):
    if shape <= 7:
        return info["member_rr"] and ((shape == 6) == (info["J"] == 0)) and (shape != 3 or info["maxrun"] > MCAP)
    if shape in (8, 9):
        return info["member_s"] and not info["gap"] and not info["member_rr"]
    return info["member_l"] and not info["dom"] and info["J"] >= 1


def block_E():
    B = "E"
    rng = random.Random(50663)
    tol = 3 if MUT else 1
    Ls = (16, 24, 32) if not QUICK else (16, 24)
    per_shape = 3 if not QUICK else 1
    modes = ("exact", "hi", "lo", "alt", "rand")
    res = Counter()
    fails = []
    shapes_done = Counter()
    werr = {"sc": Fr(0), "lm": Fr(0)}
    routes = Counter()
    wbad = []
    wtot = Counter()
    for L in Ls:
        for shape in range(len(SHAPES)):
            if shape == 12 and 4 > p_low(L):
                continue
            got = tries = 0
            while got < per_shape and tries < 400:
                tries += 1
                S = make_small(rng, L, shape)
                if not is_prim(S) or len(S) <= L:
                    continue
                h = len(S)
                info = rm_analysis(S, L, p_low(L), kS(h, L))
                if not want(shape, info):
                    continue
                got += 1
                shapes_done[SHAPES[shape]] += 1
                for br, memb in (("sc", info["member_s"]), ("lm", info["member_l"])):
                    for H in scales(h, L):
                        for mode in modes:
                            stt = {}
                            out, why = xrep_rm(S, L, H, mode, branch=br, seed=res["runs"], tol_mult=tol, stats=stt)
                            res["runs"] += 1
                            right = out == canon_fast(S)
                            if not work_ok(stt, L):
                                wbad.append((L, SHAPES[shape], br, H, mode, stt.get("work")))
                            res["work_runs"] += "work" in stt
                            for x in ("relay", "twoblock", "reveal", "inherit_from_run", "phase_first_as_child"):
                                wtot[x] = max(wtot[x], stt.get("work", {}).get(x, 0))
                            wtot["inherit_runs"] += stt.get("work", {}).get("inherit_from_run", 0) > 0
                            if memb:
                                res["member_runs"] += 1
                                res["member_ok"] += right
                                if not right:
                                    fails.append((L, SHAPES[shape], br, H, mode, why))
                                for x in stt.get("werr", []):
                                    werr[br] = max(werr[br], x)
                                if br == "lm" and "lm_route" in stt:
                                    routes[stt["lm_route"]] += 1
                            else:
                                res["outside_runs"] += 1
                                res["outside_ok"] += right
                                res["outside_wrong"] += (out is not None and not right)
    ok(B, not fails, "XREP-RM oracle: %d/%d runs of a branch on members of its class return canon(S) (first failure %s)"
       % (res["member_ok"], res["member_runs"], fails[:1]))
    ok(B, len(shapes_done) == len(SHAPES), "all %d shapes have members: %s" % (len(SHAPES), dict(shapes_done)))
    ok(B, routes["A"] > 0 and routes["D"] > 0, "both meter routes exercised: %s" % dict(routes))
    ok(B, not wbad and wtot["inherit_runs"] > 0 and res["outside_runs"] > 0,
       "work counters on all %d runs (members and non-members): fresh relay estimates <= (L - k) + V, two-block tests "
       "<= 3V, reveal passes <= V + 1; children of run vertices inherit in %d runs (first bad %s)"
       % (res["work_runs"], wtot["inherit_runs"], wbad[:1]))
    INFO["E"] = dict(res, werr_sc=float(werr["sc"]), werr_lm=float(werr["lm"]), routes=dict(routes), shapes=dict(shapes_done),
                     work_max=dict(wtot))


# =========================================================================== blocks F, G: words at L = 1000
def words_1000():
    W = {}
    rng = random.Random(50641)
    base = rnd_word(rng, 7000)
    W["MED"] = base[:2000] + "A" * 1002 + base[2000:5000] + "A" * 600 + base[5000:]
    rng = random.Random(50651)
    base = rnd_word(rng, 6000)
    W["MED3"] = base[:2000] + periodic("ACG", 0, 1002) + base[2000:4500] + periodic("ACG", 0, 600) + base[4500:]
    rng = random.Random(50643)
    W["DOM"] = "A" * 4990 + "C" + rnd_word(rng, 9)
    rng = random.Random(50652)
    W["DOM2"] = "A" * 4000 + rnd_word(rng, 30) + periodic("CG", 0, 1000) + rnd_word(rng, 30)
    rng = random.Random(50653)
    W["DOM4"] = periodic("ACGT", 0, 4960) + rnd_word(rng, 40)
    rng = random.Random(50654)
    base = rnd_word(rng, 5000)
    W["SHADOW"] = base[:2000] + "A" * 1002 + "C" + "A" * 600 + base[2000:]
    rng = random.Random(50655)
    base = rnd_word(rng, 6000)
    X = rnd_word(rng, 60)
    W["SAMECTX"] = base[:2000] + "A" * 1002 + "C" + X + base[2000:4500] + "A" * 600 + "C" + X + base[4500:]
    rng = random.Random(50656)
    bal = list("A" * 25 + "C" * 25)
    rng.shuffle(bal)
    W["BAL"] = periodic("AC", 0, 4950) + "".join(bal)
    rng = random.Random(50657)
    W["TWO"] = "A" * 4500 + rnd_word(rng, 150) + periodic("CGT", 0, 1200) + rnd_word(rng, 150)
    return W


_W1000 = {}


def w1000():
    if not _W1000:
        _W1000.update(words_1000())
    return _W1000


_A1000 = {}


def a1000(name):
    if name not in _A1000:
        S = w1000()[name]
        _A1000[name] = rm_analysis(S, 1000, p_low(1000), kS(len(S), 1000))
    return _A1000[name]


def dmin_le1(S, L):
    E = cnt(S, L)
    if max(E.values()) >= 2:
        return True
    return max(cnt(S, L - 1).values()) >= 2


def block_F():
    B = "F"
    L = 1000
    rows = {}
    expect = dict(MED=("s", "gap"), MED3=("s", "gap"), DOM=("l", "dom"), DOM2=("l", "dom"), DOM4=("l", "dom"))
    for name, (br, why_out) in expect.items():
        S = w1000()[name]
        info = a1000(name)
        h = len(S)
        inb = info["member_s"] if br == "s" else info["member_l"]
        if MUT and name == "DOM":
            inb = info["member_s"]
        ok(B, inb and info["c506"] is True, "%s: member of the %s-branch class (C_506 by compacted BEST)" % (name, br))
        ok(B, not info["member_rr"] and not info[why_out], "%s: outside H_RR ((%s) fails)" % (name, "GAP" if why_out == "gap" else "R4"))
        ok(B, not info["krmu_all"], "%s: (KRmu) fails (outside H_XR', H_XR, H_LM)" % name)
        ok(B, dmin_le1(S, L) and is_prim(S) and 2 * L <= h and not (len(set(S)) == 2 and min(Counter(S).values()) == 1),
           "%s: dmin <= 1, primitive, 2L <= h, not a^(h-1)c" % name)
        rows[name] = dict(h=h, kS=kS(h, L), J=info["J"], Dp=info["Dp"], Omega=round(float(info["Omega"]), 2),
                          classes={P[:6]: (c["p"], c["T"], c["nmed"], c["G"]) for P, c in info["classes"].items()},
                          absent=info["absent"], maxrun=info["maxrun"], member_s=info["member_s"], member_l=info["member_l"])
    plan = (dict(MED=[("sc", "hi"), ("lm", "lo")], MED3=[("sc", "alt"), ("lm", "hi")], DOM=[("lm", "hi"), ("lm", "alt")],
                 DOM2=[("lm", "lo")], DOM4=[("lm", "hi"), ("lm", "lo")])
            if not QUICK else dict(MED=[("sc", "hi")], DOM=[("lm", "hi")]))
    for name, runs in plan.items():
        S = w1000()[name]
        H = scales(len(S), L)[0]
        for br, mode in runs:
            stt = {}
            out, why = xrep_rm(S, L, H, mode, branch=br, seed=11, tol_mult=3 if MUT else 1, stats=stt)
            ok(B, out == canon_fast(S) and work_ok(stt, L),
               "%s: XREP-RM %s branch (%s, H = %d) returns canon(S) [%s], work within bounds %s"
               % (name, br, mode, H, why, stt.get("work")))
            rows[name].setdefault("runs", []).append((br, mode, why, stt.get("vertices"), stt.get("lm_route"),
                                                       round(float(max(stt.get("werr", [0]))), 4)))
    INFO["F"] = rows


def block_G():
    B = "G"
    L = 1000
    out = {}
    # SHADOW: a medium A-run one letter after a long one; ISO fails, the two-block pattern overcounts
    S = w1000()["SHADOW"]
    info = a1000("SHADOW")
    h = len(S)
    k = min(klog(scales(h, L)[0]), L // 2)
    sh = info["classes"]["A"]["shadow"]
    e, psi, b = sh[0]
    c2 = two_block_count(S, "A", L, k, 0, b)
    cfb = cnt_get(S, "A" * (L - 1) + b, L)
    ok(B, info["c506"] is True and not info["iso"] and (c2 == cfb + 1) != MUT,
       "SHADOW: in C_506, ISO fails, c(B) = %d but c(A^(L-1) %s) = %d" % (c2, b, cfb))
    whys = []
    gw = True
    for mode in ("exact", "hi", "lo", "alt"):
        stt = {}
        o, why = xrep_rm(S, L, scales(h, L)[0], mode, seed=3, stats=stt)
        whys.append((mode, why, o is None))
        gw &= work_ok(stt, L)
    ok(B, all(not (x[1] == "ok") for x in whys) != MUT and gw,
       "SHADOW: XREP-RM returns no word in modes exact, hi, lo, alt (%s); work within bounds" % whys)
    out["SHADOW"] = (h, len(sh), c2, cfb, whys, info["r1"])
    # SAMECTX: long and medium runs with the same end context; (R1) fails
    S = w1000()["SAMECTX"]
    info = a1000("SAMECTX")
    ok(B, info["c506"] is True and info["iso"] and not info["r1"] and (info["r1_viol"] is not None),
       "SAMECTX: in C_506, ISO holds, (R1) fails (first uncertified window at %s)" % info["r1_viol"])
    out["SAMECTX"] = (len(S), info["r1_viol"])
    # BAL: one class AC, balanced binary rest: delta_b = 0 for every letter and (R4) fails
    S = w1000()["BAL"]
    info = a1000("BAL")
    ok(B, info["c506"] is True and info["J"] == 1 and all(r["delta"] == 0 for r in info["lm_rows"].values())
       and not info["dom"] and not info["absent"] and not info["member"],
       "BAL: in C_506, delta_b = 0 for all b, (R4) fails (Omega = %.1f): outside both branches" % float(info["Omega"]))
    H = scales(len(S), L)[0]
    o1, w1 = xrep_rm(S, L, H, "exact", branch="lm", seed=4)
    o2, w2 = xrep_rm(S, L, H, "hi", branch="sc", seed=4)
    ok(B, (o1 is None and o2 != canon_fast(S)) != MUT, "BAL: meter refuses (%s), SC at worst-case estimates misses (%s)" % (w1, w2))
    out["BAL"] = (len(S), float(info["Omega"]), w1, w2)
    # TWO: classes A and CGT, every letter in a period word, (R4) fails
    S = w1000()["TWO"]
    info = a1000("TWO")
    ok(B, info["c506"] is True and info["J"] == 2 and not info["absent"] and not info["dom"] and not info["member"],
       "TWO: in C_506, J = 2, no absent letter, (R4) fails (Omega = %.1f): outside both branches" % float(info["Omega"]))
    H = scales(len(S), L)[0]
    o1, w1 = xrep_rm(S, L, H, "exact", branch="lm", seed=5)
    o2, w2 = xrep_rm(S, L, H, "lo", branch="sc", seed=5)
    ok(B, o1 is None and o2 != canon_fast(S), "TWO: meter refuses (%s), SC at worst-case estimates misses (%s)" % (w1, w2))
    out["TWO"] = (len(S), float(info["Omega"]), w1, w2)
    # MED with XREP-R's (k+1)-mer end pattern: refused at the flow test
    S = w1000()["MED"]
    whys = []
    for mode in ("exact", "hi", "lo", "alt"):
        o, why = xrep_rm(S, L, scales(len(S), L)[0], mode, seed=7, old_break=True)
        whys.append((mode, why))
    ok(B, all(w == "flow" for _, w in whys), "MED with XREP-R's end pattern: refused at the flow test in modes exact, "
                                            "hi, lo, alt (%s)" % whys)
    out["MED_old"] = whys
    # DOM through the SC branch: misread at worst-case estimates (XREP-R's obstruction)
    S = w1000()["DOM"]
    o, why = xrep_rm(S, L, scales(len(S), L)[0], "hi", branch="sc", seed=6)
    ok(B, o != canon_fast(S), "DOM: the SC branch misreads the winding at worst-case estimates (%s)" % why)
    INFO["G"] = out


# =========================================================================== block L: links
def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "medium-and-dominant-runs-506.md")
    root = here
    if not os.path.exists(note):
        ok(B, False, "note present")
        return
    txt = open(note).read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+)\)", txt)))
    if MUT:
        links.append("no-such-note-506.md")
    miss = [l for l in links if not os.path.exists(os.path.join(root, l))]
    ok(B, not miss and len(links) >= 8, "%d relative links resolve in the note's folder (missing %s)" % (len(links), miss))
    ok(B, not any(l.startswith("/") or "://" in l for l in links), "links are relative")
    need_ = ("periodic-run-counts-506.md", "periodic-run-counts-506-review.md", "medium-and-dominant-runs-506-review.md",
             "verify_506_medium_and_dominant_runs_audit.py")
    ok(B, all(x in links for x in need_),
       "the merged periodic-run note, its review, this note's review and audit checker are linked (R-MD-3)")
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
        for b in BAD[:24]:
            print("  ", b[0], b[1][:160])
        sys.exit(1 if caught == len(BLOCKS) else 2)
    if BAD:
        for b in BAD:
            print("FAIL [%s] %s" % b)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (N_OK[0], len(BLOCKS), " ".join(n for n, _ in BLOCKS)))
    for key in sorted(INFO):
        print("  [%s] %s" % (key, str(INFO[key])[:700]))
    sys.exit(0)


if __name__ == "__main__":
    main()
