#!/usr/bin/env python3
"""Verifier for long-exact-repeat-proposer-506.md (#506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_long_exact_repeat_proposer.py
Prints "OK: ..." and exits 0 when every block passes.  With --mutate, one claim in
every block is replaced by a false variant; every block must then fail, the script
prints "MUTATION: n/n blocks caught" and exits 1.

Blocks
  [A] Lemma S for the patterns XREP queries (a k-mer, or a k-mer plus one point):
      E X_P = c(P)/h, E[X_P^2] <= rho^|P|, |X_P| <= R^|P|, by full enumeration.
  [B] Theorem B (BEST criterion for C_506 membership) against brute-force fibres,
      on the full order-(L-1) graph and on the compacted graph.
  [C] Theorem CH (chord criterion when every (L-1)-window occurs at most twice),
      Corollary NR (U != V, single letters and arbitrary middles), the U = V
      counterexample GTGCGTCAGGTGCCTCAG at L = 4 (singleton fibre by Euler-circuit
      enumeration) and random U = V draws, and H_LM subset of H_XR, by brute force.
  [D] Decision margins: exact rounding of counts up to M = 4, the count test,
      7.6252 > 11 ln 2, block failure 2^-9, vote tails.
  [E] Read constant c_XR = 2 x 10^10 (Proposition SC'): exact range, majorant,
      G(k), and the tail k > 400 analytically (every term P(k) theta^k of the
      symbolic majorant decreases from k = 400 on); monotonicity; N_blk L <= W_blk;
      W_blk >= H^3.
  [F] Exact-oracle runs of XREP on random small members (planted repeats, nested,
      triple, near-exact), all perturbation modes, two scales; one fixed estimate
      per (sample, pattern), z** = the relay estimate of v; work counters (vertices,
      relay and reveal estimates, arrows, total multiplicity) against the loop caps,
      on members and on random non-members.
  [G] The L = 1000 members O1, X1..X4: class facts, outside-row facts, oracle runs.
  [H] The R3 member (counter word with a copied run of blocks): arithmetic,
      structural scans of the full 23-million-letter word, the window analysis
      near the two copied runs (exact counts in the full word, one maximal repeat,
      certificates of at most 43 letters), scaled analogs.
  [I] Obstructions: two long exact pieces (Corollary NR witness), interleaved
      repeats, Proposition RUN (brute force and an L = 1000 witness), the mosaic
      O2, a C_506 word without a count-1 window.
  [J] [numerical] XREP on real noisy reads at L = 12 with reduced samples.
  [K] Lemma UNIT (gcd of the L-mer counts of a C_506 member is 1; a gcd g > 1 puts
      the non-primitive g-th power S'^g in the own-length fibre), the Farey margins,
      the count reconstruction, and the constants of Theorem XR' (c_XR' = 4 x 10^10,
      exact range, majorant, analytic tail) and of Corollary XR'-M (every fixed M).
  [M] Exact-oracle runs of XREP' (the unit-free proposer): random small members,
      ACACAGAG, ACACGCGC, AGAGCGCG at L = 3 (rebuilt, while XREP refuses), O1 and X3
      at L = 1000, a five-copy member at M = 5, and non-members within the caps.
  [L] Every relative link of the note resolves in docs/research/.
"""
import itertools
import math
import os
import random
import re
import sys
import zlib
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from math import factorial

MUT = "--mutate" in sys.argv
ALPH = "ACGT"
KEEP = F(19, 20)
SUB = F(1, 60)
RHO = F(3307, 3136)
RR = F(59, 56)
QQ = F(20, 19)
MCAP = 4                      # multiplicity cap M of the class
C_XR = 2 * 10 ** 10           # read constant of Theorem XR
C_XRP = 4 * 10 ** 10          # read constant of Theorem XR' (XREP', no (U))
H1 = 12800                    # start of the majorant region in [E]

FAILS = {}
NCHK = [0]
INFO = {}


def chk(block, cond, msg):
    NCHK[0] += 1
    if not cond:
        FAILS.setdefault(block, []).append(msg)


# ---------------------------------------------------------------- arithmetic helpers
def klog(x):
    """largest k >= 0 with 5^k <= 4^k x."""
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def ceilf(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def bfun(r, e, X):
    """Bernstein sample size: failure <= 2/X per pattern (ln X < 0.6932 bitlen X)."""
    return ceilf((2 * RHO ** r + 2 * (RR ** r + 1) * e / 3) / (e * e) * F(6932, 10000) * X.bit_length())


def epsden(M, unit=True):
    """XREP: eps = 1/((2M + 4)H); XREP' (no unit): eps' = 1/((4M(M - 1) + 2)H)."""
    return 2 * M + 4 if unit else 4 * M * (M - 1) + 2


def params(L, H, M=MCAP, unit=True):
    k = min(klog(H), L // 2)
    Nc = ceilf(F(76252, 10000) * H * QQ ** k)
    eT = F(1, 8 * H)
    eps = F(1, epsden(M, unit) * H)
    mT = bfun(k, eT, 4096 * Nc)
    mR = bfun(k, eps, 4096 * H)
    mE = bfun(k + 1, eps, 16384 * H * L)
    Nblk = Nc + mT + mR + mE
    W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + H + 1) * k * mR
         + (k + L + H * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + H + 1) + 16 * H * L + 2 * H * H)
    if not unit:                 # XREP': Farey rounding of at most 4H arrows, M denominators each
        W += 16 * M * (k + 2) ** 2 * (4 * H + 1)
    return dict(k=k, Nc=Nc, eT=eT, eps=eps, mT=mT, mR=mR, mE=mE, Nblk=Nblk, W=W)


def need(L, j, M=MCAP, unit=True):
    H = 2 ** j * L
    p = params(L, H, M, unit)
    hmin = L + 1 if j == 1 else 2 ** (j - 1) * L + 1
    return F(2, 3) * 52500 * max(p["Nblk"] * L, p["W"]) / hmin ** 4, p


# ---------------------------------------------------------------- word combinatorics
def cyc(S, x, j):
    h = len(S)
    x %= h
    if x + j <= h:
        return S[x:x + j]
    out = S[x:]
    j -= h - x
    while j > h:
        out += S
        j -= h
    return out + S[:j]


def least_rot(S):
    """Booth's algorithm."""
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


def primitive(S):
    return (S + S).find(S, 1) == len(S)


def wins(S, j):
    h = len(S)
    return [cyc(S, i, j) for i in range(h)]


def counts(S, j):
    return Counter(wins(S, j))


def carr(S, j):
    c = counts(S, j)
    return [c[w] for w in wins(S, j)]


def kS(h, L):
    return min(klog(h), L // 2)


def det_int(Mx):
    """Bareiss integer determinant."""
    n = len(Mx)
    if n == 0:
        return 1
    A = [row[:] for row in Mx]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def best_full(S, L, drop_factorial=False):
    """(ec, prod m_e!) on the full order-(L-1) multigraph of S."""
    E = counts(S, L)
    nodes = sorted(set(e[:-1] for e in E) | set(e[1:] for e in E))
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    out = [0] * n
    Lap = [[0] * n for _ in range(n)]
    for e, m in E.items():
        a, b = idx[e[:-1]], idx[e[1:]]
        out[a] += m
        if a != b:
            Lap[a][a] += m
            Lap[a][b] -= m
    ec = det_int([row[1:] for row in Lap[1:]])
    if not drop_factorial:
        for d in out:
            ec *= factorial(d - 1)
    pm = 1
    for m in E.values():
        pm *= factorial(m)
    return ec, pm


def compacted(S, L):
    """branch vertices and unitigs (start, end, multiplicity) of the order-(L-1) graph."""
    E = counts(S, L)
    outs = defaultdict(list)
    ins = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    nodes = set(outs) | set(ins)
    br = sorted(v for v in nodes if len(outs[v]) != 1 or len(ins[v]) != 1)
    brs = set(br)
    U = []
    for v in br:
        for e in outs[v]:
            m = E[e]
            w = e[1:]
            ln = 1
            while w not in brs:
                e2 = outs[w][0]
                if E[e2] != m:
                    raise AssertionError("unitig multiplicity not constant")
                w = e2[1:]
                ln += 1
            U.append((v, w, m, ln))
    return br, U


def best_compact(S, L):
    br, U = compacted(S, L)
    if not br:
        return None
    idx = {v: i for i, v in enumerate(br)}
    n = len(br)
    Lap = [[0] * n for _ in range(n)]
    d = [0] * n
    for (a, b, m, _) in U:
        i, j = idx[a], idx[b]
        d[i] += m
        if i != j:
            Lap[i][i] += m
            Lap[i][j] -= m
    ec = det_int([r[1:] for r in Lap[1:]])
    for x in d:
        ec *= factorial(x - 1)
    pm = 1
    for (_, _, m, _) in U:
        pm *= factorial(m)
    return ec, pm


def in_C506(S, L):
    """Theorem B on the compacted graph (Corollary B1)."""
    if not primitive(S):
        return False
    r = best_compact(S, L)
    if r is None:
        return True
    return r[0] == r[1]


def class_facts(S, L, k):
    """(KRmu) with cap k, max (L-1)-window count, (U), (W1)."""
    h = len(S)
    nc = carr(S, L - 1)
    kc = carr(S, k)
    w = L - k
    ext = kc + kc[:w]
    dq = deque()
    mins = []
    for i in range(h + w - 1):
        while dq and ext[dq[-1]] >= ext[i]:
            dq.pop()
        dq.append(i)
        if dq[0] <= i - w:
            dq.popleft()
        if i >= w - 1:
            mins.append(ext[dq[0]])
    bad = [x for x in range(h) if mins[x] != nc[x]]
    return dict(krmu=not bad, viol=(bad[0] if bad else None), maxc=max(nc),
                U=(min(nc) == 1), w1=(max(nc) == 1))


def member(S, L, k, M=MCAP):
    f = class_facts(S, L, k)
    return f["krmu"] and f["U"] and f["maxc"] <= M and in_C506(S, L)


def reach_KR(S, L, k):
    """LMARK's (KR) with cap k."""
    h = len(S)
    uniq = [False] * h
    cnt = {}
    for j in range(1, k + 1):
        cnt[j] = counts(S, j)
    for x in range(h):
        ok = False
        for y in range(x + 1, x + L):
            for j in range(1, k + 1):
                if y + j - 1 > x + L - 1:
                    break
                if cnt[j][cyc(S, y, j)] == 1:
                    ok = True
                    break
            if ok:
                break
        if not ok:
            return False
    return True


# ---------------------------------------------------------------- the algorithm XREP (one block)
def farey_round(r, M):
    """the member a/b (1 <= a <= b <= M) nearest to r (ties: the smaller), M candidates."""
    best = None
    for b in range(1, M + 1):
        a = math.floor(r * b + F(1, 2))
        a = min(max(a, 1), b)
        c = F(a, b)
        key = (abs(r - c), c)
        if best is None or key < best[0]:
            best = (key, c)
    return best[1]


def reconstruct(xh, M, work=None):
    """XREP' step (e): counts from raw arrow estimates without a unit (Lemma UNIT).
    Ratios to the largest estimate, rounded to Farey fractions with denominators <= M,
    scaled to the primitive integer vector."""
    keys = sorted(xh)
    x0 = max(xh[e] for e in keys)
    rat = {}
    for e in keys:
        rat[e] = farey_round(xh[e] / x0, M)
        if work is not None:
            work["round"] += M
    den = 1
    for c in rat.values():
        den = den * c.denominator // math.gcd(den, c.denominator)
    vec = {e: int(c * den) for e, c in rat.items()}
    g = 0
    for v in vec.values():
        g = math.gcd(g, v)
    return {e: v // g for e, v in vec.items()}


def xrep_block(L, H, zT_list, cands, zR, zE, M=MCAP, cert="argmin", unit=True, work=None):
    """One block of XREP (unit=True) or XREP' (unit=False) given the estimate functions.

    zT_list[i]: count-test mean of candidate i; zR(kmer): relay mean; zE(kmer, o, b):
    reveal mean.  All are exact rationals.  XREP's unit z** is the relay estimate of v,
    the same number the exploration reads.  work (a Counter) records vertices, relay and
    reveal estimates, arrows, total multiplicity and rounding steps.
    Returns (canonical word or None, info)."""
    if work is None:
        work = Counter()
    k = min(klog(H), L // 2)
    eT = F(1, 8 * H)
    ep = F(1, epsden(M, unit) * H)

    def R_(km):
        work["relay"] += 1
        return zR(km)

    def E_(km, o, b):
        work["reveal"] += 1
        return zE(km, o, b)

    A = [i for i in range(len(cands)) if zT_list[i] > 2 * eT]
    if not A:
        return None, "A empty"
    zmin = min(zT_list[i] for i in A)
    istar = min(i for i in A if zT_list[i] <= zmin + 2 * eT)
    v = cands[istar]
    if unit:
        zss = R_(v)
        if zss <= 0:
            return None, "z** <= 0"

        def conv(zz):
            return sum(1 for i in range(1, M + 2) if zz > (i - F(1, 2)) * zss)
    else:
        def conv(zz):
            return zz
    top = L if unit else L - 1                 # XREP' reads columns k..L-2 only
    V = list(v)
    for o in range(k, top):
        ests = {b: E_(v, o, b) for b in ALPH}
        V.append(max(ALPH, key=lambda b: (ests[b], -ALPH.index(b))))
    F0 = "".join(V[:L - 1])
    nodes = {F0: [conv(R_(F0[s:s + k])) for s in range(L - k)]}
    order = [F0]
    edges = {}
    qi = 0
    while qi < len(order):
        Fn = order[qi]
        qi += 1
        work["vert"] += 1
        arr = nodes[Fn]
        if unit:
            m = min(arr)
            if m < 1 or m > M:
                return None, "node count out of range"
            q = arr.index(m) if cert == "argmin" else 0
        else:
            amin = min(arr)
            q = next(s for s in range(len(arr)) if arr[s] <= amin + 2 * ep) if cert == "argmin" else 0
        kap = Fn[q:q + k]
        o = L - 1 - q
        if unit:
            cb = {b: conv(E_(kap, o, b)) for b in ALPH}
            if sum(cb.values()) != m:
                return None, "edge sum"
        else:
            cb = {}
            for b in ALPH:
                z = E_(kap, o, b)
                cb[b] = z if z > 2 * ep else 0
        for b in ALPH:
            if cb[b] != 0:
                edges[(Fn, b)] = cb[b]
                work["arrows"] += 1
                ch = Fn[1:] + b
                if ch not in nodes:
                    nodes[ch] = arr[1:] + [conv(R_(ch[L - 1 - k:]))]
                    order.append(ch)
                    if len(order) > H:
                        return None, "node cap"
    if not unit:
        if not edges:
            return None, "no arrows"
        edges = reconstruct(edges, M, work)
        if max(edges.values()) > M:
            return None, "count above M"
    hh = sum(edges.values())
    work["mult"] = hh
    if hh <= L or hh > H:
        return None, "length"
    indeg = Counter()
    outdeg = Counter()
    for (Fn, b), m in edges.items():
        outdeg[Fn] += m
        indeg[Fn[1:] + b] += m
    if any(indeg[x] != outdeg[x] for x in nodes):
        return None, "unbalanced"
    adj = {x: [] for x in nodes}
    for (Fn, b), m in sorted(edges.items()):
        adj[Fn] += [b] * m
    ptr = {x: 0 for x in nodes}
    stack = [(F0, None)]
    circ = []
    while stack:
        x, e = stack[-1]
        if ptr[x] < len(adj[x]):
            nb = adj[x][ptr[x]]
            ptr[x] += 1
            stack.append((x[1:] + nb, (x, nb)))
        else:
            stack.pop()
            if e is not None:
                circ.append(e)
    circ.reverse()
    if len(circ) != hh:
        return None, "disconnected"
    word = "".join(x[0] for (x, b) in circ)
    return least_rot(word), dict(k=k, nodes=len(nodes), h=hh, v=v)


def caps_ok(work, L, H, k, M=MCAP, unit=True, h=None):
    """the loop caps of the work bound: vertices <= H, relay <= L - k + H + 1,
    reveal <= 4(L - k) + 4H, arrows <= 4H, total multiplicity checked (<= H) before
    Hierholzer, rounding <= 4HM; with h given (a member), the tighter counts with h."""
    T = H if h is None else h
    ok = (work["vert"] <= T and work["relay"] <= L - k + T + 1 and work["reveal"] <= 4 * (L - k) + 4 * T
          and work["arrows"] <= 4 * T and work["round"] <= 4 * T * M)
    return ok


def oracle_run(S, L, H, mode, seed, M=MCAP, cert="argmin", unit=True, work=None):
    """XREP (or XREP') with every estimate equal to the truth moved inside its tolerance.

    One fixed estimate per (sample, pattern), as with a real sample: the count test,
    the relay sample and the reveal sample each memoise their estimates, and XREP's
    z** is the relay estimate of v.  Modes: plus/minus (every error +eps / -eps),
    alt (sign by a hash of the key), rand (uniform inside the tolerance), up (relay
    estimates of the patterns with the anchor's count at -eps, every other estimate at
    +eps: pushes counts up), down (the reverse)."""
    h = len(S)
    k = min(klog(H), L // 2)
    eT = F(1, 8 * H)
    eps = F(1, epsden(M, unit) * H)
    rng = random.Random(seed)
    occ = defaultdict(list)
    for i in range(h):
        occ[cyc(S, i, k)].append(i)
    kc = Counter({km: len(p) for km, p in occ.items()})
    target = 1 if unit else min(kc.values())

    def dev(e, key):
        if mode == "rand":
            return F(rng.randint(-1000, 1000), 1000) * e
        if mode == "plus":
            return e
        if mode == "minus":
            return -e
        if mode == "alt":
            return e if zlib.crc32(repr(key).encode()) & 1 else -e
        low = key[0] == "R" and kc.get(key[1], 0) == target
        if mode == "up":
            return -e if low else e
        if mode == "down":
            return e if low else -e
        raise ValueError(mode)

    def cnt(kmer, o=None, b=None):
        if o is None:
            return len(occ.get(kmer, ()))
        return sum(1 for z in occ.get(kmer, ()) if S[(z + o) % h] == b)

    memo = {}

    def est(key, true, e):
        if key not in memo:
            memo[key] = true + dev(e, key)
        return memo[key]

    pool = [x for x in range(h) if kc[cyc(S, x, k)] == target]
    cands = [cyc(S, rng.randrange(h), k) for _ in range(30)]
    cands += ["".join(rng.choice(ALPH) for _ in range(k)) for _ in range(8)]
    if pool:
        cands.insert(rng.randrange(len(cands) + 1), cyc(S, pool[rng.randrange(len(pool))], k))
    zT = [est(("T", v), F(cnt(v), h), eT) for v in cands]

    def zR(kmer):
        return est(("R", kmer), F(cnt(kmer), h), eps)

    def zE(kmer, o, b):
        return est(("E", kmer, o, b), F(cnt(kmer, o, b), h), eps)

    return xrep_block(L, H, zT, cands, zR, zE, M=M, cert=cert, unit=unit, work=work)


def scale(L, h):
    j = 1
    while (1 << j) * L < h:
        j += 1
    return j, (1 << j) * L


# ---------------------------------------------------------------- random member builders (small L)
def rw(rng, n):
    return [rng.choice(ALPH) for _ in range(n)]


def bump(S, p):
    S[p] = ALPH[(ALPH.index(S[p]) + 1) % 4]


def fix_diff(S, p, q):
    h = len(S)
    if S[p % h] == S[q % h]:
        bump(S, p % h)


def plant(S, src, dst, ln):
    S[dst:dst + ln] = S[src:src + ln]
    fix_diff(S, dst + ln, src + ln)
    fix_diff(S, dst - 1, src - 1)


def small_members(L, rng, want):
    out = []
    tries = 0
    while len(out) < want and tries < 40 * want:
        tries += 1
        typ = tries % 4
        if typ == 0:            # one exact repeat of length r in [L-1, 2L]
            r = rng.randint(L - 1, 2 * L)
            h = 2 * r + rng.randint(2 * L, 4 * L)
            S = rw(rng, h)
            a = rng.randrange(h - 2 * r - 2)
            b = rng.randint(a + r + 1, h - r - 1)
            plant(S, a, b, r)
        elif typ == 1:          # two non-interleaved repeats (nested or disjoint)
            r1, r2 = rng.randint(L - 1, L + 5), rng.randint(L - 1, L + 5)
            h = 2 * (r1 + r2) + rng.randint(4 * L, 6 * L)
            S = rw(rng, h)
            g = (h - 2 * (r1 + r2)) // 5
            p1 = g
            p2 = p1 + r1 + g
            p3 = p2 + r2 + g
            p4 = p3 + r2 + g
            if rng.random() < 0.5:       # nested: r1, r2, r2, r1
                plant(S, p1, p4, r1)
                plant(S, p2, p3, r2)
            else:                        # disjoint: r1, r1, r2, r2
                plant(S, p1, p2, r1)
                plant(S, p3, p4, r2)
        elif typ == 2:          # triple: R X R X R Y
            R = rw(rng, rng.randint(L - 1, L + 4))
            X = rw(rng, rng.randint(L, 2 * L))
            Y = rw(rng, rng.randint(2 * L, 3 * L))
            if Y[0] == X[0]:
                bump(Y, 0)
            if Y[-1] == X[-1]:
                bump(Y, len(Y) - 1)
            S = R + X + R + X + R + Y
        else:                   # near-exact repeat with one long exact piece
            ln = 2 * L + rng.randint(0, L)
            h = 2 * ln + rng.randint(2 * L, 3 * L)
            S = rw(rng, h)
            a = 1
            b = ln + rng.randint(L, 2 * L)
            plant(S, a, b, ln)
            off = L + rng.randint(0, 3)
            while off < ln - 1:
                bump(S, b + off)
                off += rng.randint(2, max(3, (L - 2) // 2))
        S = "".join(S)
        h = len(S)
        if member(S, L, kS(h, L)):
            out.append((typ, S))
    return out


# ---------------------------------------------------------------- L = 1000 builders
def build_O1():                          # LMARK's witness O1 (its Random(5071) construction)
    rng = random.Random(5071)
    S = bytearray(rng.choice(b"ACGT") for _ in range(5000))
    S[2500:3499] = S[0:999]
    for p, q in ((3499, 999), (2499, 4999)):
        if S[p] == S[q]:
            S[p] = b"ACGT"[(b"ACGT".index(S[p]) + 1) % 4]
    return S.decode()


def build_O2():                          # LMARK's mosaic witness O2 (Random(5072))
    rng = random.Random(5072)
    S = bytearray(rng.choice(b"ACGT") for _ in range(7000))
    Z = S[0:1200]
    S[1500:2100] = Z[0:600]
    S[2500:3100] = Z[300:900]
    S[3500:4100] = Z[600:1200]
    S[5800:6700] = S[4500:5400]
    return S.decode()


def build_X1():
    rng = random.Random(50601)
    S = rw(rng, 8000)
    S[4000:7000] = S[0:3000]
    fix_diff(S, 7000, 3000)
    fix_diff(S, 3999, 7999)
    return "".join(S)


def build_X2():
    rng = random.Random(50602)
    S = rw(rng, 12000)
    S[9000:10500] = S[0:1500]
    fix_diff(S, 10500, 1500)
    fix_diff(S, 8999, 11999)
    S[6000:7500] = S[3000:4500]
    fix_diff(S, 7500, 4500)
    fix_diff(S, 5999, 2999)
    return "".join(S)


def build_X3():
    rng = random.Random(50603)
    R = rw(rng, 1200)
    X = rw(rng, 800)
    Y = rw(rng, 2000)
    if Y[0] == X[0]:
        bump(Y, 0)
    if Y[-1] == X[-1]:
        bump(Y, len(Y) - 1)
    return "".join(R + X + R + X + R + Y)


def build_X4():
    rng = random.Random(50604)
    S = rw(rng, 9000)
    S[5000:7500] = S[0:2500]
    fix_diff(S, 7500, 2500)
    fix_diff(S, 4999, 8999)
    for off in (1100, 1400, 1700, 2000, 2300):
        p = 5000 + off
        S[p] = ALPH[(ALPH.index(S[p]) + 1 + (off // 300) % 3) % 4]
    return "".join(S)


def build_N2():                          # two long exact pieces: not in C_506
    rng = random.Random(50605)
    S = rw(rng, 9000)
    S[5000:7500] = S[0:2500]
    fix_diff(S, 7500, 2500)
    fix_diff(S, 4999, 8999)
    bump(S, 6250)                        # one mismatch at copy offset 1250
    return "".join(S)


def build_IL():                          # interleaved repeats: not in C_506
    rng = random.Random(50606)
    S = rw(rng, 12000)
    S[6000:7500] = S[0:1500]
    fix_diff(S, 7500, 1500)
    fix_diff(S, 5999, 11999)
    S[9000:10500] = S[3000:4500]
    fix_diff(S, 10500, 4500)
    fix_diff(S, 8999, 2999)
    return "".join(S)


def build_RUN():                         # a run of L + 2 letters A: in C_506, (KRmu) fails
    rng = random.Random(50607)
    S = rw(rng, 5000)
    S[1000:2002] = ["A"] * 1002
    if S[999] == "A":
        S[999] = "C"
    if S[2002] == "A":
        S[2002] = "G"
    return "".join(S)


def counter_blocks(bits):
    blocks = []
    for i in range(1 << bits):
        code = "".join("C" if (i >> (bits - 1 - t)) & 1 else "A" for t in range(bits))
        blocks.append("GG" + code)
    return blocks


def counter_copy(bits, i, j, r):
    """counter word C_bits with blocks j..j+r-1 replaced by copies of blocks i..i+r-1."""
    B = counter_blocks(bits)
    B2 = B[:j] + B[i:i + r] + B[j + r:]
    return B2


def K_of(L):
    a = L * L * 3307 ** L
    b = 3136 ** L
    k = max(L, math.isqrt(a // b))
    while k * k * b < a:
        k += 1
    while k > L and (k - 1) * (k - 1) * b >= a:
        k -= 1
    return k


def tier(L):
    if L < 1000:
        return F(8 * L, 25) - 1
    if L < 4000:
        return F(29 * L, 100) - 1
    return F(13 * L, 50) - 1


# ================================================================ blocks
def block_A():
    B = "A"
    # channel and inverse channel
    Kc = {(a, y): (KEEP if a == y else SUB) for a in ALPH for y in ALPH}
    Mi = {(w, y): (F(59, 56) if w == y else F(-1, 56)) for w in ALPH for y in ALPH}
    for a in ALPH:
        for w in ALPH:
            s = sum(Kc[(a, y)] * Mi[(w, y)] for y in ALPH)
            chk(B, s == (1 if a == w else 0), "K M = I")
    sq = {a: {w: sum(Kc[(a, y)] * Mi[(w, y)] ** 2 for y in ALPH) for w in ALPH} for a in ALPH}
    chk(B, all(sq[a][a] == RHO for a in ALPH) and all(sq[a][w] == F(59, 3136) for a in ALPH for w in ALPH if a != w),
        "second moments rho and 59/3136")
    rng = random.Random(1)
    nchecked = 0
    for _ in range(12):
        h = rng.randint(5, 8)
        Lr = rng.randint(3, 4)
        S = "".join(rng.choice(ALPH) for _ in range(h))
        k = rng.randint(1, Lr - 1)
        kap = "".join(rng.choice(ALPH) for _ in range(k)) if rng.random() < 0.3 else cyc(S, rng.randrange(h), k)
        o = rng.randint(k, Lr - 1)
        b = rng.choice(ALPH)
        for with_point in (False, True):
            cols = list(range(k)) + ([o] if with_point else [])
            lets = list(kap) + ([b] if with_point else [])
            EX = F(0)
            EX2 = F(0)
            for s in range(h):
                ex = F(1)
                ex2 = F(1)
                for c, wl in zip(cols, lets):
                    a = S[(s + c) % h]
                    ex *= sum(Kc[(a, y)] * Mi[(wl, y)] for y in ALPH)
                    ex2 *= sq[a][wl]
                EX += ex / h
                EX2 += ex2 / h
                chk(B, ex2 <= RHO ** len(cols), "E[X^2|s] <= rho^|P|")
            occ = sum(1 for s in range(h) if all(S[(s + c) % h] == wl for c, wl in zip(cols, lets)))
            target = F(occ, h) + (F(1, h) if MUT else 0)
            chk(B, EX == target, "E X_P = c(P)/h")
            chk(B, EX2 <= RHO ** len(cols), "E X_P^2 <= rho^|P|")
            nchecked += 1
    chk(B, RR < RHO and RR ** 7 == max(abs(F(59, 56) ** (7 - mm) * F(1, 56) ** mm) for mm in range(8)), "|X_P| <= R^|P|")
    INFO["A"] = nchecked


def block_B():
    B = "B"
    tot = 0
    bad = 0
    badc = 0
    for alpha, hmax in (("ab", 12), ("abc", 7), ("abcd", 6)):
        for h in range(2, hmax + 1):
            words = set(least_rot("".join(p)) for p in itertools.product(alpha, repeat=h))
            for L in range(2, h + 1):
                fib = defaultdict(list)
                spec = {}
                for w in words:
                    s = tuple(sorted(wins(w, L)))
                    spec[w] = s
                    fib[s].append(w)
                for w in words:
                    single = primitive(w) and len(fib[spec[w]]) == 1
                    ec, pm = best_full(w, L, drop_factorial=MUT)
                    pred = primitive(w) and ec == pm
                    tot += 1
                    if single != pred:
                        bad += 1
                    if single != in_C506(w, L):
                        badc += 1
                    # the orbit identity ec = prod m! * sum_T 1/p(T)
                    if not MUT and h <= 9:
                        ssum = F(0)
                        for t in fib[spec[w]]:
                            per = min(q for q in range(1, len(t) + 1) if len(t) % q == 0 and t[q:] + t[:q] == t)
                            ssum += F(per, len(t))
                        chk(B, ec == pm * ssum, "BEST orbit identity")
    chk(B, bad == 0, "Theorem B: singleton fibre <=> primitive and ec = prod m!  (%d mismatches)" % bad)
    chk(B, badc == 0, "Corollary B1 (compacted graph) agrees with brute force")
    INFO["B"] = tot


def chord_pred(w, L):
    """None if some (L-1)-window occurs 3+ times; else True iff no two maximal repeats interleave."""
    h = len(w)
    nd = wins(w, L - 1)
    pos = defaultdict(list)
    for i, v in enumerate(nd):
        pos[v].append(i)
    if max(len(p) for p in pos.values()) > 2:
        return None
    pair = {}
    for p in pos.values():
        if len(p) == 2:
            pair[p[0]] = p[1]
            pair[p[1]] = p[0]
    lab = {}
    rid = 0
    for x in sorted(pair):
        if x in lab:
            continue
        # chain through parallel continuations in both directions
        comp = [x]
        lab[x] = rid
        lab[pair[x]] = rid
        dq = deque([x])
        while dq:
            y = dq.popleft()
            for d in (1, -1):
                z = (y + d) % h
                if z in pair and pair[z] == (pair[y] + d) % h and z not in lab:
                    lab[z] = rid
                    lab[pair[z]] = rid
                    dq.append(z)
                    dq.append(pair[z])
        rid += 1
    s = [lab[x] for x in range(h) if x in lab]
    blocks = []
    for c in s:
        if not blocks or blocks[-1] != c:
            blocks.append(c)
    if len(blocks) > 1 and blocks[0] == blocks[-1]:
        blocks.pop()
    occ = defaultdict(list)
    for i, c in enumerate(blocks):
        occ[c].append(i)
    ids = list(occ)
    for a in ids:
        for b in ids:
            if a < b and len(occ[a]) == 2 and len(occ[b]) == 2:
                a1, a2 = occ[a]
                b1, b2 = occ[b]
                if (a1 < b1 < a2 < b2) or (b1 < a1 < b2 < a2):
                    return MUT       # under --mutate interleaving is (falsely) allowed
    return True


def euler_words(S, L):
    """the set of canonical label words of all Euler circuits of G_S (brute force, small graphs)."""
    E = counts(S, L)
    outs = defaultdict(list)
    for e in sorted(E):
        outs[e[:-1]].append(e)
    rem = dict(E)
    h = len(S)
    start = cyc(S, 0, L - 1)
    res = set()
    path = []

    def go(v):
        if len(path) == h:
            if v == start:
                res.add(least_rot("".join(e[0] for e in path)))
            return
        for e in outs[v]:
            if rem[e] > 0:
                rem[e] -= 1
                path.append(e)
                go(e[1:])
                path.pop()
                rem[e] += 1
    go(start)
    return res


def block_C():
    B = "C"
    tot = 0
    bad = 0
    nou = [0]
    for alpha, hmax in (("ab", 13), ("abc", 8)):
        for h in range(2, hmax + 1):
            words = set(least_rot("".join(p)) for p in itertools.product(alpha, repeat=h))
            for L in range(2, h + 1):
                fib = defaultdict(int)
                spec = {}
                for w in words:
                    s = tuple(sorted(wins(w, L)))
                    spec[w] = s
                    fib[s] += 1
                for w in words:
                    if not primitive(w):
                        continue
                    if fib[spec[w]] == 1 and h > L and min(carr(w, L - 1)) >= 2:
                        nou[0] += 1
                    cp = chord_pred(w, L)
                    if cp is None:
                        continue
                    tot += 1
                    if cp != (fib[spec[w]] == 1):
                        bad += 1
    chk(B, bad == 0, "Theorem CH by brute force (%d mismatches of %d)" % (bad, tot))
    chk(B, nou[0] == 417, "C_506 words with h > L and no count-1 (L-1)-window: 417")
    # Corollary NR (U != V): the swapped word has the same L-spectrum; with counts <= 2 it is
    # neither a rotation nor in C_506.  Single letters x != x' and arbitrary middles X != Y.
    rng = random.Random(33)
    nr = ngen = 0
    for trial in range(240):
        L = rng.randint(4, 9)
        P = rw(rng, rng.randint(L - 1, L + 3))
        Qp = rw(rng, rng.randint(L - 1, L + 3))
        if trial % 2 == 0:
            X = [rng.choice(ALPH)]
            Y = [ALPH[(ALPH.index(X[0]) + rng.randint(1, 3)) % 4]]
        else:
            X = rw(rng, rng.randint(1, L))
            Y = rw(rng, rng.randint(1, L))
            if X == Y:
                continue
        U = rw(rng, rng.randint(0, 3 * L))
        V = rw(rng, rng.randint(0, 3 * L))
        if U == V:
            continue
        S = "".join(P + X + Qp + U + P + Y + Qp + V)
        T = "".join(P + Y + Qp + U + P + X + Qp + V)
        chk(B, sorted(wins(S, L)) == sorted(wins(T, L)), "NR: same L-spectrum")
        if max(carr(S, L - 1)) <= 2 and primitive(S):
            chk(B, least_rot(S) != least_rot(T), "NR: swapped word is not a rotation (counts <= 2, U != V)")
            chk(B, not in_C506(S, L), "NR: S not in C_506 (U != V)")
            if trial % 2 == 0:
                nr += 1
            else:
                ngen += 1
    chk(B, nr > 0 and ngen > 0, "NR: both forms drawn")
    # U = V is needed: the near square S = (P x Q U)(P x' Q U); T is a rotation of S and S can be in C_506.
    cexw = "GTGC" + "G" + "TCAG" + "" + "GTGC" + "C" + "TCAG" + ""
    cex_ok = (cexw == "GTGCGTCAGGTGCCTCAG" and primitive(cexw) and max(carr(cexw, 3)) <= 2
              and euler_words(cexw, 4) == {least_rot(cexw)} and in_C506(cexw, 4))
    chk(B, cex_ok, "U = V counterexample GTGCGTCAGGTGCCTCAG in C_506(4) (singleton fibre)")
    nuv = nuvin = 0
    for _ in range(300):
        L = rng.randint(3, 6)
        P = rw(rng, rng.randint(L - 1, L + 1))
        Qp = rw(rng, rng.randint(L - 1, L + 1))
        U = rw(rng, rng.randint(0, 3))
        x = rng.choice(ALPH)
        xp = ALPH[(ALPH.index(x) + rng.randint(1, 3)) % 4]
        S = "".join(P + [x] + Qp + U + P + [xp] + Qp + U)
        T = "".join(P + [xp] + Qp + U + P + [x] + Qp + U)
        chk(B, sorted(wins(S, L)) == sorted(wins(T, L)) and least_rot(S) == least_rot(T), "U = V: T is a rotation of S")
        if primitive(S) and max(carr(S, L - 1)) <= 2:
            nuv += 1
            nuvin += in_C506(S, L)
    chk(B, nuvin > 0, "U = V: some draws with counts <= 2 are in C_506 (%d of %d)" % (nuvin, nuv))
    # H_LM subset of H_XR: (KR) => (KRmu), (U), counts 1, C_506 (all binary words h <= 10)
    nlm = 0
    for h in range(3, 11):
        for p in itertools.product("ab", repeat=h):
            S = "".join(p)
            if S != least_rot(S):
                continue
            for L in range(2, h):
                for k in range(1, L):
                    if reach_KR(S, L, k):
                        f = class_facts(S, L, k)
                        chk(B, f["krmu"] and f["U"] and f["w1"] and in_C506(S, L), "H_LM subset H_XR")
                        nlm += 1
    INFO["C"] = (tot, nr, ngen, nuvin, nuv, nlm, nou[0])


def block_D():
    B = "D"
    M = MCAP
    ok = True
    for H in (40, 400, 800, 1600, 6400):
        eps = F(1, (2 * M + 2) * H) if MUT else F(1, (2 * M + 4) * H)
        for h in range(2, H + 1):
            zs_lo, zs_hi = F(1, h) - eps, F(1, h) + eps
            for c in range(0, M + 4):
                want = min(c, M + 1)
                for zs in (zs_lo, zs_hi):
                    for z in (F(c, h) - eps, F(c, h) + eps):
                        got = sum(1 for i in range(1, M + 2) if z > (i - F(1, 2)) * zs)
                        if got != want:
                            ok = False
    chk(B, ok, "rounding is exact (min(c, M+1)) at every extreme error, h <= H")
    # the count test (eps_T = 1/(8H)) as in the marker-relay note
    okt = True
    for H in (40, 800, 6400):
        eT = F(1, 8 * H)
        for h in range(2, H + 1):
            if not (eT < 2 * eT < F(1, h) - eT):
                okt = False
            if not (F(2, h) - eT > F(1, h) + eT + 2 * eT):
                okt = False
            if not (F(1, h) - eT > 0):
                okt = False
    chk(B, okt, "count-test margins")
    chk(B, 7.6252 > 11 * math.log(2) and math.exp(-7.6252) < 2 ** -11, "7.6252 > 11 ln 2")
    chk(B, 4 * F(1, 2 ** 11) == F(1, 2 ** 9), "block failure 4 * 2^-11 = 2^-9")
    okv = True
    for u in range(3, 61):
        g = (u + 1) // 2
        p = F(1, 2 ** 9)
        tail = sum(math.comb(g, i) * p ** i * (1 - p) ** (g - i) for i in range(g + 1) if 2 * i >= g)
        if not (tail <= F(1, 2 ** u) and 3 * g <= 2 * u and 2 * g >= u):
            okv = False
    chk(B, okv, "vote: tails <= 2^-u, g <= 2u/3")
    # 2M + 4 > 2M + 3 strictness and sigma bound numbers
    chk(B, F(1, (2 * M + 4)) < F(1, 2 * M + 3), "eps < 1/((2M+3)h)")


def log2_up(x):
    """an integer upper bound on log2 x for a rational x >= 1."""
    return ceilf(F(x)).bit_length()


def phi(k, H, D=12, rnd=0):
    """majorant of 560000 W_blk / H^4 for H >= H1 (real-valued form, logs bounded above).
    D: eps = 1/(D H) for the relay and reveal samples (12 for XREP, 50 for XREP');
    rnd: M for XREP' (its rounding term 16 M (k+2)^2 (4H + 1)), 0 for XREP."""
    H = F(H)
    c = F(6932, 10000)
    nc = F(76252, 10000) * QQ ** k * H + 1
    lT = log2_up(4096 * (F(76252, 10000) * QQ ** k + F(1, H1))) + log2_up(H) + 1
    lR = 12 + log2_up(H) + 1
    lE = 13 + 2 * log2_up(H) + 1
    mT = (2 * RHO ** k + 2 * (RR ** k + 1) / (3 * 8 * H)) * 64 * H * H * c * lT + 1
    mR = (2 * RHO ** k + 2 * (RR ** k + 1) / (3 * D * H)) * D * D * H * H * c * lR + 1
    mE = (2 * RHO ** (k + 1) + 2 * (RR ** (k + 1) + 1) / (3 * D * H)) * D * D * H * H * c * lE + 1
    W = (k * nc * (1 + mT) + 2 * (k + 1) ** 2 * nc + (F(3, 2) * H + 1) * k * mR
         + (k + H / 2 + H * (k + 1)) * mE + 8 * (k + 2) ** 2 * (F(3, 2) * H + 1) + 10 * H * H
         + 16 * rnd * (k + 2) ** 2 * (4 * H + 1))
    return 560000 * W / H ** 4


LG54 = F(32193, 100000)     # >= log2(5/4)
LGQ = F(7401, 100000)       # >= log2(20/19)
LT0 = F(159309, 10000)      # >= 12 + log2(7.6252 + 1/H1) + 1


def phi_aff(k, D=12, rnd=0):
    """the majorant at real H = (5/4)^k with every log replaced by an affine upper bound in k."""
    H = F(5, 4) ** k
    c = F(6932, 10000)
    lg = k * LG54                                   # >= log2 H
    nc = F(76252, 10000) * QQ ** k * H + 1
    lT = LT0 + k * LGQ + lg
    lR = 13 + lg
    lE = 14 + 2 * lg
    mT = (2 * RHO ** k + 2 * (RR ** k + 1) / (3 * 8 * H)) * 64 * H * H * c * lT + 1
    mR = (2 * RHO ** k + 2 * (RR ** k + 1) / (3 * D * H)) * D * D * H * H * c * lR + 1
    mE = (2 * RHO ** (k + 1) + 2 * (RR ** (k + 1) + 1) / (3 * D * H)) * D * D * H * H * c * lE + 1
    W = (k * nc * (1 + mT) + 2 * (k + 1) ** 2 * nc + (F(3, 2) * H + 1) * k * mR
         + (k + H / 2 + H * (k + 1)) * mE + 8 * (k + 2) ** 2 * (F(3, 2) * H + 1) + 10 * H * H
         + 16 * rnd * (k + 2) ** 2 * (4 * H + 1))
    return 560000 * W / H ** 4


# symbolic form of phi_aff: a sum of terms P(k) theta^k, theta = q^a rho^b R^c (5/4)^e.
# An expression is a dict (a, b, c, e) -> polynomial in k (list of coefficients, low degree first).
def _padd(p, r):
    n = max(len(p), len(r))
    return [(p[i] if i < len(p) else 0) + (r[i] if i < len(r) else 0) for i in range(n)]


def _pmul(p, r):
    out = [F(0)] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            out[i + j] += x * y
    return out


def xadd(*xs):
    out = {}
    for x in xs:
        for key, p in x.items():
            out[key] = _padd(out.get(key, []), p)
    return out


def xmul(*xs):
    out = {(0, 0, 0, 0): [F(1)]}
    for x in xs:
        new = {}
        for k1, p1 in out.items():
            for k2, p2 in x.items():
                key = tuple(a + b for a, b in zip(k1, k2))
                new[key] = _padd(new.get(key, []), _pmul(p1, p2))
        out = new
    return out


def xc(c, key=(0, 0, 0, 0)):
    return {key: [F(c)]}


def xpoly(*coef):
    return {(0, 0, 0, 0): [F(c) for c in coef]}


def phi_terms(D=12, rnd=0):
    """phi_aff as an explicit sum of terms (same arithmetic, expanded)."""
    Hx = xc(1, (0, 0, 0, 1))
    one = xc(1)
    c = F(6932, 10000)
    nc = xadd(xc(F(76252, 10000), (1, 0, 0, 1)), one)
    lT = xpoly(LT0, LGQ + LG54)
    lR = xpoly(13, LG54)
    lE = xpoly(14, 2 * LG54)

    def msz(Dd, shift, l):
        rho_ = xc(RHO ** shift, (0, 1, 0, 0))
        Rt = xadd(xc(RR ** shift, (0, 0, 1, 0)), one)
        inner = xadd(xmul(xc(2 * Dd * Dd), rho_, Hx, Hx), xmul(xc(F(2, 3) * Dd), Rt, Hx))
        return xadd(xmul(xc(c), l, inner), one)
    mT, mR, mE = msz(8, 0, lT), msz(D, 0, lR), msz(D, 1, lE)
    kx = xpoly(0, 1)
    Hp = xadd(xmul(xc(F(3, 2)), Hx), one)
    W = xadd(xmul(kx, nc, xadd(one, mT)), xmul(xc(2), xpoly(1, 2, 1), nc), xmul(Hp, kx, mR),
             xmul(xadd(kx, xmul(xc(F(1, 2)), Hx), xmul(Hx, xpoly(1, 1))), mE),
             xmul(xc(8), xpoly(4, 4, 1), Hp), xmul(xc(10), Hx, Hx),
             xmul(xc(16 * rnd), xpoly(4, 4, 1), xadd(xmul(xc(4), Hx), one)))
    return {(a, b, cc, e - 4): [560000 * x for x in p] for (a, b, cc, e), p in W.items()}


def terms_eval(T, k):
    tot = F(0)
    for (a, b, c, e), p in T.items():
        tot += sum(x * k ** i for i, x in enumerate(p)) * QQ ** (a * k) * RHO ** (b * k) * RR ** (c * k) * F(5, 4) ** (e * k)
    return tot


def tail_analytic(D=12, rnd=0, k0=400):
    """every term P(k) theta^k has P with nonnegative coefficients and theta (1 + 1/k0)^deg P < 1, so it
    decreases for every k >= k0; the sum equals phi_aff (checked at two points); returns (ok, value at k0, max ratio)."""
    T = phi_terms(D, rnd)
    ok = True
    worst = F(0)
    for (a, b, c, e), p in T.items():
        while p and p[-1] == 0:
            p = p[:-1]
        if not p:
            continue
        theta = QQ ** a * RHO ** b * RR ** c * F(5, 4) ** e
        ok &= all(x >= 0 for x in p) and 0 <= a <= 1 and 0 <= b <= 1 and 0 <= c <= 1 and b + c <= 1
        ratio = theta * F(k0 + 1, k0) ** (len(p) - 1)
        worst = max(worst, ratio)
        ok &= ratio < 1
    for kk in (k0, k0 + 37):
        ok &= terms_eval(T, kk) == phi_aff(kk, D, rnd)
    return ok, phi_aff(k0, D, rnd), worst


def majorant_checks(B, tag, D, rnd, cap, M=MCAP, unit=True):
    """Proposition SC' (or its XREP' form): exact range, monotonicity, the majorant region, the tail."""
    worst = (F(0), None)
    allok = True
    for j in range(1, 6):
        for L in range(400, H1 // 2 ** j + 1):
            H = 2 ** j * L
            if H >= H1:
                break
            v, p = need(L, j, M, unit)
            if not (p["Nblk"] * L <= p["W"] and p["W"] >= H ** 3):
                allok = False
            if v > worst[0]:
                worst = (v, (L, j, p["k"]))
    chk(B, allok, tag + ": N_blk L <= W_blk and W_blk >= H^3 on the exact range")
    chk(B, worst[0] < cap, tag + ": exact range: Need < c")
    mono = True
    for L in (400, 401, 404, 997, 1000, 4000):
        prev = None
        for j in range(1, 9):
            p = params(L, 2 ** j * L, M, unit)
            t = (p["k"], p["Nblk"], p["W"])
            if prev and not all(a <= b for a, b in zip(prev, t)):
                mono = False
            prev = t
    chk(B, mono, tag + ": parameters nondecreasing in the scale")
    k1 = klog(H1)
    G = []
    for k in range(k1, 401):
        Hs = max(H1, ceilf(F(5, 4) ** k))
        G.append(phi(k, Hs, D, rnd))
    chk(B, max(G) < cap, tag + ": G(k) < c for k1 <= k <= 400")
    chk(B, all(G[i] >= G[i + 1] for i in range(len(G) - 1)), tag + ": G decreasing on [k1, 400]")
    dom = True
    for (L, j) in ((6400, 1), (6401, 1), (10000, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 6),
                   (50000, 1), (10 ** 5, 2), (10 ** 6, 1), (777, 7)):
        H = 2 ** j * L
        v, p = need(L, j, M, unit)
        if not (phi(p["k"], H, D, rnd) >= v):
            dom = False
    chk(B, dom, tag + ": majorant >= exact at sample points")
    tok, t400, wr = tail_analytic(D, rnd)
    chk(B, tok and t400 < 1, tag + ": tail k > 400: every term decreases (max ratio %.4f), value %.3g at 400" % (float(wr), float(t400)))
    return worst, max(G), t400, wr


def block_E():
    B = "E"
    worst, gmax, t400, wr = majorant_checks(B, "XR", 12, 0, C_XR)
    INFO["E_exact"] = (float(worst[0]), worst[1])
    k1 = klog(H1)
    chk(B, k1 == 42, "klog(12800) = 42")
    th = [QQ * RHO / F(5, 4), QQ * RR / F(5, 4) ** 2, QQ / F(5, 4) ** 2, RHO / F(5, 4), RHO / F(5, 4) ** 2,
          RR / F(5, 4) ** 2, F(4, 5)]
    chk(B, max(th) < F(8881, 10000) and F(401, 400) ** 2 * F(8881, 10000) < 1, "tail ratio")
    chk(B, math.log2(1.25) < 0.32193 and math.log2(20 / 19) < 0.07401 and
        12 + math.log2(7.6252 + 1 / H1) + 1 < 15.9309, "affine log bounds")
    INFO["E_major"] = (float(gmax), k1, float(t400), float(wr))
    if MUT:
        chk(B, worst[0] < 10 ** 9, "mutant: c_XR = 10^9 suffices")


MEMBER_CACHE = {}


def member_sets():
    """the random small members used by [F] and [M] (Random(506))."""
    if not MEMBER_CACHE:
        rng = random.Random(506)
        for L in (12, 16, 24, 40):
            MEMBER_CACHE[L] = small_members(L, rng, 6 if L < 40 else 4)
    return MEMBER_CACHE


def nonmember_runs(B, unit, seed):
    """random words (mostly outside the class), at the least scale and at a scale below h:
    the loops stay within the caps on every input."""
    rng = random.Random(seed)
    n = 0
    okc = True
    for L in (8, 10, 16):
        for t in range(16):
            h = rng.randint(L + 1, 8 * L)
            alph = ("AC", "ACG", ALPH)[t % 3]
            S = "".join(rng.choice(alph) for _ in range(h))
            if t % 4 == 3:                  # a long run, outside (KRmu)
                p = rng.randrange(h - L)
                S = S[:p] + "A" * (L + 1) + S[p + L + 1:]
            for H in ((scale(L, h)[1], L * 2) if h > 2 * L else (scale(L, h)[1],)):
                k = min(klog(H), L // 2)
                for mode in ("rand", "up"):
                    wk = Counter()
                    w, info = oracle_run(S, L, H, mode, seed=n, unit=unit, work=wk)
                    okc &= caps_ok(wk, L, H, k, unit=unit) and (w is None or len(w) <= H)
                    n += 1
    chk(B, okc and n > 0, "non-members (%d runs, unit=%s): every loop within its cap" % (n, unit))
    return n


def block_F():
    B = "F"
    runs = 0
    types = Counter()
    capok = True
    for L, mem in member_sets().items():
        for typ, S in mem:
            types[typ] += 1
            h = len(S)
            j, H = scale(L, h)
            for (HH, modes) in ((H, ("plus", "minus", "up", "down", "alt", "rand")), (4 * H, ("up", "rand"))):
                for mode in modes:
                    wk = Counter()
                    w, info = oracle_run(S, L, HH, mode, seed=runs, cert=("first" if MUT else "argmin"), work=wk)
                    chk(B, w == least_rot(S), "oracle run L=%d h=%d type=%d mode=%s: %s" % (L, h, typ, mode, info))
                    k = min(klog(HH), L // 2)
                    capok &= caps_ok(wk, L, HH, k, h=h) and wk["mult"] == h
                    runs += 1
    chk(B, all(types[t] > 0 for t in range(4)), "every member type occurs")
    chk(B, capok, "members: vertices <= h, relay <= L - k + h + 1, reveal <= 4(L - k) + 4h, multiplicity h")
    nn = nonmember_runs(B, True, 5061)
    INFO["F"] = (runs, dict(types), nn)


def block_G():
    B = "G"
    L = 1000
    wits = [("O1", build_O1()), ("X1", build_X1()), ("X2", build_X2()), ("X3", build_X3()), ("X4", build_X4())]
    rows = []
    for name, S in wits:
        h = len(S)
        k = kS(h, L)
        f = class_facts(S, L, k)
        c5 = in_C506(S, L)
        br, U = compacted(S, L)
        chk(B, f["krmu"] and f["U"] and f["maxc"] <= MCAP and c5, name + " in H_XR")
        chk(B, (f["w1"] if MUT and name == "X1" else not f["w1"]), name + " fails (W1), so outside H_LM")
        # dmin <= 1: two windows that share an (L-1)-window differ in at most one letter
        nd = wins(S, L - 1)
        first = {}
        d = None
        for x, v in enumerate(nd):
            if v in first:
                y = first[v]
                d = sum(1 for a, b in zip(cyc(S, (x - 1) % h, L), cyc(S, (y - 1) % h, L)) if a != b)
                break
            first[v] = x
        chk(B, d is not None and d <= 1, name + " dmin <= 1")
        chk(B, 2 * L <= h < K_of(L) and L >= 400, name + " in 2L <= h < K")
        cnt = sorted(S.count(a) for a in ALPH)
        chk(B, cnt[-2] > 1, name + " is not a^{h-1}c")
        chk(B, d < tier(L) and d < F(2 * L, 5) - 1, name + " below the H_gamma3 and W_band scales")
        j, H = scale(L, h)
        w, info = oracle_run(S, L, H, "up" if name in ("O1", "X3") else "rand", seed=h)
        chk(B, w == least_rot(S), name + " oracle run: %s" % (info,))
        rows.append((name, h, k, f["maxc"], len(br), sorted(u[2] for u in U), info.get("nodes") if isinstance(info, dict) else None))
    INFO["G"] = rows


def block_H():
    B = "H"
    L = 400
    bits = 20
    i0, j0, r = 1000, 500000, 19
    h = 22 * 2 ** bits
    K = K_of(L)
    chk(B, K == 16356417 and K <= h < 64 * K, "K(400) <= h < 64 K <= K4")
    chk(B, (h ** 4 < L * 4 ** L), "not (D): h^4 < L 4^L")
    chk(B, kS(h, L) == 75, "k_S(h) = 75")
    chk(B, 22 * r >= L - 1 and 21 + 22 <= 75, "copied run 418 >= L - 1; partial block + block <= k_S")
    if MUT:
        chk(B, h < K, "mutant: h < K(400)")
    # full word: structural scans
    blocks = counter_copy(bits, i0, j0, r)
    Sb = "".join(blocks)
    chk(B, len(Sb) == h, "length")
    chk(B, Sb.count("G") == 2 * len(blocks), "G only in separators")
    gpos_ok = all(Sb[22 * t:22 * t + 2] == "GG" for t in range(0, len(blocks), 9973))
    chk(B, gpos_ok, "separators at multiples of 22 (sampled)")
    bc = Counter(blocks)
    chk(B, all(bc[b] == 2 for b in blocks[i0:i0 + r]) and max(bc.values()) == 2
        and sum(1 for v in bc.values() if v == 2) == r, "exactly blocks i..i+18 occur twice")
    # window analysis near the two copied runs (the proof of Proposition R3X): every (L-1)-window
    # that starts within one block of either run; exact cyclic counts in the full word.
    Wl = L - 1
    Sc = Sb + Sb[:Wl]

    def count_full(pat):
        c = 0
        p = Sc.find(pat)
        while p != -1 and p < h:
            c += 1
            p = Sc.find(pat, p + 1)
        return c
    near = []
    for t0 in (i0, j0):
        near += list(range(22 * t0 - 22, 22 * (t0 + r) + 22 - Wl + 1))
    wc = {}
    for x in near:
        wd = Sb[x:x + Wl]
        if wd not in wc:
            wc[wd] = count_full(wd)
    c2 = [x for x in near if wc[Sb[x:x + Wl]] == 2]
    maxc_near = max(wc.values())
    shifts = set()
    for x in c2:
        wd = Sb[x:x + Wl]
        p = Sc.find(wd)
        q = Sc.find(wd, p + 1)
        shifts.add(((q - p) % h, min(p, q)))
    firsts = sorted(p_ for _, p_ in shifts)
    one_rep = (len({d for d, _ in shifts}) == 1 and len(c2) % 2 == 0 and len(c2) > 0 and len(firsts) == len(c2) // 2
               and firsts == list(range(firsts[0], firsts[0] + len(firsts))))
    chk(B, maxc_near == 2 and one_rep, "near the runs: counts <= 2; count-2 windows form one maximal repeat (%d windows)" % len(c2))
    certok = True
    ncert = 0
    for x in near:
        wd = Sb[x:x + Wl]
        fb0 = -(-x // 22)
        fb1 = (x + Wl) // 22 - 1
        certok &= fb1 - fb0 + 1 >= 17
        cF = wc[wd]
        if cF == 2:          # any full block certifies: it occurs exactly twice
            certok &= count_full(Sb[22 * fb0:22 * fb0 + 22]) == 2
            continue
        if any(bc[blocks[t]] == 1 for t in range(fb0, fb1 + 1)):
            continue
        lam = Sb[x:22 * fb0 + 22]
        pi = Sb[22 * fb1:x + Wl]
        if len(lam) <= 43 and count_full(lam) == 1:
            ncert += 1
        elif len(pi) <= 43 and count_full(pi) == 1:
            ncert += 1
        else:
            certok = False
    chk(B, certok and ncert > 0, "near the runs: >= 17 full blocks; (KRmu) with <= 43 letters (%d count-1 windows need a flank)" % ncert)
    # scaled analogs, brute force membership and oracle
    res = []
    for (bb, ii, jj, rr) in ((8, 20, 150, 40), (10, 100, 700, 40)):
        S = "".join(counter_copy(bb, ii, jj, rr))
        hh = len(S)
        k = kS(hh, L)
        f = class_facts(S, L, k)
        chk(B, f["krmu"] and f["U"] and f["maxc"] == 2 and in_C506(S, L) and not f["w1"],
            "scaled analog C_%d member, outside H_LM" % bb)
        jx, H = scale(L, hh)
        w, info = oracle_run(S, L, H, "up", seed=bb)
        chk(B, w == least_rot(S), "scaled analog oracle C_%d" % bb)
        res.append((bb, hh, k, info.get("nodes") if isinstance(info, dict) else info))
    INFO["H"] = (h, K, len(c2), ncert, res)


def block_I():
    B = "I"
    L = 1000
    # (a) two long exact pieces: the swap has the same spectrum, is not a rotation; not C_506
    S = build_N2()
    T = list(S)
    T[1250], T[6250] = T[6250], T[1250]
    T = "".join(T)
    chk(B, sorted(wins(S, L)) == sorted(wins(T, L)), "N2: swapped word has the same L-spectrum")
    chk(B, (least_rot(S) == least_rot(T)) if MUT else (least_rot(S) != least_rot(T)), "N2: not a rotation")
    chk(B, max(carr(S, L - 1)) <= 2 and not in_C506(S, L), "N2 not in C_506 (counts <= 2)")
    # (b) interleaved repeats
    S2 = build_IL()
    chk(B, max(carr(S2, L - 1)) <= 2 and not in_C506(S2, L), "IL not in C_506")
    # (c) Proposition RUN, brute force on small words
    nrun = 0
    okr = True
    for h in range(6, 13):
        for p in itertools.product("ab", repeat=h):
            Sw = "".join(p)
            if Sw != least_rot(Sw) or not primitive(Sw):
                continue
            for L2 in range(3, h):
                for k in range(1, L2):
                    for per in (1, 2):
                        if 2 * per + k > L2 - 1:
                            continue
                        # a maximal per-periodic stretch of length >= L2 - 1
                        found = False
                        for a in range(h):
                            if Sw[(a - 1) % h] == Sw[(a - 1 + per) % h]:
                                continue
                            ln = per
                            while ln < h and Sw[(a + ln) % h] == Sw[(a + ln - per) % h]:
                                ln += 1
                            if L2 - 1 <= ln < h:
                                found = True
                                break
                        if found:
                            nrun += 1
                            if class_facts(Sw, L2, k)["krmu"]:
                                okr = False
    chk(B, okr and nrun > 0, "Proposition RUN by brute force (%d cases)" % nrun)
    S3 = build_RUN()
    f3 = class_facts(S3, L, kS(len(S3), L))
    chk(B, in_C506(S3, L) and not f3["krmu"], "RUN witness: in C_506, (KRmu) fails")
    # (d) the mosaic O2: (W1) holds, so C_506, and (KRmu) fails
    S4 = build_O2()
    f4 = class_facts(S4, L, kS(len(S4), L))
    chk(B, f4["w1"] and not f4["krmu"], "O2: (W1), (KRmu) fails")
    # (e) a C_506 word whose (L-1)-windows all occur at least twice
    w = "ababbabb"
    chk(B, primitive(w) and in_C506(w, 3) and min(carr(w, 2)) >= 2, "(U) is not implied by C_506")
    INFO["I"] = nrun


def real_reads_run(S, L, H, mR, mE, mT, Nc, seed):
    """one XREP block on real noisy reads (reduced samples), exact integer arithmetic."""
    h = len(S)
    k = min(klog(H), L // 2)
    rng = random.Random(seed)
    others = {a: [b for b in ALPH if b != a] for a in ALPH}

    def read():
        s = rng.randrange(h)
        out = []
        for c in range(L):
            a = S[(s + c) % h]
            if rng.random() < 0.05:
                a = rng.choice(others[a])
            out.append(a)
        return "".join(out)

    cand_reads = [read() for _ in range(Nc)]
    cands = [y[:k] for y in cand_reads]
    pre_T = Counter(read()[:k] for _ in range(mT))
    pre_R = Counter(read()[:k] for _ in range(mR))
    tabE = defaultdict(Counter)      # o -> Counter((prefix, letter))
    for _ in range(mE):
        y = read()
        pk = y[:k]
        for o in range(k, L):
            tabE[o][(pk, y[o])] += 1
    D = 56 ** k

    def X(kap, pk):
        mm = sum(1 for a, b in zip(kap, pk) if a != b)
        return (-1) ** mm * 59 ** (k - mm)

    def mean_pref(table, m, kap):
        return F(sum(c * X(kap, pk) for pk, c in table.items()), m * D)

    zT = [mean_pref(pre_T, mT, v) for v in cands]
    cacheR = {}

    def zR(kap):
        if kap not in cacheR:
            cacheR[kap] = mean_pref(pre_R, mR, kap)
        return cacheR[kap]

    def zE(kap, o, b):
        tot = 0
        for (pk, y), c in tabE[o].items():
            tot += c * X(kap, pk) * (59 if y == b else -1)
        return F(tot, mE * D * 56)

    return xrep_block(L, H, zT, cands, zR, zE)


def block_J():
    B = "J"
    L = 12
    rng = random.Random(9)
    S = None
    while S is None:
        Sl = rw(rng, 40)
        plant(Sl, 2, 20, 12)
        Sc = "".join(Sl)
        if member(Sc, L, kS(len(Sc), L)) and not class_facts(Sc, L, kS(len(Sc), L))["w1"]:
            S = Sc
    j, H = scale(L, len(S))
    w, info = real_reads_run(S, L, H, mR=150000, mE=150000, mT=60000, Nc=600, seed=11)
    ok = (w == least_rot(S))
    chk(B, (not ok) if MUT else ok, "real-noise run returns canon(S): %s" % (info,))
    INFO["J"] = (len(S), H, info if isinstance(info, str) else info.get("nodes"))


def euler_from_mult(mult):
    """one Euler circuit (as a list of L-mers) of the multigraph with arrow multiplicities mult, or None."""
    adj = defaultdict(list)
    for e in sorted(mult):
        adj[e[:-1]] += [e] * mult[e]
    tot = sum(mult.values())
    start = min(adj)
    ptr = defaultdict(int)
    stack = [(start, None)]
    out = []
    while stack:
        x, e = stack[-1]
        if ptr[x] < len(adj[x]):
            e2 = adj[x][ptr[x]]
            ptr[x] += 1
            stack.append((e2[1:], e2))
        else:
            stack.pop()
            if e is not None:
                out.append(e)
    out.reverse()
    return out if len(out) == tot else None


def block_K():
    """Lemma UNIT, the Farey reconstruction, the constants of Theorem XR' and Corollary XR'-M."""
    B = "K"
    M = MCAP
    nmem = nbad = ngcd = npow = nproof = nsmall = 0
    recon = reconbad = 0
    for alpha, hmax in (("ab", 12), ("abc", 8), ("abcd", 6)):
        for h in range(2, hmax + 1):
            words = set(least_rot("".join(p)) for p in itertools.product(alpha, repeat=h))
            for L in range(2, h + 1):
                fib = defaultdict(list)
                spec = {}
                for w in words:
                    s = tuple(sorted(wins(w, L)))
                    spec[w] = s
                    fib[s].append(w)
                for w in words:
                    if not primitive(w):
                        continue
                    E = counts(w, L)
                    g = 0
                    for m in E.values():
                        g = math.gcd(g, m)
                    if len(fib[spec[w]]) == 1:
                        nmem += 1
                        nbad += (g != 1)
                        if max(E.values()) <= M:
                            keys = sorted(E)
                            ep = F(1, epsden(M, False) * h)          # H = h: the largest relative error
                            for pat in range(4):
                                xh = {e: F(E[e], h) + (ep if ((i >> (pat & 1)) + pat) % 2 else -ep)
                                      for i, e in enumerate(keys)}
                                recon += 1
                                reconbad += reconstruct(xh, M) != dict(E)
                    elif g > 1:
                        ngcd += 1
                        nsmall += (h // g < L)
                        # the repaired proof: divide the multiplicities by g, take an Euler circuit S' of
                        # length h/g; S'^g has length h, the L-spectrum of w, and is not primitive
                        circ = euler_from_mult({e: m // g for e, m in E.items()})
                        if circ is not None:
                            Sp = "".join(e[0] for e in circ)
                            Spg = Sp * g
                            if len(Spg) == h and counts(Spg, L) == E and not primitive(Spg):
                                nproof += 1
                        if any(not primitive(t) for t in fib[spec[w]]):
                            npow += 1
    if MUT:
        nbad += ngcd            # mutant: "every primitive word has gcd 1"
    chk(B, nbad == 0 and nmem > 10000, "Lemma UNIT: every C_506 member has gcd 1 (%d members)" % nmem)
    chk(B, ngcd > 0 and nproof == ngcd and npow == ngcd, "gcd g > 1: S'^g built by the proof lies in the own-length fibre (%d)" % ngcd)
    chk(B, nsmall == 0, "h/g < L never occurs for a primitive word")
    chk(B, recon > 10000 and reconbad == 0, "count reconstruction exact at relative error 1/50 (%d runs)" % recon)
    w = "aaaabaab"
    E = counts(w, 3)
    chk(B, primitive(w) and set(E.values()) == {2} and counts("aaab" * 2, 3) == E, "aaaabaab: every 3-mer twice, S' = aaab")
    # Farey margins: consecutive members of F_M differ by >= 1/(M(M-1)); delta = 1/(4M(M-1)+2) rounds exactly
    fm = True
    for Mm in range(2, 13):
        fs = sorted(set(F(a, b) for b in range(1, Mm + 1) for a in range(1, b + 1)))
        gap = min(y - x for x, y in zip(fs, fs[1:]))
        d = F(1, epsden(Mm, False))
        fm &= gap == F(1, Mm * (Mm - 1)) and 2 * d / (1 - d) < gap / 2
        fm &= 4 * F(1, epsden(Mm, False)) < 1           # 1/h > 4 eps': minimiser window and arrow threshold
    chk(B, fm and epsden(4, False) == 50 and epsden(4) == 12, "Farey margins 2 <= M <= 12; eps' = 1/(50H) at M = 4")
    # decision margins of XREP' (eps' = 1/(50H), eps_T = 1/(8H)) for every h <= H
    okn = True
    for H in (40, 800, 6400):
        e = F(1, 50 * H)
        eT = F(1, 8 * H)
        for h in range(2, H + 1):
            t = F(1, h)
            for c in range(1, M + 1):
                okn &= (c + 1) * t - eT > c * t + 3 * eT     # count test picks a least-count k-mer
                okn &= (c + 1) * t - e > c * t + 3 * e       # minimiser window 2 eps'
                okn &= c * t - e > (c - 1) * t + e           # argmax arrow has the largest count
            okn &= t - e > 2 * e > e                         # arrow present iff estimate > 2 eps'; first reveal
            okn &= e * h <= F(1, 50)
    chk(B, okn, "XREP' decision margins for h <= H")
    # constants of Theorem XR' (Proposition SC' with eps' and the rounding term)
    worst, gmax, t400, wr = majorant_checks(B, "XR'", epsden(M, False), M, C_XRP, unit=False)
    w12, _ = need(*worst[1][:2])
    INFO["K_exact"] = (float(worst[0]), worst[1], float(worst[0] / w12))
    INFO["K_major"] = (float(gmax), float(t400), float(wr))
    INFO["K_unit"] = (nmem, ngcd, recon)
    # Corollary XR'-M: c(M) = 4e10 ((4M(M-1)+2)/50)^2 for every fixed M >= 4
    cm = True
    for Mm in range(4, 2001):
        D = epsden(Mm, False)
        cm &= D >= 50 and 2 * D >= 25 * Mm and F(D * D, 2500) >= F(Mm, 4)
    mmin = None
    for j in range(1, 4):
        for L in (400, 401, 404, 1000):
            p = params(L, 2 ** j * L, M, False)
            mmin = min(mmin or p["mR"], p["mR"], p["mE"])
    cm &= mmin >= 10 ** 9
    ratio_ok = True
    worstM = {}
    for Mm in (5, 6, 8):
        D = epsden(Mm, False)
        fac = F(D * D, 2500) * (1 + F(1, 10 ** 9))
        best = F(0)
        for j in range(1, 6):
            for L in range(400, H1 // 2 ** j + 1, 7):
                if 2 ** j * L >= H1:
                    break
                vM, pM = need(L, j, Mm, False)
                v4, p4 = need(L, j, M, False)
                ratio_ok &= vM <= fac * v4 and pM["W"] <= fac * p4["W"] and pM["Nblk"] <= fac * p4["Nblk"]
                best = max(best, vM)
        for (L, j) in ((6400, 1), (10 ** 5, 2), (777, 7)):
            vM, _ = need(L, j, Mm, False)
            v4, _ = need(L, j, M, False)
            ratio_ok &= vM <= fac * v4
        worstM[Mm] = float(best)
        ratio_ok &= best < 4 * 10 ** 10 * F(D * D, 2500)
    chk(B, cm and ratio_ok, "Corollary XR'-M: Need_M <= ((4M(M-1)+2)/50)^2 (1 + 1e-9) Need_4 < c(M)")
    INFO["K_M"] = worstM


def member_p(S, L, k, M=MCAP):
    """H_XR'(L) with cap k: C_506, (KRmu), every (L-1)-window at most M times (no (U))."""
    f = class_facts(S, L, k)
    return f["krmu"] and f["maxc"] <= M and in_C506(S, L)


def block_M():
    """XREP' (unit-free) oracle runs."""
    B = "M"
    cert = "first" if MUT else "argmin"
    runs = 0
    capok = True
    for L, mem in member_sets().items():
        for typ, S in mem:
            h = len(S)
            j, H = scale(L, h)
            for (HH, modes) in ((H, ("plus", "minus", "up", "down", "alt", "rand")), (4 * H, ("up", "rand"))):
                for mode in modes:
                    wk = Counter()
                    w, info = oracle_run(S, L, HH, mode, seed=7000 + runs, unit=False, cert=cert, work=wk)
                    chk(B, w == least_rot(S), "XREP' oracle L=%d h=%d mode=%s: %s" % (L, h, mode, info))
                    capok &= caps_ok(wk, L, HH, min(klog(HH), L // 2), unit=False, h=h) and wk["mult"] == h
                    runs += 1
    # truths without a once-occurring window: XREP' rebuilds them, XREP refuses them
    nofree = refused = xtruth = 0
    for w0 in ("ACACAGAG", "ACACGCGC", "AGAGCGCG"):
        L = 3
        f = class_facts(w0, L, 1)
        chk(B, in_C506(w0, L) and not f["U"] and f["krmu"] and f["maxc"] <= MCAP, w0 + ": C_506, (KRmu), no count-1 window")
        j, H = scale(L, len(w0))
        for HH in (H, 4 * H):
            for mode in ("plus", "minus", "up", "down", "rand"):
                w, info = oracle_run(w0, L, HH, mode, seed=8000 + nofree, unit=False, cert=cert)
                nofree += (w == least_rot(w0))
                w2, info2 = oracle_run(w0, L, HH, mode, seed=8000 + nofree, unit=True)
                refused += (w2 is None)
                xtruth += (w2 == least_rot(w0))
    chk(B, nofree == 30 and xtruth == 0, "U-free words: XREP' rebuilds %d/30; XREP never returns the truth "
        "(refuses %d/30, a wrong word otherwise)" % (nofree, refused))
    # L = 1000: O1 and the three-copy member X3
    big = []
    for name, S, mode in (("O1", build_O1(), "up"), ("X3", build_X3(), "down")):
        L = 1000
        j, H = scale(L, len(S))
        wk = Counter()
        w, info = oracle_run(S, L, H, mode, seed=len(S), unit=False, cert=cert, work=wk)
        chk(B, w == least_rot(S), name + " XREP' oracle at L = 1000: %s" % (info,))
        capok &= caps_ok(wk, L, H, min(klog(H), L // 2), unit=False, h=len(S))
        big.append((name, info.get("nodes") if isinstance(info, dict) else info))
    # a five-copy repeat (R X)^4 R Y: in H_XR'(L) at M = 5 (Corollary XR'-M), refused at M = 4
    rng = random.Random(5065)
    L = 12
    S5 = None
    while S5 is None:
        R = rw(rng, L + 1)
        X = rw(rng, L + 2)
        Y = rw(rng, 2 * L)
        if Y[0] == X[0]:
            bump(Y, 0)
        if Y[-1] == X[-1]:
            bump(Y, len(Y) - 1)
        S = "".join((R + X) * 4 + R + Y)
        if member_p(S, L, kS(len(S), L), M=5) and class_facts(S, L, kS(len(S), L))["maxc"] == 5:
            S5 = S
    j, H = scale(L, len(S5))
    ok5 = True
    for mode in ("plus", "minus", "up", "down", "rand"):
        w, info = oracle_run(S5, L, H, mode, seed=9000 + runs, M=5, unit=False, cert=cert)
        ok5 &= w == least_rot(S5)
        w4, info4 = oracle_run(S5, L, H, mode, seed=9100 + runs, M=4, unit=False)
        ok5 &= w4 != least_rot(S5)
    chk(B, ok5, "five-copy member: XREP' at M = 5 rebuilds it in 5 modes; at M = 4 (outside its class) it never returns it")
    chk(B, capok, "XREP' work counters within the member caps")
    nn = nonmember_runs(B, False, 5062)
    INFO["M"] = (runs, nofree, refused, big, len(S5), nn)


def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "long-exact-repeat-proposer-506.md")
    docs = os.path.join(here, "repo", "docs", "research")
    if not os.path.isdir(docs):
        docs = here
    if not os.path.exists(note):
        chk(B, False, "note present")
        return
    txt = open(note, encoding="utf-8").read()
    links = re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", txt)
    rel = [x for x in links if not x.startswith("http")]
    missing = [x for x in rel if not os.path.exists(os.path.join(docs, x)) and
               not os.path.exists(os.path.join(here, x))]
    if MUT:
        missing.append("nonexistent-506.md")
    chk(B, not missing, "links resolve: missing %s" % missing)
    INFO["L"] = len(rel)


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E), ("F", block_F),
          ("G", block_G), ("H", block_H), ("I", block_I), ("J", block_J), ("K", block_K), ("M", block_M),
          ("L", block_L)]


def main():
    for name, fn in BLOCKS:
        try:
            fn()
        except Exception as ex:          # a crash is a failure of that block
            FAILS.setdefault(name, []).append("exception: %r" % (ex,))
    if MUT:
        caught = sum(1 for name, _ in BLOCKS if name in FAILS)
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        if caught != len(BLOCKS):
            print("  not caught:", [n for n, _ in BLOCKS if n not in FAILS])
        sys.exit(1)
    if FAILS:
        for b, msgs in FAILS.items():
            for m in msgs[:5]:
                print("FAIL [%s] %s" % (b, m))
        sys.exit(1)
    print("OK: %d checks passed (%d blocks); %s" % (NCHK[0], len(BLOCKS), INFO))
    sys.exit(0)


if __name__ == "__main__":
    main()
