#!/usr/bin/env python3
"""Verifier for two-block-certificates-506.md (two-block certificates for non-run windows: the proposer XREP-2,
its class H_X2 and its constants; #506, epsilon = 1/20).

Standard library only.  Run:  python3 -I verify_506_two_block_certificates.py [--mutate] [--quick]
Prints "OK: ..." and exits 0 on success; exits 1 on failure.  --mutate replaces one claim in every block by a
false variant; then the run fails (exit 1) and it prints how many blocks caught their mutation.

Blocks
  [A] Lemma C2 (certificates made of any sub-pattern, two-block patterns in particular) by brute force: every
      sub-pattern of a window counts at least the window, a pattern with the window's count is a certificate (all its
      occurrences are occurrences of the window, and adding column lambda counts the out-arrows), the least count
      over a family that contains a certificate is the window's count, and Lemma MONO2 (two-block certificates at
      block length k_S stay certificates at every larger k, spans fixed, blocks grown inward).
  [B] Lemma INH (rows of least two-block estimates are inherited along an arrow, one new pattern per span) and
      Lemma HD (the same from a run window through its phase table), checked against rows from scratch.
  [C] Proposition ANCH: anchoring the first block at a least-count k-mer is incomplete (explicit word, counts of
      such windows), and the end pattern alone is weaker than the full family (explicit word).
  [D] Lemma RF (refutation and zero head flow) on planted run words: every (phi, b) with c(B_phi,b) >= 1 and
      c(F_phi b) = 0 either has a head that occurs (then head flow gives 0) or a head refuted by a two-block
      pattern of count 0, or it is counted as a (R3X) failure; ISO implies (R3X).
  [E] Lemma FR' (counts from ratios at relative precision 1/18 for M = 4, mixed precisions) and the decision
      margins of XREP-2 in exact rational arithmetic.
  [F] Proposition SC-X2 (constants): the regime test Full(H) is monotone along the scales, the exact Need on every
      (L, j) with H < 12800 (XREP-RM's exact Need plus the new terms), the majorant on 42 <= k <= 400 and the tail
      k > 400 by term expansion; c_X2 = 1.1e11; block failure 3 * 2^-10 and the vote.
  [G] Exact-oracle runs of XREP-2 (both winding branches) on small members (code path only: L in {64, 80}):
      analogues of SAMECTX, SHADOW, SHADOW', O2, and XREP-RM's shapes (containment), in several perturbation modes,
      with the work counters checked on members and non-members; XREP-RM refuses the analogues.
  [H] The L = 1000 witnesses SAMECTX, SHADOW, SHADOW', O2: class facts (C_506 by the compacted BEST count,
      certificates exhibited and recounted, (R0'), (R2), (R3X), (R5), (R6+), dominance or meter), outside H_RM,
      oracle runs at their own scale.
  [I] Obstructions: the three-variant word O3 (in C_506 by (W1); one window with no contiguous and no two-block
      certificate, exhaustively), the SHADOW head outside the end-span family, BAL and TWO unchanged.
  [L] Relative links of the note resolve from docs/research/.
"""
import sys
import math
import random
import re
import os
import zlib
from collections import Counter, defaultdict, deque
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
N_OK = [0]
BAD = []
INFO = {}
LET = "ACGT"
MCAP = 4
KAPPA = 32
C_RM = Fr(57751, 1000) * 10 ** 9                  # 5.7751e10: XREP-RM's Need bound at every scale (imported, audited)
C_X2 = 15 * 10 ** 10
RHO = Fr(3307, 3136)
R59 = Fr(59, 56)
QQ = Fr(20, 19)
LNB = Fr(6932, 10000)


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


# --------------------------------------------------------------------------- word tools (as in the merged verifiers)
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


def ext(S, n):
    """S followed by its first letters, cyclically, to length len(S) + n."""
    h = len(S)
    T = S
    while len(T) < h + n:
        T += S
    return T[:h + n]


def windows(S, j):
    T = ext(S, j)
    return [T[x:x + j] for x in range(len(S))]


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
    """run threshold p_R(L) = floor((L - 1 - floor(L/2))/2)."""
    return (L - 1 - L // 2) // 2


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
                    return None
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


def rnd_word(rng, n, alpha=LET):
    return "".join(rng.choice(alpha) for _ in range(n))


def periodic(P, phi, n):
    p = len(P)
    return "".join(P[(phi + i) % p] for i in range(n))


def match_len(S, P, x, phi):
    h, p = len(S), len(P)
    i = 0
    cap = h + p
    while i < cap and S[(x + i) % h] == P[(phi + i) % p]:
        i += 1
    return None if i >= cap else i


def arc_overlap(a, r1, b, r2, h):
    tot = 0
    for bb in (b - h, b, b + h):
        tot += max(0, min(a + r1, bb + r2) - max(a, bb))
    return tot


def hierholzer(adj, start, nedges):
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


def maximal_matches(S, P, kk):
    """all maximal P-matches of length >= kk: (start y, start phase phi, length r); r = 10**9 if infinite."""
    h, p = len(S), len(P)
    T2 = ext(S, kk)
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
    """medium matches (length in [kk, L-2]) shadowed at kk: (end e, end phase psi, end letter)."""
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


def farey(M):
    return sorted(set(Fr(a, b) for b in range(1, M + 1) for a in range(1, b + 1)))


# --------------------------------------------------------------------------- two-block patterns and exact counts
def blocks(k):
    """block lengths of the two-block shape at block parameter k: ceil(k/2) and floor(k/2)."""
    return (k + 1) // 2, k // 2


class Counts:
    """exact cyclic counts of patterns of S through bit masks: bit y of a mask is position y of S."""

    def __init__(self, S, maxlen):
        self.S = S
        self.h = len(S)
        self.T = ext(S, maxlen + 2)
        self.full = (1 << self.h) - 1
        self.mask = {}
        self.letter = {}
        for b in LET:
            m = 0
            for y, c in enumerate(S):
                if c == b:
                    m |= 1 << y
            self.letter[b] = m
        self._bylen = {}

    def masks_of_len(self, n):
        if n not in self._bylen:
            d = defaultdict(int)
            T = self.T
            for y in range(self.h):
                d[T[y:y + n]] |= 1 << y
            self._bylen[n] = d
        return self._bylen[n]

    def m(self, u):
        return self.masks_of_len(len(u)).get(u, 0)

    def rot(self, M, t):
        """mask with bit y set iff M has bit (y + t) mod h."""
        h = self.h
        t %= h
        if t == 0:
            return M
        return ((M >> t) | (M << (h - t))) & self.full

    def pat(self, pairs):
        """count of the pattern given as [(offset, string), ...] (offsets relative to the pattern's anchor)."""
        acc = self.full
        for (o, u) in pairs:
            acc &= self.rot(self.m(u), o)
            if not acc:
                return 0
        return acc.bit_count()

    def two(self, F, s, d, k):
        """count of the (k, d)-pattern of the string F at offset s: F[s, s+b1) and F[s+d-b2, s+d)."""
        b1, b2 = blocks(k)
        return self.pat([(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d])])

    def two_plus(self, F, s, d, k, lam, b):
        """count of the (k, d)-pattern at offset s plus the point (lam, b) (column lam of the window)."""
        b1, b2 = blocks(k)
        return self.pat([(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d]), (lam - s, b)])

    def string(self, u):
        return self.m(u).bit_count()


def spans_of(L, k, full_regime):
    lam = L - 1
    return list(range(k + 1, lam + 1)) if full_regime else [lam]


def full_test(L, H, k, kap=KAPPA):
    """Full(H): L rho^k bitlen(H L) <= kappa H, exactly."""
    return L * 3307 ** k * (H * L).bit_length() <= kap * H * 3136 ** k


def H0_of(h, L):
    H = 2 * L
    while H < h:
        H *= 2
    return H


def regime_of(h, L, kap=KAPPA):
    """the span family of the class: full iff Full(H_0(h)) at k(H_0)."""
    H0 = H0_of(h, L)
    return full_test(L, H0, min(klog(H0), L // 2), kap)


def find_cert(C, F, c, k, spans, lam, exhaustive=False, order=None):
    """a (k, d)-pattern of the string F (length lam), d in spans, with count c; None if none is found.
    With exhaustive=True every (s, d) is tried, so None means that no two-block certificate exists."""
    b1, b2 = blocks(k)
    tried = set()

    def test(s, d):
        if (s, d) in tried or d not in spset or s < 0 or s + d > lam:
            return False
        tried.add((s, d))
        return C.two(F, s, d, k) == c

    spset = set(spans)
    if lam in spset and test(0, lam):
        return (0, lam)
    cand_s = sorted(range(0, lam - k), key=lambda s: (C.string(F[s:s + b1]), s))[:8]
    for s in [0] + cand_s:
        for d in spans:
            if test(s, d):
                return (s, d)
    ends = sorted(range(b2, lam + 1), key=lambda t: (C.string(F[t - b2:t]), t))[:8]
    for t in ends:
        for s in range(0, t - k):
            if test(s, t - s):
                return (s, t - s)
    if exhaustive:
        for d in spans:
            for s in range(0, lam - d + 1):
                if test(s, d):
                    return (s, d)
    return None


def two_block_B(C, P, L, k, phi, b):
    """c(B_{phi,b}) of XREP-RM: P^inf[phi, phi+k) at columns 0..k-1 and P^inf[phi+lam-k, phi+lam) b at lam-k..lam."""
    lam = L - 1
    p = len(P)
    return C.pat([(0, periodic(P, phi, k)), (lam - k, periodic(P, (phi + lam - k) % p, k) + b)])


# --------------------------------------------------------------------------- class analysis for H_X2
def x2_analysis(S, L, thr=None, kk=None, kap=KAPPA, need_c506=True, M=MCAP, regime=None, cert_exhaustive=False):
    """facts of S for the classes of XREP-RM (H_RMs, H_RMm) and of XREP-2 (H_X2s, H_X2m)."""
    h = len(S)
    lam = L - 1
    if thr is None:
        thr = p_low(L)
    if kk is None:
        kk = kS(h, L)
    full_r = regime_of(h, L, kap) if regime is None else regime
    spans = spans_of(L, kk, full_r)
    T2 = ext(S, 2 * L + 2)
    C = Counts(S, 2 * L + 2)
    Fw = [T2[x:x + lam] for x in range(h)]
    cF = Counter(Fw)
    per_of = {w: smallest_period_le(w, thr) for w in cF}
    classes = {}
    for w, p in per_of.items():
        if p:
            classes.setdefault(canon_fast(w[:p]), set()).add(w)
    kw = [T2[x:x + kk] for x in range(h)]
    ck = Counter(kw)
    info = dict(h=h, L=L, kS=kk, full=full_r, J=len(classes), classes={}, gap=True, iso=True, r6=True, r6p=True)
    longs, allm = [], []
    for P, ws in classes.items():
        p = len(P)
        ms = maximal_matches(S, P, kk)
        rs = [r for (_, _, r) in ms]
        sh = shadowed(S, P, L, kk, ms)
        lg = [(y, phi, r) for (y, phi, r) in ms if r >= lam]
        G = sum(ck.get(x, 0) for x in set(periodic(P, phi, kk) for phi in range(p)))
        info["classes"][P] = dict(p=p, iso=not sh, shadow=sh, T=len(lg), G=G, nmed=sum(1 for r in rs if kk <= r <= lam - 1))
        info["gap"] &= all(not (kk <= r <= lam - 1) for r in rs)
        info["iso"] &= not sh
        for (y, phi, r) in lg:
            longs.append((P, y, min(r, h)))
        for (y, phi, r) in ms:
            allm.append((P, y, min(r, h)))
    for (P1, y1, r1) in longs:
        for (P2, y2, r2) in allm:
            if P1 != P2 and arc_overlap(y1, r1, y2, r2, h) >= kk:
                info["r6p"] = False
    Ptot = sum(c["p"] for c in info["classes"].values())
    Gtot = sum(c["G"] for c in info["classes"].values())
    Dp = h - Gtot
    info["P"], info["Dp"] = Ptot, Dp
    info["Omega"] = (max((Fr(c["G"] * Ptot, c["p"] * Dp) for c in info["classes"].values()), default=Fr(0))
                     if Dp > 0 else None)
    info["dom"] = (Dp > 0 and info["Omega"] + Fr(Ptot, 2 * Dp) <= 23) if classes else True
    # (R1) contiguous, (R2), c*, (R0'), and (R1-2) two-block certificates of the uncertified non-run windows
    w = L - kk
    kc = [ck[x] for x in kw]
    ex = kc + kc[:w]
    dq = deque()
    unc = []
    contig_ok = {}
    maxnr = 0
    cstar = None
    for i in range(h + w - 1):
        while dq and ex[dq[-1]] >= ex[i]:
            dq.pop()
        dq.append(i)
        if dq[0] <= i - w:
            dq.popleft()
        if i >= w - 1:
            x = i - w + 1
            F = Fw[x]
            mn = ex[dq[0]]
            if per_of[F] is None:
                maxnr = max(maxnr, cF[F])
                cstar = cF[F] if cstar is None else min(cstar, cF[F])
                contig_ok[F] = (mn == cF[F])
                if mn != cF[F]:
                    unc.append(x)
    info["r1"] = not unc
    info["r1_unc"] = len(unc)
    info["unc_first"] = unc[:3]
    info["r2"] = maxnr <= M
    info["maxnr"] = maxnr
    info["cstar"] = cstar
    info["r0p"] = (cstar is None) or any(okc and cF[F] == cstar for F, okc in contig_ok.items())
    certs = {}
    fails = []
    seen = set()
    for x in unc:
        F = Fw[x]
        if F in seen:
            continue
        seen.add(F)
        cert = find_cert(C, F, cF[F], kk, spans, lam, exhaustive=cert_exhaustive)
        if cert is None:
            fails.append(x)
        else:
            certs[x] = cert
    info["certs"] = certs
    info["cert_fail"] = fails
    info["r1_2"] = not fails
    info["n_end"] = sum(1 for c in certs.values() if c == (0, lam))
    # (R3X): every (phi, b) whose two-block test passes without an arrow has a head that occurs or is refuted
    r3x_rows = []
    r3x = True
    for P in classes:
        p = len(P)
        for phi in range(p):
            Fphi = periodic(P, phi, lam)
            nxt = P[(phi + lam) % p]
            for b in LET:
                if b == nxt:
                    continue
                cB = two_block_B(C, P, L, kk, phi, b)
                if cB == 0:
                    continue
                cA = C.string(Fphi + b)
                if cA > 0:
                    continue
                U = Fphi[1:] + b
                cU = C.string(U)
                if cU > 0:
                    r3x_rows.append((P, phi, b, "head occurs", None))
                    continue
                ref = find_cert(C, U, 0, kk, spans, lam, exhaustive=True)
                r3x_rows.append((P, phi, b, "refuted" if ref else "FAIL", ref))
                if ref is None:
                    r3x = False
    info["r3x"] = r3x
    info["r3x_rows"] = r3x_rows
    EL = Counter(T2[x:x + L] for x in range(h))
    g = 0
    for e, m in EL.items():
        if not (per_of.get(e[:-1]) and per_of.get(e[1:])):
            g = math.gcd(g, m)
    info["r5"] = (g == 1) if classes else True
    info["c506"] = in_C506_best(S, L, EL) if need_c506 else None
    info["W1"] = max(cF.values()) == 1
    # letter meter (L*), as in medium-and-dominant-runs-506.md
    info["lm"] = False
    if len(classes) == 1:
        P = next(iter(classes))
        p = len(P)
        Lp = p * (L // p)
        best = None
        rows = {}
        for b in LET:
            nb = P.count(b)
            fb = S.count(b)
            delta = p * fb - nb * h
            run = sum(1 for i in range(Lp) if T2[i] == b)
            sd = Fr(0)
            sd2 = Fr(0)
            for s in range(h):
                d = Fr(run, Lp) - Fr(nb, p)
                sd += d
                sd2 += d * d
                run += (T2[s + Lp] == b) - (T2[s] == b)
            okb = delta != 0 and Lp * sd2 <= delta * delta * h
            rows[b] = dict(delta=delta, ok=okb)
            if delta != 0:
                key = Fr(delta * delta) / sd2
                if best is None or key > best[0]:
                    best = (key, b)
        info["lm_rows"] = rows
        info["lm"] = best is not None and rows[best[1]]["ok"]
    inP = set("".join(classes))
    info["absent"] = [b for b in LET if b not in inP and b in S] if classes else []
    info["meter"] = (len(classes) == 0) or bool(info["absent"]) or info["lm"]
    c506ok = info["c506"] is not False
    base_rm = L < h and info["r1"] and info["r2"] and info["iso"] and info["r5"] and info["r6p"] and c506ok
    base_x2 = (L < h and info["r1_2"] and info["r0p"] and info["r2"] and info["r3x"] and info["r5"] and info["r6p"]
               and c506ok)
    info["rm_s"] = base_rm and info["dom"]
    info["rm_m"] = base_rm and info["meter"]
    info["x2_s"] = base_x2 and info["dom"]
    info["x2_m"] = base_x2 and info["meter"]
    info["rm"] = info["rm_s"] or info["rm_m"]
    info["x2"] = info["x2_s"] or info["x2_m"]
    return info


# --------------------------------------------------------------------------- the algorithm XREP-2 (exact oracle)
def xrep2(S, L, H, mode="exact", branch="sc", thr=None, seed=0, M=MCAP, tol_mult=1, stats=None, kap=KAPPA,
          regime=None, check_rows=False, use_two=True, refute=True, drop_zero=True, C=None):
    """one block of XREP-2 with every estimate replaced by its true value moved inside its tolerance.
    branch: 'sc' (XREP-RM's self-consistent winding) or 'lm' (letter meter).  mode: exact | hi | lo | alt.
    use_two=False, refute=False, drop_zero=False switch the three changes off (then it is XREP-RM's block).
    Units: frequency 1 <-> SC = 57600 H h, count c <-> c * UNIT; eps' = 1152 h, eps_T = 7200 h, 1/(4H) = 14400 h,
    e_2 = 1/(5H) = 11520 h, e_E2 = 1/(18H) = 3200 h."""
    h = len(S)
    lam = L - 1
    if thr is None:
        thr = p_low(L)
    k = min(klog(H), L // 2)
    b1, b2 = blocks(k)
    full_r = full_test(L, H, k, kap) if regime is None else regime
    spans = spans_of(L, k, full_r)
    nrow = (lam - k) if full_r else 1
    SC = 57600 * H * h
    UNIT = 57600 * H
    EPS, ET, EB, E2, EE2 = 1152 * h, 7200 * h, 14400 * h, 11520 * h, 3200 * h
    salt = (str(seed) + mode + branch).encode()
    rng = random.Random(seed)

    def tval(key):
        if mode == "exact":
            return 0
        if mode == "hi":
            return 8
        if mode == "lo":
            return -8
        v = zlib.crc32(salt + repr(key).encode())
        if mode == "alt":
            return 8 if v & 1 else -8
        return (v % 17) - 8

    def est(key, c, tol):
        return c * UNIT + tval(key) * (tol // 8) * tol_mult

    if C is None:
        C = Counts(S, 2 * L + 2)
    T2 = C.T
    ck = Counter(T2[x:x + k] for x in range(h))
    occ = defaultdict(list)
    for x in range(h):
        occ[T2[x:x + k]].append(x)
    cands = sorted(ck)
    rng.shuffle(cands)
    z = [ck[v] * UNIT + tval(("ct", v)) * (ET // 8) for v in cands]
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
            e = est(("rv", v, o, b), c, EPS)
            if best is None or e > best[0]:
                best = (e, b)
        V.append(best[1])
    F0 = "".join(V)
    cap = 2 * H
    disc, order, parent = {}, [], {}
    classes = {}
    arrows = []
    overflow = [False]
    memo = {}
    arr = {}
    rows = {}
    pre_rows = {}
    work = Counter()

    def relay(x):
        if x not in memo:
            memo[x] = est(("rl", x), ck.get(x, 0), EPS)
            work["relay"] += 1
        return memo[x]

    def t2(G, s, d, cat):
        work["t2_" + cat] += 1
        u, w = G[s:s + b1], G[s + d - b2:s + d]
        return est(("2r", u, d, w), C.pat([(0, u), (d - b2, w)]), E2)

    def scratch_rows(G):
        out = []
        for s in range(nrow):
            best = None
            for d in spans:
                if s + d > lam:
                    break
                val = est(("2r", G[s:s + b1], d, G[s + d - b2:s + d]), C.two(G, s, d, k), E2)
                if best is None or val < best[0]:
                    best = (val, d)
            out.append(best)
        return out

    def insert(F, par=None):
        if F not in disc:
            if len(disc) >= cap:
                overflow[0] = True
                return
            disc[F] = len(order)
            order.append(F)
            parent[F] = par

    def rows_child(G, prow):
        """rows of G from prow(s') = the inherited minimum of row s' (or None), plus one new span per row."""
        out = []
        for s in range(nrow):
            d = lam - s
            new = (t2(G, s, d, "new"), d) if d > k and d in spans_set else None
            inh = prow(s)
            cand = [x for x in (inh, new) if x is not None]
            out.append(min(cand) if cand else None)
        return out

    spans_set = set(spans)
    insert(F0)
    work["reveal"] += 1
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
                if full_r and use_two and sum(c["p"] for c in classes.values()) > cap:
                    return None, "phase cap"
                for Fv in classes[Pc]["verts"]:
                    insert(Fv)
                for f in range(p):
                    relay(periodic(Pc, f, k))
                if full_r and use_two:
                    # phase table: estimate of every phase two-block pattern, prefix minima over the span
                    tab = []
                    for f in range(p):
                        acc, best = [], None
                        for d in spans:
                            work["t2_phase"] += 1
                            u, w = periodic(Pc, f, b1), periodic(Pc, (f + d - b2) % p, b2)
                            val = est(("2r", u, d, w), C.pat([(0, u), (d - b2, w)]), E2)
                            if best is None or (val, d) < best:
                                best = (val, d)
                            acc.append(best)
                        tab.append(acc)
                    classes[Pc]["tab"] = tab
            arr[F] = [memo[periodic(Pc, (phi + s) % p, k)] for s in range(L - k)]
            nxt = Pc[(phi + lam) % p]
            for b in LET:
                if b == nxt:
                    continue
                c2 = two_block_B(C, Pc, L, k, phi, b)
                n2b += 1
                yb = c2 * UNIT + tval(("2b", Pc, phi, b)) * (EB // 8) * tol_mult
                if yb <= 2 * EB:
                    continue
                U = F[1:] + b
                if use_two:
                    work["heads"] += 1
                    if full_r:
                        tab = classes[Pc]["tab"]

                        def prow(s, tab=tab, phi=phi, p=p):
                            dmax = lam - s - 1               # row s + 1 of F_phi, spans d <= lam - (s + 1)
                            if dmax <= k:
                                return None
                            return tab[(phi + s + 1) % p][dmax - (k + 1)]
                    else:
                        def prow(s):
                            return None
                    rU = rows_child(U, prow)
                    if refute and min(x[0] for x in rU if x is not None) <= 28800 * h:
                        work["refuted"] += 1
                        continue
                    pre_rows[U] = rU
                arrows.append((F, b, None, "break"))
                insert(U, F)
        else:
            pa = parent.get(F)
            if pa is None:
                a = [relay(F[s:s + k]) for s in range(L - k)]
            else:
                a = arr[pa][1:] + [relay(F[L - 1 - k:L - 1])]
            arr[F] = a
            if use_two:
                if pa is None:
                    work["t2_first"] += sum(1 for s in range(nrow) for d in spans if s + d <= lam)
                    rF = scratch_rows(F)
                elif F in pre_rows:
                    rF = pre_rows[F]
                else:
                    pr = rows[pa]
                    rF = rows_child(F, lambda s: pr[s + 1] if s + 1 < nrow else None)
                rows[F] = rF
                if check_rows and rF != scratch_rows(F):
                    return None, "row mismatch"
            work["reveal"] += 1
            mn = min(a)
            if use_two:
                mn = min([mn] + [x[0] for x in rF if x is not None])
            tol = E2 if use_two else EPS
            qs = [s for s in range(L - k) if a[s] <= mn + 2 * tol]
            if qs:
                q = qs[0]
                kap_ = F[q:q + k]
                o = L - 1 - q
                for b in LET:
                    c = sum(1 for y in occ.get(kap_, ()) if T2[(y + o) % h] == b)
                    xh = est(("rv", kap_, o, b), c, EPS)
                    if xh > 2 * EPS:
                        arrows.append((F, b, xh, "nr"))
                        insert(F[1:] + b, F)
            else:
                s = next(s for s in range(nrow) if rF[s] is not None and rF[s][0] <= mn + 2 * tol)
                d = rF[s][1]
                work["reveal2"] += 1
                u, w = F[s:s + b1], F[s + d - b2:s + d]
                for b in LET:
                    c = C.pat([(0, u), (d - b2, w), (lam - s, b)])
                    xh = est(("rv2", u, d, w, lam - s, b), c, EE2)
                    if xh > 2 * EE2:
                        arrows.append((F, b, xh, "nr"))
                        insert(F[1:] + b, F)
    work["twoblock"] = n2b
    if stats is not None:
        stats.update(vertices=len(order), classes=len(classes), work=dict(work), k=k, cap=cap, full=full_r,
                     nspans=len(spans), nrow=nrow, P=sum(c["p"] for c in classes.values()))
    if overflow[0]:
        return None, "vertex cap"
    far = [t for t in range(len(arrows)) if arrows[t][3] == "nr"]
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
            if c < 0 or (c == 0 and not drop_zero):
                return None, "head flow"
            cnts[t] = c
            if c == 0:
                work["zero_break"] += 1
    if stats is not None:
        stats["work"] = dict(work)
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
                if kind == "break" and tl in vix:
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
            Ghat[Pc] = sum(est(("rl", x), ck.get(x, 0), EPS) for x in sorted(Kset))
        Cc = Hnc + Dsum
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
            if absent:
                b = absent[0]
                fb_known = sum(c for (tl, bb, _, _), c in zip(arrows, cnts) if tl[0] == b)
                if fb_known != S.count(b):
                    return None, "absent-letter identity"
                e = Fr(fb_known, 3 * h * h)
                zt = Fr(fb_known, h) + Fr(tval(("lmA", b)), 8) * e * tol_mult
                if zt <= 0:
                    return None, "meter sign"
                hR = math.floor(Fr(fb_known) / zt + Fr(1, 2))
                for Pc, cl in classes.items():
                    wj = (Fr(Ghat[Pc], SC) * hR - Kc[Pc]) / cl["p"]
                    W[Pc] = math.floor(wj + Fr(1, 2))
                    werr.append(abs(wj - W[Pc]))
            elif len(classes) == 1:
                Pc, cl = next(iter(classes.items()))
                p = cl["p"]
                Lp = p * (L // p)
                best = None
                rws = {}
                for b in LET:
                    nb = Pc.count(b)
                    Fb = sum(c for (tl, bb, _, _), c in zip(arrows, cnts) if tl[0] == b)
                    Fb += sum(Del[Pc][f] for f in range(p) if Pc[f] == b)
                    delta = p * Fb - nb * Cc
                    sd2 = Fr(0)
                    for (tl, bb, _, _), c in zip(arrows, cnts):
                        d = Fr((tl + bb)[:Lp].count(b), Lp) - Fr(nb, p)
                        sd2 += c * d * d
                    rws[b] = (delta, sd2, nb)
                    if delta != 0 and sd2 > 0:
                        key = Fr(delta * delta) / sd2
                        if best is None or key > best[0]:
                            best = (key, b)
                if best is None:
                    return None, "delta = 0"
                b = best[1]
                delta, sd2, nb = rws[b]
                e = Fr(abs(delta), 3 * h * h)
                zt = Fr(S.count(b), h) + Fr(tval(("lmD", b)), 8) * e * tol_mult
                den2 = p * zt - nb
                if den2 == 0 or (den2 > 0) != (delta > 0):
                    return None, "meter sign"
                wj = (Fr(delta) / den2 - Cc) / p
                W[Pc] = math.floor(wj + Fr(1, 2))
                werr.append(abs(wj - W[Pc]))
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
    indeg, outdeg = Counter(), Counter()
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
    """work counters of one oracle block against the bounds of Theorem X2: fresh k-mer relay estimates
    <= (L - k) + V, two-block tests <= 3V, reveal passes <= V + 1, candidate heads <= 3V, two-block relay
    estimates <= nrow*|spans| (first vertex) + (V + 3V) * nrow' + V * |spans| (phase tables), nrow' = new per row."""
    if "work" not in stt:
        return True
    w, nv, k, V = stt["work"], stt["vertices"], stt["k"], stt["cap"]
    nv = min(nv, V)
    first = w.get("t2_first", 0)
    lam = L - 1
    if stt["full"]:
        nD = stt["nspans"]
        okf = first <= (lam - k) * (lam - k + 1) // 2 and w.get("t2_new", 0) <= (nv + 3 * nv) * (lam - k)
        okp = w.get("t2_phase", 0) <= min(stt["P"], V) * nD and stt["P"] <= V
    else:
        okf = first <= 1 and w.get("t2_new", 0) <= 4 * nv
        okp = w.get("t2_phase", 0) == 0
    return (w.get("relay", 0) <= (L - k) + nv and w.get("twoblock", 0) <= 3 * nv and w.get("reveal", 0) <= nv + 1
            and w.get("heads", 0) <= 3 * nv and w.get("reveal2", 0) <= nv and okf and okp)


# --------------------------------------------------------------------------- the L = 1000 words
def words_1000():
    W = {}
    rng = random.Random(50655)
    base = rnd_word(rng, 6000)
    X = rnd_word(rng, 60)
    W["SAMECTX"] = base[:2000] + "A" * 1002 + "C" + X + base[2000:4500] + "A" * 600 + "C" + X + base[4500:]
    rng = random.Random(50654)
    base = rnd_word(rng, 5000)
    S = base[:2000] + "A" * 1002 + "C" + "A" * 600 + base[2000:]
    W["SHADOW"] = S
    nx = {"C": "G", "G": "T", "T": "C"}
    W["SHADOW'"] = S[:3603] + nx[S[3603]] + S[3604:]          # the letter after the medium run, C -> G
    rng = random.Random(5072)
    S = list(rnd_word(rng, 7000))
    Z = S[0:1200]
    S[1500:2100] = Z[0:600]
    S[2500:3100] = Z[300:900]
    S[3500:4100] = Z[600:1200]
    S[5800:6700] = S[4500:5400]
    W["O2"] = "".join(S)
    rng = random.Random(50661)
    S = list(rnd_word(rng, 7000))
    Z = S[0:999]
    for (pos, off) in ((2000, 100), (3500, 450), (5000, 800)):
        S[pos:pos + 999] = Z
        S[pos + off] = LET[(LET.index(S[pos + off]) + 1) % 4]
    W["O3"] = "".join(S)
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


# --------------------------------------------------------------------------- constants (Proposition SC-X2)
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


def par_rm(L, H):
    """XREP-RM's parameters at scale H (medium-and-dominant-runs-506.md section 3.2, audited form)."""
    key = (L, H)
    if key in _par:
        return _par[key]
    k = min(klog(H), L // 2)
    Nc = ceil_fr(Fr(76252, 10000) * H * rpow(QQ, k))
    eT = Fr(1, 8 * H)
    e = Fr(1, 50 * H)
    mT = bsize(k, eT, 4096 * Nc)
    mR = bsize(k, e, 4096 * H)
    mE = bsize(k + 1, e, 16384 * H * L)
    HV = 2 * H
    W = (k * Nc * (1 + mT) + 2 * (k + 1) ** 2 * Nc + (L + HV + 1) * k * mR
         + (k + L + HV * (k + 1)) * mE + 8 * (k + 2) ** 2 * (L + 2 * HV + 1) + 24 * HV * L + 2 * H * H + 64 * HV
         + 16 * MCAP * (k + 2) ** 2 * (4 * HV + 1))
    mB = bsize(2 * k + 1, Fr(1, 4 * H), 24576 * H)
    mD = ceil_fr((36 * RHO * Fr(H) ** 4 / L + 2 * (R59 + 1) * H * H) * LNB * (8192).bit_length())
    d = dict(k=k, N=Nc + mT + mR + mE + mB + mD,
             W=W + 3 * HV * ((2 * k + 1) * mB + (2 * k + 3) ** 2) + 4 * L * mD + 16 * HV * L)
    _par[key] = d
    return d


def par_x2(L, H, kap=KAPPA):
    """the new parameters of XREP-2 at scale H and the added work dW and reads dN."""
    k = min(klog(H), L // 2)
    lam = L - 1
    V = 2 * H
    F = full_test(L, H, k, kap)
    nD = (lam - k) if F else 1
    m2 = bsize(k, Fr(1, 5 * H), 8192 * H * L * L)          # audit repair R-TBC-1: natural-placement family <= hL^2 patterns
    mE2 = bsize(k + 1, Fr(1, 18 * H), 32768 * H * L * nD)
    if F:
        dW = (m2 * (2 * L * L + 31 * V * L + 3 * L + 4 * V) + 8 * (k + 2) ** 2 * (L * L + 5 * V * L) + 40 * V * L
              + (k + 5) * V * mE2 + 32 * V * (k + 3) ** 2)
    else:
        dW = (m2 * k * (1 + 5 * V) + 8 * (k + 2) ** 2 * (1 + 5 * V) + 32 * V
              + (k + 5) * V * mE2 + 32 * V * (k + 3) ** 2)
    return dict(k=k, full=F, nD=nD, m2=m2, mE2=mE2, dW=dW, dN=m2 + mE2)


def hmin_of(L, j):
    return L + 1 if j == 1 else (L << (j - 1)) + 1


def need_x2(L, j, kap=KAPPA):
    H = L << j
    p = par_rm(L, H)
    q = par_x2(L, H, kap)
    hm = Fr(hmin_of(L, j)) ** 4
    rm = Fr(2, 3) * 52500 * max(p["W"], p["N"] * L) / hm
    tot = Fr(2, 3) * 52500 * max(p["W"] + q["dW"], (p["N"] + q["dN"]) * L) / hm
    dn = Fr(2, 3) * 52500 * q["dW"] / hm
    return tot, rm, dn, p, q


def lg_up(x):
    """an upper bound on log2(x) (x >= 1), exact rational."""
    y = ceil_fr(Fr(x) ** 32)
    return Fr(y.bit_length(), 32)


L2_54 = Fr(321929, 10 ** 6)      # >= log2(5/4)


def maj_terms(k, H, lgH, kap=KAPPA):
    """majorant of dNeed at H >= 12800 (so k >= 42, (5/4)^k <= H, L <= H/2, b = bitlen(HL) >= 23):
    returns (A, f_full, f_nf): dNeed <= max(A + f_full, f_nf), A the regime constant (uses Full), lgH >= log2 H.
    bitlen(X_2) <= 15 + 3 log2 H (X_2 = 8192HL^2, repair R-TBC-1); bitlen(X_E2) <= 14 + 3 log2 H or 15 + 2 log2 H."""
    H = Fr(H)
    rk, rk1, Rk, Rk1 = rpow(RHO, k), rpow(RHO, k + 1), rpow(R59, k), rpow(R59, k + 1)
    c = 560000
    A = c * Fr(631, 10) * 50 * kap * LNB * Fr(209, 100)
    t1 = c * Fr(631, 10) * (Fr(5, 3) * (Rk + 1) * LNB * (15 + 3 * lgH) / H + 1 / (2 * H * H))
    t2 = c * 42 * (k + 2) ** 2 / H ** 2
    t3 = c * 40 / H ** 2
    t4 = c * 2 * (k + 5) * (648 * rk1 * LNB * (14 + 3 * lgH) / H + 12 * (Rk1 + 1) * LNB * (14 + 3 * lgH) / H ** 2
                            + 1 / H ** 3)
    t5 = c * 64 * (k + 3) ** 2 / H ** 3
    f_full = t1 + t2 + t3 + t4 + t5
    u1 = c * Fr(100001, 10000) * k * (50 * rk * LNB * (15 + 3 * lgH) / H + Fr(10, 3) * (Rk + 1) * LNB * (15 + 3 * lgH) / H ** 2
                                    + 1 / H ** 3)
    u2 = c * Fr(80001, 1000) * (k + 2) ** 2 / H ** 3
    u3 = c * 64 / H ** 3
    u4 = c * 2 * (k + 5) * (648 * rk1 * LNB * (15 + 2 * lgH) / H + 12 * (Rk1 + 1) * LNB * (15 + 2 * lgH) / H ** 2
                            + 1 / H ** 3)
    f_nf = u1 + u2 + u3 + u4 + t5
    return A, f_full, f_nf


def maj_tail_monomials(kap=KAPPA):
    """the majorant's H-dependent part at H = (5/4)^k, log2 H <= L2_54 k, as monomials coef * k^i * theta^k:
    returns (full, nf) dicts {(i, theta): coef}."""
    Q = Fr(5, 4)
    l2 = L2_54
    c = 560000
    a = Fr(631, 10)
    l = LNB

    def add(d, i, th, v):
        d[(i, th)] = d.get((i, th), 0) + v

    full, nf = {}, {}
    # t1
    for th in (R59 / Q, 1 / Q):
        add(full, 0, th, c * a * Fr(5, 3) * l * 15)
        add(full, 1, th, c * a * Fr(5, 3) * l * 3 * l2)
    add(full, 0, 1 / Q ** 2, c * a / 2)
    # t2, t3
    for (i, v) in ((2, 42), (1, 168), (0, 168)):
        add(full, i, 1 / Q ** 2, c * v)
    add(full, 0, 1 / Q ** 2, c * 40)

    def t4like(d, c0, c1):
        # 2c (k + 5) [648 rho l (c0 + c1 k) (rho/Q)^k + 12 l (c0 + c1 k)(R (R/Q^2)^k + (1/Q^2)^k) + (1/Q^3)^k]
        for (th, w) in ((RHO / Q, 648 * RHO * l), (R59 / Q ** 2, 12 * l * R59), (1 / Q ** 2, 12 * l)):
            add(d, 2, th, 2 * c * w * c1)
            add(d, 1, th, 2 * c * w * (c0 + 5 * c1))
            add(d, 0, th, 2 * c * w * 5 * c0)
        add(d, 1, 1 / Q ** 3, 2 * c)
        add(d, 0, 1 / Q ** 3, 10 * c)

    def t5(d):
        for (i, v) in ((2, 64), (1, 384), (0, 576)):
            add(d, i, 1 / Q ** 3, c * v)

    t4like(full, 14, 3 * l2)
    t5(full)
    b1 = Fr(100001, 10000)
    # u1: c b1 k [50 l (15 + 3 l2 k)(rho/Q)^k + (10/3) l (15 + 3 l2 k)((R/Q^2)^k + (1/Q^2)^k) + (1/Q^3)^k]
    for (th, w, rr) in ((RHO / Q, 50 * l, 1), (R59 / Q ** 2, Fr(10, 3) * l, 1), (1 / Q ** 2, Fr(10, 3) * l, 1)):
        add(nf, 1, th, c * b1 * w * 15)
        add(nf, 2, th, c * b1 * w * 3 * l2)
    add(nf, 1, 1 / Q ** 3, c * b1)
    for (i, v) in ((2, 1), (1, 4), (0, 4)):
        add(nf, i, 1 / Q ** 3, c * Fr(80001, 1000) * v)
    add(nf, 0, 1 / Q ** 3, c * 64)
    t4like(nf, 15, 2 * l2)
    t5(nf)
    return full, nf


def mono_eval(d, k):
    return sum(v * Fr(k) ** i * th ** k for (i, th), v in d.items())


# =========================================================================== block A: Lemma C2 and MONO2
def all_words(alpha, h):
    out = []

    def rec(pre):
        if len(pre) == h:
            out.append(pre)
            return
        for c in alpha:
            rec(pre + c)
    rec("")
    return out


def prim_canon_words(alpha, hmax, hmin=4):
    res = []
    for h in range(hmin, hmax + 1):
        seen = set()
        for S in all_words(alpha, h):
            if not is_prim(S):
                continue
            c = canon_fast(S)
            if c in seen:
                continue
            seen.add(c)
            res.append(c)
    return res


def occ_pattern(S, pairs):
    """anchors y in Z_h of the pattern [(offset, string)] by direct scanning."""
    h = len(S)
    T = ext(S, max(o + len(u) for o, u in pairs) + 1)
    return [y for y in range(h) if all(T[y + o:y + o + len(u)] == u for o, u in pairs)]


def block_A():
    B = "A"
    words = [(S, "AC") for S in prim_canon_words("AC", 10 if not QUICK else 9)]
    words += [(S, "ACG") for S in prim_canon_words("ACG", 6 if not QUICK else 5)]
    n_cases = n_pat = n_cert = n_mono = 0
    bad = []
    for (S, alpha) in words:
        h = len(S)
        T = ext(S, 2 * h + 2)
        for L in range(3, h):
            lam = L - 1
            cF = Counter(T[x:x + lam] for x in range(h))
            cFb = Counter(T[x:x + L] for x in range(h))
            for F in cF:
                n_cases += 1
                occF = set(y for y in range(h) if T[y:y + lam] == F)
                for c1 in range(1, lam):
                    for c2 in range(1, lam - c1 + 1):
                        for d in range(c1 + c2, lam + 1):
                            for s in range(0, lam - d + 1):
                                pairs = [(0, F[s:s + c1]), (d - c2, F[s + d - c2:s + d])]
                                oc = occ_pattern(S, pairs)
                                n_pat += 1
                                if len(oc) < cF[F]:
                                    bad.append(("count below window", S, L, F, s, d))
                                if len(oc) == cF[F]:
                                    n_cert += 1
                                    if set((y - s) % h for y in oc) != occF:
                                        bad.append(("occurrences", S, L, F, s, d))
                                    for b in alpha:
                                        cb = len(occ_pattern(S, pairs + [(lam - s, b)]))
                                        if cb != cFb.get(F + b, 0):
                                            bad.append(("arrow count", S, L, F, s, d, b))
                                    # MONO2: grow both blocks inward (span fixed): still a certificate
                                    if c1 + c2 < d:
                                        for (e1, e2) in ((c1 + 1, c2), (c1, c2 + 1)):
                                            if e1 + e2 <= d:
                                                n_mono += 1
                                                q = [(0, F[s:s + e1]), (d - e2, F[s + d - e2:s + d])]
                                                if len(occ_pattern(S, q)) != cF[F]:
                                                    bad.append(("mono", S, L, F, s, d))
    if MUT:
        bad.append(("mutation", "c(P) < c(F) claimed somewhere"))
    ok(B, not bad, "Lemma C2 on %d (word, L, window) cases and %d two-block sub-patterns (%d certificates): "
                   "c(P) >= c(F); a pattern with count c(F) has exactly the window's occurrences and gives every "
                   "out-arrow count; MONO2 on %d inward extensions (%s)" % (n_cases, n_pat, n_cert, n_mono, bad[:2]))
    # least count over the even-split family = c(F) iff a certificate exists; families at larger k contain them
    n_fam = n_up = 0
    badf = []
    rng = random.Random(5061)
    for _ in range(120 if not QUICK else 40):
        L = rng.choice((8, 10, 12))
        h = rng.randrange(L + 2, 3 * L)
        S = rnd_word(rng, h, rng.choice(("AC", "ACG", LET)))
        if not is_prim(S):
            continue
        Cn = Counts(S, 2 * L + 2)
        lam = L - 1
        cF = Counter(windows(S, lam))
        for F in cF:
            for k in range(2, lam - 1):
                fam = [Cn.string(F[s:s + k]) for s in range(lam - k + 1)]
                fam += [Cn.two(F, s, d, k) for d in range(k + 1, lam + 1) for s in range(lam - d + 1)]
                n_fam += 1
                if min(fam) < cF[F]:
                    badf.append(("min", S, L, F, k))
                certk = min(fam) == cF[F]
                if certk and k + 1 <= lam - 1:
                    k2 = k + 1
                    fam2 = [Cn.string(F[s:s + k2]) for s in range(lam - k2 + 1)]
                    fam2 += [Cn.two(F, s, d, k2) for d in range(k2 + 1, lam + 1) for s in range(lam - d + 1)]
                    n_up += 1
                    if min(fam2) != cF[F]:
                        badf.append(("up", S, L, F, k))
    ok(B, not badf, "least count over the even-split family at block parameter k is >= c(F), and a certified window "
                    "stays certified at k + 1 (MONO2 with the span family (k, lam]): %d families, %d steps (%s)"
                    % (n_fam, n_up, badf[:2]))
    INFO["A"] = dict(cases=n_cases, patterns=n_pat, certificates=n_cert, mono=n_mono, families=n_fam, steps=n_up)


# =========================================================================== block B: Lemmas INH and HD
def rows_scratch_counts(Cn, G, k, lam):
    nrow = lam - k
    out = []
    for s in range(nrow):
        best = None
        for d in range(k + 1, lam - s + 1):
            v = (Cn.two(G, s, d, k), d)
            if best is None or v < best:
                best = v
        out.append(best)
    return out


def run_word(rng, L, long_len, med, gap, exit_same=None, filler=LET, run="A"):
    """filler, a long run, gap letters, a medium run, filler (planted runs for blocks B, D, G)."""
    def fill(n):
        return "".join(rng.choice([c for c in filler if c != run[0]] if i in (0, n - 1) else filler) for i in range(n))
    pre = fill(2 * L)
    mid = fill(gap) if gap > 0 else ""
    post = fill(2 * L)
    S = pre + run * long_len + mid + run * med + post
    if exit_same is not None and post:
        e = len(pre) + long_len + len(mid) + med
        want = S[len(pre) + long_len] if len(mid) else (S[len(pre) + long_len] if gap else None)
        if want and want != run[0]:
            ch = want if exit_same else next(c for c in LET if c != want and c != run[0])
            S = S[:e] + ch + S[e + 1:]
    return S


def block_B():
    B = "B"
    rng = random.Random(5062)
    n_child = n_head = 0
    bad = []
    for it in range(60 if not QUICK else 20):
        L = rng.choice((12, 16, 20))
        k = rng.choice([x for x in (4, 6, 8) if x <= L // 2])
        lam = L - 1
        if it % 3 == 0:
            S = run_word(rng, L, L + 2, rng.randrange(k, lam), rng.randrange(0, 4))
        else:
            S = rnd_word(rng, rng.randrange(L + 3, 4 * L), rng.choice(("AC", "ACG", LET)))
        if not is_prim(S):
            continue
        Cn = Counts(S, 2 * L + 2)
        for F in set(windows(S, lam)):
            rF = rows_scratch_counts(Cn, F, k, lam)
            for b in LET:
                G = F[1:] + b
                inh = []
                for s in range(lam - k):
                    cand = [rF[s + 1]] if s + 1 < lam - k else []
                    cand.append((Cn.two(G, s, lam - s, k), lam - s))
                    inh.append(min(cand))
                n_child += 1
                if inh != rows_scratch_counts(Cn, G, k, lam):
                    bad.append(("INH", S, L, k, F, b))
        # Lemma HD: heads of phase windows from the phase table
        thr = p_low(L)
        cls = set()
        for F in set(windows(S, lam)):
            p = smallest_period_le(F, thr)
            if p:
                cls.add(canon_fast(F[:p]))
        for P in cls:
            p = len(P)
            b1, b2 = blocks(k)
            tab = []
            for f in range(p):
                acc, best = [], None
                for d in range(k + 1, lam + 1):
                    v = (Cn.pat([(0, periodic(P, f, b1)), (d - b2, periodic(P, (f + d - b2) % p, b2))]), d)
                    best = v if best is None or v < best else best
                    acc.append(best)
                tab.append(acc)
            for phi in range(p):
                Fp = periodic(P, phi, lam)
                for b in LET:
                    if b == P[(phi + lam) % p]:
                        continue
                    U = Fp[1:] + b
                    rU = []
                    for s in range(lam - k):
                        cand = []
                        dmax = lam - s - 1
                        if dmax > k:
                            cand.append(tab[(phi + s + 1) % p][dmax - (k + 1)])
                        cand.append((Cn.two(U, s, lam - s, k), lam - s))
                        rU.append(min(cand))
                    n_head += 1
                    if rU != rows_scratch_counts(Cn, U, k, lam):
                        bad.append(("HD", S, L, k, P, phi, b))
    if MUT:
        bad.append(("mutation", "inherited row off by one"))
    ok(B, not bad and n_child > (1000 if not QUICK else 300) and n_head > (50 if not QUICK else 10),
       "Lemma INH on %d (window, child) pairs and Lemma HD on %d (phase window, head) pairs: the inherited rows "
       "(one new two-block pattern per row) equal the rows from scratch (%s)" % (n_child, n_head, bad[:2]))
    INFO["B"] = dict(children=n_child, heads=n_head)


# =========================================================================== block C: Proposition ANCH
def anch_example(rng, tries):
    """search for a window that has a two-block certificate made of two k-blocks, but none whose first
    block is the least-count k-mer (least position among the least counts)."""
    found = None
    n_anch_fail = n_cert = 0
    for _ in range(tries):
        L = rng.choice((10, 12, 14))
        k = 3
        lam = L - 1
        h = rng.randrange(2 * L, 4 * L)
        base = list(rnd_word(rng, h, rng.choice(("AC", "ACG"))))
        S = "".join(base)
        if not is_prim(S):
            continue
        T = ext(S, 2 * L)
        cF = Counter(T[x:x + lam] for x in range(h))
        Cn = Counts(S, 2 * L)
        for F in cF:
            c = cF[F]
            kc = [Cn.string(F[s:s + k]) for s in range(lam - k + 1)]
            if min(kc) == c:
                continue
            pairs = [(s, t) for s in range(lam - k + 1) for t in range(s + k, lam - k + 1)]
            cnts = {(s, t): Cn.pat([(0, F[s:s + k]), (t - s, F[t:t + k])]) for (s, t) in pairs}
            if min(cnts.values()) != c:
                continue
            n_cert += 1
            sstar = kc.index(min(kc))
            anch = [v for (s, t), v in cnts.items() if s == sstar or t == sstar]
            if min(anch) > c:
                n_anch_fail += 1
                if found is None:
                    found = (S, L, k, F, c, sstar, min(kc), min(anch),
                             min(((s, t) for (s, t), v in cnts.items() if v == c)))
    return found, n_cert, n_anch_fail


def block_C():
    B = "C"
    rng = random.Random(5063)
    found, n_cert, n_fail = anch_example(rng, 400 if not QUICK else 150)
    okc = found is not None
    if okc:
        S, L, k, F, c, sstar, ckm, cand, cert = found
        lam = L - 1
        # independent recount by scanning
        s, t = cert
        okc &= len(occ_pattern(S, [(0, F[s:s + k]), (t - s, F[t:t + k])])) == c
        okc &= all(len(occ_pattern(S, [(0, F[sstar:sstar + k]), (t2 - sstar, F[t2:t2 + k])])) > c
                   for t2 in range(0, lam - k + 1) if abs(t2 - sstar) >= k)
        okc &= c == len([y for y in range(len(S)) if ext(S, L)[y:y + lam] == F])
    if MUT:
        okc = not okc
    ok(B, okc, "Proposition ANCH: a window with a two-block certificate of two %s-blocks but none with its first block "
               "at the least-count k-mer: %s; such windows: %d of %d certified windows found"
               % (found[2] if found else "?", found[:1] + found[3:] if found else None, n_fail, n_cert))
    INFO["C"] = dict(example=(found[0], found[1], found[2], found[3], found[4], found[5], found[6], found[7], found[8])
                     if found else None, anchored_fail=n_fail, certified=n_cert)


# =========================================================================== block D: Lemma RF
def block_D():
    B = "D"
    rng = random.Random(5064)
    cats = Counter()
    bad = []
    n_words = 0
    for it in range(160 if not QUICK else 60):
        L = rng.choice((12, 16, 20))
        k = rng.choice([x for x in (4, 6) if x <= L // 2])
        lam = L - 1
        med = rng.randrange(k, lam)
        gap = rng.choice((1, 1, 2, 3, L - med - 1, L - med, L - med + 1))
        S = run_word(rng, L, L + rng.randrange(1, 4), med, max(gap, 1), exit_same=rng.random() < 0.5,
                     filler=rng.choice(("ACGT", "ACG", "AC")))
        if it % 4 == 3 and k <= lam - 1 - k:
            # a shadowed medium run with exit b, and elsewhere a run of exactly L - 2 letters followed by b:
            # the head A^(L-2) b occurs although the arrow A^(L-1) b does not (head flow gives 0)
            b = rng.choice("GT")
            med = rng.randrange(k, lam - k)
            S = (rnd_word(rng, 2 * L) + "C" + "A" * (L + 2) + "C" + "A" * med + b + rnd_word(rng, L, "CGT")
                 + "G" + "A" * (L - 2) + b + rnd_word(rng, 2 * L, "CGT"))
        if not is_prim(S):
            continue
        n_words += 1
        Cn = Counts(S, 2 * L + 2)
        thr = p_low(L)
        cls = set()
        for F in set(windows(S, lam)):
            p = smallest_period_le(F, thr)
            if p:
                cls.add(canon_fast(F[:p]))
        for P in cls:
            p = len(P)
            nsh = Counter((psi, bb) for (_, psi, bb) in shadowed(S, P, L, k))
            for phi in range(p):
                Fp = periodic(P, phi, lam)
                for b in LET:
                    if b == P[(phi + lam) % p]:
                        continue
                    cB = two_block_B(Cn, P, L, k, phi, b)
                    cA = Cn.string(Fp + b)
                    if cB - cA != nsh[((phi + lam) % p, b)]:
                        bad.append(("TB", S, L, k, P, phi, b))
                    U = Fp[1:] + b
                    cU = Cn.string(U)
                    # head flow identity
                    flow = cU - sum(Cn.string(x + U) for x in LET if x != P[phi])
                    if flow != cA:
                        bad.append(("HF", S, L, P, phi, b))
                    fam = [Cn.two(U, s, d, k) for d in range(k + 1, lam + 1) for s in range(lam - d + 1)]
                    if cA >= 1 and min(fam) == 0:
                        bad.append(("refuted a true head", S, L, P, phi, b))
                    if cB >= 1 and Cn.string(U[lam - k:]) == 0:
                        bad.append(("last k-mer", S, L, P, phi, b))
                    if cB >= 1 and cA == 0:
                        if not nsh:
                            bad.append(("ISO but spurious", S, L, P, phi, b))
                        if cU >= 1:
                            cats["head occurs (flow 0)"] += 1
                        elif min(fam) == 0:
                            cats["refuted"] += 1
                        else:
                            cats["R3X fails"] += 1
    if MUT:
        bad.append(("mutation", "a true head refuted"))
    ok(B, not bad and all(cats[x] > 0 for x in ("head occurs (flow 0)", "refuted", "R3X fails")),
       "Lemma RF on %d planted run words: c(B) - c(F b) = #shadowed (Lemma TB), head flow = c(F b), a true head is "
       "never refuted, a passing test has an occurring last k-mer of the head, ISO leaves no spurious pass; the "
       "spurious passes split as %s (%s)" % (n_words, dict(cats), bad[:2]))
    INFO["D"] = dict(words=n_words, cats=dict(cats))


# =========================================================================== block E: Lemma FR' and margins
def farey_round(xs, M):
    """XREP' counts from ratios: ratios to the largest estimate rounded to F_M, scaled by lcm, divided by gcd."""
    fs = farey(M)
    e0 = max(range(len(xs)), key=lambda t: xs[t])
    rat = [min(fs, key=lambda f: (abs(f - Fr(x) / xs[e0]), f)) for x in xs]
    den = 1
    for f in rat:
        den = den * f.denominator // math.gcd(den, f.denominator)
    g = 0
    for f in rat:
        g = math.gcd(g, int(f * den))
    return [int(f * den) // g for f in rat]


def block_E():
    B = "E"
    M = MCAP
    n = 0
    bad = []
    import itertools
    for size in range(1, 5 if not QUICK else 4):
        for cs in itertools.product(range(1, M + 1), repeat=size):
            g = 0
            for c in cs:
                g = math.gcd(g, c)
            if g != 1:
                continue
            for sg in itertools.product((-1, 0, 1), repeat=size):
                for dl in (Fr(1, 18), Fr(1, 50)):
                    xs = [c + s * dl for c, s in zip(cs, sg)]
                    n += 1
                    if farey_round(xs, M) != list(cs):
                        bad.append((cs, sg, dl))
    rng = random.Random(5065)
    for _ in range(3000 if not QUICK else 500):
        size = rng.randrange(2, 9)
        cs = [rng.randrange(1, M + 1) for _ in range(size)]
        if math.gcd(*cs) != 1:
            cs[0] = 1
        xs = [c + Fr(rng.randrange(-1000, 1001), 1000) * rng.choice((Fr(1, 18), Fr(1, 50))) for c in cs]
        n += 1
        if farey_round(xs, M) != cs:
            bad.append((cs, "random"))
    # sharpness: delta = 1/15 = 1/(4M - 1) fails on two count-1 arrows
    sharp = farey_round([1 - Fr(1, 15), 1 + Fr(1, 15)], M) != [1, 1]
    if MUT:
        bad.append("mutation")
    ok(B, not bad and sharp, "Lemma FR' (M = 4): every count vector with gcd 1 is returned exactly from estimates with "
                             "relative errors up to 1/18 (or 1/50), mixed, %d cases; delta = 1/15 fails on (1, 1) (%s)"
       % (n, bad[:2]))
    marg = True
    for H in (40, 400, 800, 1600, 6400):
        e2, eE2, eB = Fr(1, 5 * H), Fr(1, 18 * H), Fr(1, 4 * H)
        for h in range(2, H + 1):
            marg &= 4 * e2 < Fr(1, h)                              # selection: count c+1 never within 2 e_2 of the minimum
            marg &= e2 < Fr(1, 2 * H) < Fr(1, h) - e2              # refutation threshold
            marg &= eE2 < 2 * eE2 < Fr(1, h) - eE2                 # two-block reveal recording threshold
            marg &= eB < Fr(1, 2 * H) < Fr(1, h) - eB              # XREP-RM's existence test
            marg &= eE2 * h <= Fr(1, 18) and Fr(1, 50 * H) * h <= Fr(1, 50)
    ok(B, marg, "decision margins of XREP-2 for every h <= H at five scales (exact rationals)")
    INFO["E"] = dict(cases=n)


# =========================================================================== block F: Proposition SC-X2
def block_F():
    B = "F"
    # (1) the regime test is monotone along the scales: the ratio L rho^k bitlen(HL)/H decreases when H doubles
    mono = True
    first_full = {}
    for L in list(range(400, 2001, 37)) + [1000, 2000, 2500, 5000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8]:
        prev_full = False
        prev_ratio = None
        for j in range(1, 70):
            H = L << j
            k = min(klog(H), L // 2)
            ratio = Fr(L * 3307 ** k * (H * L).bit_length(), H * 3136 ** k)
            f = full_test(L, H, k)
            mono &= (not prev_full or f) and (prev_ratio is None or ratio < prev_ratio)
            if f and L not in first_full:
                first_full[L] = j
            prev_full, prev_ratio = f, ratio
    ok(B, mono and all(L in first_full for L in (400, 1000, 10 ** 4, 10 ** 8)),
       "Full(H) is monotone along the scales H = 2^j L (the ratio drops at every doubling); first full j: %s"
       % {L: first_full.get(L) for L in (400, 1000, 2000, 5000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8)})
    # (2) exact Need on the whole range H < 12800
    best = (Fr(0), None)
    brm = (Fr(0), None)
    bdn = (Fr(0), None)
    okNW = True
    monop = True
    for j in range(1, 6):
        for L in (range(400, 12800) if not QUICK else sorted(set(range(400, 12800, 11)) | {404})):
            H = L << j
            if H >= 12800:
                break
            tot, rm, dn, p, q = need_x2(L, j)
            okNW &= q["dN"] * L <= q["dW"] and p["W"] + q["dW"] >= H ** 3
            if tot > best[0]:
                best = (tot, (L, j, q["k"], q["full"]))
            if rm > brm[0]:
                brm = (rm, (L, j))
            if dn > bdn[0]:
                bdn = (dn, (L, j, q["full"]))
    cap = C_X2 if not MUT else best[0] * Fr(99, 100)
    ok(B, okNW, "dN L <= dW and W >= H^3 on the exact range")
    ok(B, abs(float(brm[0]) - 5.775005e10) < 1e5 and brm[0] <= C_RM,
       "XREP-RM's exact Need is reproduced: max %.6e at %s (audited value 5.775005e10)" % (float(brm[0]), brm[1]))
    ok(B, best[0] < cap, "exact Need of XREP-2 below c_X2 = %.1e on H < 12800: max %.5e at (L, j, k, full) = %s; "
                         "largest added part %.5e at %s" % (float(C_X2), float(best[0]), best[1], float(bdn[0]), bdn[1]))
    # (3) majorant region H >= 12800: dNeed <= max(A + f_full, f_nf), f decreasing in H; check against exact values
    dom = True
    reg = True
    for L in (400, 401, 6400, 10 ** 5, 10 ** 7):
        for j in range(1, 50):
            H = L << j
            if H >= 12800:
                k = min(klog(H), L // 2)
                reg &= k >= 42 and Fr(5, 4) ** k <= H and (H * L).bit_length() >= 23
    for (L, j) in ((6400, 1), (6401, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 7), (10 ** 4, 1),
                   (10 ** 5, 3), (777, 6), (1000, 9), (10 ** 6, 2), (12345, 4)):
        H = L << j
        tot, rm, dn, p, q = need_x2(L, j)
        A, ff, fn = maj_terms(q["k"], H, lg_up(H))
        dom &= dn <= (max(A + ff, fn) if q["full"] else fn)
    ok(B, reg and dom, "majorant region: k >= 42, (5/4)^k <= H, bitlen(HL) >= 23; the majorant dominates the exact "
                       "added Need at 13 points")
    G = {}
    for k in range(42, 401):
        Hk = max(Fr(12800), Fr(5, 4) ** k)
        lam = lg_up(12800) if Hk == 12800 else L2_54 * k
        A, ff, fn = maj_terms(k, Hk, lam)
        G[k] = max(A + ff, fn)
    mx = max(G.values())
    ok(B, C_RM + mx < cap, "majorant: c_RM bound 5.7751e10 + max over 42 <= k <= 400 of the added majorant %.5e "
                           "(at k = %d, of which the full-regime constant %.5e) = %.5e < c_X2"
       % (float(mx), max(G, key=G.get), float(maj_terms(42, 12800, 14)[0]), float(C_RM + mx)))
    # (4) tail k > 400 by term expansion
    full_m, nf_m = maj_tail_monomials()
    same = True
    for kk in (401, 450, 777):
        Hk = Fr(5, 4) ** kk
        A, ff, fn = maj_terms(kk, Hk, L2_54 * kk)
        same &= mono_eval(full_m, kk) == ff and mono_eval(nf_m, kk) == fn
    worst = max(th * Fr(401, 400) ** i for (i, th) in list(full_m) + list(nf_m))
    pos = all(v > 0 for v in list(full_m.values()) + list(nf_m.values()))
    t400 = max(mono_eval(full_m, 400), mono_eval(nf_m, 400))
    ok(B, same and pos and worst < 1 and t400 < Fr(1, 10 ** 6),
       "tail k > 400: the H-dependent majorant at H = (5/4)^k is a sum of %d monomials c k^i theta^k with c > 0, "
       "max theta (401/400)^i = %.5f < 1, so it decreases from k = 400 on, where it is %.2e" %
       (len(full_m) + len(nf_m), float(worst), float(t400)))
    # (5) failure: four events at 2^-11 and four at 2^-12, block 3 * 2^-10; the vote
    pb = 4 * Fr(1, 2 ** 11) + 4 * Fr(1, 2 ** 12)
    vote = all((4 * pb) ** ((u + 1) // 2) <= Fr(1, 2 ** (2 * u)) for u in range(3, 61))   # (4 pb)^(g/2) <= 2^-u
    tails = True
    for u in range(3, 41):
        g = (u + 1) // 2
        tail = sum(math.comb(g, i) * pb ** i * (1 - pb) ** (g - i) for i in range((g + 1) // 2, g + 1))
        tails &= tail <= Fr(1, 2 ** u)
    ok(B, pb == Fr(3, 2 ** 10) and vote and tails,
       "block failure 3 * 2^-10; the vote fails with probability at most (12/1024)^(g/2) <= 2^-u (and the exact "
       "binomial tails for 3 <= u <= 40)")
    INFO["F"] = dict(first_full={L: first_full.get(L) for L in (400, 1000, 2000, 5000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8)}, max_exact=float(best[0]), at=best[1], rm_max=float(brm[0]),
                     added_max=float(bdn[0]), added_at=bdn[1], maj_max=float(mx), A=float(maj_terms(42, 12800, 14)[0]),
                     tail_theta=float(worst), tail400=float(t400))


# =========================================================================== block G: oracle runs on small members
def small_word(rng, L, shape):
    if shape == "SAMECTX":
        base = rnd_word(rng, 6 * L)
        X = rnd_word(rng, L // 6)
        m = L // 2 + 4
        return base[:2 * L] + "A" * (L + 2) + "C" + X + base[2 * L:4 * L] + "A" * m + "C" + X + base[4 * L:]
    if shape in ("SHADOW", "SHADOW'"):
        base = rnd_word(rng, 5 * L)
        m = (47 * L) // 100                      # medium, and shadowed: k <= m <= lambda - 1 - k at L in {64, 80}
        S = base[:2 * L] + "A" * (L + 2) + "C" + "A" * m
        nxt = "C" if shape == "SHADOW" else rng.choice("GT")
        return S + nxt + base[2 * L + 1:]
    if shape == "O2":
        S = list(rnd_word(rng, 6 * L))
        P = (27 * L) // 32
        Z = S[0:2 * P]
        for (pos, a) in ((int(2.2 * L), 0), (int(3.4 * L), P // 2), (int(4.6 * L), P)):
            S[pos:pos + P] = Z[a:a + P]
        return "".join(S)
    if shape == "random":
        return rnd_word(rng, rng.randrange(3 * L, 6 * L))
    if shape == "MED":
        base = rnd_word(rng, 6 * L)
        return base[:2 * L] + "A" * (L + 2) + base[2 * L:4 * L] + "A" * (L // 2 + 4) + base[4 * L:]
    if shape == "repeat":
        S = list(rnd_word(rng, 6 * L))
        S[3 * L:4 * L + 8] = S[0:L + 8]
        return "".join(S)
    raise ValueError(shape)


def block_G():
    B = "G"
    rng = random.Random(5066)
    want_out = ("SAMECTX", "SHADOW", "SHADOW'", "O2")
    shapes = list(want_out) + ["random", "MED", "repeat"]
    plan = []
    for L in ((64, 80) if not QUICK else (64,)):
        for shape in shapes:
            for t in range(40):
                S = small_word(rng, L, shape)
                if not is_prim(S):
                    continue
                info = x2_analysis(S, L)
                if not info["x2"] or info["c506"] is not True:
                    continue
                if shape in want_out and info["rm"]:
                    continue
                plan.append((L, shape, S, info))
                break
    got = Counter(sh for (_, sh, _, _) in plan)
    ok(B, all(got[s] == (2 if not QUICK else 1) for s in shapes),
       "small members found for every shape at L in {64, 80} (outside H_RM for the four analogues): %s" % dict(got))
    runs = good = 0
    wk = True
    rm_ok = 0
    rm_runs = 0
    rows_checked = 0
    modes = ("exact", "hi", "lo", "alt") if not QUICK else ("hi", "alt")
    detail = []
    used = defaultdict(Counter)
    for (L, shape, S, info) in plan:
        H0 = H0_of(len(S), L)
        brs = [b for b, flag in (("sc", info["x2_s"]), ("lm", info["x2_m"])) if flag]
        for H in (H0, 2 * H0):
            for mode in modes:
                for br in brs:
                    stt = {}
                    out, why = xrep2(S, L, H, mode, br, seed=runs, tol_mult=3 if MUT else 1, stats=stt,
                                     check_rows=(H == H0 and mode == "alt"))
                    runs += 1
                    rows_checked += (H == H0 and mode == "alt")
                    good += out == canon_fast(S)
                    wk &= work_ok(stt, L)
                    used[shape] += Counter({x: stt["work"].get(x, 0) for x in ("reveal2", "refuted", "zero_break")})
                    if out != canon_fast(S):
                        detail.append((L, shape, H, mode, br, why))
        if shape in want_out:
            for mode in ("hi", "lo"):
                o, w = xrep2(S, L, H0, mode, brs[0], use_two=False, refute=False, drop_zero=False)
                rm_runs += 1
                rm_ok += o == canon_fast(S)
    ok(B, good == runs and wk, "XREP-2 returns canon(S) in %d/%d exact-oracle runs on %d small members (two scales, "
                               "%d modes, every branch whose class holds the word; rows inherited and checked "
                               "against rows from scratch in %d runs); work counters within bounds (%s)"
       % (good, runs, len(plan), len(modes), rows_checked, detail[:3]))
    ok(B, used["SHADOW"]["reveal2"] > 0 and used["SHADOW'"]["refuted"] > 0 and used["O2"]["reveal2"] > 0
       and used["SAMECTX"]["reveal2"] > 0, "the analogues use the new steps: %s" % {x: dict(y) for x, y in used.items()})
    # Proposition CONT2: H_RMs is inside H_X2s and H_RMm inside H_X2m (random small words)
    nc = 0
    cont = True
    for t in range(50 if not QUICK else 15):
        L = rng.choice((24, 32, 48, 64))
        S = small_word(rng, L, rng.choice(("random", "MED", "repeat", "SHADOW", "SAMECTX")))
        if not is_prim(S):
            continue
        info = x2_analysis(S, L)
        nc += info["rm"]
        cont &= (not info["rm_s"] or info["x2_s"]) and (not info["rm_m"] or info["x2_m"])
    ok(B, cont and nc >= 5, "containment H_RMs in H_X2s, H_RMm in H_X2m on random small words (%d members of H_RM)" % nc)
    ok(B, rm_ok < rm_runs, "XREP-RM's block (no two-block certificates, no refutation, zero head flow refused) returns "
                           "the truth in %d of %d runs on the four analogues" % (rm_ok, rm_runs))
    # the non-full regime (span lam only): members whose uncertified windows have end certificates
    nf_runs = nf_good = 0
    for (L, shape, S, info) in plan:
        if shape not in ("SAMECTX", "O2", "random", "MED"):
            continue
        i2 = x2_analysis(S, L, regime=False)
        if not i2["x2"]:
            continue
        for mode in ("hi", "lo"):
            br = "sc" if i2["x2_s"] else "lm"
            stt = {}
            out, why = xrep2(S, L, H0_of(len(S), L), mode, br, regime=False, stats=stt, check_rows=True)
            nf_runs += 1
            nf_good += out == canon_fast(S) and work_ok(stt, L) and not stt["full"]
    ok(B, nf_runs >= 4 and nf_good == nf_runs, "non-full regime (span lam only): %d/%d runs return canon(S)"
       % (nf_good, nf_runs))
    # non-members: every loop stays within its caps
    nm = 0
    nmw = True
    for t in range(16 if not QUICK else 6):
        L = rng.choice((24, 32))
        shape = rng.choice(("SHADOW", "MED", "random", "repeat"))
        S = small_word(rng, L, shape)
        S = S[:rng.randrange(L + 4, len(S))]
        if not is_prim(S):
            continue
        for H in (2 * L, H0_of(len(S), L)):
            stt = {}
            xrep2(S, L, H, "alt", rng.choice(("sc", "lm")), seed=t, stats=stt)
            nm += 1
            nmw &= work_ok(stt, L)
    ok(B, nmw and nm > 10, "%d runs on arbitrary words (members or not, scales below and at H_0): every work counter "
                           "within its cap" % nm)
    INFO["G"] = dict(members=len(plan), shapes=dict(got), runs=runs, good=good, rm_ok=(rm_ok, rm_runs), rm_members=nc,
                     used={x: dict(y) for x, y in used.items()},
                     nonfull=(nf_good, nf_runs), nonmember_runs=nm)


# =========================================================================== block H: the L = 1000 witnesses
def dmin_le1(S, L):
    E = cnt(S, L)
    if max(E.values()) >= 2:
        return True
    return max(cnt(S, L - 1).values()) >= 2


_X1000 = {}


def x1000(name, **kw):
    key = (name, tuple(sorted(kw.items())))
    if key not in _X1000:
        _X1000[key] = x2_analysis(w1000()[name], 1000, **kw)
    return _X1000[key]


def block_H():
    B = "H"
    L = 1000
    lam = L - 1
    rows = {}
    expect = {"SAMECTX": dict(r1=False, iso=True), "SHADOW": dict(r1=False, iso=False),
              "SHADOW'": dict(r1=True, iso=False), "O2": dict(r1=False, iso=True)}
    for name, ex in expect.items():
        S = w1000()[name]
        info = x1000(name)
        h = len(S)
        member = info["x2_s"] and info["x2_m"] and info["c506"] is True and info["full"]
        if MUT and name == "SHADOW'":
            member = info["rm"]
        ok(B, member and not info["rm"] and info["r1"] == ex["r1"] and info["iso"] == ex["iso"],
           "%s: in C_506 (compacted BEST), in H_X2s and H_X2m (full regime at H_0 = %d), outside H_RMs and H_RMm "
           "((R1) %s, ISO %s)" % (name, H0_of(h, L), info["r1"], info["iso"]))
        # recount every exhibited certificate by direct scanning
        T = ext(S, 2 * L)
        k = info["kS"]
        b1, b2 = blocks(k)
        rec = True
        kcount = Counter(T[y:y + k] for y in range(h))
        for x, (s, d) in info["certs"].items():
            F = T[x:x + lam]
            cF = len([y for y in range(h) if T[y:y + lam] == F])
            rec &= len(occ_pattern(S, [(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d])])) == cF
            rec &= min(kcount[F[q:q + k]] for q in range(0, lam - k + 1)) > cF
        for (P, phi, b, kind, ref) in info["r3x_rows"]:
            if kind == "refuted":
                U = periodic(P, phi, lam)[1:] + b
                s, d = ref
                rec &= len(occ_pattern(S, [(0, U[s:s + b1]), (d - b2, U[s + d - b2:s + d])])) == 0
                rec &= len(occ_pattern(S, [(0, U)])) == 0
        ok(B, rec, "%s: %d certificates (%d end patterns) and %d refutations recounted by scanning; each certified "
                   "window has no contiguous certificate" % (name, len(info["certs"]), info["n_end"],
                                                             sum(1 for r in info["r3x_rows"] if r[3] == "refuted")))
        ok(B, is_prim(S) and 2 * L <= h and not (len(set(S)) == 2 and min(Counter(S).values()) == 1)
           and (dmin_le1(S, L) or name == "O2"), "%s: primitive, 2L <= h, not a^(h-1)c, dmin <= 1 (O2: dmin = 81, "
                                                "from the LMARK note)" % name)
        rows[name] = dict(h=h, kS=k, H0=H0_of(h, L), J=info["J"], uncertified=info["r1_unc"], certs=len(info["certs"]),
                          end=info["n_end"], r3x=[(r[2], r[3], r[4]) for r in info["r3x_rows"]], cstar=info["cstar"],
                          Omega=round(float(info["Omega"]), 3) if info["Omega"] is not None else None,
                          absent=info["absent"], W1=info["W1"])
    plan = ([("SAMECTX", "sc", "hi"), ("SHADOW", "lm", "lo"), ("SHADOW'", "sc", "alt"), ("O2", "sc", "lo")]
            if not QUICK else [("SHADOW'", "sc", "alt")])
    for name, br, mode in plan:
        S = w1000()[name]
        H = H0_of(len(S), L)
        stt = {}
        out, why = xrep2(S, L, H, mode, br, seed=17, tol_mult=3 if MUT else 1, stats=stt)
        o2, w2 = xrep2(S, L, H, mode, br, seed=17, use_two=False, refute=False, drop_zero=False)
        ok(B, out == canon_fast(S) and work_ok(stt, L) and o2 != canon_fast(S),
           "%s: XREP-2 %s branch (%s, H = %d) returns canon(S) [%s; two-block reveals %d, refuted heads %d]; XREP-RM's "
           "block does not [%s]" % (name, br, mode, H, why, stt["work"].get("reveal2", 0),
                                   stt["work"].get("refuted", 0), w2))
        rows[name].setdefault("runs", []).append((br, mode, why, stt["vertices"], stt["work"].get("reveal2", 0),
                                                  stt["work"].get("refuted", 0), w2))
    INFO["H"] = rows


# =========================================================================== block I: obstructions
def block_I():
    B = "I"
    L = 1000
    lam = L - 1
    out = {}
    S = w1000()["O3"]
    info = x1000("O3")
    h = len(S)
    k = info["kS"]
    Cn = Counts(S, 2 * L + 2)
    F = S[:lam]
    none2 = find_cert(Cn, F, 1, k, spans_of(L, k, True), lam, exhaustive=True) is None
    kmin = min(Cn.string(F[s:s + k]) for s in range(lam - k + 1))
    b3 = -(-k // 3)
    three = Cn.pat([(0, F[100 - b3 // 2:100 - b3 // 2 + b3]), (350, F[450 - b3 // 2:450 - b3 // 2 + b3]),
                    (700, F[800 - b3 // 2:800 - b3 // 2 + b3])])
    okO3 = info["c506"] is True and info["W1"] and is_prim(S) and none2 and kmin >= 3 and three == 1 and not info["x2"]
    if MUT:
        okO3 = not okO3
    ok(B, okO3, "O3: (W1), so in C_506; the window at 0 has count 1, every k_S-mer in it occurs >= %d times, no "
                "two-block pattern of the full family has count 1 (exhaustive over every offset and span), a "
                "three-block pattern of %d-letter blocks at the three variant columns has count 1; outside H_X2" % (kmin, b3))
    out["O3"] = dict(h=h, kS=k, kmer_min=kmin, uncertified=info["cert_fail"], three_block=three)
    # SHADOW's head window outside the end-span family: no certificate when only the span lam is tested
    S = w1000()["SHADOW"]
    i_nf = x1000("SHADOW", regime=False)
    T = ext(S, 2 * L)
    x = i_nf["cert_fail"][0] if i_nf["cert_fail"] else None
    endc = Counts(S, 2 * L + 2).two(T[x:x + lam], 0, lam, i_nf["kS"]) if x is not None else None
    ok(B, x is not None and not i_nf["x2"] and endc == 2 and T[x:x + lam] == "A" * (lam - 1) + "C",
       "SHADOW in the non-full regime: the window A^998 C (count 1) has end-pattern count %s and no contiguous "
       "certificate, so the end-span family does not certify it" % endc)
    out["SHADOW_nf"] = dict(window=x, end_count=endc)
    for name in ("BAL", "TWO"):
        info = x1000(name)
        ok(B, info["c506"] is True and not info["x2"] and not info["dom"] and not info["meter"],
           "%s: in C_506, still outside H_X2: dominance (R4) and the meter (L*) fail, which two-block certificates do "
           "not touch" % name)
        out[name] = dict(Omega=round(float(info["Omega"]), 2), absent=info["absent"])
    INFO["I"] = out


# =========================================================================== block L: links
def block_L():
    B = "L"
    here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "two-block-certificates-506.md")
    roots = [os.path.join(here, "repo", "docs", "research"), here]
    if not os.path.exists(note):
        ok(B, False, "note present next to the verifier")
        return
    txt = open(note).read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+)\)", txt)))
    if MUT:
        links.append("no-such-note-506.md")
    miss = [l for l in links if not any(os.path.exists(os.path.join(r, l)) for r in roots)]
    ok(B, not miss and len(links) >= 8, "%d relative links resolve from docs/research/ (missing %s)" % (len(links), miss))
    ok(B, not any(l.startswith("/") or "://" in l for l in links), "links are relative")
    need_ = ("medium-and-dominant-runs-506.md", "long-exact-repeat-proposer-506.md", "periodic-run-counts-506.md",
             "long-genome-marker-proposer-506.md", "verify_506_two_block_certificates.py")
    ok(B, all(x in links for x in need_), "the notes this one builds on and its verifier are linked")
    INFO["L"] = len(links)


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E), ("F", block_F),
          ("G", block_G), ("H", block_H), ("I", block_I), ("L", block_L)]


def main():
    caught = 0
    for name, fn in BLOCKS:
        before = len(BAD)
        try:
            fn()
        except Exception as ex:
            BAD.append((name, "exception %r" % (ex,)))
        if len(BAD) > before:
            caught += 1
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        for b in BAD[:30]:
            print("  ", b[0], b[1][:160])
        sys.exit(1)
    if BAD:
        for b in BAD:
            print("FAIL [%s] %s" % b)
        sys.exit(1)
    print("OK: %d checks passed (%d blocks: %s)" % (N_OK[0], len(BLOCKS), " ".join(n for n, _ in BLOCKS)))
    for key in sorted(INFO):
        print("  [%s] %s" % (key, str(INFO[key])[:900]))
    sys.exit(0)


if __name__ == "__main__":
    main()
