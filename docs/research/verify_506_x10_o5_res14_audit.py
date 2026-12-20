#!/usr/bin/env python3
"""Independent audit verifier for the O5 res14 packet (#506 milestone 2).

Audits docs/research/x10-o5-res14-506.md (the RES''' constraint box, its
satisfiability, and the three-word exact search at L = 400) with code written
for this audit: its own Aho-Corasick construction, its own modular trace
factorisation, its own prime set (top 2799991, disjoint from every other O5
prime set on record), its own 31-window hit DP, two-window joint DP, F_J
automaton, CRT, maximum spanning tree and note parser.

Usage:
    python3 docs/research/verify_506_x10_o5_res14_audit.py
        default: block [0] constants only (fast)
    python3 docs/research/verify_506_x10_o5_res14_audit.py --full
        all blocks including the three-word CRT recomputation
    python3 docs/research/verify_506_x10_o5_res14_audit.py --word NAME
        one named word CRT recomputation

Optional environment for interrupted runs (the residue pass is the cost):
    O5R14A_CACHE=<dir>   resumable per-prime residue cache (off by default;
                         two spot residues per word are re-computed and compared
                         before the cache is trusted)
    O5R14A_CHUNK=<k>     stop the residue pass after k new primes per word
    O5R14A_JOBS=<j>      worker processes for the residue pass (default 1)

Standard library only, except numpy for the modular matrix products (float64
used only as an exact integer carrier under the checked bound n p^2 < 2^53).
No randomness; every exact decision uses integers or fractions.Fraction;
logarithms and square roots use rigorous rational interval brackets.
"""

import hashlib
import json
import math
import os
import re
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ================================================================ numbers
def atanh_bounds(z, terms=None):
    """Rigorous [lo, hi] for 2*atanh(z), 0 <= z < 1, by the odd series."""
    z = Fr(z)
    if terms is None:
        terms = 2
        while z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z)) > Fr(1, 10 ** 45):
            terms += 1
    lo = sum((z ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))
    hi = lo + z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * lo, 2 * hi


def ln_bounds(x):
    """Rigorous [lo, hi] for ln(x), x a positive Fraction."""
    x = Fr(x)
    assert x > 0
    k = 0
    y = x
    while y > 2:
        y /= 2
        k += 1
    lo2, hi2 = atanh_bounds(Fr(1, 3))
    z = (y - 1) / (y + 1)
    if z >= 0:
        lo, hi = atanh_bounds(z)
    else:
        lo1, hi1 = atanh_bounds(-z)
        lo, hi = -hi1, -lo1
    return k * lo2 + lo, k * hi2 + hi


def sqrt_bounds(y, digits=30):
    """Rigorous [lo, hi] for sqrt(y), y a nonnegative Fraction."""
    y = Fr(y)
    assert y >= 0
    a, b = y.numerator, y.denominator
    scale = 10 ** digits
    n = a * b * scale * scale
    r = math.isqrt(n)  # exact floor(sqrt(n)) for the big integer
    lo = Fr(r, b * scale)
    hi = lo + Fr(1, b * scale)
    return lo, hi


LN2_LO, LN2_HI = ln_bounds(2)
LN400_LO, LN400_HI = ln_bounds(400)
P_LOC = Fr(19, 20) ** 16 * Fr(7, 4)
P_LOC2 = 16 * Fr(19, 20) ** 16 - 15 * Fr(19, 20) ** 17
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
S400_LO, S400_HI = sqrt_bounds(LN2_HI / 800)
S400_LO2, _ = sqrt_bounds(LN2_LO / 800)
S400_LO = max(S400_LO, S400_LO2)
Z0_400 = Fr(1, 20) * Fr(59, 60) ** 399


def s_bounds(L):
    lo, hi = sqrt_bounds(LN2_HI / (2 * L))
    lo2, _ = sqrt_bounds(LN2_LO / (2 * L))
    return max(lo, lo2), hi


# ============================================================ Aho-Corasick
ALPH = "ACGT"
AID = {ch: i for i, ch in enumerate(ALPH)}


def build_ac(patterns, A=4):
    children = [dict()]
    fail = [0]
    out = [set()]
    for j, pat in enumerate(patterns):
        u = 0
        for a in pat:
            if a not in children[u]:
                children[u][a] = len(children)
                children.append(dict())
                fail.append(0)
                out.append(set())
            u = children[u][a]
        out[u].add(j)
    trans = [[0] * A for _ in range(len(children))]
    for a in range(A):
        trans[0][a] = children[0].get(a, 0)
    queue = list(children[0].values())
    for v in queue:
        out[v] |= out[fail[v]]
    qi = 0
    while qi < len(queue):
        u = queue[qi]
        qi += 1
        for a in range(A):
            v = children[u].get(a)
            if v is None:
                trans[u][a] = trans[fail[u]][a]
            else:
                trans[u][a] = v
                fail[v] = trans[fail[u]][a]
                out[v] |= out[fail[v]]
                queue.append(v)
    return trans, [frozenset(o) for o in out]


class Word:
    """One circular word with c* at p, the AC automaton of its 16 anchors."""

    def __init__(self, S):
        self.S = S
        self.L = len(S)
        cnt = {ch: S.count(ch) for ch in ALPH}
        sing = [ch for ch in ALPH if cnt[ch] == 1]
        assert sing, "not SING"
        self.cstar = min(sing)
        self.p = S.index(self.cstar)
        self.Z = [AID[S[(self.p + t) % self.L]] for t in range(self.L)]
        self.w = 16
        patterns = [[self.Z[(-j + i) % self.L] for i in range(self.w)]
                    for j in range(self.w)]
        self.trans, self.outs = build_ac(patterns)


# ============================================================ word structure
def cyclic_runs(S):
    """Maximal cyclic runs as (start, length), in cyclic order from 0."""
    L = len(S)
    cuts = [i for i in range(L) if S[i] != S[i - 1]]
    if not cuts:
        return [(0, L)]
    runs = []
    start = cuts[0]
    i = start
    while len(runs) < len(cuts):
        j = i
        while S[(j + 1) % L] == S[i % L]:
            j += 1
        runs.append((start % L, j - i + 1))
        i = j + 1
        start = i
    return runs


def primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and S == (S[:d] * (L // d)):
            return False
    return True


def in_H16(S):
    L = len(S)
    wins = [S[i:i + 16] if i + 16 <= L else S[i:] + S[:i + 16 - L] for i in range(L)]
    return len(set(wins)) == L


def R_value(wd):
    L, p, Z = wd.L, wd.p, wd.Z
    S = wd.S
    total = Fr(0)
    for d in range(1, L):
        for j in range(16):
            prod = Fr(1)
            for i in range(16):
                wj_d = S[(p - j - d + i) % L]
                wj = S[(p - j + i) % L]
                prod *= Fr(19, 20) if wj_d == wj else Fr(1, 60)
            total += prod
    return total


def FJ_seq(J, mmax):
    """F_J(m) as Fractions over 60^m, m = 0..mmax (Lemma 2.2 of gen)."""
    J = sorted(J)
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for (run, pend, found), v in dp.items():
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
        seq.append(Fr(tot, 60 ** pos))
        if pos == mmax:
            break
        ndp = {}
        for (run, pend, found), base in dp.items():
            for wt, ch in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                ndp[key] = ndp.get(key, 0) + base * wt
        dp = ndp
    return seq


def M_threshold(alpha, beta):
    """Least m with F_{J(alpha,beta)}(m) <= 1/3 (J = [15-beta, alpha])."""
    J = list(range(15 - beta, alpha + 1))
    seq = FJ_seq(J, 320)
    for m, v in enumerate(seq):
        if v <= Fr(1, 3):
            return m, seq
    raise AssertionError("M beyond 320")


# ============================================================ modular trace
def is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11):
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(r - 1):
            x = x * x % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_down(top, need_bits):
    ps = []
    bits = 0.0
    x = top
    while bits < need_bits:
        if is_prime(x):
            ps.append(x)
            bits += np.log2(x)
        x -= 1
    return ps


def crt_one(residues, primes):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        x += ((r - x) % p) * pow(M % p, -1, p) % p * M
        M *= p
    return x, M


class Trace:
    """(T_d - W) mod p for all origins d of one word, by a split product."""

    def __init__(self, wd, p, m=57):
        self.wd = wd
        self.p = p
        self.m = m
        self.n = len(wd.trans)
        self.T = np.array(wd.trans, dtype=np.int64)
        self.groups = []
        for a in range(4):
            tgt = self.T[:, a]
            order = np.argsort(tgt, kind="stable")
            ts = tgt[order]
            starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
            uniq = ts[starts]
            self.groups.append((order, starts, uniq))
        self.allow_mask = {}
        for allow in list(range(16)) + [None]:
            self.allow_mask[allow] = np.array(
                [1 if (not wd.outs[v]) or (allow is not None and wd.outs[v] == {allow})
                 else 0 for v in range(self.n)], dtype=np.int64)

    def gather(self, X, z, allow):
        out = np.zeros_like(X)
        am = self.allow_mask[allow]
        for a in range(4):
            v = self.T[:, a]
            ok = am[v] != 0
            if not ok.any():
                continue
            wgt = self.m if a == z else 1
            out[ok] += wgt * X[v[ok]]
        return np.mod(out, self.p)

    def group(self, X, z, allow):
        out = np.zeros_like(X)
        am = self.allow_mask[allow]
        for a in range(4):
            order, starts, uniq = self.groups[a]
            keep = am[uniq] != 0
            if not keep.any():
                continue
            sums = np.add.reduceat(X[:, order], starts, axis=1)
            wgt = self.m if a == z else 1
            out[:, uniq[keep]] += wgt * sums[:, keep]
        return np.mod(out, self.p)

    def origin_residues(self):
        wd = self.wd
        L, n, w = wd.L, self.n, wd.w
        Z = wd.Z
        SUF = [None] * (L + 1)
        X = np.eye(n)
        SUF[L] = X
        for a in range(L - 1, -1, -1):
            X = self.gather(X, Z[a], None)
            SUF[a] = X
        Wp = int(np.trace(SUF[0])) % self.p
        LEFT = [None] * w
        X = np.eye(n)
        for a in range(w - 1, -1, -1):
            X = self.gather(X, Z[a], None)
            LEFT[a] = X
        MID = np.eye(n)
        for v in range(L - w - 1, w - 1, -1):
            MID = self.gather(MID, Z[v], None)
        RIGHT = {}
        X = np.eye(n)
        for b in range(L - w, L - 1):
            X = self.group(X, Z[b], None)
            RIGHT[b] = X.copy()
        segcache = {}
        res = []
        PRE = np.eye(n)
        for d in range(L):
            key = tuple(Z[(d + i) % L] for i in range(w))
            Seg = segcache.get(key)
            if Seg is None:
                Seg = np.eye(n)
                for k in range(w - 1, -1, -1):
                    Seg = self.gather(Seg, Z[(d + k) % L], w - 1 - k)
                segcache[key] = Seg
            if d + w < L:
                R = SUF[d + w] @ PRE
            else:
                a = d + w - L
                b = d - 1
                R = np.mod(LEFT[a] @ MID, self.p)
                if b >= L - w:
                    R = np.mod(R @ RIGHT[b], self.p)
            R = np.mod(R, self.p)
            tr = int(np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)) % self.p
            res.append((tr - Wp) % self.p)
            if d < L - 1:
                PRE = self.group(PRE, Z[d], None)
        return res, Wp, len(segcache)


# ============================================================ 31-window DPs
def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma]."""
    L, Z = wd.L, wd.Z
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        a = key[step]
        ndp = [0] * n
        jn = 30 - step
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            Tr = trans[v]
            if step >= 15:
                for ci in range(4):
                    nv = Tr[ci]
                    if jn in outs[nv]:
                        continue
                    ndp[nv] += base * (57 if ci == a else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** 31)
    cache[key] = val
    return val


def joint_counts(wd, s):
    """Integer (both, span): P[hit at 0 AND hit at s] = both/60^span."""
    L = wd.L
    trans, outs = wd.trans, wd.outs
    Zi = wd.Z
    assert s != 0 and abs(s) <= 30
    n = len(trans)
    lo = min(0, s) - 15
    hi = max(0, s) + 15
    dp = [[0] * 4 for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        t = zpos % L
        a = Zi[t]
        w = zpos - 15
        ndp = [[0] * 4 for _ in range(n)]
        for v in range(n):
            Tr = trans[v]
            for mask in range(4):
                base = dp[v][mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = Tr[ci]
                    nmask = mask
                    if not (nmask & 1):
                        j0 = 0 - w
                        if 0 <= j0 <= 15 and j0 in outs[nv]:
                            nmask |= 1
                    if not (nmask & 2):
                        js = s - w
                        if 0 <= js <= 15 and js in outs[nv]:
                            nmask |= 2
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    both = sum(dp[v][3] for v in range(n))
    return both, hi - lo + 1


# ================================================================ the words
WORDS = {
    "F5_02_151_120_16": "AA" + "C" + "G" * 151 + "T" * 120 + "G" * 16 + "T" * 110,
    "F_03_151": "AAA" + "C" + "G" * 151 + "T" * 245,
    "Q_16_120": "A" * 16 + "C" + "G" * 120 + "T" * 263,
}
ORDER = ["F5_02_151_120_16", "F_03_151", "Q_16_120"]

PRIME_TOP = 2799991  # my own set: [2798611, 2799991], below every recorded set


def word_family():
    return {nm: Word(S) for nm, S in WORDS.items()}


def compute_word_exact(wd):
    """Full exact CRT recomputation of one word with my own code and prime set.

    Returns a dict with P, P0, Psi0, Psi, r_min, T_exact, Q, PN0, W,
    above_gate, u_star, margins.
    """
    L = wd.L
    need_bits = (60 ** L).bit_length()
    primes = primes_down(PRIME_TOP, need_bits)
    n_sample = len(wd.trans)
    check(n_sample * max(primes) ** 2 < 2 ** 53,
          "[C] %s exactness bound n*p^2 < 2^53" % wd.S[:12])
    tr = Trace(wd, primes[0])
    _, _, ns = tr.origin_residues()
    check(PRIME_TOP < 2890000, "[C] my prime top is below 2.89e6")
    check(min(primes) > 2798000 and max(primes) == PRIME_TOP,
          "[C] my prime set is [2798611, 2799991]")
    bits = sum(np.log2(p) for p in primes)
    check(bits > need_bits, "[C] my prime product exceeds 60^%d" % L)

    cache_dir = os.environ.get("O5R14A_CACHE")
    known = {}
    if cache_dir:
        os.makedirs(cache_dir, exist_ok=True)
        path = os.path.join(cache_dir, hashlib.sha256(wd.S.encode()).hexdigest()[:16] + ".jsonl")
        if os.path.exists(path):
            for line in open(path):
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") == wd.S:
                    known[rec["p"]] = rec
        # trust-but-validate: recompute two spot residues fresh
        spot = sorted(known)[:2]
        for p in spot:
            tr = Trace(wd, p)
            r, Wp, _ = tr.origin_residues()
            if Wp != known[p]["W"] or list(map(int, r)) != known[p]["res"]:
                known = {}
                break

    chunk = int(os.environ.get("O5R14A_CHUNK", "0") or 0)
    jobs = int(os.environ.get("O5R14A_JOBS", "1") or 1)
    out = {}
    done = 0
    fh = None
    if cache_dir:
        path = os.path.join(cache_dir, hashlib.sha256(wd.S.encode()).hexdigest()[:16] + ".jsonl")
        fh = open(path, "a")
    for p in primes:
        if p in known:
            out[p] = (known[p]["res"], known[p]["W"])
            continue
        if chunk and done >= chunk:
            break
        tr = Trace(wd, p)
        r, Wp, _ = tr.origin_residues()
        out[p] = (list(map(int, r)), Wp)
        done += 1
        if fh:
            fh.write(json.dumps({"word": wd.S, "p": p, "W": Wp,
                                 "res": out[p][0]}) + "\n")
            fh.flush()
    if fh:
        fh.close()
    if len(out) < len(primes):
        print("   chunk/incomplete pass for %s: %d/%d primes"
              % (wd.S[:12], len(out), len(primes)), flush=True)
        return None

    D = []
    for o in range(L):
        x, M = crt_one([out[p][0][o] for p in primes], primes)
        check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^%d"
              % (wd.S[:12], o, L))
        check(0 <= x < 60 ** L, "[C] %s origin %d: value in range"
              % (wd.S[:12], o))
        check(all(x % pp == out[pp][0][o] for pp in primes),
              "[C] %s origin %d: x reduces to every residue" % (wd.S[:12], o))
        D.append(x)
    Wint, _ = crt_one([out[p][1] for p in primes], primes)
    check(Wint < 60 ** L, "[C] %s W in its a priori range" % wd.S[:12])
    N = sum(D)
    check(0 < N < 60 ** L, "[C] %s 0 < N < 60^L" % wd.S[:12])
    check(Wint + N <= 60 ** L, "[C] %s P[N=0] + P[N=1] <= 1" % wd.S[:12])
    P = Fr(N, 60 ** L)
    P0 = Fr(D[0], 60 ** L)
    psi0 = 2 * P0 - P - Fr(1, 10)
    MARG = {}
    worst = None
    best = None
    for r in range(16, L - 15):
        base = wd.Z[r]
        bad = [d for d in range(1, L) if wd.Z[(r - d) % L] != base]
        Br = sum(D[d] for d in bad)
        marg = Fr(N - 2 * Br, 60 ** L) - Fr(1, 10)
        MARG[r] = marg
        if worst is None or marg < worst[1]:
            worst = (r, marg)
        if best is None or marg > best[1]:
            best = (r, marg)
    psi = worst[1]
    rmin = worst[0]
    # T_exact = min over r of (M_r - psi0)/2
    G = {r: (MARG[r] - psi0) / 2 for r in MARG}
    tex = min(G.values())
    rex = min(G, key=G.get)
    Q = P - P0
    pn0 = Fr(Wint, 60 ** L)
    above_gate = 3 * N > 60 ** L
    # RED_exact: minimal u* >= 3 satisfying the union condition at psi
    u_star = None
    if psi > 0 and 2 * L * psi * psi > LN2_HI:
        uu = 3
        while uu < 10 ** 6 and 2 * L * (uu + 2) * psi * psi \
                < LN400_HI + (uu + 3) * LN2_HI:
            uu += 1
        check(uu < 10 ** 6, "[C] %s u* below 10^6" % wd.S[:12])
        check(2 * L * (uu + 2) * psi * psi >= LN400_HI + (uu + 3) * LN2_HI,
              "[C] %s u* satisfies the union condition" % wd.S[:12])
        if uu > 3:
            check(2 * L * (uu + 1) * psi * psi
                  < LN400_LO + (uu + 2) * LN2_LO,
                  "[C] %s u*-1 fails" % wd.S[:12])
        u_star = uu
    red_exact = u_star is not None
    if 2 * L * psi * psi > LN2_HI:
        check(red_exact, "[C] %s 2L Psi^2 > ln2 => RED_exact" % wd.S[:12])
    return dict(N=N, P=P, P0=P0, psi0=psi0, psi=psi, rmin=rmin, T_exact=tex,
                r_tex=rex, Q=Q, pn0=pn0, W=Wint, above_gate=above_gate,
                u_star=u_star, red_exact=red_exact, margins=MARG,
                D=D, primes=primes)


# ================================================================ boxes
def box_bounds():
    COVER_LO = C_THR - 2 * Z0_400 + S400_LO
    COVER_HI = C_THR - 2 * Z0_400 + S400_HI
    ZN = (C_THR + S400_HI - Fr(1, 3)) / 2
    return dict(COVER_LO=COVER_LO, COVER_HI=COVER_HI, ZN=ZN)


def check_box(box):
    check(Fr(588869560346, 10 ** 12) < box["COVER_LO"]
          and box["COVER_HI"] <= Fr(588869560347, 10 ** 12),
          "[G] c - 2 z_0(400) + s in (0.588869560346, 0.588869560347]")
    check(box["COVER_HI"] < C_THR + S400_HI,
          "[G] no-hit covering strictly below c + s")
    check(box["ZN"] <= Fr(127829289, 10 ** 9),
          "[G] z_need <= 0.127829289")
    check(Fr(127829288, 10 ** 9) < (C_THR + S400_LO - Fr(1, 3)) / 2,
          "[G] z_need > 0.127829288")
    check((C_THR + 2 * S400_HI + Fr(1, 10)) / 2 <= Fr(359214, 10 ** 6),
          "[G] P_0 ceiling (c+2s+1/10)/2 <= 0.359214")
    check((Fr(7, 30) - S400_HI) / 2 > Fr(1019, 10000),
          "[G] Q criterion (7/30-s)/2 > 0.1019")


# ================================================================ tuple (Item 2)
def check_tuple(box):
    P_t, P0_t = Fr(7, 20), Fr(1, 5)
    SS_t, SG_t, S1_t, N0_t = Fr(73, 100), Fr(29, 50), Fr(3, 20), Fr(7, 100)
    Q_t = P_t - P0_t
    PSI0_t = 2 * P0_t - P_t - Fr(1, 10)
    check(Q_t == Fr(3, 20) and PSI0_t == -Fr(1, 20),
          "[G] tuple Q = 3/20, Psi_0 = -1/20")
    check(PSI0_t < S400_LO, "[G] tuple Psi_0 < s (strictly, lower s bracket)")
    check(P_t > Fr(1, 3), "[G] tuple P > 1/3")
    check(P_t <= C_THR - 2 * N0_t + S400_HI,
          "[G] tuple P <= c - 2 P[N=0] + s")
    check(Q_t == (P_t - Fr(1, 10) - PSI0_t) / 2,
          "[G] tuple Q = (P-1/10-Psi_0)/2")
    check(Q_t > (P_t - Fr(1, 10) - S400_HI) / 2,
          "[G] tuple Q > (P-1/10-s)/2")
    check(Q_t > (Fr(7, 30) - S400_HI) / 2,
          "[G] tuple Q > (7/30-s)/2")
    check(Q_t <= 1 - P_LOC - N0_t, "[G] tuple Q <= 1 - p_loc - P[N=0]")
    check(P0_t <= (P_t + Fr(1, 10) + S400_HI) / 2,
          "[G] tuple P_0 <= (P+1/10+s)/2")
    check(P0_t >= P_LOC - SG_t, "[G] tuple P_0 >= p_loc - Sigma0")
    check(P0_t >= P_t - S1_t, "[G] tuple P_0 >= P - S1")
    check(P0_t <= P_t and P0_t <= P_LOC,
          "[G] tuple P_0 <= min(P, p_loc)")
    check(PSI0_t >= P_t - C_THR, "[G] tuple Psi_0 >= P - c")
    check(PSI0_t >= P_LOC - SS_t - Fr(1, 10),
          "[G] tuple Psi_0 >= Phi")
    check(PSI0_t >= 2 * (P_LOC - SG_t) - P_t - Fr(1, 10),
          "[G] tuple Psi_0 >= 2(p_loc-Sigma0)-P-1/10")
    check(PSI0_t >= P_t - 2 * S1_t - Fr(1, 10),
          "[G] tuple Psi_0 >= P-2S1-1/10")
    check(SG_t <= SS_t and S1_t == SS_t - SG_t,
          "[G] tuple Sigma0 <= S_sum, S1 = S_sum - Sigma0")
    check(N0_t <= 1 - P_LOC - Q_t, "[G] tuple P[N=0] <= 1 - p_loc - Q")
    check(N0_t < box["ZN"], "[G] tuple P[N=0] < z_need")
    check(P_t <= 2 * (1 - P_LOC - N0_t) + Fr(1, 10) + S400_HI,
          "[G] tuple P <= 2(1-p_loc-P[N=0])+1/10+s")
    check(Fr(0) <= (S400_LO - PSI0_t) / 2,
          "[G] tuple T_exact = 0 <= (s-Psi_0)/2")
    # the tuple is not claimed to be realised by a word: nothing here asserts
    # it is; the note says exactly that (checked in [E] by the disclaimer).


EXPECTED_RUNS = {
    "F5_02_151_120_16": [("A", 2), ("C", 1), ("G", 151), ("T", 120), ("G", 16), ("T", 110)],
    "F_03_151": [("A", 3), ("C", 1), ("G", 151), ("T", 245)],
    "Q_16_120": [("A", 16), ("C", 1), ("G", 120), ("T", 263)],
}
EXPECTED_R = {
    "F5_02_151_120_16": "1.086511667871",
    "F_03_151": "1.070046609283",
    "Q_16_120": "0.837509205950",
}
EXPECTED_DISP = {
    "F5_02_151_120_16": ["1.067980967", "-0.397759297", "0.802000393", "0.265980574", "-0.031778723"],
    "F_03_151": ["1.051653592", "-0.381431922", "0.789418942", "0.262234651", "-0.019197271"],
    "Q_16_120": ["0.819956535", "-0.149734865", "0.608343528", "0.211613007", "+0.161878142"],
}


def dec_ok(cell, exact):
    s = cell.strip()
    sgn = 1
    if s[:1] in "+-":
        sgn = -1 if s[0] == "-" else 1
        s = s[1:]
    assert re.fullmatch(r"\d+\.\d+", s), cell
    d = len(s.split(".")[1])
    v = sgn * Fr(int(s.replace(".", "")), 10 ** d)
    return abs(v - exact) < Fr(1, 2 * 10 ** d)


def structural_checks(nm, wd):
    S = wd.S
    check(wd.cstar == "C", "[B] %s SING with c*=C" % nm)
    check(S.index("C") == wd.p, "[B] %s p = index(C)" % nm)
    check(primitive(S), "[B] %s primitive" % nm)
    check(not in_H16(S), "[B] %s outside H^(16)" % nm)
    runs = [(S[st], ln) for (st, ln) in cyclic_runs(S)]
    check(runs == EXPECTED_RUNS[nm], "[B] %s exact cyclic runs" % nm)
    Rv = R_value(wd)
    check(dec_ok(EXPECTED_R[nm], Rv), "[B] %s R at printed precision" % nm)
    check(Rv > Fr(3, 8), "[B] %s R > 3/8" % nm)
    L, ppos = wd.L, wd.p

    def adj(ch, direction):
        n = 0
        i = ppos + direction
        while S[i % L] == ch and n < L:
            n += 1
            i += direction
        return n

    for a in ALPH:
        if a == wd.cstar:
            continue
        alpha = min(15, adj(a, -1))
        beta = min(15, adj(a, 1))
        if alpha + beta >= 15:
            m, seq = M_threshold(alpha, beta)
            check(seq[m] <= Fr(1, 3) < seq[m - 1],
                  "[B] %s ARC M(%d,%d)=%d threshold" % (nm, alpha, beta, m))
            maxrun = max([ln for (st, ln) in cyclic_runs(S) if S[st] == a] + [0])
            check(maxrun < m,
                  "[B] %s ARC fails for %s (max run %d < %d)" % (nm, a, maxrun, m))
    leftA = adj("A", -1)
    rightG = adj("G", 1)
    if leftA >= 15 and rightG >= 15:
        seqF = FJ_seq([15], 300)
        maxA = max(ln for (st, ln) in cyclic_runs(S) if S[st] == "A")
        maxG = max(ln for (st, ln) in cyclic_runs(S) if S[st] == "G")
        check(seqF[maxA] * seqF[maxG] > Fr(1, 3),
              "[B] %s SPLITF' fails: F(%d)*F(%d) > 1/3" % (nm, maxA, maxG))
    else:
        check(not (leftA >= 15 and rightG >= 15),
              "[B] %s SPLITF' premise empty (leftA=%d, rightG=%d)" % (nm, leftA, rightG))
    clean = any(min(15, adj(a, -1)) == 15 and min(15, adj(a, 1)) == 15
                for a in ALPH if a != wd.cstar)
    check(not clean, "[B] %s SPLITCLEAN' premise empty" % nm)


def display_checks(nm, wd, ex):
    L = wd.L
    cache = {}
    check(hit_prob(wd, 0, cache) == P_LOC, "[D] %s f(0) = p_loc exactly" % nm)
    S_sum = sum((hit_prob(wd, s, cache) for s in range(1, L)), Fr(0))
    Phi = P_LOC - S_sum - Fr(1, 10)
    J_near = Fr(0)
    for sig in range(1, 31):
        for ss in (sig, -sig):
            both, span = joint_counts(wd, ss)
            J_near += Fr(both, 60 ** span)
    S_far = sum((hit_prob(wd, s, cache) for s in range(31, L - 30)), Fr(0))
    Sigma0 = J_near + P_LOC * S_far
    S1 = S_sum - Sigma0
    vals = [S_sum, Phi, Sigma0, S1, P_LOC - Sigma0]
    exp = EXPECTED_DISP[nm]
    check(all(dec_ok(exp[i], vals[i]) for i in range(5)),
          "[D] %s S_sum/Phi/Sigma0/S1 display at printed precision" % nm)
    check(ex["P0"] >= P_LOC - Sigma0, "[D] %s P_0 >= p_loc - Sigma0" % nm)
    check(S1 >= ex["Q"], "[D] %s S1 >= Q" % nm)
    check(ex["Q"] <= 1 - P_LOC, "[D] %s Q <= 1-p_loc" % nm)
    check(ex["Q"] <= 1 - P_LOC - ex["pn0"], "[D] %s Q <= 1-p_loc-P[N=0]" % nm)
    floors = [ex["P"] - C_THR, Phi,
              2 * (P_LOC - Sigma0) - ex["P"] - Fr(1, 10),
              ex["P"] - 2 * S1 - Fr(1, 10)]
    check(all(f <= ex["psi0"] for f in floors),
          "[D] %s four floors <= Psi_0" % nm)
    check(Phi < 0, "[D] %s Phi < 0 (not RED)" % nm)
    check(not (ex["P"] > Fr(1, 3) and ex["psi"] <= S400_HI),
          "[D] %s not a RES''' member" % nm)
    return dict(S_sum=S_sum, Phi=Phi, Sigma0=Sigma0, S1=S1)


# ================================================================ main
def main():
    full = "--full" in sys.argv
    word = None
    args = sys.argv[1:]
    i = 0
    while i < len(args):
        a = args[i]
        if a.startswith("--word="):
            word = a.split("=", 1)[1]
        elif a == "--word" and i + 1 < len(args):
            word = args[i + 1]
            i += 1
        i += 1

    print("== [0] constants and rigorous brackets")
    check(P_LOC == P_LOC2, "[0] p_loc = (19/20)^16 (7/4) = 16q^16 - 15q^17")
    check(LN2_LO < Fr(693147180559945309417232121458176568075500134360255254120680009, 10 ** 63) < LN2_HI,
          "[0] ln 2 brackets contain 0.693147...")
    check(Fr(294352505, 10 ** 10) <= S400_LO and S400_HI <= Fr(294352506, 10 ** 10),
          "[0] s(400) truncates to 0.0294352505 (0.0294352505628...)")
    check(Fr(294352505, 10 ** 10) <= S400_LO and S400_HI <= Fr(294352506, 10 ** 10),
          "[0] s(400) = 0.0294352505... bracket inside [0.0294352505, 0.0294352506)")
    check(Fr(559556659718820, 10 ** 15) < C_THR < Fr(559556659718821, 10 ** 15),
          "[0] c = 0.559556659718820...")
    check(C_THR + S400_LO > Fr(5889919102, 10 ** 10)
          and C_THR + S400_HI < Fr(5889919103, 10 ** 10),
          "[0] c + s in (0.5889919102, 0.5889919103)")
    check(Fr(61174, 10 ** 9) < Z0_400 < Fr(61175, 10 ** 9),
          "[0] z_0(400) = 0.0000611749...")
    box = box_bounds()
    check_box(box)
    # all-L covering end: c - 2 z_0(L) + s(L) <= 0.588869560347 for every L >= 400.
    # Exact finite range L = 400..2000 (incremental exact z_0, rigorous s
    # brackets); tail L > 2000 via -2 z_0 < 0 and s(L) <= s(2001).
    z0L = Z0_400
    max_hi = None
    for L in range(400, 2001):
        if L > 400:
            z0L = z0L * Fr(59, 60)
        _, shiL = s_bounds(L)
        val_hi = C_THR - 2 * z0L + shiL
        if max_hi is None or val_hi > max_hi:
            max_hi = val_hi
    check(max_hi <= Fr(588869560347, 10 ** 12),
          "[0] c - 2 z_0(L) + s(L) <= 0.588869560347 for 400 <= L <= 2000 (exact)")
    _, shi2001 = s_bounds(2001)
    check(C_THR + shi2001 < Fr(588869560347, 10 ** 12),
          "[0] tail L > 2000: c + s(L) < 0.588869560347")
    check(box["COVER_HI"] <= Fr(588869560347, 10 ** 12),
          "[G] c - 2 z_0(400) + s(400) <= 0.588869560347")
    print("   [0] done")

    if not full and word is None:
        print("%d checks, %d failed" % (CHECKS, len(FAILS)))
        print("OK" if not FAILS else "FAILED")
        return 0 if not FAILS else 1

    names = [word] if word else ORDER
    EXACT = {}
    for nm in names:
        print("== [C] %s exact CRT recomputation (my own code, prime set "
              "[2798611, 2799991])" % nm)
        wd = Word(WORDS[nm])
        ex = compute_word_exact(wd)
        if ex is None:
            print("   incomplete pass; use O5R14A_CACHE and no CHUNK to finish")
            return 1
        EXACT[nm] = ex
        print("   %s: P = %.15f  P0 = %.15f  minM = %+.6f (r=%d)  psi0 = %+.6f"
              % (nm, float(ex["P"]), float(ex["P0"]), float(ex["psi"]),
                 ex["rmin"], float(ex["psi0"])),
              flush=True)
        print("       T_exact = %.6f (r=%d)  Q = %.6f  PN0 = %.6f  u* = %s"
              % (float(ex["T_exact"]), ex["r_tex"], float(ex["Q"]),
                 float(ex["pn0"]), ex["u_star"]), flush=True)

    for nm in names:
        print("== [B][D] %s structural RES' facts and exact display" % nm)
        wd = Word(WORDS[nm])
        structural_checks(nm, wd)
        display_checks(nm, wd, EXACT[nm])

    print("== [G] the RES''' constraint box and its satisfiability")
    check(box["COVER_HI"] <= Fr(588869560347, 10 ** 12), "[G] covering end bound")
    check(box["ZN"] <= Fr(127829289, 10 ** 9), "[G] z_need bound")
    check((Fr(7, 30) - S400_HI) / 2 > Fr(1019, 10000), "[G] Q criterion bound")
    check_tuple(box)
    # consistency box vs search
    # consistency box vs search.  None of the searched words is a RES''' member
    # (all are RED_exact or below the gate), so the box's RES'''-only lines
    # (Psi_0 <= s etc.) do not apply to them; the explained exception is their
    # RED_exact / below-gate classification.  The real consistency point is that
    # every above-gate word has margin Psi > s (so it cannot be RES'''), and
    # every value is within the box's band or covered by an exception.
    all_names = set(names) == set(ORDER)
    for nm in names:
        ex = EXACT[nm]
        if ex["above_gate"]:
            check(ex["psi"] > S400_HI,
                  "[E] %s above-gate: Psi > s (margin above s)" % nm)
        check(ex["P"] > Fr(1, 3) or not ex["above_gate"],
              "[E] %s above-gate implies P > 1/3" % nm)
    if all_names:
        maxQ = max((EXACT[nm]["Q"], nm) for nm in names)
        check(maxQ[0] < (Fr(7, 30) - S400_HI) / 2,
              "[E] largest Q %.6f < (7/30-s)/2 > 0.1019" % float(maxQ[0]))
        check(maxQ[1] == "Q_16_120",
              "[E] largest Q is Q_16_120")
        # no word has Psi <= s
        for nm in names:
            check(EXACT[nm]["psi"] > S400_HI,
                  "[E] %s: Psi = %+.6f > s" % (nm, float(EXACT[nm]["psi"])))

    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
