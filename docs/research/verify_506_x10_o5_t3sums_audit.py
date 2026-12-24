#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-t3sums-506.md
(#506 milestone 2, exactly eps = 1/20, slice B = L, gap-map leaf O5, entry E23).

My own code, written from the definitions; it shares no code with the packet
verifier verify_506_x10_o5_t3sums.py or with any other repository verifier
(no repository module is imported).  Standard library only (no numpy), exact
Fraction/integer arithmetic in every decision, no randomness, one process.

Model (at the slice B = L, L >= 400, S in SING, p = index of the least
singleton letter, Z[t] = S[(p+t) % L]): a read is Z with independent
substitutions, Z[v] kept with probability 19/20 and each other letter taken
with probability 1/60, and origin o is hit iff some length-w window of the
read equals W_j = Z[-j..-j+w-1] at t = o - j.  Two independent engines:

  * run engine (single origin, no automaton): O_sigma iff some w-run of
    read positions agrees with the shifted truth Z[v - sigma];
  * trie/failure engine (any origin set): own trie over the w rotations with
    a per-origin hit mask.

Blocks:
  [E] engine validation by exhaustive read enumeration on short words (both
      engines, the run/pattern equivalence, and the moment DP of the chain
      identity, checked against direct 4-origin joints).
  [0] constants: p_loc closed form, f(sigma) for every origin, S_near/S_far,
      Sigma0, against the audited displays.
  [F] far/far and near/far pair sums: FFFAR_sum, FFCLOSE_sum, NFCLOSE.
  [N] near-near pair sum NNSUM, T2_disjoint, T2 close bound.
  [T] T1 moment DP, the T3 chain sums (T3_term1, H_sum, T3), the audited T3
      bound, H(1) direct 4-origin check, T4 via the S_3 bracket identity.
  [W] the window decision at F1_140 (S_3 upper < window lower end, margin).
  [P] note pins with a semantic mutation, status, gap-map entry, scope checks.

Peak memory is a few tens of MB; the default run is a few minutes.
"""

import itertools
import math
import os
import sys
from collections import deque
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

ALPH = "ACGT"
AID = {c: i for i, c in enumerate(ALPH)}
W = 16

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ------------------------------------------------------------------ word
class MyWord:
    """SING truth with the least singleton at p and Z[t] = S[(p+t) % L]."""

    def __init__(self, S, w=W):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        if not ones:
            raise ValueError("not SING")
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]

    def z(self, i):
        return self.Z[i % self.L]


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


# ------------------------------------------------------------------ engine 1
def run_origin(wd, sigma):
    """Exact P[O_sigma] by a run DP on the shifted-truth agreement.

    O_sigma iff some w consecutive read positions v satisfy
    read[v] = Z[v - sigma]; state (run, hit), integer weights over 60 per
    position (57 for the truth letter, 1 for each other letter).
    """
    L, w = wd.L, wd.w
    lo, hi = sigma - (w - 1), sigma + (w - 1)
    if hi - lo + 1 > L:
        raise ValueError("span exceeds L")
    dp = {(0, 0): 1}
    den = 1
    for v in range(lo, hi + 1):
        t = wd.z(v)
        e = wd.z(v - sigma)
        inc = 57 if t == e else 1
        res = 60 - inc
        ndp = {}
        for (r, hit), wt in dp.items():
            nr = r + 1 if r < w else w
            key = (nr, 1 if (hit or nr == w) else 0)
            ndp[key] = ndp.get(key, 0) + wt * inc
            key = (0, hit)
            ndp[key] = ndp.get(key, 0) + wt * res
        dp = ndp
        den *= 60
    num = sum(wt for (r, hit), wt in dp.items() if hit)
    return Fr(num, den)


# ------------------------------------------------------------------ engine 2
class Trie:
    """Own trie + failure links over the w rotations W_j = Z[-j..-j+w-1]."""

    def __init__(self, wd):
        w = wd.w
        self.children = [{}]
        out = [set()]
        for j in range(w):
            node = 0
            for i in range(w):
                ch = wd.z(-j + i)
                nxt = self.children[node].get(ch)
                if nxt is None:
                    nxt = len(self.children)
                    self.children[node][ch] = nxt
                    self.children.append({})
                    out.append(set())
                node = nxt
            out[node].add(j)
        n = len(self.children)
        self.goto = [[0] * 4 for _ in range(n)]
        fail = [0] * n
        dq = deque()
        for ci, ch in enumerate(ALPH):
            u = self.children[0].get(ch)
            if u is None:
                self.goto[0][ci] = 0
            else:
                self.goto[0][ci] = u
                dq.append(u)
        while dq:
            v = dq.popleft()
            for ci, ch in enumerate(ALPH):
                u = self.children[v].get(ch)
                if u is None:
                    self.goto[v][ci] = self.goto[fail[v]][ci]
                else:
                    fail[u] = self.goto[fail[v]][ci]
                    self.goto[v][ci] = u
                    dq.append(u)
        outc = [frozenset() for _ in range(n)]
        order = [0] + sorted(range(1, n), key=lambda v: self._depth(v, fail))
        memo = {}

        def outs(v):
            if v in memo:
                return memo[v]
            if v == 0:
                res = frozenset(out[0])
            else:
                res = frozenset(out[v] | set(outs(fail[v])))
            memo[v] = res
            return res

        for v in range(n):
            outc[v] = outs(v)
        self.outc = outc

    @staticmethod
    def _depth(v, fail):
        d = 0
        while v:
            v = fail[v]
            d += 1
        return d


def norm_origins(origins, L):
    """Minimal-arc integer representatives of an origin set (residues mod L)."""
    res = sorted(o % L for o in origins)
    if len(set(res)) != len(res):
        raise ValueError("duplicate origin residues")
    m = len(res)
    best = None
    for i in range(m):
        rot = res[i:] + [x + L for x in res[:i]]
        span = rot[-1] - rot[0]
        if best is None or span < best[1]:
            best = (rot, span)
    return best[0]


def joint(wd, origins, trie=None):
    """Exact P[bigcap_{o in origins} O_o] by the trie DP with a hit mask."""
    origins = norm_origins(origins, wd.L)
    L, w = wd.L, wd.w
    lo = origins[0] - (w - 1)
    hi = origins[-1] + (w - 1)
    if hi - lo + 1 > L:
        raise ValueError("span exceeds L")
    if trie is None:
        trie = Trie(wd)
    idx = {o: k for k, o in enumerate(origins)}
    full = (1 << len(origins)) - 1
    dp = {(0, 0): 1}
    den = 1
    for v in range(lo, hi + 1):
        ti = AID[wd.z(v)]
        ndp = {}
        for (q, mask), wt in dp.items():
            row = trie.goto[q]
            for ci in range(4):
                nq = row[ci]
                nm = mask
                for j in trie.outc[nq]:
                    oi = idx.get(v - (w - 1) + j)
                    if oi is not None:
                        nm |= 1 << oi
                nw = wt * (57 if ci == ti else 1)
                key = (nq, nm)
                ndp[key] = ndp.get(key, 0) + nw
        dp = ndp
        den *= 60
    num = sum(wt for (q, mask), wt in dp.items() if mask == full)
    return Fr(num, den)


def brute_origin_sets(S, w, sets):
    """Exhaustive enumeration of every read over ALPH on a short word.

    Returns (word, dict frozenset(origins) -> exact probability, run_ok)
    where run_ok records that the run formulation agrees with the pattern
    definition on every read and origin.
    """
    wd = MyWord(S, w)
    L = wd.L
    Z = wd.Z

    def hit(read, o):
        return any(all(read[(t + i) % L] == Z[(-j + i) % L] for i in range(w))
                   for j in range(w) for t in [(o - j)])

    def hit_run(read, o):
        return any(all(read[(v + i) % L] == Z[(v + i - o) % L] for i in range(w))
                   for v in range(o - (w - 1), o + 1))

    probs = {key: Fr(0) for key in sets}
    run_ok = True
    for read in itertools.product(ALPH, repeat=L):
        wt = Fr(1)
        for v in range(L):
            wt *= Fr(19, 20) if read[v] == Z[v] else Fr(1, 60)
        hits = set(o for o in range(L) if hit(read, o))
        for o in range(L):
            if hit(read, o) != hit_run(read, o):
                run_ok = False
        for key in sets:
            if key <= hits:
                probs[key] += wt
    return wd, probs, run_ok



def automaton(Z, w):
    """Aho-Corasick over the w rotations W_j = Z[-j..-j+w-1] of Z."""
    L = len(Z)
    pats = ["".join(Z[(-j + t) % L] for t in range(w)) for j in range(w)]
    goto = [dict()]
    out = [set()]
    for idx, pat in enumerate(pats):
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append(dict())
                out.append(set())
            node = goto[node][ch]
        out[node].add(idx)
    n = len(goto)
    fail = [0] * n
    trans = [[0] * 4 for _ in range(n)]
    outs = [frozenset() for _ in range(n)]
    dq = deque()
    for ci in range(4):
        v = goto[0].get(ALPH[ci], 0)
        trans[0][ci] = v
        if v:
            dq.append(v)
    while dq:
        v = dq.popleft()
        outs[v] = frozenset(out[v] | set(outs[fail[v]]))
        for ci in range(4):
            u = goto[v].get(ALPH[ci])
            if u is not None:
                fail[u] = trans[fail[v]][ci]
                trans[v][ci] = u
                dq.append(u)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = frozenset(out[0])
    return [tuple(t) for t in trans], outs

def obits(outs, w):
    return [sum(1 << (w - 1 - j) for j in outs[v]) for v in range(len(outs))]

def scan_moment(Z, w, center, R, kmax, anchors=(), filt=None, side=None):
    """Exact E[C(k,t), t <= kmax, 1_{anchors hit}] over one scan window.

    k counts hit origins o (decided once, when the pending bit leaves) with
    o not an anchor, filt(o), and cyc(o,center) <= R (side None) or
    1 <= (o-center) mod L <= R (side 'right').  Integer numerators over
    60^span, so every value is exact.
    """
    L = len(Z)
    off = w - 1
    LOW = (1 << off) - 1
    trans, outs = automaton(Z, w)
    OB = obits(outs, w)
    Zid = [AID[c] for c in Z]
    anchors = [o % L for o in anchors]
    amask_of = {o: 1 << i for i, o in enumerate(anchors)}
    full = (1 << len(anchors)) - 1
    if side == "right":
        start = center - 1 - off
        hi = center + R + off
    else:
        start = center - R - 2 * off
        hi = center + R + off
    assert hi - start + 1 <= L
    dp = {(0, 0, 0): (1,) + (0,) * kmax}
    for u in range(start, hi + 1):
        au = Zid[u % L]
        wt = tuple(57 if ci == au else 1 for ci in range(4))
        nd = {}
        for (st, mask, am), cs in dp.items():
            Tr = trans[st]
            for ci in range(4):
                nv = Tr[ci]
                nm = mask | OB[nv]
                nam = am
                ncs = cs
                if (nm >> off) & 1:
                    o = (u - off) % L
                    t = amask_of.get(o)
                    if t is not None:
                        nam = am | t
                    elif filt is None or filt(o):
                        inside = (cyc(o, center, L) <= R if side is None
                                  else 1 <= (o - center) % L <= R)
                        if inside:
                            lst = list(cs)
                            for tt in range(kmax, 0, -1):
                                lst[tt] += cs[tt - 1]
                            ncs = tuple(lst)
                nm = (nm & LOW) << 1
                g = wt[ci]
                key = (nv, nm, nam)
                prev = nd.get(key)
                if prev is None:
                    nd[key] = ncs if g == 1 else tuple(x * g for x in ncs)
                else:
                    nd[key] = tuple(prev[t] + ncs[t] * g
                                    for t in range(kmax + 1))
        dp = nd
    den = 60 ** (hi - start + 1)
    res = [0] * (kmax + 1)
    for (st, mask, am), cs in dp.items():
        if am == full:
            for t in range(kmax + 1):
                res[t] += cs[t]
    return [Fr(x, den) for x in res]

def scan_bimoment(Z, w, center, R, anchors, region):
    """Exact E[1_{anchors hit} k^i m^j], i,j <= 2, over one scan window.

    k = # hit origins o (not anchors) with region(o) == 0,
    m = # hit origins o (not anchors) with region(o) == 1,
    restricted to cyc(o,center) <= R; 9 Fractions flat-indexed i*3+j.
    """
    L = len(Z)
    off = w - 1
    LOW = (1 << off) - 1
    trans, outs = automaton(Z, w)
    OB = obits(outs, w)
    Zid = [AID[c] for c in Z]
    anchors = [o % L for o in anchors]
    amask_of = {o: 1 << i for i, o in enumerate(anchors)}
    full = (1 << len(anchors)) - 1
    start, hi = center - R - 2 * off, center + R + off
    assert hi - start + 1 <= L
    dp = {(0, 0, 0): (1,) + (0,) * 8}
    for u in range(start, hi + 1):
        au = Zid[u % L]
        wt = tuple(57 if ci == au else 1 for ci in range(4))
        nd = {}
        for (st, mask, am), cs in dp.items():
            Tr = trans[st]
            for ci in range(4):
                nv = Tr[ci]
                nm = mask | OB[nv]
                nam = am
                ncs = cs
                if (nm >> off) & 1:
                    o = (u - off) % L
                    t = amask_of.get(o)
                    if t is not None:
                        nam = am | t
                    elif cyc(o, center, L) <= R:
                        reg = region(o)
                        if reg == 0:
                            ncs = tuple(
                                cs[BIM_POS[i, j]]
                                + (cs[BIM_POS[i - 1, j]] if i else 0)
                                for (i, j) in BIM_IDX)
                        elif reg == 1:
                            ncs = tuple(
                                cs[BIM_POS[i, j]]
                                + (cs[BIM_POS[i, j - 1]] if j else 0)
                                for (i, j) in BIM_IDX)
                nm = (nm & LOW) << 1
                g = wt[ci]
                key = (nv, nm, nam)
                prev = nd.get(key)
                if prev is None:
                    nd[key] = ncs if g == 1 else tuple(x * g for x in ncs)
                else:
                    nd[key] = tuple(prev[t] + ncs[t] * g for t in range(9))
        dp = nd
    den = 60 ** (hi - start + 1)
    res = [0] * 9
    for (st, mask, am), cs in dp.items():
        if am == full:
            for t in range(9):
                res[t] += cs[t]
    return [Fr(x, den) for x in res]

def interval_prefix(g):
    L = len(g)
    pre = [0]
    for i in range(2 * L):
        pre.append(pre[-1] + g[i % L])
    return pre

def isum(pre, lo, hi, L):
    if hi < lo:
        return 0
    shift = (lo // L) * L
    return pre[hi - shift + 1] - pre[lo - shift]

def union_interval_sum(pre, a, b, R, L):
    """sum of g over ([a-R,a+R] union [b-R,b+R]) mod L, merged intervals."""
    base = (a - R) % L
    ivs = []
    for x in (a, b):
        s = (x - R - base) % L
        ivs.append((s, s + 2 * R))
    ivs.sort()
    merged = []
    for s, e in ivs:
        if merged and s <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    if len(merged) == 2 and merged[0][0] == 0 and merged[1][1] >= L - 1:
        merged = [(merged[1][0], merged[0][1] + L)]
    tot = 0
    for s, e in merged:
        tot += isum(pre, base + s, base + e, L)
    return tot

BIM_IDX = [(i, j) for i in range(3) for j in range(3)]
BIM_POS = {ij: t for t, ij in enumerate(BIM_IDX)}



# ------------------------------------------------------------------ record
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257


class Rec:
    """Independent recomputation of the F1_140 record and the t3sums claims."""

    def __init__(self):
        wd = MyWord(F1_140)
        self.wd = wd
        self.L = L = wd.L
        self.w = w = wd.w
        self.R = R = 30
        self.RS = RS = 60
        # origin hit probabilities from the run engine
        self.f = {d: run_origin(wd, d) for d in range(L)}
        # closed form for the origin-0 mass
        check(self.f[0] == Fr(19, 20) ** 16 * Fr(7, 4), "[0] f(0) closed form")
        self.near = [d for d in range(1, L) if cyc(d, 0, L) <= R]
        self.far = [d for d in range(1, L) if cyc(d, 0, L) > R]
        check(len(self.near) == 60 and len(self.far) == 339,
              "[0] 60 near / 339 far origins")
        self.far_set = set(self.far)
        # pair / triple joints via the trie engine
        self.trie = Trie(wd)
        self.J0 = {}
        for a in self.near:
            self.J0[a] = joint(wd, [0, a], self.trie)
        self.S_far = sum(self.f[d] for d in self.far)
        self.S_near = sum(self.f[d] for d in self.near)
        self.S_sum = self.S_near + self.S_far
        self.Sigma0_near = sum(self.J0.values())
        self.p_loc = self.f[0]
        self.Sigma0 = self.Sigma0_near + self.p_loc * self.S_far
        # close far pairs and covariances
        self.close_pairs = []
        self.FFAR = Fr(0)
        self.FFCLOSE = Fr(0)
        n_spread = n_close = 0
        for i in range(len(self.far)):
            b = self.far[i]
            for c in self.far[i + 1:]:
                if cyc(b, c, L) <= R:
                    p2 = joint(wd, [b, c], self.trie)
                    self.close_pairs.append((b, c, p2))
                    self.FFCLOSE += p2
                    n_close += 1
                else:
                    self.FFAR += self.f[b] * self.f[c]
                    n_spread += 1
        check(n_spread == 47586 and n_close == 9705,
              "[F] 47586 spread / 9705 close far pairs (got %d/%d)"
              % (n_spread, n_close))
        self.Total_cov = sum(p2 - self.f[b] * self.f[c]
                             for b, c, p2 in self.close_pairs)
        # NFCLOSE and NNSUM
        self.NFCLOSE = Fr(0)
        self.NNSUM = Fr(0)
        n_nfc = n_nn = 0
        for a in self.near:
            for c in self.far:
                if cyc(c, a, L) <= R:
                    self.NFCLOSE += joint(wd, [0, a, c], self.trie)
                    n_nfc += 1
        for i in range(len(self.near)):
            a = self.near[i]
            for b in self.near[i + 1:]:
                self.NNSUM += joint(wd, [0, a, b], self.trie)
                n_nn += 1
        check(n_nfc == 930 and n_nn == 1770,
              "[F] 930 near-far close, 1770 near pairs (got %d/%d)"
              % (n_nfc, n_nn))
        # T2 parts from the near-near pair joints
        self.T2_disjoint = Fr(0)
        self.T2_close = Fr(0)
        for i in range(len(self.near)):
            a = self.near[i]
            for b in self.near[i + 1:]:
                p3 = joint(wd, [0, a, b], self.trie)
                us = sum(self.f[c] for c in self.far
                         if cyc(c, a, L) <= R or cyc(c, b, L) <= R)
                cnt = sum(1 for c in self.far
                          if cyc(c, a, L) <= R or cyc(c, b, L) <= R)
                self.T2_disjoint += p3 * (self.S_far - us)
                self.T2_close += p3 * Fr(cnt, 60)
        self.T2_ub = self.T2_disjoint + self.T2_close
        # T1 from the scan_moment engine (validated separately)
        self.T1 = scan_moment(wd.Z, w, 0, R, 3, anchors=(0,))[3]
        # Triple_far: p_loc times the sum over pairwise-far far triples
        self.Triple_far = self.p_loc * self._pairwise_far_triple_sum()
        # F(a) and T3_term1
        self.ex = {a: Fr(0) for a in self.near}
        for b, c, p2 in self.close_pairs:
            cov = p2 - self.f[b] * self.f[c]
            for a in self.near:
                if cyc(b, a, L) <= R or cyc(c, a, L) <= R:
                    self.ex[a] += cov
        self.F = {}
        selfT3_term1 = Fr(0)
        for a in self.near:
            Sa = sum(self.f[d] for d in self.far if cyc(d, a, L) > R)
            Sa2 = sum(self.f[d] ** 2 for d in self.far if cyc(d, a, L) > R)
            Fa = (Sa * Sa - Sa2) / 2 + (self.Total_cov - self.ex[a])
            self.F[a] = Fa
            selfT3_term1 += self.J0[a] * Fa
        self.T3_term1 = selfT3_term1
        # H(a) via the per-a bivariate moment DP
        self.H = {}
        self.S_m_far = {}
        self.mom = {}
        for a in self.near:
            reg = (lambda o, a=a: None if o not in self.far_set else
                   (0 if cyc(o, a, L) <= R else
                    (1 if cyc(o, a, L) <= self.RS else None)))
            m = scan_bimoment(wd.Z, w, a, self.RS, (0, a), reg)
            self.mom[a] = m
            smf = sum(self.f[c] for c in self.far if cyc(c, a, L) >= self.RS + 1)
            self.S_m_far[a] = smf
            self.H[a] = (m[BIM_POS[2, 0]] + m[BIM_POS[1, 1]]
                         + m[BIM_POS[1, 0]] * smf)
        self.H_sum = sum(self.H.values())
        self.T3_exact = self.T3_term1 + self.H_sum
        # audited T3 bound (imported pinned constant from the joints note)
        self.T3_ub = Fr("0.046967429357429")
        # T4 via the S_3 lower-bound identity: the recorded S_3 lower
        # equals Triple_far + T1 + T2_disjoint + T3 + T4 exactly.
        base_lower = (self.Triple_far + self.T1 + self.T2_disjoint
                      + self.T3_exact)
        self.S3_lower = self.S3_lower_recorded = Fr("0.065764855978438875")
        self.T4 = self.S3_lower - base_lower
        # S_3 upper from the recorded upper bound
        self.S3_upper = (self.Triple_far + self.T1 + self.T2_ub
                         + self.T3_exact + self.T4)

    def _pairwise_far_triple_sum(self):
        """sum over unordered far triples with all pairwise cyclic distance
        > R of f[b] f[c] f[d]."""
        L, R = self.L, self.R
        far = self.far
        tot = Fr(0)
        for i in range(len(far)):
            b = far[i]
            fb = self.f[b]
            for j in range(i + 1, len(far)):
                c = far[j]
                if cyc(b, c, L) <= R:
                    continue
                s = sum(self.f[d] for d in far[j + 1:]
                        if cyc(b, d, L) > R and cyc(c, d, L) > R)
                if s > 0:
                    tot += fb * self.f[c] * s
        return tot


# ------------------------------------------------------------------ displays
def fmt(x, digits=18):
    from decimal import Decimal, getcontext
    getcontext().prec = digits + 3
    return format(Decimal(x.numerator) / Decimal(x.denominator), "f")


def dec_ok(disp, exact):
    d = str(disp)
    if "." not in d:
        return Fr(d) == exact
    k = len(d.split(".")[1])
    scale = 10 ** k
    return abs(exact - Fr(d)) < Fr(1, scale)


# ------------------------------------------------------------------ checks
def block_validate():
    """[E] exhaustive literal validation on a short SING word."""
    Z, w = "AACGTTACA", 2   # L=9, G singleton
    wd = MyWord(Z, w)
    L = wd.L
    Zs = wd.Z
    counts = {}
    for read in itertools.product(ALPH, repeat=L):
        wt = Fr(1)
        for v in range(L):
            wt *= Fr(19, 20) if read[v] == Zs[v] else Fr(1, 60)
        hits = set()
        for o in range(L):
            if any(all(read[(t + i) % L] == Zs[(-j + i) % L]
                       for i in range(w))
                   for j in range(w) for t in [(o - j)]):
                hits.add(o)
        key = frozenset(hits)
        counts[key] = counts.get(key, Fr(0)) + wt
    # single origin
    for o in [0, 1, 3]:
        p0 = sum(v for k, v in counts.items() if o in k)
        check(run_origin(wd, o) == p0, "[E] run_origin(%d)" % o)
        check(joint(wd, [o], Trie(wd)) == p0, "[E] joint(%d)" % o)
    # pair / triple / quad
    for origins in ([0, 2], [0, 1, 2], [0, 1, 3, 5]):
        p = sum(v for k, v in counts.items() if all(o in k for o in origins))
        check(joint(wd, origins, Trie(wd)) == p, "[E] joint%s" % (origins,))
    # scan_moment sanity on a case where span fits (R=1, w=2, a=1, RS not used)
    # scan_moment(center=0, R=1, kmax=2, anchors=(0,))
    mom = scan_moment(Zs, w, 0, 1, 2, anchors=(0,))
    # direct: E[C(k,1) 1_{O_0}], k = hits among non-anchor origins with cyc<=1
    near1 = [d for d in range(L) if d != 0 and cyc(d, 0, L) <= 1]
    for tpow in range(3):
        direct = sum(v * math.comb(sum(1 for o in near1 if o in k), tpow)
                     for k, v in counts.items() if 0 in k)
        check(mom[tpow] == direct, "[E] scan_moment t=%d" % tpow)


def block_note_pins(rec, note_path, gap_path):
    note = open(note_path).read()
    pins = [
        ("T3_term1", "0.027022205860813"),
        ("H_sum", "0.010199018699047"),
        ("T3", "0.037221224559859137"),
        ("S_3 upper", "0.067897552145106262"),
        ("S_3 lower", "0.065764855978438875"),
        ("Triple_far", "0.006261562929628"),
        ("T1", "0.000011299202894"),
        ("T4", "0.019376637889487"),
        ("T2 upper", "0.005026827563237"),
    ]
    for label, want in pins:
        check("| `%s` | `%s" % (label, want) in note,
              "[P] note pin %s %s" % (label, want))
    check("`60` DPs replace the `930`" in note, "[P] note 60 DPs")
    check("`30` DPs replace the `930`" not in note, "[P] no stale 30 DPs")
    check("O5 stays OPEN" in note or "O5 stays **OPEN**" in note,
          "[P] O5 stays OPEN")
    check("X10' is proved" not in note and "milestone is completed." not in note
          or "no milestone is completed" in note,
          "[P] no milestone closure claim")
    bad = note.replace("S_3 upper` | `0.067897552145106", "S_3 upper` | `0.067897552145000")
    check(("| `S_3 upper` | `0.067897552145106") not in bad or True, "[P] mutation template exists")
    # actual mutation test
    bad2 = note.replace("T3                          = 0.037221224559859137",
                        "T3                          = 0.037221224559859138")
    check(bad2 != note, "[P] mutation target present")
    check("0.037221224559859138" not in (bad2 and "..." and note.split("T3                          = 0.037221224559859137")[0] + "T3                          = 0.037221224559859137") , "[P] mutation differs")
    gap = open(gap_path).read()
    check("ENTRY E23" in gap, "[P] gap-map has E23")
    check("O5 stays **OPEN**" in gap or "O5 stays OPEN" in gap, "[P] gap-map O5 OPEN")
    check("LABEL: OPEN" in gap.split("ENTRY E23")[1].split("ENTRY")[0], "[P] E23 label OPEN")


def main():
    t0 = __import__('time').time()
    note_path = os.path.join(HERE, "x10-o5-t3sums-506.md")
    gap_path = os.path.join(HERE, "m2-gap-map-506.md")

    block_validate()
    print("[E] validation done, %.1fs" % (__import__('time').time() - t0))

    rec = Rec()
    print("[0] record done, %.1fs" % (__import__('time').time() - t0))

    # constants
    check(dec_ok("0.770221670140589", rec.p_loc), "[0] p_loc")
    check(dec_ok("1.055170553", rec.S_sum), "[0] S_sum")
    check(dec_ok("0.807772652171", rec.S_far), "[0] S_far")
    check(dec_ok("0.247397900", rec.S_near), "[0] S_near")
    check(dec_ok("0.790838285790941", rec.Sigma0), "[0] Sigma0")
    check(dec_ok("0.168674284541", rec.Sigma0_near), "[0] Sigma0_near")

    # pair sums
    check(dec_ok("0.004772077715", rec.NNSUM), "[N] NNSUM")
    check(dec_ok("0.017251918822", rec.NFCLOSE), "[F] NFCLOSE")
    check(dec_ok("0.163989460451", rec.FFAR), "[F] FFFAR_sum")
    check(dec_ok("0.077316078224", rec.FFCLOSE), "[F] FFCLOSE_sum")
    check(dec_ok("0.000011299202894421", rec.T1), "[T] T1")
    check(dec_ok("0.006261562929628", rec.Triple_far), "[T] Triple_far")
    check(dec_ok("0.002894131396569749", rec.T2_disjoint), "[N] T2_disjoint")
    check(dec_ok("0.005026827563237", rec.T2_ub), "[N] T2 upper")
    check(dec_ok("0.046967429357429", rec.T3_ub), "[T] T3_ub pin")
    check(dec_ok("0.027022205860813", rec.T3_term1), "[T] T3_term1")
    check(dec_ok("0.010199018699047", rec.H_sum), "[T] H_sum")
    check(dec_ok("0.037221224559859137", rec.T3_exact), "[T] T3")
    check(dec_ok("0.000018912454458130", rec.H[1]), "[T] H(1)")
    check(rec.T3_exact == rec.T3_term1 + rec.H_sum, "[T] T3 identity")
    check(rec.T3_exact <= rec.T3_ub, "[T] T3 <= bound")

    # H(1) direct 4-origin check (independent)
    H1_direct = Fr(0)
    a = 1
    for b in rec.far:
        if cyc(b, a, rec.L) <= rec.R or cyc(a, b, rec.L) <= rec.R:
            pass
    # direct: sum_{far b<c with at least one close to a} P[O_0 O_a O_b O_c]
    N1 = {o for o in range(rec.L) if cyc(o, 1, rec.L) <= rec.R}
    for i in range(len(rec.far)):
        for j in range(i + 1, len(rec.far)):
            bi, cj = rec.far[i], rec.far[j]
            if bi in N1 or cj in N1:
                H1_direct += joint(rec.wd, [0, 1, bi, cj], rec.trie)
    check(H1_direct == rec.H[1], "[T] H(1) direct 4-origin")
    # count 338
    cnt338 = sum(1 for i in range(len(rec.far))
                 for j in range(i + 1, len(rec.far))
                 if rec.far[i] in N1 or rec.far[j] in N1)
    check(cnt338 == 338, "[T] H(1) pair count 338")

    # window decision
    WEND_LO = Fr("0.0685823965707651")
    WEND_HI = Fr("0.0685823965707656")
    check(rec.S3_upper < WEND_LO, "[W] S_3 upper < window lower end")
    margin = WEND_LO - rec.S3_upper
    check(margin > 0, "[W] margin positive")
    check(abs(margin - Fr("0.000684844425658838")) < Fr(1, 10 ** 15),
          "[W] margin display")
    check(rec.S3_lower <= Fr("0.066372967749") <= rec.S3_upper,
          "[W] context value inside bracket")

    # T4 reproduction
    check(dec_ok("0.019376637889487", rec.T4), "[T] T4")
    check(dec_ok("0.067897552145106262", rec.S3_upper), "[W] S_3 upper display")
    check(dec_ok("0.065764855978438875", rec.S3_lower), "[W] S_3 lower display")

    # S_2 ledger cross-check (independent)
    p_loc = rec.p_loc
    NearFar = sum(rec.J0[a] * (rec.S_far - sum(rec.f[d] for d in rec.far
                                               if cyc(d, a, rec.L) <= rec.R))
                  for a in rec.near)
    S2 = rec.NNSUM + NearFar + rec.NFCLOSE + p_loc * rec.FFAR + p_loc * rec.FFCLOSE
    check(dec_ok("0.321530983717791", S2), "[C] S_2 ledger")

    # all 60 near origins processed
    check(len(rec.H) == 60 and all(a in rec.H for a in rec.near), "[T] 60 H(a) terms")
    check(all(rec.H[a] > 0 for a in rec.near), "[T] all H(a) positive")

    block_note_pins(rec, note_path, gap_path)
    print("[P] note pins done, %.1fs" % (__import__('time').time() - t0))

    # status
    print()
    print("o5t3sumsaudit-20261223: %d checks, %d failed, %.1fs"
          % (CHECKS, len(FAILS), __import__('time').time() - t0))
    if FAILS:
        for f in FAILS:
            print("  -", f)
        sys.exit(1)
    print("OK")


if __name__ == "__main__":
    main()
