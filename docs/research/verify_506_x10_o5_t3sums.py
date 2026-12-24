#!/usr/bin/env python3
"""Exact verifier for x10-o5-t3sums-506.md
(#506 milestone 2, exactly eps = 1/20, slice B = L, gap-map leaf O5, entry E23).

The exact T3 chain sums at F1_140 (L = 400), by a batched moment DP: one
bivariate moment DP per near origin a accumulates

    H(a) = E[1_{O_0 O_a} (C(k,2) + k m)]  =  sum over far pairs {b,c} with
           at least one member close to a of P[O_0 O_a O_b O_c],

where k = far hits within cyclic distance 30 of a and m = the remaining far
hits, so T3 = sum_a [P(0,a) F(a) + H(a)] exactly.  The 930 near-far-close
pairs are batched inside the per-a DP (k m counts them), and the far part of
m factorizes exactly against the DP window.  The exact T3 then decides
S_3 < Window at F1_140 against the audited T2 upper bound.

Definitions (Z coordinates, w = 16, off = w - 1, read law: read[i] = Z[i] with
probability 19/20 and each other letter with probability 1/60, independently;
integer numerators over 60 per position):

  O_d    = "origin d is hit" = there is j in [0,w-1] with
           read[d+u] = Z[u] for all u in [-j, w-1-j],
  f(d)   = P[O_d],  P2(b,c) = P[O_b O_c],  p_loc = f(0),
  Near   = {d : 1 <= cyc(d,0) <= 30},  Far = {d : cyc(d,0) >= 31},
  N_near/N_far the hit counts among nonzero near/far origins on O_0,
  T1 = E[C(N_near,3) 1_{O_0}],  T2 = E[C(N_near,2) N_far 1_{O_0}],
  T3 = E[N_near C(N_far,2) 1_{O_0}],  T4 = E[C(N_far,3) 1_{O_0}] - Triple_far,
  S_3 = T1 + T2 + T3 + T4 + Triple_far,   Window = S_2 - K_req.

Blocks:
  [A] exhaustive validation on short words against the literal read law:
      hit_prob, joint_prob, scan_moment, scan_bimoment (anchors + regions),
      and the whole T3 chain identity T3 = sum_a [P(0,a) F(a) + H(a)];
  [B] F1_140 record: word, runs, exact masses, pair and triple joints, pinned
      against the audited displays;
  [C] the exact pair ledger, S_2, the exact T2 and T3 upper bounds and the
      reproduction of the audited T3 and T4 displays;
  [D] the batched chain moments: per-a identities against the single-region
      moment DP, H(a), the direct 4-origin validation of H(1), exact T3;
  [E] the window decision at F1_140, the exact S_3 bracket, robustness;
  [F] note pins by exact decimal strings and semantic mutations.

Standard library only (no numpy), exact integer/Fraction arithmetic, no
randomness, one process.
"""

import itertools
import math
import os
import sys
import time
from collections import deque
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

ALPH = "ACGT"
AID = {c: i for i, c in enumerate(ALPH)}

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


def dec_ok(disp, exact, direction="nearest"):
    """`disp` is `exact` at its printed precision (rounding/truncation)."""
    d = str(disp)
    if "." not in d:
        return Fr(d) == exact
    k = len(d.split(".")[1])
    scale = 10 ** k
    lo = Fr(math.floor(exact * scale), scale)
    hi = Fr(math.ceil(exact * scale), scale)
    v = Fr(d)
    if direction == "down":
        return v <= exact and exact - v < Fr(1, scale)
    if direction == "up":
        return v >= exact and v - exact < Fr(1, scale)
    return lo <= v <= hi and abs(exact - v) <= Fr(1, 2 * scale)


def dec_pin(disp, exact, tol=1):
    """The recorded display at its printed precision, at most `tol` ulp off."""
    d = str(disp)
    k = len(d.split(".")[1])
    return abs(exact - Fr(d)) <= Fr(tol, 10 ** k)


def cast(disp, exact):
    """The display is exact to within its own ulp (rounding *or* truncation)."""
    d = str(disp)
    k = len(d.split(".")[1])
    return abs(exact - Fr(d)) < Fr(1, 10 ** k)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def fmt(x, digits=18):
    getcontext().prec = digits + 3
    return format(Decimal(x.numerator) / Decimal(x.denominator), "f")


# --------------------------------------------------------------- automaton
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


# ----------------------------------------------------------- literal engines
def literal_origins(read, Z, w):
    L = len(Z)
    origins = set()
    for t in range(L):
        for j in range(w):
            if all(read[(t + u) % L] == Z[(-j + u) % L] for u in range(w)):
                origins.add((t + j) % L)
    return origins


def read_weight_num(read, Z):
    num = 1
    for i in range(len(Z)):
        num *= 57 if read[i] == Z[i] else 1
    return num


# ------------------------------------------------------- exact DP primitives
def hit_prob(Z, o, w):
    """Exact P[O_o] by a span DP forbidding the anchor alignment."""
    L = len(Z)
    trans, outs = automaton(Z, w)
    off = w - 1
    Zid = [AID[c] for c in Z]
    nst = len(trans)
    dp = [0] * nst
    dp[0] = 1
    for step in range(2 * w - 1):
        i = (o - off + step) % L
        a = Zid[i]
        jn = 2 * w - 2 - step
        ndp = [0] * nst
        for v in range(nst):
            base = dp[v]
            if base == 0:
                continue
            for c in range(4):
                nv = trans[v][c]
                if step >= off and jn in outs[nv]:
                    continue
                ndp[nv] += base * (57 if c == a else 1)
        dp = ndp
    return Fr(1) - Fr(sum(dp), 60 ** (2 * w - 1))


def norm_origins(origins, L):
    os2 = sorted([o % L for o in origins])
    best = os2
    best_span = os2[-1] - os2[0]
    for i in range(1, len(os2)):
        rot = os2[i:] + [x + L for x in os2[:i]]
        span = rot[-1] - rot[0]
        if span < best_span:
            best = rot
            best_span = span
    return best


def joint_prob(Z, origins, w):
    """Exact P[hit at every origin in origins] by a span mask DP."""
    L = len(Z)
    origins = norm_origins(origins, L)
    off = w - 1
    trans, outs = automaton(Z, w)
    Zid = [AID[c] for c in Z]
    k = len(origins)
    assert len(set(origins)) == k
    lo = min(origins) - off
    hi = max(origins) + off
    assert hi - lo + 1 <= L
    full = (1 << k) - 1
    dp = {(0, 0): 1}
    for zpos in range(lo, hi + 1):
        a = Zid[zpos % L]
        ww = zpos - off
        ndp = {}
        for (v, mask), base in dp.items():
            Tr = trans[v]
            for c in range(4):
                nv = Tr[c]
                nmask = mask
                if nmask != full:
                    O = outs[nv]
                    if O:
                        for idx, o in enumerate(origins):
                            if not (nmask >> idx) & 1:
                                j = o - ww
                                if 0 <= j < w and j in O:
                                    nmask |= 1 << idx
                key = (nv, nmask)
                ndp[key] = ndp.get(key, 0) + base * (57 if c == a else 1)
        dp = ndp
    tot = sum(val for (v, mask), val in dp.items() if mask == full)
    return Fr(tot, 60 ** (hi - lo + 1))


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


BIM_IDX = [(i, j) for i in range(3) for j in range(3)]
BIM_POS = {ij: t for t, ij in enumerate(BIM_IDX)}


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


# ------------------------------------------------------------------- blocks
def block_validate():
    """[A] exhaustive literal validation of every engine on short words."""
    for Z, w, R in [("ACGTACGT", 3, 0), ("AACGTTAC", 2, 2)]:
        L = len(Z)
        data = []
        for read in itertools.product(ALPH, repeat=L):
            data.append((read, read_weight_num(read, Z),
                         literal_origins(read, Z, w)))
        den = Fr(60) ** L
        for o in range(L):
            acc = sum((Fr(num, den) for read, num, org in data if o in org),
                      Fr(0))
            check(hit_prob(Z, o, w) == acc, "[A] %s f(%d) literal" % (Z, o))
        for origins in ([0, 1], [0, L - 1], [0, L // 2]):
            if max(origins) - min(origins) + 1 + 2 * (w - 1) > L:
                continue
            acc = sum((Fr(num, den) for read, num, org in data
                       if all(o in org for o in origins)), Fr(0))
            check(joint_prob(Z, origins, w) == acc,
                  "[A] %s joint %s literal" % (Z, origins))
        for center in range(L):
            for kmax in (1, 2):
                acc = [Fr(0)] * (kmax + 1)
                accr = [Fr(0)] * (kmax + 1)
                for read, num, org in data:
                    k = sum(1 for o in org if cyc(o, center, L) <= R)
                    kr = sum(1 for o in org if 1 <= (o - center) % L <= R)
                    for t in range(kmax + 1):
                        acc[t] += Fr(num * math.comb(k, t), den)
                        accr[t] += Fr(num * math.comb(kr, t), den)
                got = scan_moment(Z, w, center, R, kmax)
                check(got == acc, "[A] %s scan_moment %d %d"
                      % (Z, center, kmax))
                got = scan_moment(Z, w, center, R, kmax, side="right")
                check(got == accr, "[A] %s scan_moment right %d %d"
                      % (Z, center, kmax))
    # anchored bimoment with a region classifier, against literal enumeration
    Z, w, R, center, anchors = "AACGTTACA", 2, 2, 0, (0, 1, 2)
    L = len(Z)
    data = [(read, read_weight_num(read, Z), literal_origins(read, Z, w))
            for read in itertools.product(ALPH, repeat=L)]
    den = Fr(60) ** L
    aset = set(anchors)
    region = lambda o: (0 if o % 3 == 0 else (1 if o % 3 == 1 else None))
    acc = [Fr(0)] * 9
    for read, num, org in data:
        if not all(o in org for o in anchors):
            continue
        k = sum(1 for o in org if o not in aset and region(o) == 0
                and cyc(o, center, L) <= R)
        m = sum(1 for o in org if o not in aset and region(o) == 1
                and cyc(o, center, L) <= R)
        for i, j in BIM_IDX:
            acc[i * 3 + j] += Fr(num * math.comb(k, i) * math.comb(m, j), den)
    got = scan_bimoment(Z, w, center, R, anchors, region)
    check(got == acc, "[A] %s scan_bimoment anchored region literal" % Z)
    # the whole T3 chain identity on a small word against direct 4-origin joints
    Z, w, R, RS = "AACGTTACGTACGTTAC", 2, 2, 4
    L = len(Z)
    near = [d for d in range(1, L) if cyc(d, 0, L) <= R]
    far = [d for d in range(1, L) if cyc(d, 0, L) > R]
    fset = set(far)
    f = {d: hit_prob(Z, d, w) for d in range(L)}
    T3_direct = Fr(0)
    T3_chain = Fr(0)
    for a in near:
        if a > RS + 2 * (w - 1):
            continue  # anchor 0 lies left of the scan window for these a
        for bi in range(len(far)):
            for cj in range(bi + 1, len(far)):
                T3_direct += joint_prob(Z, [0, a, far[bi], far[cj]], w)
        F = Fr(0)
        far_a = [d for d in far if cyc(d, a, L) > R]
        for bi in range(len(far_a)):
            for cj in range(bi + 1, len(far_a)):
                F += joint_prob(Z, [far_a[bi], far_a[cj]], w)
        reg = lambda o, a=a: (None if o not in fset else
                             (0 if cyc(o, a, L) <= R else
                              (1 if cyc(o, a, L) <= RS else None)))
        mom = scan_bimoment(Z, w, a, RS, (0, a), reg)
        S_m_far = sum(f[c] for c in far if cyc(c, a, L) >= RS + 1)
        H = (mom[BIM_POS[2, 0]] + mom[BIM_POS[1, 1]]
             + mom[BIM_POS[1, 0]] * S_m_far)
        T3_chain += joint_prob(Z, [0, a], w) * F + H
    check(T3_direct == T3_chain,
          "[A] T3 chain identity on a small word (T3 = %.6e)" % float(T3_direct))
    check(T3_direct > 0, "[A] the small-word T3 is nonzero")


R_NEAR = 30
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257


class Rec:
    """The F1_140 record: Z frame, exact masses, pair joints, triple joints."""

    def __init__(self):
        S = F1_140
        self.L = L = len(S)
        p = S.index("C")
        self.Z = Z = [S[(p + t) % L] for t in range(L)]
        self.w = w = 16
        self.R = R = R_NEAR
        self.RS = RS = 60
        self.f = f = {}
        cache = {}
        for d in range(1, L):
            key = tuple(Z[(d - 15 + i) % L] for i in range(31))
            if key not in cache:
                cache[key] = hit_prob(Z, d, w)
            f[d] = cache[key]
        f[0] = hit_prob(Z, 0, w)
        self.p_loc = p_loc = f[0]
        self.near = near = [d for d in range(1, L) if cyc(d, 0, L) <= R]
        self.far = far = [d for d in range(1, L) if cyc(d, 0, L) > R]
        self.far_set = set(far)
        self.S_far = sum(f[d] for d in far)
        self.S_near = sum(f[d] for d in near)
        self.Sum = self.S_far + self.S_near
        # close far pairs, cached on the local word pattern
        self.close_far_pairs = []
        pcache = {}
        for bi in range(len(far)):
            b = far[bi]
            for cj in range(bi + 1, len(far)):
                c = far[cj]
                if cyc(b, c, L) <= R:
                    key = (c - b, tuple(Z[(b - 15 + i) % L]
                                       for i in range(c - b + 31)))
                    if key not in pcache:
                        pcache[key] = joint_prob(Z, [b, c], w)
                    self.close_far_pairs.append((b, c, pcache[key]))
        self.FFCLOSE_sum = sum(p2 for _, _, p2 in self.close_far_pairs)
        self.cov = {(b, c): p2 - f[b] * f[c]
                    for b, c, p2 in self.close_far_pairs}
        self.Total_cov = sum(self.cov.values())
        self.FFFAR_sum = sum(f[b] * f[c] for bi, b in enumerate(far)
                             for c in far[bi + 1:] if cyc(b, c, L) > R)
        # pair joints with 0, near pairs, near-far-close triples
        self.J0 = {a: joint_prob(Z, [0, a], w) for a in near}
        self.Sigma0_near = sum(self.J0.values())
        self.Sigma0 = self.Sigma0_near + p_loc * self.S_far
        self.NN_pairs = []
        for i in range(len(near)):
            a = near[i]
            for j in range(i + 1, len(near)):
                self.NN_pairs.append(
                    (a, near[j], joint_prob(Z, [0, a, near[j]], w)))
        self.NNSUM = sum(p for _, _, p in self.NN_pairs)
        self.NFC = []
        for a in near:
            for c in far:
                if cyc(c, a, L) <= R:
                    self.NFC.append((a, c, joint_prob(Z, [0, a, c], w)))
        self.NFCLOSE = sum(p for _, _, p in self.NFC)
        # F(a)
        partner = {}
        for b, c, p2 in self.close_far_pairs:
            cv = self.cov[(b, c)]
            partner.setdefault(b, []).append((c, cv))
            partner.setdefault(c, []).append((b, cv))
        self.F_sum = {}
        for a in range(1, L):
            seen = set()
            ex = Fr(0)
            for b in far:
                if cyc(b, a, L) > R:
                    continue
                for (c, cv) in partner.get(b, ()):
                    key = (b, c) if b < c else (c, b)
                    if key in seen:
                        continue
                    seen.add(key)
                    ex += cv
            Sa = sum(f[d] for d in far if cyc(d, a, L) > R)
            Sa2 = sum(f[d] ** 2 for d in far if cyc(d, a, L) > R)
            self.F_sum[a] = (Sa * Sa - Sa2) / 2 + (self.Total_cov - ex)
        self.T3_term1 = sum(self.J0[a] * self.F_sum[a] for a in near)
        # the single-region T3 bound of I-JT, reproduced from this record
        pre = interval_prefix([Fr(0) if d not in self.far_set else f[d]
                               for d in range(L)])
        preh = interval_prefix([0 if d not in self.far_set else 1
                                for d in range(L)])
        self.T3_term2 = Fr(0)
        self.T3_term2_a = {}
        for a, b, p3 in self.NFC:
            us = union_interval_sum(pre, a, b, R, L)
            cnt = union_interval_sum(preh, a, b, R, L)
            term = p3 * (self.S_far - us + Fr(cnt - 1, 60))
            self.T3_term2 += term
            self.T3_term2_a[a] = self.T3_term2_a.get(a, Fr(0)) + term
        self.T3_ub = self.T3_term1 + self.T3_term2
        # T2
        self.T2_disjoint = Fr(0)
        self.T2_close_ub = Fr(0)
        for a, b, p3 in self.NN_pairs:
            us = union_interval_sum(pre, a, b, R, L)
            cnt = union_interval_sum(preh, a, b, R, L)
            self.T2_disjoint += p3 * (self.S_far - us)
            self.T2_close_ub += p3 * Fr(cnt, 60)
        self.T2_ub = self.T2_disjoint + self.T2_close_ub
        # exact chain moments, batched per near origin
        self.mom = {}
        self.S_m_far = {}
        self.H = {}
        for a in near:
            reg = (lambda o, a=a: None if o not in self.far_set else
                   (0 if cyc(o, a, L) <= R else
                    (1 if cyc(o, a, L) <= RS else None)))
            self.mom[a] = scan_bimoment(Z, w, a, RS, (0, a), reg)
            self.S_m_far[a] = sum(f[c] for c in far if cyc(c, a, L) >= RS + 1)
            m = self.mom[a]
            self.H[a] = (m[BIM_POS[2, 0]] + m[BIM_POS[1, 1]]
                         + m[BIM_POS[1, 0]] * self.S_m_far[a])
        self.H_sum = sum(self.H.values())
        self.T3_exact = self.T3_term1 + self.H_sum
        # exact far/total pieces
        self.T1 = scan_moment(Z, w, 0, R, 3, anchors=(0,))[3]
        self.Triple_far = self._triple_far(pre)
        self.E1 = Fr(0)
        for b, c, p2 in self.close_far_pairs:
            self.E1 += p2 * (self.S_far - union_interval_sum(pre, b, c, R, L))
        self.Msum = Fr(0)
        self.Rsum = Fr(0)
        for y in far:
            self.Msum += scan_moment(Z, w, y, R, 2, anchors=(y,),
                                     filt=self.is_far)[2]
            self.Rsum += scan_moment(Z, w, y, R, 2, anchors=(y,),
                                     filt=self.is_far, side="right")[2]
        self.T4 = p_loc * (self.E1 + self.Msum - 2 * self.Rsum)

    def is_far(self, o):
        return o in self.far_set

    def _window_f_sum(self, b, c):
        L = self.L
        return sum(self.f[d] for d in self.far
                   if cyc(d, b, L) <= self.R or cyc(d, c, L) <= self.R)

    def _triple_far(self, pre):
        L, R = self.L, self.R
        tri = Fr(0)
        for a in self.far:
            inner = Fr(0)
            for b in self.far:
                if b == a or cyc(a, b, L) <= R:
                    continue
                H = self.S_far - union_interval_sum(pre, a, b, R, L)
                inner += self.f[b] * H
            tri += self.f[a] * inner
        return self.p_loc * tri / 6

    def S3_upper(self):
        return (self.Triple_far + self.T1 + self.T2_ub + self.T3_exact
                + self.T4)

    def S3_lower(self):
        return (self.Triple_far + self.T1 + self.T2_disjoint + self.T3_exact
                + self.T4)


def block_record(rec):
    """[B] the F1_140 record against the audited displays."""
    check(rec.p_loc == (Fr(19, 20)) ** 16 * Fr(7, 4), "[B] p_loc closed form")
    check(dec_pin("0.770221670140589", rec.p_loc), "[B] p_loc display")
    check(len(rec.near) == 60 and len(rec.far) == 339,
          "[B] 60 near, 339 far origins")
    check(dec_pin("1.055170553", rec.Sum), "[B] S_sum display")
    check(dec_pin("0.807772652171", rec.S_far), "[B] S_far display")
    check(dec_pin("0.247397900", rec.S_near), "[B] S_near display")
    check(dec_pin("0.790838285790941", rec.Sigma0), "[B] Sigma0 display")
    check(dec_pin("0.168674284541", rec.Sigma0_near), "[B] Sigma0_near display")
    check(dec_pin("0.004772077715", rec.NNSUM), "[B] NNSUM display")
    check(dec_pin("0.017251918822", rec.NFCLOSE), "[B] NFCLOSE display")
    check(dec_pin("0.163989460451", rec.FFFAR_sum), "[B] FFFAR_sum display")
    check(dec_pin("0.077316078224", rec.FFCLOSE_sum), "[B] FFCLOSE_sum display")
    check(len(rec.close_far_pairs) == 9705, "[B] 9705 close far pairs")
    check(len(rec.NFC) == 930, "[B] 930 near-far-close triples")
    check(len(rec.NN_pairs) == 1770, "[B] 1770 near pairs")
    check(dec_pin("0.000011299202894421", rec.T1), "[B] T1 display")
    check(dec_pin("0.006261562929628", rec.Triple_far), "[B] Triple_far display")


def block_pairs(rec):
    """[C] the exact pair ledger and the reproduced audited bounds."""
    p_loc, R = rec.p_loc, rec.R
    NearFar = sum(rec.J0[a] * (rec.S_far - rec._window_f_sum(a, a))
                  for a in rec.near)
    S2 = (rec.NNSUM + NearFar + rec.NFCLOSE
          + p_loc * rec.FFFAR_sum + p_loc * rec.FFCLOSE_sum)
    check(dec_ok("0.321530983717791", S2), "[C] S_2 ledger display")
    check(abs(S2 - Fr("0.321530983717791")) < Fr(1, 10 ** 15),
          "[C] S_2 within half an ulp")
    check(dec_pin("0.113648232", NearFar), "[C] NearFar display")
    check(dec_pin("0.002894131396569749", rec.T2_disjoint),
          "[C] T2_disjoint display")
    check(dec_pin("0.005026827563237", rec.T2_ub), "[C] T2 upper display")
    check(dec_pin("0.046967429357429", rec.T3_ub), "[C] T3 upper display")
    check(rec.T3_exact <= rec.T3_ub, "[C] exact T3 <= recorded T3 bound")
    check(rec.T2_disjoint <= rec.T2_ub, "[C] T2 disjoint <= T2 upper")
    for a in rec.near:
        check(rec.H[a] <= rec.T3_term2_a.get(a, Fr(0)),
              "[C] H(a) <= the bound part at a=%d" % a)
    check(dec_pin("0.019376637889487", rec.T4), "[C] T4 display")
    check(dec_pin("0.018211927155663", rec.E1), "[C] E1 display")
    check(dec_pin("0.007015112010682", rec.Msum), "[C] Msum display")
    check(dec_pin("0.000034908359503", rec.Rsum), "[C] Rsum display")


def block_chain(rec):
    """[D] the batched chain moments and the exact T3."""
    L, R, RS, Z, w = rec.L, rec.R, rec.RS, rec.Z, rec.w
    for a in rec.near:
        mom = rec.mom[a]
        m2 = scan_moment(Z, w, a, RS, 2, anchors=(0, a), filt=rec.is_far)
        check(mom[BIM_POS[0, 0]] == m2[0], "[D] a=%d E[1] identity" % a)
        check(mom[BIM_POS[1, 0]] + mom[BIM_POS[0, 1]] == m2[1],
              "[D] a=%d E[k+m] identity" % a)
        check(mom[BIM_POS[2, 0]] + mom[BIM_POS[0, 2]]
              + mom[BIM_POS[1, 1]] == m2[2],
              "[D] a=%d E[C(k+m,2)] identity" % a)
    # direct 4-origin validation of H(1): a = 1 has |N(1) cap Far| = 1
    a = 1
    Kset = [b for b in rec.far if cyc(b, a, L) <= R]
    check(len(Kset) == 1, "[D] |N(1) cap Far| = 1")
    direct = Fr(0)
    for b in Kset:
        for c in rec.far:
            if c == b:
                continue
            direct += joint_prob(Z, [0, a, b, c], w)
    check(direct == rec.H[a], "[D] H(1) direct 4-origin sum")
    check(cast("0.000018912454458130", rec.H[a]), "[D] H(1) display")
    check(cast("0.027022205860812616", rec.T3_term1),
          "[D] T3_term1 display")
    check(cast("0.010199018699046521", rec.H_sum), "[D] H_sum display")
    check(cast("0.037221224559859137", rec.T3_exact), "[D] T3 display")


def block_window(rec):
    """[E] the window decision at F1_140 and the exact S_3 bracket."""
    WEND_LO = Fr("0.0685823965707651")
    S3_upper = rec.S3_upper()
    S3_lower = rec.S3_lower()
    check(S3_upper < WEND_LO, "[E] S_3 upper < window lower end")
    check(S3_lower <= S3_upper, "[E] bracket ordered")
    check(S3_lower <= Fr("0.066372967749") <= S3_upper,
          "[E] context S_3 value inside the bracket")
    check(rec.T3_ub - rec.T3_exact > WEND_LO - S3_upper,
          "[E] the T3 exactification is what closes the gap")
    for sign in (1, -1):
        d = Fr(sign, 10 ** 9)
        check(S3_upper < WEND_LO - d,
              "[E] robust under %+d e-9 perturbation of the window" % sign)
    check(WEND_LO - S3_upper > Fr(6, 10000), "[E] margin above 6e-4")


def note_rows(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        rows.setdefault(cells[0].strip().strip("`"), []).append(cells)
    return rows


def note_pins(text, rec):
    rows = note_rows(text)
    pins = [
        ("p_loc", rec.p_loc), ("S_far", rec.S_far), ("S_near", rec.S_near),
        ("Sigma0", rec.Sigma0), ("Sigma0_near", rec.Sigma0_near),
        ("NNSUM", rec.NNSUM), ("NFCLOSE", rec.NFCLOSE),
        ("FFFAR_sum", rec.FFFAR_sum), ("FFCLOSE_sum", rec.FFCLOSE_sum),
        ("Triple_far", rec.Triple_far), ("T1", rec.T1), ("T4", rec.T4),
        ("T2 upper", rec.T2_ub), ("T3 bound", rec.T3_ub),
        ("T3_term1", rec.T3_term1), ("T3_term2", rec.T3_term2),
        ("H(1)", rec.H[1]), ("H_sum", rec.H_sum),
        ("T3", rec.T3_exact), ("S_3 upper", rec.S3_upper()),
        ("S_3 lower", rec.S3_lower()),
    ]
    out = []
    for label, exact in pins:
        cells = rows.get(label)
        ok = (cells is not None and dec_ok(cells[0][1].strip("`"), exact))
        out.append((ok, "pin " + label))
    return out


def status_ok(text):
    return ("O5 stays **OPEN**" in text
            and "O5 is proved" not in text
            and "O5 is closed" not in text)


def block_note(rec):
    """[F] note pins and semantic mutations."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "x10-o5-t3sums-506.md")
    check(os.path.exists(path), "[F] note exists")
    text = open(path).read()
    for ok, label in note_pins(text, rec):
        check(ok, "[F] " + label)
    check(status_ok(text), "[F] status keeps O5 open")
    bad = text.replace("O5 stays **OPEN**", "O5 is proved")
    check(bad != text and not status_ok(bad),
          "[F] M1 OPEN-label mutation caught")
    bad = text.replace("| `T3` | `0.037221224559859137` |",
                       "| `T3` | `0.037221224559859138` |")
    check(bad != text, "[F] M2 mutation target present")
    idx = [l for _, l in note_pins(bad, rec)].index("pin T3")
    check(not note_pins(bad, rec)[idx][0], "[F] M2 T3 decimal mutation caught")
    bad = text.replace("| `S_3 upper` | `0.067897552145106262` |",
                       "| `S_3 upper` | `0.067897552145016262` |")
    check(bad != text, "[F] M3 mutation target present")
    idx = [l for _, l in note_pins(bad, rec)].index("pin S_3 upper")
    check(not note_pins(bad, rec)[idx][0],
          "[F] M3 S_3 decimal mutation caught")


def main():
    t0 = time.time()
    block_validate()
    print("[A] validation done, %.1fs" % (time.time() - t0), flush=True)
    rec = Rec()
    print("[B] record built, %.1fs" % (time.time() - t0), flush=True)
    block_record(rec)
    print("[B] done, %.1fs" % (time.time() - t0), flush=True)
    block_pairs(rec)
    print("[C] done, %.1fs" % (time.time() - t0), flush=True)
    block_chain(rec)
    print("[D] done, %.1fs" % (time.time() - t0), flush=True)
    block_window(rec)
    print("[E] S_3 upper = %s  window lo = 0.068582396570765100"
          % fmt(rec.S3_upper()), flush=True)
    block_note(rec)
    print("[F] done, %.1fs" % (time.time() - t0), flush=True)
    if CHECKS != 396:
        FAILS.append("[T] pinned check count %d != 396" % CHECKS)
        print("FAIL:", FAILS[-1])
    print("\n%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
