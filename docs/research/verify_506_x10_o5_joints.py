#!/usr/bin/env python3
"""Exact verifier for x10-o5-joints-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Exact multi-origin joints for the close terms of the O5 order-3 decomposition at
F1_140 (L = 400), by restructured moment DPs that accumulate weighted pair
masses, and a corrected T4 decomposition without close-pair overcount.

Definitions (Z coordinates, w = 16, off = w-1, read law: read[i] = Z[i] w.p.
19/20 and each other letter w.p. 1/60, independently; all weights are integer
numerators over 60 per position):

  O_d      = "origin d is hit" = there is j in [0,w-1] with
             read[d+u] = Z[u] for all u in [-j, w-1-j],
  f(d)     = P[O_d],   P2(b,c) = P[O_b O_c],   p_loc = f(0),
  Near     = {d : 1 <= cyc(d,0) <= R},  Far = {d : cyc(d,0) >= R+1},  R = 30,
  T1 = E[C(N_near,3) 1_{O_0}],  T2 = E[C(N_near,2) C(N_far,1) 1_{O_0}],
  T3 = E[C(N_near,1) C(N_far,2) 1_{O_0}],
  T4 = E[C(N_far,3) 1_{O_0}] - Triple_far,
  Triple_far = p_loc * sum_{a<b<c far pairwise far} f(a) f(b) f(c),
  S_3 = T1 + T2 + T3 + T4 + Triple_far.

The corrected T4 decomposition (proved in the note, checked here):
component classes of the close graph on a far triple,
  E1 = sum_{edge {b,c}} sum_{d isolated} P2(b,c) f(d),
  E2 = sum_{path triples} P[O_x O_y O_z],   E3 = sum_{triangle triples} P[...],
  T4 = p_loc (E1 + E2 + E3),
  E2 + 3 E3 = sum_y M_y,  M_y = E[1_{O_y} C(k_y,2)], k_y = # far hits close to y,
  E3 = sum_x R_x,        R_x = E[1_{O_x} C(r_x,2)], r_x = # far hits y in
                        (x, x+R] (one-sided),
hence T4 = p_loc (E1 + sum_y M_y - 2 sum_x R_x), all pieces exact.

Blocks:
  [A] exhaustive validation against literal enumeration of every read on short
      words: hit_prob, joint_prob, window_moment and the full T4 decomposition;
  [B] F1_140 audited cross-checks (p_loc, S_far, Sigma0, S_2, T1, NNSUM,
      Sigma0_near, NFCLOSE, FFFAR_sum, FFCLOSE_sum, Triple_far);
  [C] exact T4 at F1_140 and its pieces;
  [D] exact X-weighted pair masses and the exact required mass;
  [E] improved rigorous bound on S_3;
  [F] note pins and semantic mutations.

Standard library only (no numpy), exact integer/Fraction arithmetic, no
randomness, one process.
"""

import itertools
import math
import os
import sys
import time
from collections import deque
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


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def dec_pin(disp, exact, tol=1):
    """The recorded display at its printed precision (rounding or truncation:
    at most `tol` units in the last digit)."""
    d = str(disp)
    k = len(d.split(".")[1])
    return abs(exact - Fr(d)) <= Fr(tol, 10 ** k)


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
    return trans, outs


def obits(outs, w):
    OB = [0] * len(outs)
    for v in range(len(outs)):
        for j in outs[v]:
            OB[v] |= 1 << (w - 1 - j)
    return OB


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
    """Rotate the origin set to its minimal cyclic span (values may leave [0,L))."""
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
    """Exact P[hit at every origin in origins] by a span mask DP (dict form)."""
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
    tot = dp.get((0, 0), 0) if False else sum(val for (v, mask), val in dp.items() if mask == full)
    return Fr(tot, 60 ** (hi - lo + 1))


def window_moment(Z, w, center, R, kmax=2, anchors=(), filt=None, side=None):
    """Exact E[C(k,t) for t <= kmax, 1_{every anchor hit}] over a scan window.

    k counts hit origins o (decided once, when its pending bit leaves) with
    o not an anchor, filt(o), and cyc(o, center) <= R (side None) or
    1 <= (o - center) mod L <= R (side 'right').  Returns a list of Fractions
    for t = 0..kmax.
    """
    L = len(Z)
    off = w - 1
    LOW = (1 << off) - 1
    trans, outs = automaton(Z, w)
    OB = obits(outs, w)
    Zid = [AID[c] for c in Z]
    anchors = list(anchors)
    amask_of = {o % L: 1 << i for i, o in enumerate(anchors)}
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
        a = Zid[u % L]
        nd = {}
        for (st, mask, am), cs in dp.items():
            for ci in range(4):
                nv = trans[st][ci]
                nm = mask
                for j in outs[nv]:
                    nm |= 1 << (off - j)
                nam = am
                ncs = cs
                if (nm >> off) & 1:
                    o = (u - off) % L
                    if o in amask_of:
                        nam |= amask_of[o]
                    else:
                        inside = (cyc(o, center, L) <= R if side is None
                                  else 1 <= (o - center) % L <= R)
                        if inside and (filt is None or filt(o)):
                            lst = list(cs)
                            for t in range(kmax, 0, -1):
                                lst[t] += cs[t - 1]
                            ncs = tuple(lst)
                nm = (nm & LOW) << 1
                wgt = 57 if ci == a else 1
                key = (nv, nm, nam)
                prev = nd.get(key)
                if prev is None:
                    nd[key] = ncs if wgt == 1 else tuple(x * wgt for x in ncs)
                else:
                    nd[key] = (tuple(prev[t] + ncs[t] for t in range(kmax + 1))
                               if wgt == 1 else
                               tuple(prev[t] + ncs[t] * wgt for t in range(kmax + 1)))
        dp = nd
    den = Fr(60) ** (hi - start + 1)
    out = [Fr(0)] * (kmax + 1)
    for (st, mask, am), cs in dp.items():
        if am == full:
            for t in range(kmax + 1):
                out[t] += Fr(cs[t], den)
    return out


# ------------------------------------------------------------------- blocks
def block_validate():
    # [A1] literal enumeration on short words; R = 2w-2 is the real relation
    # (far = window-disjoint: cyclic distance >= 2w-1).
    words = [("ACGTACGT", 3, 4, False), ("ACGTACGTA", 2, 2, True),
             ("AACGTTACA", 2, 2, True), ("ACAGATTACA", 2, 2, True)]
    for Z, w, R, do_scan in words:
        L = len(Z)
        far = lambda o: cyc(o, 0, L) > R
        data = []
        for read in itertools.product(ALPH, repeat=L):
            data.append((read, read_weight_num(read, Z), literal_origins(read, Z, w)))
        den = Fr(60) ** L
        f = {}
        for o in range(L):
            f[o] = sum((Fr(num, den) for read, num, org in data if o in org), Fr(0))
            check(hit_prob(Z, o, w) == f[o], "[A] %s f(%d) literal" % (Z, o))
        for origins in ([0, 1], [0, L - 1], [0, L // 2], [0, 1, L - 1]):
            if max(origins) - min(origins) + 1 + 2 * (w - 1) > L:
                continue
            acc = sum((Fr(num, den) for read, num, org in data
                       if all(o in org for o in origins)), Fr(0))
            check(joint_prob(Z, origins, w) == acc,
                  "[A] %s joint %s literal" % (Z, origins))
        if not do_scan:
            continue
        for kmax in (1, 2):
            acc = [Fr(0)] * (kmax + 1)
            for read, num, org in data:
                k = sum(1 for o in org if cyc(o, 0, L) <= R)
                for t in range(kmax + 1):
                    acc[t] += Fr(num * math.comb(k, t), den)
            got = window_moment(Z, w, 0, R, kmax=kmax)
            check(all(got[t] == acc[t] for t in range(kmax + 1)),
                  "[A] %s window_moment R=%d kmax=%d literal" % (Z, R, kmax))
        acc = [Fr(0)] * 2
        for read, num, org in data:
            k = sum(1 for o in org if 1 <= (o - 0) % L <= R)
            acc[0] += Fr(num, den)
            acc[1] += Fr(num * k, den)
        got = window_moment(Z, w, 0, R, kmax=1, side="right")
        check(got[0] == acc[0] and got[1] == acc[1],
              "[A] %s window_moment one-sided literal" % Z)
        acc = [Fr(0)] * 2
        for read, num, org in data:
            if 0 not in org:
                continue
            k = sum(1 for o in org if o != 0 and cyc(o, 0, L) <= R and far(o))
            acc[0] += Fr(num, den)
            acc[1] += Fr(num * k, den)
        got = window_moment(Z, w, 0, R, kmax=1, anchors=(0,), filt=far)
        check(got[0] == acc[0] and got[1] == acc[1],
              "[A] %s window_moment anchored+filtered literal" % Z)
    # [A2] T4 decomposition against direct triple sums (joint_prob), varied w
    for Z, w in [("ACGTACGTACGTACGTACGT", 3), ("ACGATCGAACGTTCGAACAGATTAACGACGTACGTACG", 5),
                 ("F1_140_shaped_but_short", 0)]:
        if w == 0:
            continue
        L = len(Z)
        R = 2 * w - 2
        far = lambda o: cyc(o, 0, L) > R
        Far = [d for d in range(L) if far(d)]
        p_loc = hit_prob(Z, 0, w)
        f = {d: hit_prob(Z, d, w) for d in range(L)}
        direct = Fr(0)
        for a in range(len(Far)):
            for b in range(a + 1, len(Far)):
                for c in range(b + 1, len(Far)):
                    x, y, z = Far[a], Far[b], Far[c]
                    e = ((cyc(x, y, L) <= R) + (cyc(y, z, L) <= R)
                         + (cyc(x, z, L) <= R))
                    if e == 0:
                        continue
                    direct += joint_prob(Z, [x, y, z], w)
        E1 = Fr(0)
        for b in Far:
            for c in Far:
                if c <= b or cyc(b, c, L) > R:
                    continue
                p2 = joint_prob(Z, [b, c], w)
                for d in Far:
                    if d != b and d != c and cyc(d, b, L) > R and cyc(d, c, L) > R:
                        E1 += p2 * f[d]
        Msum = Fr(0)
        for y in Far:
            Msum += window_moment(Z, w, y, R, kmax=2, anchors=(y,), filt=far)[2]
        Rsum = Fr(0)
        for x in Far:
            Rsum += window_moment(Z, w, x, R, kmax=2, anchors=(x,), filt=far, side="right")[2]
        check(p_loc * (E1 + Msum - 2 * Rsum) == p_loc * direct,
              "[A] %s w=%d T4 decomposition == direct triple sum" % (Z, w))


# ------------------------------------------------------------ F1_140 record
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257
R_NEAR = 30


class Rec:
    """The F1_140 record: Z frame, exact masses, pair joints, triple joints."""

    def __init__(self):
        S = F1_140
        self.L = len(S)
        p = S.index("C")
        self.Z = [S[(p + t) % self.L] for t in range(self.L)]
        self.w = 16
        self.R = R_NEAR
        L, R = self.L, self.R
        self.f = {}
        cache = {}
        for d in range(1, L):
            key = tuple(self.Z[(d - 15 + i) % L] for i in range(31))
            if key not in cache:
                cache[key] = hit_prob(self.Z, d, self.w)
            self.f[d] = cache[key]
        self.f[0] = hit_prob(self.Z, 0, self.w)
        self.p_loc = self.f[0]
        self.near = [d for d in range(1, L) if cyc(d, 0, L) <= R]
        self.far = [d for d in range(1, L) if cyc(d, 0, L) > R]
        self.far_set = set(self.far)
        self.S_far = sum(self.f[d] for d in self.far)
        self.S_near = sum(self.f[d] for d in self.near)
        self.Sum = self.S_far + self.S_near
        # pair joints
        self.J0 = {a: joint_prob(self.Z, [0, a], self.w) for a in self.near}
        self.Sigma0_near = sum(self.J0.values())
        self.Sigma0 = self.Sigma0_near + self.p_loc * self.S_far
        self.close_far_pairs = []
        for bi in range(len(self.far)):
            b = self.far[bi]
            for cj in range(bi + 1, len(self.far)):
                c = self.far[cj]
                if cyc(b, c, L) <= R:
                    self.close_far_pairs.append((b, c, joint_prob(self.Z, [b, c], self.w)))
        self.close_far_set = {(b, c): p2 for b, c, p2 in self.close_far_pairs}
        self.FFCLOSE_sum = sum(p2 for _, _, p2 in self.close_far_pairs)
        self.FFFAR_sum = sum(self.f[b] * self.f[c] for bi, b in enumerate(self.far)
                            for c in self.far[bi + 1:] if cyc(b, c, L) > R)
        # near-near pairs
        self.NN_pairs = []
        for i in range(len(self.near)):
            a = self.near[i]
            for j in range(i + 1, len(self.near)):
                b = self.near[j]
                self.NN_pairs.append((a, b, joint_prob(self.Z, [0, a, b], self.w)))
        self.NNSUM = sum(p for _, _, p in self.NN_pairs)
        # near-far-close triples
        self.NFC = []
        for a in self.near:
            for c in self.far:
                if cyc(c, a, L) <= R:
                    self.NFC.append((a, c, joint_prob(self.Z, [0, a, c], self.w)))
        self.NFCLOSE = sum(p for _, _, p in self.NFC)
        # near-far pairs close to a (for T3), with union counts
        self.NFC_set = {(a, c): p for a, c, p in self.NFC}
        # T1 and NNSUM by moment DP
        mom3 = window_moment(self.Z, self.w, 0, R, kmax=3, anchors=(0,))
        self.T1 = mom3[3]
        self.NNSUM_dp = mom3[2]
        self.Sigma0_near_dp = mom3[1]
        # exact T4 pieces
        self.E1 = Fr(0)
        for b, c, p2 in self.close_far_pairs:
            self.E1 += p2 * (self.S_far - self.window_f_sum(b, c))
        self.Msum = Fr(0)
        for y in self.far:
            self.Msum += window_moment(self.Z, self.w, y, R, kmax=2,
                                       anchors=(y,), filt=self.is_far)[2]
        self.Rsum = Fr(0)
        for x in self.far:
            self.Rsum += window_moment(self.Z, self.w, x, R, kmax=2,
                                       anchors=(x,), filt=self.is_far, side="right")[2]
        self.T4 = self.p_loc * (self.E1 + self.Msum - 2 * self.Rsum)

    def is_far(self, o):
        return o in self.far_set

    def window_f_sum(self, b, c):
        """sum of f over (N(b) union N(c)) cap Far."""
        L = self.L
        tot = Fr(0)
        for d in self.far:
            if cyc(d, b, L) <= self.R or cyc(d, c, L) <= self.R:
                tot += self.f[d]
        return tot

    def n_close_pair(self, b, c):
        L = self.L
        return sum(1 for d in self.far
                   if d != b and d != c
                   and (cyc(d, b, L) <= self.R or cyc(d, c, L) <= self.R))


def interval_prefix(g):
    """doubled prefix sums of g (list indexed mod L)."""
    L = len(g)
    pre = [0]
    for i in range(2 * L):
        pre.append(pre[-1] + g[i % L])
    return pre


def isum(pre, lo, hi, L):
    """sum of g over the cyclic interval [lo, hi] (hi >= lo)."""
    if hi < lo:
        return 0
    shift = (lo // L) * L
    return pre[hi - shift + 1] - pre[lo - shift]


def union_interval_sum(pre, a, b, R, L):
    """sum of g over ([a-R,a+R] union [b-R,b+R]) mod L, via merged intervals."""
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


def block_record(rec):
    L, w, R = rec.L, rec.w, rec.R
    Z = rec.Z
    p_loc = rec.p_loc
    check(p_loc == (Fr(19, 20)) ** 16 * Fr(7, 4), "[B] p_loc closed form")
    check(dec_pin("0.770221670140589", p_loc), "[B] p_loc display")
    check(len(rec.near) == 60 and len(rec.far) == 339, "[B] 60 near, 339 far origins")
    check(dec_pin("1.055170553", rec.Sum), "[B] S_sum display")
    check(dec_pin("0.807772652171", rec.S_far), "[B] S_far display")
    check(dec_pin("0.247397900", rec.S_near), "[B] S_near display")
    check(dec_pin("0.790838285790941", rec.Sigma0), "[B] Sigma0 display")
    check(dec_pin("0.168674284541", rec.Sigma0_near), "[B] Sigma0_near display")
    check(rec.Sigma0_near_dp == rec.Sigma0_near, "[B] Sigma0_near moment DP == pair sum")
    check(dec_pin("0.004772077715", rec.NNSUM), "[B] NNSUM display")
    check(rec.NNSUM_dp == rec.NNSUM, "[B] NNSUM moment DP == pair sum")
    check(dec_pin("0.017251918822", rec.NFCLOSE), "[B] NFCLOSE display")
    check(dec_pin("0.163989460451", rec.FFFAR_sum), "[B] FFFAR_sum display")
    check(dec_pin("0.077316078224", rec.FFCLOSE_sum), "[B] FFCLOSE_sum display")
    check(dec_pin("0.000011299202894421", rec.T1), "[B] T1 display")
    # S_2 by the exact decomposition
    S2_far = p_loc * (rec.FFFAR_sum + rec.FFCLOSE_sum)
    S2_cross = Fr(0)
    for a in rec.near:
        S2_cross += rec.J0[a] * (rec.S_far - sum(rec.f[c] for c in rec.far
                                                if cyc(c, a, L) <= R))
    for a, c, p in rec.NFC:
        S2_cross += p  # close c contributes its exact joint (the f(c) was removed above)
    S2 = rec.NNSUM + S2_cross + S2_far
    check(dec_ok("0.321530983717791", S2), "[B] S_2 display")
    rec.S2 = S2
    # Triple_far
    g = [Fr(0)] * L
    for d in rec.far:
        g[d] = rec.f[d]
    pre = interval_prefix(g)
    tri = Fr(0)
    for a in rec.far:
        inner = Fr(0)
        for b in rec.far:
            if b == a or cyc(a, b, L) <= R:
                continue
            H = rec.S_far - union_interval_sum(pre, a, b, R, L)
            inner += rec.f[b] * H
        tri += rec.f[a] * inner
    Triple_far = p_loc * tri / 6
    rec.Triple_far = Triple_far
    check(dec_pin("0.006261562929628", Triple_far), "[B] Triple_far display")
    print("[B] done")


def block_t4(rec):
    L, R = rec.L, rec.R
    check(rec.T4 >= 0, "[C] exact T4 nonnegative")
    check(rec.Msum >= 0 and rec.Rsum >= 0 and rec.E1 >= 0, "[C] T4 pieces nonnegative")
    # pair-overcount version, exactly evaluated
    T4_pairs = Fr(0)
    for b, c, p2 in rec.close_far_pairs:
        T4_pairs += p2 * (rec.S_far + rec.n_close_pair(b, c))
    T4_pairs *= rec.p_loc
    check(rec.T4 <= T4_pairs, "[C] exact T4 <= pair-overcount T4")
    # the recorded mass bound
    T4_massfix = Fr("0.136436550288035563")
    check(rec.T4 <= T4_massfix, "[C] exact T4 <= recorded massfix T4 bound")
    print("[C] T4 exact = %.15f  (pair overcount %.15f, massfix %.15f)"
          % (float(rec.T4), float(T4_pairs), float(T4_massfix)))
    rec.T4_pairs = T4_pairs
    rec.T4_massfix = T4_massfix


def block_pairmass(rec):
    L, R = rec.L, rec.R
    PK = sum(p2 for _, _, p2 in rec.close_far_pairs)
    WX = sum(p2 * rec.n_close_pair(b, c) for b, c, p2 in rec.close_far_pairs)
    mean_X = WX / PK
    W = 60 * rec.NNSUM + 60 * rec.NFCLOSE + rec.p_loc * WX
    # window end imported audited (R-O5S3N-2 / R-O5O3C-3), not rederived here
    WEND_LO = Fr("0.0685823965707651")
    WEND_HI = Fr("0.0685823965707656")
    budget = WEND_LO - rec.Triple_far
    M_req = budget / W
    check(Fr(30) <= mean_X <= Fr(89), "[D] weighted mean count in the exact bracket")
    check(W >= Fr(0), "[D] W positive")
    print("[D] X-weighted mean count = %.15f" % float(mean_X))
    print("[D] W = %.15f, budget = %.15f, required mass = %.15f (sharp 1/60 = %.15f)"
          % (float(W), float(budget), float(M_req), 1 / 60))
    check(M_req < Fr(1, 60), "[D] uniform mass 1/60 does not close (exact weighted mean)")
    rec.W = W
    rec.M_req = M_req
    rec.mean_X = mean_X


def block_bound(rec):
    L, R = rec.L, rec.R
    pre = interval_prefix([Fr(0) if d not in rec.far_set else rec.f[d] for d in range(L)])
    preh = interval_prefix([0 if d not in rec.far_set else 1 for d in range(L)])
    # T2
    T2_disjoint = Fr(0)
    T2_close_ub = Fr(0)
    for a, b, p3 in rec.NN_pairs:
        us = union_interval_sum(pre, a, b, R, L)
        cnt = union_interval_sum(preh, a, b, R, L)
        T2_disjoint += p3 * (rec.S_far - us)
        T2_close_ub += p3 * Fr(cnt, 60)
    T2_ub = T2_disjoint + T2_close_ub
    check(dec_pin("0.002894131396569749", T2_disjoint), "[E] T2_disjoint display")
    # F_sum(a) = sum_{b<c both far from a} P2(b,c)
    partner = {}
    Total_cov = Fr(0)
    for b, c, p2 in rec.close_far_pairs:
        cov = p2 - rec.f[b] * rec.f[c]
        partner.setdefault(b, []).append((c, cov))
        partner.setdefault(c, []).append((b, cov))
        Total_cov += cov
    F_sum = {}
    for a in range(1, L):
        seen = set()
        ex = Fr(0)
        for b in rec.far:
            if cyc(b, a, L) > R:
                continue
            for (c, cov) in partner.get(b, ()):
                key = (b, c) if b < c else (c, b)
                if key in seen:
                    continue
                seen.add(key)
                ex += cov
        Sa = rec.S_far - union_interval_sum(pre, a, a, R, L)
        Sa2 = sum(rec.f[d] ** 2 for d in rec.far if cyc(d, a, L) > R)
        F_sum[a] = (Sa * Sa - Sa2) / 2 + (Total_cov - ex)
        check(F_sum[a] >= 0, "[E] F_sum(a) nonnegative")
    # T3
    T3_term1 = Fr(0)
    for a in rec.near:
        T3_term1 += rec.J0[a] * F_sum[a]
    T3_term2 = Fr(0)
    for a, b, p3 in rec.NFC:
        us = union_interval_sum(pre, a, b, R, L)
        cnt = union_interval_sum(preh, a, b, R, L)
        T3_term2 += p3 * (rec.S_far - us + Fr(cnt - 1, 60))
    T3_ub = T3_term1 + T3_term2
    S3_ub = rec.Triple_far + rec.T1 + T2_ub + T3_ub + rec.T4
    WEND_LO = Fr("0.0685823965707651")
    check(S3_ub >= rec.Triple_far + rec.T1, "[E] bound above the exact floor")
    check(rec.T4 <= rec.T4_massfix and T2_ub <= Fr("0.130855901397"), "[E] pieces improve")
    print("[E] T2_ub = %.15f (record 0.130855901397)" % float(T2_ub))
    print("[E] T3_ub = %.15f (record 0.071889586136)" % float(T3_ub))
    print("[E] S_3 bound = %.15f (massfix 0.222265207668), window end %.15f, closes: %s"
          % (float(S3_ub), float(WEND_LO), S3_ub < WEND_LO))
    rec.S3_ub = S3_ub
    rec.T2_ub = T2_ub
    rec.T3_ub = T3_ub


def note_rows(text):
    """label -> list of cell lists for table rows `| `label` | ... |`."""
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        key = cells[0].strip().strip("`")
        rows.setdefault(key, []).append(cells)
    return rows


def note_pins(text, rec):
    """The pinned displays of the note (a pure function so mutations can be
    tested).  Returns a list of (ok, label)."""
    rows = note_rows(text)
    pins = [
        ("p_loc", rec.p_loc), ("S_far", rec.S_far), ("S_near", rec.S_near),
        ("Sigma0_near", rec.Sigma0_near), ("Sigma0", rec.Sigma0),
        ("NNSUM", rec.NNSUM), ("NFCLOSE", rec.NFCLOSE),
        ("FFFAR_sum", rec.FFFAR_sum), ("FFCLOSE_sum", rec.FFCLOSE_sum),
        ("Triple_far", rec.Triple_far), ("S_2", rec.S2),
        ("E1", rec.E1), ("sum_y M_y", rec.Msum), ("sum_x R_x", rec.Rsum),
        ("T4", rec.T4), ("T2 upper", rec.T2_ub), ("T3 upper", rec.T3_ub),
        ("S_3 upper", rec.S3_ub), ("Xbar", rec.mean_X), ("W", rec.W),
        ("M_req", rec.M_req),
    ]
    out = []
    for label, exact in pins:
        cells = rows.get(label)
        ok = (cells is not None
              and dec_ok(cells[0][1].strip("`"), exact))
        out.append((ok, "pin " + label))
    cells = rows.get("T1")
    out.append((cells is not None and dec_pin(cells[0][1].strip("`"), rec.T1),
                "pin T1"))
    for s in ("O5 stays **OPEN**", "No general lower bound is claimed",
              "does not overcount close pairs"):
        out.append((s in text, "contains %r" % s))
    return out


def status_ok(text):
    return "O5 stays **OPEN**" in text and "O5 is proved" not in text


def block_note(rec):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "x10-o5-joints-506.md")
    check(os.path.exists(path), "[F] note exists")
    text = open(path).read()
    for ok, label in note_pins(text, rec):
        check(ok, "[F] " + label)
    check(status_ok(text), "[F] status")
    # semantic mutations are caught
    bad = text.replace("O5 stays **OPEN**", "O5 is proved")
    check(bad != text and not status_ok(bad), "[F] M1 OPEN-label mutation caught")
    bad = text.replace("| `T4` | `0.019376637889487` |",
                       "| `T4` | `0.019376637889488` |")
    check(bad != text, "[F] M2 mutation target present")
    check(not note_pins(bad, rec)[[l for _, l in note_pins(bad, rec)].index("pin T4")][0],
          "[F] M2 T4 decimal mutation caught")
    bad = text.replace("| `S_3 upper` | `0.077643756942676` |",
                       "| `S_3 upper` | `0.077643756942677` |")
    idx = [l for _, l in note_pins(bad, rec)].index("pin S_3 upper")
    check(not note_pins(bad, rec)[idx][0], "[F] M3 S_3 decimal mutation caught")


def main():
    t0 = time.time()
    block_validate()
    print("[A] validation done, %.1fs" % (time.time() - t0))
    rec = Rec()
    print("[B] record built, %.1fs" % (time.time() - t0))
    block_record(rec)
    block_t4(rec)
    block_pairmass(rec)
    block_bound(rec)
    block_note(rec)
    print("[T] elapsed %.1fs" % (time.time() - t0))
    print("\n%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
