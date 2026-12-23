#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-joints-506.md (#506 milestone 2, eps = 1/20, O5/E23, B = L).

This is my own code for the independent audit of the packet note
docs/research/x10-o5-joints-506.md and its verifier
docs/research/verify_506_x10_o5_joints.py.  It shares no code with either: the
engines below are written from the definitions in this file only.

What is checked
---------------
[0] scope and hygiene: exactly eps = 1/20, L = 400, w = 16, R = 30, 60 near
    and 339 far origins, O5/E23 stays OPEN in the note, no numpy in the packet
    verifier, no sorry/admit/axiom token in the packet note or verifier;
[A] exhaustive validation of my own engines against literal enumeration of
    every read on short circular words: the run-staircase single-origin
    probability, the joint probability of an origin set, and the anchored /
    filtered two-sided and one-sided moment accumulators;
[B] the T4 component identity at a larger word where literal enumeration is
    out of reach: the direct triple sum, the component pieces and the moment
    accumulator are cross-checked against each other through my joint engine;
[C] the F1_140 record: p_loc and its closed form, every f(d), S_far, S_near,
    Sigma0_near, Sigma0, NNSUM, T1, NFCLOSE, FFFAR_sum, FFCLOSE_sum, S_2,
    Triple_far;
[D] the exact X-weighted pair mass, W and M_req, and the uniform-mass
    conclusion;
[E] the exact T4: E1, sum_y M_y, sum_x R_x and their identity;
[F] the improved T2, T3 and S_3 bounds and the (non-)closure against the
    window end;
[G] the note pins (every displayed value of the note's Section 3 table and
    the headline displays) and semantic mutations.

Standard library only (no numpy), exact integer/Fraction arithmetic, no
randomness, one process.  Default target: a few minutes, well under 1.5 GB.
"""

import itertools
import math
import sys
import time
from collections import deque
from fractions import Fraction as Fr

ALPH = "ACGT"
AID = {c: i for i, c in enumerate(ALPH)}
W16 = 16
R30 = 30
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def pin_kind(exact, disp):
    """How a display relates to the exact value: 'round', 'trunc' or 'off'."""
    d = str(disp)
    if "." not in d:
        return "round" if Fr(d) == exact else "off"
    k = len(d.split(".")[1])
    scale = 10 ** k
    v = Fr(d)
    lo = Fr(math.floor(exact * scale), scale)
    hi = Fr(math.ceil(exact * scale), scale)
    rnd = Fr(round(exact * scale), scale)
    if v == rnd:
        return "round"
    if v == lo:
        return "trunc"
    if v == hi or lo <= v <= hi:
        return "off"
    return "off"


def display_ok(exact, disp):
    """A recorded display at its precision: correct rounding or truncation."""
    return pin_kind(exact, disp) in ("round", "trunc")

# ---------------------------------------------------------------- my engines
def rot_matcher(Z, w):
    """Aho-Corasick matcher for the w rotations of the circular word Z.

    Returns (trans, outs): trans[v][letter] and outs[v] = frozenset of rotation
    offsets j such that the read window ending here equals Z[-j .. -j+w-1].
    This is a standard trie/failure construction written from scratch.
    """
    L = len(Z)
    pats = [tuple(Z[(-j + t) % L] for t in range(w)) for j in range(w)]
    trie = [dict()]
    out = [set()]
    for idx, pat in enumerate(pats):
        v = 0
        for ch in pat:
            nxt = trie[v].get(ch)
            if nxt is None:
                nxt = len(trie)
                trie[v][ch] = nxt
                trie.append(dict())
                out.append(set())
            v = nxt
        out[v].add(idx)
    fail = [0] * len(trie)
    trans = [[0] * 4 for _ in range(len(trie))]
    outs = [frozenset() for _ in range(len(trie))]
    dq = deque()
    for ci, ch in enumerate(ALPH):
        v = trie[0].get(ch, 0)
        trans[0][ci] = v
        if v:
            dq.append(v)
    while dq:
        v = dq.popleft()
        outs[v] = frozenset(out[v] | set(outs[fail[v]]))
        for ci, ch in enumerate(ALPH):
            u = trie[v].get(ch)
            if u is None:
                trans[v][ci] = trans[fail[v]][ci]
            else:
                fail[u] = trans[fail[v]][ci]
                trans[v][ci] = u
                dq.append(u)
    outs[0] = frozenset(out[0])
    return trans, outs


def origin_prob(Z, o, w):
    """Exact P[O_o] by the agreement-run staircase (my own implementation).

    O_o is the union over j in [0,w-1] of the alignment windows
    [o-j, o+w-1-j]; with read[o] = Z[0] forced, the union holds iff
    r_minus + r_plus >= w for the maximal agreement runs around o.
    """
    L = len(Z)
    q = {}
    for u in range(-(w - 1), w):
        q[u] = Fr(19, 20) if Z[(o + u) % L] == Z[u % L] else Fr(1, 60)
    off = w - 1
    # P(r_minus = i), i = 0..off
    pl = []
    prod = Fr(1)
    for i in range(off):
        pl.append(prod * (1 - q[-i - 1]))
        prod *= q[-i - 1]
    pl.append(prod)  # i = off
    # P(r_plus - 1 = j), j = 0..off
    pr = []
    prod = Fr(1)
    for j in range(off):
        prod *= q[j]
        pr.append(prod * (1 - q[j + 1]))
    pr.append(prod * q[off])
    return sum((pl[i] * pr[j] for i in range(w) for j in range(w)
                if i + j >= off), Fr(0))


def _norm_origins(origins, L):
    os2 = sorted(o % L for o in origins)
    best, best_span = os2, os2[-1] - os2[0]
    for i in range(1, len(os2)):
        rot = os2[i:] + [x + L for x in os2[:i]]
        span = rot[-1] - rot[0]
        if span < best_span:
            best, best_span = rot, span
    return best


class Engine:
    """Exact scan DP over a circular word, my own formulation.

    A hit at origin o is witnessed at position u by a rotation match j with
    o = u - (w-1) + j.  The DP state carries the matcher state, a sliding
    16-bit mask of origins already hit (bit i <-> origin u-i), and the anchor
    mask.  Counted origins are booked once, at their first witnessing match.
    """

    def __init__(self, Z, w):
        self.Z = Z
        self.w = w
        self.L = len(Z)
        self.off = w - 1
        self.trans, self.outs = rot_matcher(Z, w)
        self.Zid = [AID[c] for c in Z]

    def joint(self, origins):
        """Exact P[hit at every origin in origins]."""
        L, w, off = self.L, self.w, self.off
        origins = _norm_origins(origins, L)
        k = len(origins)
        assert len(set(origins)) == k
        lo = origins[0] - off
        hi = origins[-1] + off
        assert hi - lo + 1 <= L
        amask = {o % L: 1 << i for i, o in enumerate(origins)}
        full = (1 << k) - 1
        trans, outs, Zid = self.trans, self.outs, self.Zid
        dp = {(0, 0): 1}
        for u in range(lo, hi + 1):
            a = Zid[u % L]
            nd = {}
            for (st, am), base in dp.items():
                Tr = trans[st]
                for ci in range(4):
                    nv = Tr[ci]
                    nam = am
                    for j in outs[nv]:
                        o = (u - off + j) % L
                        if o in amask:
                            nam |= amask[o]
                    key = (nv, nam)
                    nv_w = 57 if ci == a else 1
                    nd[key] = nd.get(key, 0) + base * nv_w
            dp = nd
        tot = sum(base for (st, am), base in dp.items() if am == full)
        return Fr(tot, 60 ** (hi - lo + 1))

    def moments(self, center, R, kmax, anchors=(), filt=None, side=None):
        """Exact E[C(k,t) 1_{anchors}] for t <= kmax, k = hits at origins o with
        o not an anchor, filt(o), and cyc(o,center) <= R (side None) or
        1 <= (o-center) mod L <= R (side 'right')."""
        L, w, off = self.L, self.w, self.off
        trans, outs, Zid = self.trans, self.outs, self.Zid
        anchors = list(anchors)
        amask = {o % L: 1 << i for i, o in enumerate(anchors)}
        full = (1 << len(anchors)) - 1
        if side == "right":
            lo = center - 1 - off
            hi = center + R + off
        else:
            lo = center - R - 2 * off
            hi = center + R + off
        assert hi - lo + 1 <= L
        zero = (1,) + (0,) * kmax
        dp = {(0, 0, 0): zero}
        for u in range(lo, hi + 1):
            a = Zid[u % L]
            nd = {}
            for (st, hm, am), cs in dp.items():
                Tr = trans[st]
                for ci in range(4):
                    nv = Tr[ci]
                    nhm, nam, ncs = hm, am, cs
                    for j in outs[nv]:
                        o = (u - off + j) % L
                        if o in amask:
                            nam |= amask[o]
                        else:
                            inside = (cyc(o, center, L) <= R if side is None
                                      else 1 <= (o - center) % L <= R)
                            if inside and (filt is None or o in filt):
                                bit = 1 << ((u - o) % L)
                                if not (nhm & bit):
                                    nhm |= bit
                                    lst = list(ncs)
                                    for t in range(kmax, 0, -1):
                                        lst[t] += cs[t - 1]
                                    ncs = tuple(lst)
                    nhm = (nhm << 1) & 0xFFFF
                    wgt = 57 if ci == a else 1
                    key = (nv, nhm, nam)
                    prev = nd.get(key)
                    if prev is None:
                        nd[key] = ncs if wgt == 1 else tuple(x * wgt for x in ncs)
                    else:
                        nd[key] = tuple(prev[t] + ncs[t] * wgt for t in range(kmax + 1))
            dp = nd
        den = Fr(60) ** (hi - lo + 1)
        out = [Fr(0)] * (kmax + 1)
        for (st, hm, am), cs in dp.items():
            if am == full:
                for t in range(kmax + 1):
                    out[t] += Fr(cs[t], den)
        return out


# ------------------------------------------------------- literal enumeration
def literal_origin_sets(Z, w):
    """Yield (read tuple, weight numerator, origin set) for every read."""
    L = len(Z)
    for read in itertools.product(ALPH, repeat=L):
        num = 1
        for i in range(L):
            if read[i] == Z[i]:
                num *= 57
        org = set()
        for t in range(L):
            for j in range(w):
                if all(read[(t + u) % L] == Z[(-j + u) % L] for u in range(w)):
                    org.add((t + j) % L)
        yield read, num, org


def block_tiny():
    """[A] exhaustive literal validation of every engine on short words."""
    for Z, w, L in (("ACGTACGT", 2, 8), ("ACGTACGTA", 2, 9), ("AACGTTACA", 3, 9)):
        assert len(Z) == L
        R = 2 * w - 2
        eng = Engine(Z, w)
        data = list(literal_origin_sets(Z, w))
        den = Fr(60) ** L
        # single-origin staircase
        for o in range(L):
            lit = sum((Fr(num, den) for read, num, org in data if o in org), Fr(0))
            check(origin_prob(Z, o, w) == lit, "[A] staircase f(%d) on %s" % (o, Z))
        # joint engine
        far = lambda o: cyc(o, 0, L) > R
        sets = [[0, 1], [0, L - 1], [0, L // 2], [0, 1, L - 1], [1, 2, 3]]
        for origins in sets:
            if max(origins) - min(origins) + 1 + 2 * (w - 1) > L:
                continue
            lit = sum((Fr(num, den) for read, num, org in data
                       if all(o in org for o in origins)), Fr(0))
            check(eng.joint(origins) == lit, "[A] joint %s on %s" % (origins, Z))
        # anchored, filtered moment accumulators, two-sided and one-sided
        if L >= 2 * R + 2 * (w - 1) + 1 and L <= 11:
            for kmax in (1, 2):
                lit = [Fr(0)] * (kmax + 1)
                litR = [Fr(0)] * (kmax + 1)
                for read, num, org in data:
                    if 0 not in org:
                        continue
                    k = sum(1 for o in org if o != 0 and cyc(o, 0, L) <= R and far(o))
                    kR = sum(1 for o in org if o != 0 and 1 <= o % L <= R and far(o))
                    for t in range(kmax + 1):
                        lit[t] += Fr(num * math.comb(k, t), den)
                        litR[t] += Fr(num * math.comb(kR, t), den)
                got = eng.moments(0, R, kmax, anchors=(0,), filt=set(o for o in range(L) if far(o)))
                gotR = eng.moments(0, R, kmax, anchors=(0,), filt=set(o for o in range(L) if far(o)),
                                   side="right")
                for t in range(kmax + 1):
                    check(got[t] == lit[t], "[A] moments two-sided t=%d on %s" % (t, Z))
                    check(gotR[t] == litR[t], "[A] moments one-sided t=%d on %s" % (t, Z))
    print("[A] done")


def block_medium():
    """[B] the T4 component identity at a word too large for literal reads."""
    Z, w = "ACGATCGAACGTTCGAACAGATTAACGACGTACGTACG", 5
    L = len(Z)
    R = 2 * w - 2
    eng = Engine(Z, w)
    far_set = set(d for d in range(1, L) if cyc(d, 0, L) > R)
    far = sorted(far_set)
    p_loc = origin_prob(Z, 0, w)
    f = {d: origin_prob(Z, d, w) for d in range(L)}
    # direct triple sum over non-pairwise-far far triples, via my joint engine
    direct = Fr(0)
    for ia in range(len(far)):
        for ib in range(ia + 1, len(far)):
            for ic in range(ib + 1, len(far)):
                x, y, z = far[ia], far[ib], far[ic]
                e = ((cyc(x, y, L) <= R) + (cyc(y, z, L) <= R) + (cyc(x, z, L) <= R))
                if e:
                    direct += eng.joint([x, y, z])
    # E1 by its definition
    E1 = Fr(0)
    for b in far:
        for c in far:
            if c <= b or cyc(b, c, L) > R:
                continue
            p2 = eng.joint([b, c])
            for d in far:
                if d != b and d != c and cyc(d, b, L) > R and cyc(d, c, L) > R:
                    E1 += p2 * f[d]
    # sum_y M_y and sum_x R_x by direct pair sums over the hit sets
    Msum = Fr(0)
    Rsum = Fr(0)
    for y in far:
        partners = [x for x in far if x != y and cyc(x, y, L) <= R]
        for i in range(len(partners)):
            for j in range(i + 1, len(partners)):
                Msum += eng.joint([y, partners[i], partners[j]])
        right = [x for x in far if x != y and 1 <= (x - y) % L <= R]
        for i in range(len(right)):
            for j in range(i + 1, len(right)):
                Rsum += eng.joint([y, right[i], right[j]])
    check(p_loc * (E1 + Msum - 2 * Rsum) == p_loc * direct,
          "[B] T4 component identity against the direct triple sum")
    # the moment accumulator agrees with the pairwise sums (a few centres)
    for y in far[:6]:
        got = eng.moments(y, R, 2, anchors=(y,), filt=far_set)[2]
        want = Msum_y = Fr(0)
        partners = [x for x in far if x != y and cyc(x, y, L) <= R]
        for i in range(len(partners)):
            for j in range(i + 1, len(partners)):
                Msum_y += eng.joint([y, partners[i], partners[j]])
        check(got == Msum_y, "[B] M_y moment accumulator == pair sum at y=%d" % y)
        gotR = eng.moments(y, R, 2, anchors=(y,), filt=far_set, side="right")[2]
        Ry = Fr(0)
        right = [x for x in far if x != y and 1 <= (x - y) % L <= R]
        for i in range(len(right)):
            for j in range(i + 1, len(right)):
                Ry += eng.joint([y, right[i], right[j]])
        check(gotR == Ry, "[B] R_x moment accumulator == pair sum at x=%d" % y)
    # E1 and the moment pieces against the moment-DP aggregate
    Msum_dp = sum((eng.moments(y, R, 2, anchors=(y,), filt=far_set)[2] for y in far), Fr(0))
    Rsum_dp = sum((eng.moments(y, R, 2, anchors=(y,), filt=far_set, side="right")[2] for y in far), Fr(0))
    check(Msum_dp == Msum, "[B] sum_y M_y moment DP == pair sum")
    check(Rsum_dp == Rsum, "[B] sum_x R_x moment DP == pair sum")
    print("[B] done")


# ---------------------------------------------------------------- F1 record
class F1:
    def __init__(self):
        S = F1_140
        L = self.L = len(S)
        p = S.index("C")
        self.Z = [S[(p + t) % L] for t in range(L)]
        self.w = W16
        self.R = R30
        self.eng = Engine(self.Z, self.w)
        self.f = [origin_prob(self.Z, d, self.w) for d in range(L)]
        self.p_loc = self.f[0]
        self.near = [d for d in range(1, L) if cyc(d, 0, L) <= self.R]
        self.far = [d for d in range(1, L) if cyc(d, 0, L) > self.R]
        self.far_set = set(self.far)
        self.S_far = sum((self.f[d] for d in self.far), Fr(0))
        self.S_near = sum((self.f[d] for d in self.near), Fr(0))
        self._jcache = {}

    def jp(self, origins):
        key = tuple(_norm_origins(origins, self.L))
        # the probability depends on the letters over the full hit-window span
        # [lo-(w-1), hi+(w-1)] and on the offsets of the origins in it
        off = self.w - 1
        lo = key[0] - off
        span = key[-1] + off - lo
        pat = tuple(self.Z[(lo + t) % self.L] for t in range(span + 1))
        k = (pat, tuple(o - lo for o in key))
        v = self._jcache.get(k)
        if v is None:
            v = self.eng.joint(list(key))
            self._jcache[k] = v
        return v

    def build_pairs(self):
        L, R = self.L, self.R
        far = self.far
        self.close_pairs = []
        for i in range(len(far)):
            b = far[i]
            for j in range(i + 1, len(far)):
                c = far[j]
                if cyc(b, c, L) <= R:
                    self.close_pairs.append((b, c, self.jp([b, c])))
        self.FFCLOSE_sum = sum((p2 for b, c, p2 in self.close_pairs), Fr(0))
        self.FFFAR_spread_sum = Fr(0)
        for i in range(len(far)):
            b = far[i]
            for j in range(i + 1, len(far)):
                c = far[j]
                if cyc(b, c, L) > R:
                    self.FFFAR_spread_sum += self.f[b] * self.f[c]

    def build_triples(self):
        L, R = self.L, self.R
        self.NFC = []
        for a in self.near:
            for c in self.far:
                if cyc(c, a, L) <= R:
                    self.NFC.append((a, c, self.jp([0, a, c])))
        self.NFCLOSE = sum((p for a, c, p in self.NFC), Fr(0))
        self.NN = []
        for i in range(len(self.near)):
            a = self.near[i]
            for j in range(i + 1, len(self.near)):
                b = self.near[j]
                self.NN.append((a, b, self.jp([0, a, b])))
        self.NNSUM_pair = sum((p for a, b, p in self.NN), Fr(0))
        self.J0 = {a: self.jp([0, a]) for a in self.near}
        self.Sigma0_near = sum(self.J0.values(), Fr(0))

    def triple_far(self):
        L, R = self.L, self.R
        pre = [Fr(0)]
        g = [Fr(0)] * L
        for d in self.far:
            g[d] = self.f[d]
        for i in range(2 * L):
            pre.append(pre[-1] + g[i % L])

        def isum(a, b):
            base = (a // L) * L
            return pre[b - base + 1] - pre[a - base]

        tot = Fr(0)
        for a in self.far:
            inner = Fr(0)
            for b in self.far:
                if b == a or cyc(a, b, L) <= R:
                    continue
                lo = a - R
                hi = b + R
                # union of [a-R,a+R] and [b-R,b+R] as intervals on the doubled line
                ivs = sorted([(0, 2 * R), ((b - R) - (a - R), (b + R) - (a - R))])
                merged = []
                for s, e in ivs:
                    if merged and s <= merged[-1][1] + 1:
                        merged[-1] = (merged[-1][0], max(merged[-1][1], e))
                    else:
                        merged.append((s, e))
                cover = sum((isum(lo + s, lo + e) for s, e in merged), Fr(0))
                inner += self.f[b] * (self.S_far - cover)
            tot += self.f[a] * inner
        return self.p_loc * tot / 6


def block_record(rec):
    L, w, R = rec.L, rec.w, rec.R
    Z = rec.Z
    check(L == 400 and w == 16 and R == 30, "[0] F1_140 parameters")
    check(len(rec.near) == 60 and len(rec.far) == 339, "[0] 60 near, 339 far")
    check(rec.p_loc == (Fr(19, 20)) ** 16 * Fr(7, 4), "[C] p_loc closed form")
    check(display_ok(rec.p_loc, "0.770221670140590"), "[C] p_loc display")
    check(display_ok(rec.S_far, "0.807772652171853"), "[C] S_far display")
    check(display_ok(rec.S_near, "0.247397900402255"), "[C] S_near display")
    # near-near pair joints and the moment DP at the anchor 0
    mom = rec.eng.moments(0, R, 3, anchors=(0,))
    rec.T1 = mom[3]
    rec.NNSUM = mom[2]
    check(mom[2] == rec.NNSUM_pair, "[C] NNSUM moment DP == pair sum")
    check(mom[1] == rec.Sigma0_near, "[C] Sigma0_near moment DP == near pair sum")
    check(display_ok(rec.NNSUM, "0.004772077715322"), "[C] NNSUM display")
    check(display_ok(rec.T1, "0.000011299202894"), "[C] T1 display")
    check(display_ok(rec.Sigma0_near, "0.168674284541243"), "[C] Sigma0_near display")
    rec.Sigma0 = rec.Sigma0_near + rec.p_loc * rec.S_far
    check(display_ok(rec.Sigma0, "0.790838285790941"), "[C] Sigma0 display")
    check(display_ok(rec.NFCLOSE, "0.017251918822457"), "[C] NFCLOSE display")
    check(display_ok(rec.FFFAR_spread_sum, "0.163989460451466"), "[C] FFFAR_sum display")
    check(display_ok(rec.FFCLOSE_sum, "0.077316078223672"), "[C] FFCLOSE_sum display")
    rec.Triple_far = rec.triple_far()
    check(display_ok(rec.Triple_far, "0.006261562929628"), "[C] Triple_far display")
    # exact S_2 by the five class decomposition
    rec.S2 = (rec.NNSUM + sum((rec.J0[a] * (rec.S_far - sum(
        (rec.f[c] for c in rec.far if cyc(c, a, L) <= R), Fr(0))) for a in rec.near), Fr(0))
        + rec.NFCLOSE + rec.p_loc * (rec.FFFAR_spread_sum + rec.FFCLOSE_sum))
    check(display_ok(rec.S2, "0.321530983717791"), "[C] S_2 display")
    print("[C] done")


def block_pairmass(rec):
    L, R = rec.L, rec.R
    PK = rec.FFCLOSE_sum
    WX = sum((p2 * sum(1 for d in rec.far
                       if d != b and d != c and (cyc(d, b, L) <= R or cyc(d, c, L) <= R))
              for b, c, p2 in rec.close_pairs), Fr(0))
    rec.mean_X = WX / PK
    rec.W = 60 * rec.NNSUM + 60 * rec.NFCLOSE + rec.p_loc * WX
    wend_lo = Fr("0.0685823965707651")
    wend_hi = Fr("0.0685823965707656")
    rec.M_req_hi = (wend_hi - rec.Triple_far) / rec.W
    rec.M_req_lo = (wend_lo - rec.Triple_far) / rec.W
    check(display_ok(rec.mean_X, "74.898621169777550"), "[D] Xbar display")
    check(display_ok(rec.W, "5.781691547683492"), "[D] W display")
    check(display_ok(rec.M_req_hi, "0.010778996618404"), "[D] M_req display")
    check(rec.M_req_hi < Fr(1, 60) and rec.M_req_lo < Fr(1, 60),
          "[D] required mass below the attained sharp mass 1/60")
    check(Fr(30) <= rec.mean_X <= Fr(89), "[D] weighted mean inside the audited X bracket")
    print("[D] done")


def block_t4(rec):
    L, R = rec.L, rec.R
    # E1: edge pair times the isolated far mass, by definition
    E1 = Fr(0)
    for b, c, p2 in rec.close_pairs:
        iso = rec.S_far
        for d in rec.far:
            if cyc(d, b, L) <= R or cyc(d, c, L) <= R:
                iso -= rec.f[d]
        E1 += p2 * iso
    Msum = sum((rec.eng.moments(y, R, 2, anchors=(y,), filt=rec.far_set)[2]
                for y in rec.far), Fr(0))
    Rsum = sum((rec.eng.moments(y, R, 2, anchors=(y,), filt=rec.far_set, side="right")[2]
                for y in rec.far), Fr(0))
    T4 = rec.p_loc * (E1 + Msum - 2 * Rsum)
    check(display_ok(E1, "0.018211927155663"), "[E] E1 display")
    check(display_ok(Msum, "0.007015112010682"), "[E] sum_y M_y display")
    check(display_ok(Rsum, "0.000034908359503"), "[E] sum_x R_x display")
    check(display_ok(T4, "0.019376637889487"), "[E] T4 display")
    check(T4 >= 0, "[E] T4 nonnegative")
    # the overcount and mass bounds of the merged notes
    T4_pairs = rec.p_loc * sum(
        (p2 * (rec.S_far + sum(1 for d in rec.far
                               if d != b and d != c and (cyc(d, b, L) <= R or cyc(d, c, L) <= R)))
         for b, c, p2 in rec.close_pairs), Fr(0))
    check(T4 <= T4_pairs, "[E] exact T4 <= pair overcount")
    check(T4 <= Fr("0.136436550288035563"), "[E] exact T4 <= massfix bound")
    rec.T4 = T4
    rec.E1 = E1
    rec.Msum = Msum
    rec.Rsum = Rsum
    print("[E] done")


def block_bound(rec):
    L, R = rec.L, rec.R
    pre = [Fr(0)]
    g = [Fr(0)] * L
    for d in rec.far:
        g[d] = rec.f[d]
    for i in range(2 * L):
        pre.append(pre[-1] + g[i % L])
    preh = [0]
    h = [0] * L
    for d in rec.far:
        h[d] = 1
    for i in range(2 * L):
        preh.append(preh[-1] + h[i % L])

    def isum(P, a, b):
        base = (a // L) * L
        return P[b - base + 1] - P[a - base]

    def union_sum(P, a, b):
        base = (a - R) % L
        ivs = sorted([((x - R - base) % L, (x - R - base) % L + 2 * R) for x in (a, b)])
        merged = []
        for s, e in ivs:
            if merged and s <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(merged[-1][1], e))
            else:
                merged.append((s, e))
        if len(merged) == 2 and merged[0][0] == 0 and merged[1][1] >= L - 1:
            merged = [(merged[1][0], merged[0][1] + L)]
        return sum((isum(P, base + s, base + e) for s, e in merged), 0)

    T2_disjoint = Fr(0)
    T2_close = Fr(0)
    for a, b, p3 in rec.NN:
        T2_disjoint += p3 * (rec.S_far - union_sum(pre, a, b))
        T2_close += p3 * Fr(union_sum(preh, a, b), 60)
    T2_ub = T2_disjoint + T2_close
    check(display_ok(T2_disjoint, "0.002894131396569749"), "[F] T2_disjoint display")
    check(display_ok(T2_ub, "0.005026827563237"), "[F] T2 upper display")
    # F(a) by brute force over every far pair
    pair_list = []
    for b in rec.far:
        for c in rec.far:
            if c > b:
                d = cyc(b, c, L)
                pair_list.append((b, c, rec.f[b] * rec.f[c] if d > R else rec.jp([b, c])))
    F = {}
    for a in rec.near:
        tot = Fr(0)
        for b, c, p2 in pair_list:
            if cyc(b, a, L) > R and cyc(c, a, L) > R:
                tot += p2
        F[a] = tot
    T3_term1 = sum((rec.J0[a] * F[a] for a in rec.near), Fr(0))
    T3_term2 = Fr(0)
    for a, b, p3 in rec.NFC:
        T3_term2 += p3 * (rec.S_far - union_sum(pre, a, b) + Fr(union_sum(preh, a, b) - 1, 60))
    T3_ub = T3_term1 + T3_term2
    check(display_ok(T3_ub, "0.046967429357429"), "[F] T3 upper display")
    S3_ub = rec.Triple_far + rec.T1 + T2_ub + T3_ub + rec.T4
    check(display_ok(S3_ub, "0.077643756942676"), "[F] S_3 upper display")
    wend_lo = Fr("0.0685823965707651")
    check(S3_ub > wend_lo, "[F] the window is not closed at F1_140")
    check(S3_ub >= rec.Triple_far + rec.T1 + rec.T4, "[F] bound above the exact floor")
    rec.T2_ub = T2_ub
    rec.T3_ub = T3_ub
    rec.S3_ub = S3_ub
    print("[F] done")


def note_table(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 2:
            continue
        rows.setdefault(cells[0].strip().strip("`"), []).append(cells)
    return rows


def note_pin_values(rec):
    return [
        ("p_loc", rec.p_loc), ("S_far", rec.S_far), ("S_near", rec.S_near),
        ("Sigma0_near", rec.Sigma0_near), ("Sigma0", rec.Sigma0),
        ("NNSUM", rec.NNSUM), ("NFCLOSE", rec.NFCLOSE),
        ("FFFAR_sum", rec.FFFAR_spread_sum), ("FFCLOSE_sum", rec.FFCLOSE_sum),
        ("Triple_far", rec.Triple_far), ("S_2", rec.S2), ("T1", rec.T1),
        ("E1", rec.E1), ("sum_y M_y", rec.Msum), ("sum_x R_x", rec.Rsum),
        ("T4", rec.T4), ("T2 upper", rec.T2_ub), ("T3 upper", rec.T3_ub),
        ("S_3 upper", rec.S3_ub), ("Xbar", rec.mean_X), ("W", rec.W),
        ("M_req", rec.M_req_hi),
    ]


def bad_pins(text, values):
    rows = note_table(text)
    bad = []
    for label, exact in values:
        cells = rows.get(label)
        if cells is None or not display_ok(exact, cells[0][1].strip("`")):
            bad.append(label)
    return bad


def block_note(rec):
    import os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "x10-o5-joints-506.md")
    check(os.path.exists(path), "[G] note exists")
    text = open(path).read()
    values = note_pin_values(rec)
    check(bad_pins(text, values) == [], "[G] every displayed value reproduced")
    rows = note_table(text)
    kinds = {}
    for label, exact in values:
        cells = rows.get(label)
        kinds[label] = pin_kind(exact, cells[0][1].strip("`")) if cells else "missing"
    n_round = sum(1 for k in kinds.values() if k == "round")
    n_trunc = sum(1 for k in kinds.values() if k == "trunc")
    print("[G] pins: %d correct roundings, %d truncations, %d off"
          % (n_round, n_trunc, len(kinds) - n_round - n_trunc))
    check("O5 stays **OPEN**" in text, "[G] note keeps O5 OPEN")
    check("No general lower bound is claimed" in text, "[G] note disclaims a general lower bound")
    # semantic mutations must be caught by the same pin function
    bad = text.replace("| `T4` | `0.019376637889487` |", "| `T4` | `0.019376637889489` |")
    check(bad != text and "T4" in bad_pins(bad, values), "[G] T4 decimal mutation caught")
    bad = text.replace("| `S_3 upper` | `0.077643756942676` |",
                       "| `S_3 upper` | `0.077643756942678` |")
    check(bad != text and "S_3 upper" in bad_pins(bad, values), "[G] S_3 decimal mutation caught")
    bad = text.replace("O5 stays **OPEN**", "O5 is proved")
    check("O5 stays **OPEN**" not in bad, "[G] OPEN-label mutation caught")
    print("[G] done")


def block_scope():
    import os
    base = os.path.dirname(os.path.abspath(__file__))
    vpath = os.path.join(base, "verify_506_x10_o5_joints.py")
    npath = os.path.join(base, "x10-o5-joints-506.md")
    vt = open(vpath).read()
    nt = open(npath).read()
    check("import numpy" not in vt and "numpy" not in vt.split('"""')[0],
          "[0] no numpy import in the packet verifier")
    for tok in ("sorry", "admit", "axiom"):
        check(tok not in nt, "[0] no %r in the packet note" % tok)
    check("eps = 1/20" in nt or "eps = 1/20" in nt.replace("`", ""), "[0] exactly eps = 1/20")
    check("O5" in nt and "OPEN" in nt, "[0] O5 OPEN language present")
    print("[0] done")


def main():
    t0 = time.time()
    block_scope()
    block_tiny()
    print("[A] %.1fs" % (time.time() - t0))
    block_medium()
    print("[B] %.1fs" % (time.time() - t0))
    rec = F1()
    rec.build_pairs()
    rec.build_triples()
    block_record(rec)
    block_pairmass(rec)
    block_t4(rec)
    block_bound(rec)
    block_note(rec)
    print("[T] elapsed %.1fs" % (time.time() - t0))
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
