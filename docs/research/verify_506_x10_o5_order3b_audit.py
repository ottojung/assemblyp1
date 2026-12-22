#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-order3b-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written from the definitions and the note, with no repository module imported
and no code shared with verify_506_x10_o5_order3b.py (or any other verifier):

  [0] own constants: p_loc two ways and as an exact fraction; an own
      atanh-series bracket for ln 2 and an own isqrt bracket for s(400);
      c, z_need, the gate constant and the identity
      1 - p_loc - z_need = (7/30 - s)/2 at both brackets of s;
  [A] the alternating expansion as exact algebra: the per-j identity, the
      remainder sign, and the expectation form on a synthetic rational law;
  [B] the structural facts of F1_140 from the letters (length, singletons,
      c*, p, primitivity, cyclic runs, far singleton);
  [C] own hit DP: f(d) for every origin, S_sum, the near/far split, J(0,d),
      Sigma0 and the K ledger against the audited displays;
  [D] the near-near three-origin sum by an own moment DP, validated against
      a direct pair sum at a small R, and against the recorded display;
  [E] the far-origin chain sums by an own subset DP, with a direct pair check;
  [F] the near-far close pair sum by an own category moment DP, the exact
      S_2 lower bound, and the rounding directions of its displays;
  [G] the star at origin 16 by own joint DPs and exact products;
  [H] the spanning-tree certificate: all 1770 near-near joint weights, the
      exact products, Kruskal.  It reproduces the note's W_tree from the
      note's edge set, shows that 30 selected edges of that set use
      non-exact products for the near residues L-30..L-1 (overestimating
      them), and computes a certified W_tree over the exact-product edge set;
  [I] the gap arithmetic with the repaired W_tree, and the rounding
      directions of every displayed inequality;
  [P] exact parsing of the note tables, of the O5 gap-map paragraph, and of
      the statement-level claims (exact required/forbidden phrases);
  [M] at least ten mutations of the note and gap map, including
      statement-level ones, each required to break a pin.

Standard library only; exact Fraction/integer arithmetic in every exact
decision; no randomness; one process.
"""

import math
import os
import re
import resource
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}
W = 16
Q = Fr(19, 20)
P_LOC = Q ** 16 * Fr(7, 4)

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 463
QUICK = "--quick" in sys.argv


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def rounded(cell, exact):
    """The cell is the exact value rounded at its printed precision."""
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    return Fr(int(ip + fp), 10 ** k) == Fr(round(exact * 10 ** k), 10 ** k)


# --------------------------------------------------------------- constants
def atanh_ln2(terms=60):
    """Rigorous [lo, hi] for ln 2 = 2 atanh(1/3)."""
    z = Fr(1, 3)
    s = Fr(0)
    zp = z
    for k in range(terms):
        s += zp / (2 * k + 1)
        zp *= z * z
    tail = zp / (2 * terms + 1) / (1 - z * z)
    return 2 * s, 2 * (s + tail)


def sqrt_bracket(x, digits=25):
    """Rigorous [lo, hi] for sqrt(x), x a nonnegative Fraction."""
    assert x >= 0
    scale = 10 ** digits
    n = x.numerator * scale * scale
    d = x.denominator
    a = math.isqrt(n // d)
    lo = Fr(a, scale)
    hi = Fr(a + 1, scale)
    assert lo * lo <= x <= hi * hi
    return lo, hi


LN2_LO, LN2_HI = atanh_ln2(60)
S400_LO, _ = sqrt_bracket(LN2_LO / 800)
_, S400_HI = sqrt_bracket(LN2_HI / 800)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
Z_NEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2


def block_constants():
    check(P_LOC == Q ** 16 * Fr(7, 4), "[0] p_loc = q^16 (7/4)")
    check(P_LOC == 16 * Q ** 16 - 15 * Q ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI and LN2_HI - LN2_LO < Fr(1, 10 ** 30), "[0] ln 2 bracket")
    check(Fr(693147, 10 ** 6) < LN2_LO and LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 in (0.693147, 0.693148)")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets")
    check(Fr(29435, 10 ** 6) < S400_LO and S400_HI < Fr(29436, 10 ** 6),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6), "[0] c bracket")
    check(Fr(101949, 10 ** 6) < GATE_LO < GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate constant in (0.101949, 0.101950)")
    check(GATE_HI > Fr("0.101949041"), "[0] gate exceeds the note's 0.101949041")
    check(GATE_HI < Fr("0.101949042"), "[0] gate below 0.101949042")
    for sb in (S400_LO, S400_HI):
        zn = (C_THR + sb - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - sb) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2")
    check(Fr(127829, 10 ** 6) < Z_NEED_LO < Z_NEED_HI < Fr(127830, 10 ** 6),
          "[0] z_need bracket")


# ---------------------------------------------------------------- the word
class Word:
    """F1_140 in Z coordinates: Z[t] = S[(p+t) mod L], anchors Z[-j..-j+15]."""

    def __init__(self, S, w=W):
        self.S = S
        self.L = len(S)
        self.w = w
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % self.L] for t in range(self.L)]
        self.patterns = ["".join(S[(self.p - j + i) % self.L] for i in range(w))
                         for j in range(w)]
        self._automaton()

    def _automaton(self):
        goto = [{}]
        out = [set()]
        for idx, pat in enumerate(self.patterns):
            node = 0
            for ch in pat:
                if ch not in goto[node]:
                    goto[node][ch] = len(goto)
                    goto.append({})
                    out.append(set())
                node = goto[node][ch]
            out[node].add(idx)
        n = len(goto)
        trans = [[0] * 4 for _ in range(n)]
        outs = [frozenset() for _ in range(n)]
        fail = [0] * n
        queue = []
        for ci in range(4):
            v = goto[0].get(ALPH[ci], 0)
            trans[0][ci] = v
            if v:
                queue.append(v)
        head = 0
        while head < len(queue):
            v = queue[head]
            head += 1
            outs[v] = frozenset(out[v] | outs[fail[v]])
            for ci in range(4):
                u = goto[v].get(ALPH[ci])
                if u is not None:
                    fail[u] = trans[fail[v]][ci]
                    trans[v][ci] = u
                    queue.append(u)
                else:
                    trans[v][ci] = trans[fail[v]][ci]
        outs[0] = frozenset(out[0])
        self.trans = trans
        self.outs = outs
        self.nstate = n
        self.outbits = []
        off = self.w - 1
        for v in range(n):
            m = 0
            for j in outs[v]:
                m |= 1 << (off - j)
            self.outbits.append(m)

    # --- exact joint probability P[O_d for every d in origins] -----------
    def joint(self, origins):
        """(numerator, span): exact probability = numerator / 60^span."""
        off = self.w - 1
        origins = sorted(set(origins))
        k = len(origins)
        full = (1 << k) - 1
        lo, hi = origins[0] - off, origins[-1] + off
        assert hi - lo + 1 <= self.L, "span must be at most L"
        trans, outbits = self.trans, self.outbits
        tgt = {o: 1 << i for i, o in enumerate(origins)}
        masklim = (1 << (off + 1)) - 1
        shift = off + 1
        dp = {0: 1}
        for u in range(lo, hi + 1):
            a = AID[self.Z[u % self.L]]
            fin = tgt.get(u - off, 0)
            ndp = {}
            for key, wt in dp.items():
                fm = key & full
                rest = key >> k
                pm = rest & masklim
                st = rest >> shift
                row = trans[st]
                for ci in range(4):
                    ns = row[ci]
                    npm = pm | outbits[ns]
                    nfm = fm
                    if (npm >> off) & 1:
                        nfm |= fin
                    npm = (npm & ((1 << off) - 1)) << 1
                    nk = (((ns << shift) | npm) << k) | nfm
                    wgt = 57 if ci == a else 1
                    ndp[nk] = ndp.get(nk, 0) + wt * wgt
            dp = ndp
        tot = sum(wt for key, wt in dp.items() if key & full == full)
        return tot, hi - lo + 1

    def prob(self, origins):
        num, span = self.joint(origins)
        return Fr(num, Fr(60) ** span)

    # --- exact marginal f(d) = P[O_d] by the no-hit complement -----------
    def hit(self, d, cache):
        off = self.w - 1
        key = tuple(self.Z[(d - off + i) % self.L] for i in range(2 * self.w - 1))
        if key in cache:
            return cache[key]
        dp = [0] * self.nstate
        dp[0] = 1
        for step in range(2 * self.w - 1):
            a = AID[key[step]]
            j = 2 * off - step
            ndp = [0] * self.nstate
            for st in range(self.nstate):
                wt = dp[st]
                if not wt:
                    continue
                row = self.trans[st]
                if 0 <= j <= off:
                    for ci in range(4):
                        ns = row[ci]
                        if j in self.outs[ns]:
                            continue
                        ndp[ns] += wt * (57 if ci == a else 1)
                else:
                    for ci in range(4):
                        ndp[row[ci]] += wt * (57 if ci == a else 1)
            dp = ndp
        val = Fr(1) - Fr(sum(dp), 60 ** (2 * self.w - 1))
        cache[key] = val
        return val

    # --- E[C(N_near,2) 1_{O_0}] by a moment DP ---------------------------
    def near_near(self, R=30):
        off = self.w - 1
        lo, hi = -R - 2 * off, R + off
        assert hi - lo + 1 <= self.L
        dp = {(0, 0, 0): (1, 0, 0)}
        for u in range(lo, hi + 1):
            a = AID[self.Z[u % self.L]]
            ndp = {}
            for (st, pm, o0), (c0, c1, c2) in dp.items():
                row = self.trans[st]
                for ci in range(4):
                    ns = row[ci]
                    npm = pm | self.outbits[ns]
                    n0, n1, n2 = o0, c1, c2
                    if (npm >> off) & 1:
                        o = u - off
                        if o == 0:
                            n0 = 1
                        elif -R <= o <= R:
                            n2 += c1
                            n1 += c0
                    npm = (npm & ((1 << off) - 1)) << 1
                    key = (ns, npm, n0)
                    p0, p1, p2 = ndp.get(key, (0, 0, 0))
                    wgt = 57 if ci == a else 1
                    ndp[key] = (p0 + c0 * wgt, p1 + n1 * wgt, p2 + n2 * wgt)
            dp = ndp
        t0 = t2 = 0
        for (st, pm, o0), (c0, c1, c2) in dp.items():
            if o0:
                t0 += c0
                t2 += c2
        den = Fr(60) ** (hi - lo + 1)
        return Fr(t2, den), Fr(t0, den), len(dp)

    # --- near/far category cross moment at R ----------------------------
    def category(self, R):
        """(P[O_0], sum over near-far pairs with |d| <= R of P[O_0 O_a O_b])."""
        off = self.w - 1
        lo, hi = -R - 2 * off, R + off
        assert hi - lo + 1 <= self.L
        dp = {(0, 0, 0): (1, 0, 0, 0)}  # (c0, c_near, c_far, c_cross)
        for u in range(lo, hi + 1):
            a = AID[self.Z[u % self.L]]
            ndp = {}
            for (st, pm, o0), (c0, cn, cf, cnf) in dp.items():
                row = self.trans[st]
                for ci in range(4):
                    ns = row[ci]
                    npm = pm | self.outbits[ns]
                    n0, nn, nf, ncnf = o0, cn, cf, cnf
                    if (npm >> off) & 1:
                        o = u - off
                        if o == 0:
                            n0 = 1
                        elif min(o % self.L, self.L - o % self.L) <= 30:
                            ncnf += cf
                            nn += c0
                        elif min(o % self.L, self.L - o % self.L) <= R:
                            ncnf += cn
                            nf += c0
                    npm = (npm & ((1 << off) - 1)) << 1
                    key = (ns, npm, n0)
                    p = ndp.get(key, (0, 0, 0, 0))
                    wgt = 57 if ci == a else 1
                    ndp[key] = (p[0] + c0 * wgt, p[1] + nn * wgt,
                                p[2] + nf * wgt, p[3] + ncnf * wgt)
            dp = ndp
        s0 = snf = 0
        for (st, pm, o0), (c0, cn, cf, cnf) in dp.items():
            if o0:
                s0 += c0
                snf += cnf
        den = Fr(60) ** (hi - lo + 1)
        return Fr(s0, den), Fr(snf, den)


# --------------------------------------------------------------------- [B]
def block_family():
    S = "A" + "C" + "A" * 140 + "G" + "T" * 257
    wd = Word(S)
    check(len(S) == 400 and wd.L == 400, "[B] length 400")
    check(sorted(ch for ch in wd.cnt if wd.cnt[ch] == 1) == ["C", "G"],
          "[B] singletons C and G")
    check(wd.c == "C" and wd.p == 1, "[B] c* = C at p = 1")
    check(all(S != S[:k] * (len(S) // k) for k in range(1, len(S)) if len(S) % k == 0),
          "[B] primitive")
    runs = []
    i = 0
    while i < len(S):
        j = i
        while j < len(S) and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        runs[0] = (runs[0][0], runs[0][1] + runs[-1][1])
        runs.pop()

    def canon(rs):
        return min(tuple(rs[k:] + rs[:k]) for k in range(len(rs)))

    check(canon(runs) == canon([("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
          "[B] exact cyclic runs")
    far = [t for t in range(wd.L)
           if wd.cnt[wd.Z[t]] == 1 and min(t, wd.L - t) >= W]
    check(len(far) == 1 and wd.Z[far[0]] == "G", "[B] unique far singleton is G")
    return wd


# --------------------------------------------------------------------- [A]
def binom(n, k):
    if k < 0:
        return 0
    if n >= 0:
        return Fr(math.comb(n, k)) if k <= n else Fr(0)
    if n == -1:
        return Fr((-1) ** k)
    raise ValueError(n)


def block_algebra():
    for j in range(1, 21):
        for m in range(2, 9):
            am = sum(((-1) ** k) * binom(j, k) for k in range(2, m + 1))
            rem = ((-1) ** (m + 1)) * binom(j - 1, m)
            check(am + rem == j - 1, "[A] per-j identity j=%d m=%d" % (j, m))
            check(binom(j - 1, m) >= 0, "[A] remainder sign j=%d m=%d" % (j, m))
        check(binom(j, 2) - (j - 1) == binom(j - 1, 2), "[A] C(j,2)-(j-1)=C(j-1,2)")
    # the expectation form on a synthetic rational law
    raw = [Fr(1, 2 ** (j + 1)) for j in range(11)]
    tot = sum(raw)
    Pj = [x / tot for x in raw]
    Sk = [sum(binom(j, k) * Pj[j] for j in range(11)) for k in range(0, 9)]
    K = sum(max(j - 1, 0) * Pj[j] for j in range(11))
    for m in range(2, 9):
        Am = sum(((-1) ** k) * Sk[k] for k in range(2, m + 1))
        rem = ((-1) ** (m + 1)) * sum(binom(j - 1, m) * Pj[j] for j in range(1, 11))
        check(K == Am + rem, "[A] expectation form m=%d" % m)
        if m % 2:
            check(K >= Am, "[A] odd order is a lower certificate m=%d" % m)
        else:
            check(K <= Am, "[A] even order is an upper certificate m=%d" % m)


# --------------------------------------------------------------------- [C]
def block_masses(wd):
    L = wd.L
    cache = {}
    f = {d: wd.hit(d, cache) for d in range(1, L)}
    check(wd.hit(0, cache) == P_LOC, "[C] f(0) = p_loc")
    S_sum = sum(f.values())
    check(rounded("1.055170553", S_sum), "[C] S_sum reproduces the audited display")
    near = [d for d in range(1, L) if min(d, L - d) <= 30]
    far = [d for d in range(1, L) if min(d, L - d) >= 31]
    check(len(far) == 339, "[C] 339 far origins")
    S_far = sum(f[d] for d in far)
    J = {}
    for d in range(1, 31):
        J[d] = wd.prob([0, d])
        J[-d] = wd.prob([0, -d])
        check(J[d] <= min(f[d], P_LOC), "[C] J(0,%d) <= min(f, p_loc)" % d)
        check(J[-d] <= min(f[L - d], P_LOC), "[C] J(0,-%d) <= min(f, p_loc)" % d)
    Sig0 = sum(J.values()) + P_LOC * S_far
    check(rounded("0.790838286", Sig0), "[C] Sigma0 reproduces the audited display")
    P0 = Fr("0.241562960123128")
    R15 = Fr(5, 10 ** 16)
    K = Sig0 - (P_LOC - P0)
    check(abs(K - Fr("0.262179576")) <= Fr(5, 10 ** 10) + R15,
          "[C] K reproduces the audited display")
    check(rounded("0.262179576", Fr("0.262179575773")), "[C] K ledger cell")
    check(Fr("0.335228692430462") > Fr(1, 3), "[C] F1_140 above the gate")
    # NearFar, the exact near-far disjoint part
    NF = Fr(0)
    for a in [d for d in range(-30, 31) if d]:
        for b in far:
            if cyc(b, a, L) >= 31:
                NF += J[a] * f[b]
    check(rounded("0.113648232", NF), "[C] NearFar reproduces the audited display")
    return f, J, NF


# --------------------------------------------------------------------- [D]
def block_nearnear(wd):
    nn, p0, states = wd.near_near(30)
    check(p0 == P_LOC, "[D] near-near DP reproduces P[O_0] = p_loc")
    check(states > 1000, "[D] near-near DP state count")
    check(rounded("0.004772078", nn), "[D] near-near reproduces its 9-decimal cell")
    # validate the moment DP against a direct pair sum at a smaller R
    R = 5
    direct = Fr(0)
    near = [d for d in range(-R, R + 1) if d]
    for i, a in enumerate(near):
        for b in near[i + 1:]:
            direct += wd.prob([0, a, b])
    small, p0s, _ = wd.near_near(R)
    check(small == direct, "[D] moment DP equals the direct pair sum at R=5")
    check(p0s == P_LOC, "[D] P[O_0] at R=5")
    return nn


# --------------------------------------------------------------------- [E]
def far_chain(f, L, kmax):
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    dp = [[Fr(0)] * (kmax + 1) for _ in range(len(far))]
    for i, a in enumerate(far):
        dp[i][1] = f[a]
    for i in range(len(far)):
        for j in range(i):
            if cyc(far[j], far[i], L) >= 31:
                for k in range(1, kmax):
                    if dp[j][k]:
                        dp[i][k + 1] += dp[j][k] * f[far[i]]
    res = [Fr(0)] * (kmax + 1)
    for i in range(len(far)):
        for k in range(1, kmax + 1):
            res[k] += dp[i][k]
    return [P_LOC * r for r in res], far


def block_farsums(f, L):
    sums, far = far_chain(f, L, 5)
    check(len(far) == 339, "[E] far origin count")
    # direct pair check
    direct = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cyc(a, b, L) >= 31:
                direct += f[a] * f[b]
    check(sums[2] == P_LOC * direct, "[E] chain DP pair term equals the direct pair sum")
    check(rounded("0.126308236", sums[2]), "[E] Pair_far display")
    check(rounded("0.006261563", sums[3]), "[E] Triple_far display")
    check(rounded("0.000119026881", sums[4]), "[E] Quad_far display")
    check(rounded("0.000001061094151", sums[5]), "[E] Quint_far display")
    check(sums[2] > sums[3] > sums[4] > sums[5] > 0, "[E] far sums strictly decreasing")
    return sums


# --------------------------------------------------------------------- [F]
def block_pairlower(wd, f, J, nn, NF, sums):
    L = wd.L
    p0, cnf = wd.category(60)
    check(p0 == P_LOC, "[F] R=60 category DP reproduces P[O_0]")
    spread = Fr(0)
    for a in [d for d in range(-30, 31) if d]:
        for b in list(range(31, 61)) + list(range(-60, -30)):
            if cyc(a, b, L) >= 31:
                spread += J[a] * f[b % L]
    class3 = cnf - spread
    check(class3 > 0, "[F] near-far close sum positive")
    check(rounded("0.017251919", class3), "[F] NearFarClose display")
    S2 = nn + NF + sums[2] + class3
    kre = Fr("0.252948587147")
    check(S2 > kre, "[F] S_2 lower bound exceeds K_req")
    check(rounded("0.261980464820", S2), "[F] S_2 lower cell at 12 decimals")
    check(S2 >= Fr("0.261980464819"), "[F] safe floor display")
    check(S2 < Fr("0.261980464820"), "[F] the note's >= 0.261980464820 is not certified")
    check(S2 - kre >= Fr("0.009031877"), "[F] safe window end floor")
    check(S2 - kre < Fr("0.009031878"), "[F] the note's >= 0.009031878 is not certified")
    return class3, S2


# --------------------------------------------------------------------- [G]
def block_star(wd, f, J):
    L = wd.L
    j0_16 = J[16]
    check(rounded("0.006250", j0_16), "[G] J(0,16) 6-decimal cell")
    near_edges = Fr(0)
    for d in range(-30, 31):
        if d in (0, 16):
            continue
        near_edges += wd.prob([0, 16, d])
    far_edges = Fr(0)
    nprod = 0
    for d in range(31, L - 30):
        if cyc(d, 16, L) > 30:
            far_edges += j0_16 * f[d]
            nprod += 1
        else:
            far_edges += wd.prob([0, 16, d])
    star = near_edges + far_edges
    check(nprod == 323, "[G] 323 far star edges are disjoint products")
    check(rounded("0.005069709", star), "[G] recorded star T_star reproduced")
    # the order-3 repair: the edge at 31 is not a product
    check(wd.prob([0, 16, 31]) != j0_16 * f[31], "[G] edge at 31 is not a product")
    return star


# --------------------------------------------------------------------- [H]
class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        self.p[ra] = rb
        return True


def kruskal(edges, nvert):
    edges = sorted(edges, key=lambda e: e[0], reverse=True)
    uf = UF(nvert)
    w = Fr(0)
    used = 0
    chosen = []
    for wt, a, b, tag in edges:
        if uf.union(a, b):
            w += wt
            chosen.append((wt, a, b, tag))
            used += 1
            if used == nvert - 2:
                break
    return w, used, chosen


def block_tree(wd, f, J):
    L = wd.L
    near = [d for d in range(-30, 31) if d]
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    t0 = time.time()
    nnw = {}
    for i, a in enumerate(near):
        for b in near[i + 1:]:
            nnw[(a, b)] = wd.prob([0, a, b])
    check(max(nnw.values()) < Fr(5, 100000), "[H] largest near-near edge below 5e-5")
    correct = [(wt, a % L, b % L, ("nn", a, b)) for (a, b), wt in nnw.items()]
    for a in near:
        for b in far:
            if cyc(a, b, L) >= 31:
                correct.append((J[a] * f[b], a % L, b, ("nf", a, b)))
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cyc(a, b, L) >= 31:
                correct.append((P_LOC * f[a] * f[b], a, b, ("ff", a, b)))
    W_corr, used, _ = kruskal(correct, L)
    check(used == L - 2, "[H] corrected tree spans all 399 vertices")
    check(rounded("0.006366676148", W_corr), "[H] corrected W_tree display")
    # the note's edge set: the same products, but b in L-30..L-1 treated as far
    note_edges = list(correct)
    for a in near:
        for b in range(L - 30, L):
            if cyc(a, b, L) >= 31 and a % L != b:
                note_edges.append((J[a] * f[b], a % L, b, ("nfnear", a, b)))
    W_note, used2, chosen = kruskal(note_edges, L)
    check(used2 == L - 2, "[H] note-style tree spans all 399 vertices")
    check(rounded("0.006371297532", W_note),
          "[H] the note's W_tree reproduced from its edge set")
    over = Fr(0)
    nover = 0
    for wt, a, b, tag in chosen:
        if tag[0] == "nfnear":
            exact = wd.prob([0, tag[1], tag[2] - L])
            if exact < wt:
                over += wt - exact
                nover += 1
    check(nover == 30, "[H] 30 selected note-style edges overestimate their exact value")
    check(rounded("0.000004622406", over),
          "[H] total overestimate of the note's selected tree")
    check(W_note - over < W_corr, "[H] the corrected tree beats the corrected note tree")
    check(W_corr > Fr("0.00636") and W_corr < Fr("0.00637"), "[H] corrected tree range")
    print("# [H] W_corr %.15f W_note %.15f over %.12f (%.1f s)"
          % (float(W_corr), float(W_note), float(over), time.time() - t0))
    return W_corr


# --------------------------------------------------------------------- [I]
def block_gaps(W, star, S2):
    kre = Fr("0.252948587147")
    R15 = Fr(5, 10 ** 16)
    R9 = Fr(5, 10 ** 10)
    P = Fr("0.335228692430462")
    Sig0 = Fr("0.790838286")
    kreq_lo = (Sig0 - R9) + (P - R15 + Fr(1, 10) + S400_LO - 2 * P_LOC) / 2
    kreq_hi = (Sig0 + R9) + (P + R15 + Fr(1, 10) + S400_HI - 2 * P_LOC) / 2
    check(kreq_lo <= kre <= kreq_hi, "[I] K_req ledger value inside the bracket")
    check(rounded("0.252948587", kre), "[I] K_req 9-decimal cell")
    qub = P + R15 - P_LOC + Sig0 + R9 - W
    check(qub <= Fr("0.349478633"), "[I] Q upper display is a safe upper bound")
    check(qub > Fr("0.349478632"), "[I] Q upper display is tight (632 is not enough)")
    check(qub - GATE_HI >= Fr("0.247529591"), "[I] Q-side gap display")
    gap = kre - W
    check(rounded("0.246581911", gap), "[I] K_req - W_tree display")
    pct = W / kre
    check(pct > Fr(251, 10000) and pct < Fr(252, 10000), "[I] 2.52% at two decimals")
    check(W > star, "[I] the tree dominates the star")
    check(W - star > Fr("0.0012"), "[I] tree-star improvement")
    check(S2 > kre and S2 - kre > Fr("0.009"), "[I] pair window positive")
    return qub, gap


# --------------------------------------------------------------------- [P]
def note_rows(text, label):
    label = label.strip("`")
    rows = []
    for line in text.splitlines():
        if line.startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells and cells[0].strip("`") == label:
                rows.append(cells)
    return rows


def decimals(text):
    return re.findall(r"\d+\.\d+", text)


def gap_para(text, marker):
    for para in text.split("\n\n"):
        if marker in para:
            return para
    return ""


REQUIRED = [
    "Goal 1 is not closed",
    "No general lower bound is claimed",
    "O5 stays **OPEN**",
    "The universal O5 statement stays **OPEN**",
    "Exactly `eps = 1/20`",
    "no milestone completion is claimed",
    "Theorem 2.1 (the alternating expansion; proved here from Lemma 2.1).",
    "Theorem 3.1 (order 4 is an upper term only; proved here).",
    "Proposition 3.2 (what every later order gives; proved here).",
    "Lemma 4.1 (the pair classes; proved here).",
    "(I-F2)", "(I-QS)", "(I-RES12)",
]
FORBIDDEN = [
    "O5 is **CLOSED**",
    "milestone 2 is complete",
    "Goal 1 is closed",
    "proves `Q <= (7/30 - s)/2`",
    "the exact maximum spanning tree over the exact edge set",
    "eps = 1/10",
]


def flat(text):
    return " ".join(text.split())


def pin_note(note):
    note = flat(note)
    ok = True
    for phrase in REQUIRED:
        ok &= phrase in note
    for phrase in FORBIDDEN:
        ok &= phrase not in note
    return ok


def pin_tables(note, vals):
    ok = True
    for label, exact in vals.items():
        rows = note_rows(note, label)
        ok &= len(rows) == 1 and len(rows[0]) == 2 and rounded(rows[0][1], exact)
    return ok


def pin_gap(gap, W):
    para = gap_para(gap, "O5 alternating-order")
    if not para:
        return False
    toks = decimals(para)
    expect = [
        ("0.000119026881", lambda t: rounded(t, QUAD)),
        ("0.000001061094151", lambda t: rounded(t, QUINT)),
        ("0.006366676148", lambda t: rounded(t, W)),
        ("0.005069709", lambda t: rounded(t, STAR)),
        ("0.262179576", lambda t: rounded(t, K_LEDGER)),
        ("2.52", lambda t: t == "2.52"),
        ("0.252948587", lambda t: rounded(t, KREQ_LEDGER)),
        ("0.246581911", lambda t: rounded(t, KREQ_LEDGER - W)),
        ("0.261980464819", lambda t: Fr(t) <= S2_LEDGER),
        ("0.006261562", lambda t: Fr(t) <= TRIPLEFAR),
        ("0.009031877", lambda t: Fr(t) <= S2_LEDGER - KREQ_LEDGER),
    ]
    if len(toks) != len(expect):
        return False
    for tok, (want, pred) in zip(toks, expect):
        if tok != want or not pred(tok):
            return False
    return ("unaudited" in para and "O5 stays **OPEN**" in para
            and "universal far-singleton statement stays **OPEN**" in para)


def pin_all(note, gap, W):
    return (pin_note(note) and pin_tables(note, TABLE_VALUES)
            and pin_gap(gap, W))


def block_pins(wd, W):
    note = open(os.path.join(HERE, "x10-o5-order3b-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    check(pin_note(note), "[P] statement-level pins of the note")
    check(pin_tables(note, TABLE_VALUES), "[P] every note table cell pinned exactly")
    check(pin_gap(gap, W), "[P] O5 gap-map paragraph pinned exactly")


def block_mutations(wd, W):
    note = open(os.path.join(HERE, "x10-o5-order3b-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()

    def mut(text, old, new):
        assert old in text, old
        return text.replace(old, new, 1)

    cases = [
        (mut(note, "| `W_tree` | 0.006366676148 |", "| `W_tree` | 0.006366676149 |"), gap),
        (mut(note, "| `Quad_far` | 0.000119026881 |", "| `Quad_far` | 0.000119026882 |"), gap),
        (mut(note, "| `NearFarClose` | 0.017251919 |", "| `NearFarClose` | 0.017251920 |"), gap),
        (mut(note, "| `NearNear` | 0.004772078 |", "| `NearNearX` | 0.004772078 |"), gap),
        (mut(note, "Goal 1 is not closed", "Goal 1 is closed"), gap),
        (mut(note, "proved here from Lemma 2.1", "conjectured here from Lemma 2.1"), gap),
        (mut(note, "O5 stays **OPEN**", "O5 is **CLOSED**"), gap),
        (mut(note, "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"), gap),
        (mut(note, "no milestone completion is claimed", "milestone 2 is complete"), gap),
        (note, mut(gap, "0.006366676148", "0.006366676149")),
        (note, mut(gap, "0.261980464819", "0.261980464538")),
        (note, mut(gap_para(gap, "O5 alternating-order"), "O5 stays **OPEN**", "O5 is CLOSED")),
    ]
    for text_n, text_g in cases:
        check(not pin_all(text_n, text_g, W), "[M] mutation caught")


# ------------------------------------------------------------------- main
F1 = "A" + "C" + "A" * 140 + "G" + "T" * 257
QUAD = QUINT = TRIPLEFAR = STAR = K_LEDGER = KREQ_LEDGER = S2_LEDGER = None
TABLE_VALUES = {}


def main():
    global QUAD, QUINT, TRIPLEFAR, STAR, K_LEDGER, KREQ_LEDGER, S2_LEDGER
    t0 = time.time()
    block_constants()
    block_algebra()
    wd = block_family()
    f, J, NF = block_masses(wd)
    nn = block_nearnear(wd)
    sums = block_farsums(f, wd.L)
    QUAD, QUINT, TRIPLEFAR = sums[4], sums[5], sums[3]
    class3, S2 = block_pairlower(wd, f, J, nn, NF, sums)
    S2_LEDGER = S2
    STAR = block_star(wd, f, J)
    K_LEDGER = Fr("0.262179575773")
    KREQ_LEDGER = Fr("0.252948587147")
    if QUICK:
        W = Fr("0.006366676148366684")
    else:
        W = block_tree(wd, f, J)
    block_gaps(W, STAR, S2)
    TABLE_VALUES.update({
        "`Pair_far`": sums[2], "`Triple_far`": sums[3],
        "`Quad_far`": sums[4], "`Quint_far`": sums[5],
        "`T_star`": STAR, "`W_tree`": W,
        "`K`": K_LEDGER, "`K_req`": KREQ_LEDGER,
        "`NearNear`": nn, "`NearFar`": NF,
        "`NearFarClose`": class3, "`S_2 lower`": S2,
    })
    block_pins(wd, W)
    block_mutations(wd, W)
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    check(rss_kb < 1500000, "[mem] peak RSS below 1.5 GB")
    print("# peak RSS %.0f MB" % (rss_kb / 1024.0))
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed (%.1f s)" % (CHECKS, len(FAILS), time.time() - t0))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
