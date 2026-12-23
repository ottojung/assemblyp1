#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-s3near-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

My own code, written from the definitions; it shares no code with the packet
verifier verify_506_x10_o5_s3near.py or with any other repository verifier
(no repository module is imported).  Standard library only (no numpy), exact
Fraction/integer arithmetic in every decision, no randomness, one process.

Model (at the slice B = L, L >= 400, S in SING, p = index of the least
singleton letter, Z[t] = S[(p+t) % L]): a read is Z with independent
substitutions, Z[v] kept with probability 19/20 and each other letter taken
with probability 1/60, and origin o is hit iff some length-w window of the
read equals W_j = Z[-j..-j+w-1] at t = o - j.  Two independent engines:

  * run engine (single origin, no automaton): O_sigma iff some w-run of
    read positions agrees with the shifted truth Z[v - sigma]; derived here
    and brute-force checked against the pattern definition;
  * trie/failure engine (any origin set): own trie over the w rotations with
    a per-origin hit mask.

Blocks:
  [E] engine validation by exhaustive read enumeration on short words (both
      engines, the run/pattern equivalence, and the moment DP).
  [0] constants: p_loc closed form, f(sigma) for every origin, S_near/S_far/
      S_sum, Sigma0, against the audited displays.
  [F] far/far and near/far pair sums: FFFAR_sum, FFCLOSE_sum, NFCLOSE.
  [N] near-near pair sum NNSUM, exact T2_disjoint, T2 close bound.
  [T] T1 moment DP (validated at R = 6 against the direct triple sum), the
      T3 and T4 count claims, the repaired T4 bound, the bound arithmetic
      and the order-3 window.
  [P] note pins with a semantic mutation.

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


# ------------------------------------------------------------------ brute force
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


def brute_moments(wd, R, kmax):
    """Exact E[C(N_near,k) 1_{O_0}] by enumeration on a short word."""
    S, w, L, Z = wd.S, wd.w, wd.L, wd.Z
    near = [d for d in range(-R, R + 1) if d != 0]
    out = [Fr(0)] * (kmax + 1)
    for read in itertools.product(ALPH, repeat=L):
        wt = Fr(1)
        for v in range(L):
            wt *= Fr(19, 20) if read[v] == Z[v] else Fr(1, 60)

        def hit(o):
            return any(all(read[(t + i) % L] == Z[(-j + i) % L] for i in range(w))
                       for j in range(w) for t in [(o - j)])
        if not hit(0):
            continue
        n = sum(1 for a in near if hit(a))
        c = 1
        for k in range(kmax + 1):
            out[k] += wt * c
            c = c * (n - k) // (k + 1)
    return out


# ------------------------------------------------------------------ moment DP
def near_moments(wd, R, kmax, trie=None):
    """Exact E[C(N_near,k) 1_{O_0}], k=0..kmax, by my own pending-mask DP.

    State (trie state, pending mask over the last w origins, o0) carrying
    integer numerator vectors over 60^(scanned positions); a hit at origin o
    is counted when its pending bit reaches position w-1.
    """
    if trie is None:
        trie = Trie(wd)
    L, w = wd.L, wd.w
    off = w - 1
    lo, hi = -R - 2 * off, R + off
    if hi - lo + 1 > L:
        raise ValueError("span exceeds L")
    dp = {(0, 0, 0): (1,) + (0,) * kmax}
    for v in range(lo, hi + 1):
        ti = AID[wd.z(v)]
        ndp = {}
        for (q, mask, o0), cs in dp.items():
            row = trie.goto[q]
            for ci in range(4):
                nq = row[ci]
                nm = (mask << 1) & ((1 << w) - 1)
                for j in trie.outc[nq]:
                    nm |= 1 << (off - j)
                n0 = o0
                ncs = list(cs)
                if (nm >> off) & 1:
                    o = v - off
                    if o == 0:
                        n0 = 1
                    elif -R <= o <= R:
                        for k in range(kmax, 0, -1):
                            ncs[k] += ncs[k - 1]
                nw = 57 if ci == ti else 1
                key = (nq, nm, n0)
                prev = ndp.get(key)
                if prev is None:
                    ndp[key] = tuple(x * nw for x in ncs)
                else:
                    ndp[key] = tuple(prev[k] + ncs[k] * nw for k in range(kmax + 1))
        dp = ndp
    den = 60 ** (hi - lo + 1)
    out = [Fr(0)] * (kmax + 1)
    for (q, mask, o0), cs in dp.items():
        if o0:
            for k in range(kmax + 1):
                out[k] += Fr(cs[k], den)
    return out


# ------------------------------------------------------------------ displays
def dec_ok_any(disp, exact):
    """Display convention agnostic: rounded or truncated, within one unit."""
    d = str(disp)
    if "." not in d:
        return Fr(d) == exact
    k = len(d.split(".")[1])
    return abs(exact - Fr(d)) < Fr(1, 10 ** k)


def sqrt_bracket(x, digits=20):
    """Rigorous [lo, hi] with lo^2 <= x <= hi^2 for a rational x > 0."""
    n = int(Fr(x) * 10 ** (2 * digits))
    r = math.isqrt(n)
    return Fr(r, 10 ** digits), Fr(r + 1, 10 ** digits)


# ------------------------------------------------------------------ main
F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257
P_140 = Fr("0.335228692430462")
P_RADIUS = Fr(5, 10 ** 16)
LN2_LO, LN2_HI = Fr("0.6931471805599453"), Fr("0.6931471805599454")
S2 = Fr("0.321530983717791")
TRIPLE_FAR_AUD = Fr("0.006261562929628163581467861521")


def main():
    import time
    t0 = time.time()

    def stamp(tag):
        print("%s t=%.1fs" % (tag, time.time() - t0))

    # ---------------------------------------------------------------- [E]
    wd_small, probs, run_ok = brute_origin_sets(
        "ACGTACGA", 2, [frozenset([o]) for o in range(8)] +
        [frozenset([0, 1]), frozenset([1, 3]), frozenset([0, 2, 5])])
    check(run_ok, "[E] run formulation equals the pattern definition on every read")
    trie_small = Trie(wd_small)
    for key in probs:
        check(joint(wd_small, sorted(key), trie_small) == probs[key],
              "[E] trie joint %s matches exhaustive enumeration" % (sorted(key),))
    for sigma in range(wd_small.L):
        check(run_origin(wd_small, sigma) == probs[frozenset([sigma])],
              "[E] run engine f(%d) matches exhaustive enumeration" % sigma)
    wd_tiny = MyWord("ACGTACGA", 2)
    for R in (1, 2):
        bm = brute_moments(wd_tiny, R, 3)
        mm = near_moments(wd_tiny, R, 3)
        for k in range(4):
            check(bm[k] == mm[k],
                  "[E] moment DP m%d at R=%d matches brute force" % (k, R))
    stamp("[E] engines validated")

    # ---------------------------------------------------------------- [0]
    wd = MyWord(F1_140)
    L = wd.L
    check(L == 400, "[0] L = 400")
    p_loc = run_origin(wd, 0)
    check(p_loc == Fr(19, 20) ** 16 * Fr(7, 4), "[0] p_loc closed form (19/20)^16*7/4")
    trie = Trie(wd)
    check(joint(wd, [0], trie) == p_loc, "[0] trie f(0) = run f(0) = p_loc")
    f = {d: run_origin(wd, d) for d in range(1, L)}
    near = [d for d in range(-30, 31) if d != 0]
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    check(len(near) == 60 and len(far) == 339, "[0] 60 near / 339 far origins")
    S_near = sum(f[d % L] for d in near)
    S_far = sum(f[d] for d in far)
    S_sum = S_near + S_far
    check(S_sum == sum(f.values()), "[0] S_sum = S_near + S_far")
    check(dec_ok_any("1.055170553", S_sum), "[0] S_sum display 1.055170553")
    check(dec_ok_any("0.807772652", S_far), "[0] S_far display 0.807772652")
    check(dec_ok_any("0.247397900", S_near), "[0] S_near display 0.247397900")
    J0 = {a: joint(wd, [0, a], trie) for a in near}
    Sigma0_near = sum(J0.values())
    check(dec_ok_any("0.168674285", Sigma0_near), "[0] Sigma0_near display 0.168674285")
    Sigma0 = Sigma0_near + p_loc * S_far
    check(dec_ok_any("0.790838286", Sigma0), "[0] Sigma0 display 0.790838286")
    stamp("[0] constants")

    # ---------------------------------------------------------------- [F]
    FFFAR = Fr(0)
    FFCLOSE = Fr(0)
    ffclose = {}
    nffs = nffc = 0
    for bi in range(len(far)):
        b = far[bi]
        for cj in range(bi + 1, len(far)):
            c = far[cj]
            if cyc(b, c, L) >= 31:
                FFFAR += f[b] * f[c]
                nffs += 1
            else:
                jv = joint(wd, [b, c], trie)
                ffclose[(b, c)] = jv
                FFCLOSE += jv
                nffc += 1
    check(nffs == 47586 and nffc == 9705, "[F] 47586 spread / 9705 close far pairs")
    check(dec_ok_any("0.163989460451", FFFAR), "[F] FFFAR_sum display 0.163989460451")
    check(dec_ok_any("0.077316078224", FFCLOSE), "[F] FFCLOSE_sum display 0.077316078224")
    check(dec_ok_any("0.126308236", p_loc * FFFAR),
          "[F] p_loc*FFFAR matches the audited Pair_far display")
    check(dec_ok_any("0.059550519", p_loc * FFCLOSE),
          "[F] p_loc*FFCLOSE matches the audited FFCLOSE display")
    NFCLOSE = Fr(0)
    nnf = 0
    for a in near:
        for c in far:
            if cyc(c, a, L) <= 30:
                NFCLOSE += joint(wd, [0, a, c], trie)
                nnf += 1
    check(nnf == 930, "[F] 930 near-far close pairs")
    check(dec_ok_any("0.017251919", NFCLOSE), "[F] NFCLOSE display 0.017251919")
    stamp("[F] pair sums")

    # ---------------------------------------------------------------- [N]
    near_pairs = list(itertools.combinations(near, 2))
    check(len(near_pairs) == 1770, "[N] 1770 near pairs")
    NNSUM = Fr(0)
    T2_disjoint = Fr(0)
    T2_close = Fr(0)
    close_terms = 0
    for a, b in near_pairs:
        p0ab = joint(wd, [0, a, b], trie)
        NNSUM += p0ab
        sum_f_close = Fr(0)
        n_close = 0
        for c in far:
            if cyc(c, a, L) <= 30 or cyc(c, b, L) <= 30:
                sum_f_close += f[c]
                n_close += 1
        T2_disjoint += p0ab * (S_far - sum_f_close)
        T2_close += p0ab * n_close
        close_terms += n_close
    check(dec_ok_any("0.004772078", NNSUM), "[N] NNSUM matches audited 0.004772078")
    check(close_terms == 45880, "[N] 45880 close far terms")
    T2_ub = T2_disjoint + T2_close
    check(dec_ok_any("0.002894131397", T2_disjoint), "[N] T2_disjoint display 0.002894131397")
    check(dec_ok_any("0.127961770", T2_close), "[N] T2_close bound display 0.127961770")
    check(dec_ok_any("0.130855901397", T2_ub), "[N] T2 bound display 0.130855901397")
    check(T2_ub >= T2_disjoint, "[N] T2 bound is above its disjoint part")
    stamp("[N] near pairs")

    # ---------------------------------------------------------------- [T]
    R6 = 6
    moms6 = near_moments(wd, R6, 3, trie)
    near6 = [d for d in range(-R6, R6 + 1) if d != 0]
    direct6 = Fr(0)
    for trio in itertools.combinations(near6, 3):
        direct6 += joint(wd, [0] + list(trio), trie)
    check(moms6[3] == direct6, "[T] moment DP T1 at R=6 equals the direct triple sum")
    check(moms6[0] == p_loc, "[T] moment DP m0 at R=6 = p_loc")
    s6 = sum(joint(wd, [0, a], trie) for a in near6)
    check(moms6[1] == s6, "[T] moment DP m1 at R=6 = direct near pair sum")
    moms = near_moments(wd, 30, 3, trie)
    check(moms[0] == p_loc, "[T] moment DP m0 at R=30 = p_loc")
    check(moms[1] == Sigma0_near, "[T] moment DP m1 at R=30 = Sigma0_near")
    check(moms[2] == NNSUM, "[T] moment DP m2 at R=30 = NNSUM")
    T1 = moms[3]
    check(dec_ok_any("0.000011299203", T1), "[T] T1 display 0.000011299203")

    t3_max = 0
    for a in near:
        for b in far:
            if cyc(b, a, L) <= 30:
                n = sum(1 for c in far
                        if c != b and (cyc(c, a, L) <= 30 or cyc(c, b, L) <= 30))
                t3_max = max(t3_max, n)
    check(t3_max <= 60, "[T] T3 close-c count at most 60 (max %d)" % t3_max)

    t4_max = 0
    t4_pair = Fr(0)
    t4_count = Fr(0)
    for (b, c), jv in ffclose.items():
        xs = sum(1 for d in far
                 if d != b and d != c and (cyc(d, b, L) <= 30 or cyc(d, c, L) <= 30))
        t4_max = max(t4_max, xs)
        p3 = p_loc * jv
        t4_pair += p3 * (S_far + xs)
        t4_count += p3 * (S_far + 60)
    check(t4_max == 89, "[T] exact T4 close-d count maximum is 89 (found %d)" % t4_max)
    check(t4_max > 60, "[T] T4 close-d count exceeds 60 (max %d): R-O5S3N-1" % t4_max)
    check(dec_ok_any("3.621134414478", t4_count),
          "[T] the old T4 display 3.621134414478 comes from the unjustified count 60")
    check(dec_ok_any("4.508355036005", t4_pair), "[T] repaired T4 display 4.508355036005")

    T3_ub = Sigma0_near * (FFFAR + FFCLOSE) + NFCLOSE * (S_far + 60)
    check(dec_ok_any("1.089752796662", T3_ub), "[T] T3 bound display 1.089752796662")
    total = T1 + T2_ub + T3_ub + t4_pair
    check(dec_ok_any("5.728975033266", total), "[T] total bound display 5.728975033266")
    S3_ub = TRIPLE_FAR_AUD + total
    check(dec_ok_any("5.735236596196", S3_ub), "[T] S_3 bound display 5.735236596196")
    check(dec_ok_any("0.002905430600", T1 + T2_disjoint),
          "[T] T1+T2_disjoint display 0.002905430600")
    check(total > T1 + T2_ub + T3_ub + t4_count,
          "[T] the exact-count T4 is below the uniform-60 version")

    s_lo, _ = sqrt_bracket(LN2_LO / (2 * L))
    _, s_hi = sqrt_bracket(LN2_HI / (2 * L))
    check(s_lo ** 2 <= LN2_LO / (2 * L) and s_hi ** 2 >= LN2_HI / (2 * L),
          "[T] s bracket is rigorous")
    kre_lo = Sigma0 + (P_140 - P_RADIUS + Fr(1, 10) + s_lo - 2 * p_loc) / 2
    kre_hi = Sigma0 + (P_140 + P_RADIUS + Fr(1, 10) + s_hi - 2 * p_loc) / 2
    we_lo = S2 - kre_hi
    we_hi = S2 - kre_lo
    check(dec_ok_any("0.068582396570", (we_lo + we_hi) / 2),
          "[T] window end display 0.068582396570")
    check(we_lo >= Fr("0.0685823965707650") and we_hi <= Fr("0.0685823965707657"),
          "[T] window end inside the P-rounding bracket")
    W_full = Fr("0.006366766337923")
    check(dec_ok_any("0.246581820809", (kre_lo + kre_hi) / 2 - W_full),
          "[T] K_req - W_full reproduces the audited gap 0.246581820809")
    check(not dec_ok_any("0.068582396361", (we_lo + we_hi) / 2),
          "[T] the 9-decimal-Sigma0 window end 0.068582396361 is excluded")
    check(TRIPLE_FAR_AUD + total > we_hi, "[T] window not closed")
    stamp("[T] bounds")

    # ---------------------------------------------------------------- [P]
    note_path = os.path.join(HERE, "x10-o5-s3near-506.md")
    check(os.path.exists(note_path), "[P] note exists")
    note = open(note_path).read()
    pins = ["S_3 - Triple_far", "T1 = 0.000011299203",
            "0.002894131397", "0.127961770",
            "T2 <= 0.130855901397", "NFCLOSE = 0.017251918822",
            "0.163989460451", "0.077316078224",
            "T3 <= Sigma0_near", "S_far + X_{b,c}",
            "4.508355036005", "5.728975033266", "5.735236596196",
            "0.068582396570", "O5 stays **OPEN**"]
    for s in pins:
        check(s in note, "[P] note contains %r" % s)
    check("0.068582396361" not in note,
          "[P] the 9-decimal-Sigma0 window end is gone from the note")
    bad = note.replace("O5 stays **OPEN**", "O5 is proved")
    check("O5 is proved" in bad and "O5 stays **OPEN**" not in bad,
          "[P] mutation of the status is detected")
    for s in ("0.000011299203", "0.002894131397", "0.127961770",
              "4.508355036005", "5.728975033266"):
        mutated = note.replace(s, s[:-1] + ("0" if s[-1] != "0" else "1"))
        check(mutated != note, "[P] mutation of %s changes the note" % s)
        lost = [q for q in pins if q in note and q not in mutated]
        check(bool(lost), "[P] pin %s is lost under its mutation" % s)

    stamp("[P] pins")
    print()
    if FAILS:
        print("FAILED: %d of %d checks" % (len(FAILS), CHECKS))
        return 1
    print("OK: x10-o5-s3near audit: %d checks passed, %.1fs"
          % (CHECKS, time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
