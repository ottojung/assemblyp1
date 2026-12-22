#!/usr/bin/env python3
"""Exact verifier for x10-o5-order3-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, rigorous atanh-series brackets for ln 2,
      sqrt brackets for s = sqrt(ln 2/(2L)) at L = 400, c = 2 - 2 p_loc + 1/10,
      z_need, the gate constant (7/30 - s)/2 and the identity
      1 - p_loc - z_need = (7/30 - s)/2 at both brackets of s;
  [F] the F_J DP thresholds M(15,15) = 169 and M(15,0) = M(0,15) = 292
      (the audited values, reproduced);
  [A] exact toys: the two- and three-origin mask DPs against exhaustive
      enumeration of the literal read law at short words (every span below L);
      the pending-mask near-near DP against the sum of the per-pair mask DPs at
      a word long enough for its scan; P[O_0] = p_loc at every instance; and
      the exact three-event atom algebra (the union identity and the tree cap);
  [B] the structural facts of the family words (length, SING, c*, p = index(c*),
      exact cyclic runs, the far singleton, primitivity);
  [C] the exact located masses at F1_140: f(d) for every origin, S_sum,
      S_near, S_far, the near joint probabilities J(0,+-s), Sigma0; the X6080
      control against the audited displays; and the audited P, P_0 carried
      with their rounding radius for the K ledger;
  [D] the exact near-near three-origin sums by the pending-mask DP at F1_140,
      B_139 and X6080, and the comparison with the jointlaw requirement
      0.019253682;
  [E] the Hunter tree: the exact weights of the near edges of the star at
      origin 16, the far edges (323 exact disjoint products and the 16 exact
      joint DPs at b = 31..46), the tree total, and the cap
      w(T) <= K;
  [G] the obstruction arithmetic: K_req, K - K_req, K_req/K, and the exact
      margin the three-term certificate is short by when the triple sum is at
      its computable floor;
  [P] the note tables and the O5 gap-map paragraph, pinned by exact parsing of
      the cells (a cell is compared with the exact value at its printed
      precision, never by substring), with real semantic mutations shown to
      be caught.

Standard library only; exact Fraction/integer arithmetic in every exact
decision; rigorous atanh-series brackets for every logarithm and isqrt
brackets for every square root; no randomness; one process.
"""

import sys
import os
import itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_x10_o5_fs as FS
from verify_506_x10_o5_fs import Word, AID, ALPH

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 191


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


P_LOC = FS.P_LOC
LN2_LO, LN2_HI = FS.LN2_LO, FS.LN2_HI
S400_LO, S400_HI = FS.S400_LO, FS.S400_HI
C_THR = FS.C_THR
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
Z_NEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2

F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257
B_139 = "A" + "C" + "A" * 139 + "G" + "T" * 358
X6080 = "A" * 60 + "C" + "G" * 80 + "T" * 259
TOY60 = "A" * 20 + "C" + "G" * 20 + "T" * 19

# audited displays (imported), 15 decimals unless noted
P_140 = Fr("0.335228692430462")
P0_140 = Fr("0.241562960123128")
PSI0_140 = Fr("0.047897227815795")
SIG0_140 = Fr("0.790838286")           # 9 decimals
K_140 = Fr("0.262179576")              # 9 decimals
KREQ_140 = Fr("0.252948587")           # 9 decimals
ROUND = Fr(5, 10 ** 16)
ROUND9 = Fr(5, 10 ** 10)

# exact values computed by this packet (filled by the blocks below)
NEARNEAR_F1 = None
NEARNEAR_X = None
STAR_TOTAL = None
STAR_NEAR = None
J0_16 = None
SHORTFALL = None


# ------------------------------------------------------------------ helpers
def hit_prob(wd, sigma, cache):
    """Exact f(sigma) = P[some hit has origin sigma] as a Fraction."""
    L = wd.L
    Z = wd.Z
    w = wd.w
    off = w - 1
    key = tuple(Z[(sigma - off + i) % L] for i in range(2 * w - 1))
    if key in cache:
        return cache[key]
    trans, outs = wd.trans, wd.outs
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(2 * w - 1):
        a = AID[key[step]]
        ndp = [0] * n
        jn = 2 * w - 2 - step
        for v in range(n):
            base = dp[v]
            if base == 0:
                continue
            Tr = trans[v]
            if step >= off:
                for ci in range(4):
                    nv = Tr[ci]
                    if jn in outs[nv]:
                        continue
                    ndp[nv] += base * (57 if ci == a else 1)
            else:
                for ci in range(4):
                    ndp[Tr[ci]] += base * (57 if ci == a else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** (2 * w - 1))
    cache[key] = val
    return val


def joint_mask(wd, origins):
    """Exact P[hit at every origin in origins] = num/60^span (span < L)."""
    L = wd.L
    w = wd.w
    off = w - 1
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    k = len(origins)
    assert len(set(origins)) == k
    n = len(trans)
    lo = min(origins) - off
    hi = max(origins) + off
    assert hi - lo + 1 <= L
    full = (1 << k) - 1
    dp = [[0] * (1 << k) for _ in range(n)]
    dp[0][0] = 1
    for zpos in range(lo, hi + 1):
        a = Zi[zpos % L]
        ww = zpos - off
        ndp = [[0] * (1 << k) for _ in range(n)]
        for v in range(n):
            Tr = trans[v]
            row = dp[v]
            for mask in range(1 << k):
                base = row[mask]
                if base == 0:
                    continue
                for ci in range(4):
                    nv = Tr[ci]
                    nmask = mask
                    if nmask != full:
                        O = outs[nv]
                        if O:
                            for idx, o in enumerate(origins):
                                if not (nmask >> idx) & 1:
                                    j = o - ww
                                    if 0 <= j < w and j in O:
                                        nmask |= (1 << idx)
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    tot = sum(dp[v][full] for v in range(n))
    return tot, hi - lo + 1


def pair_prob(wd, o1, o2):
    num, span = joint_mask(wd, [o1, o2])
    return Fr(num, Fr(60) ** span)


def j3(wd, a, b):
    num, span = joint_mask(wd, [0, a, b])
    return Fr(num, Fr(60) ** span)


def near_near(wd, R=30):
    """Exact E[C(N_near,2) 1_{O_0}] = sum over near pairs of P[O_0 O_a O_b]
    by a pending-mask DP (integer arithmetic, common denominator 60^t).
    The scan is 2R + 4(w-1) + 1 positions, so it needs L above that.
    Returns (near-near sum, P[O_0], number of reachable states)."""
    L = wd.L
    w = wd.w
    off = w - 1
    trans, outs = wd.trans, wd.outs
    Zi = [AID[ch] for ch in wd.Z]
    hi = R + off
    start = -R - 2 * off
    assert hi - start + 1 <= L
    dp = {(0, 0, 0): (1, 0, 0)}
    for u in range(start, hi + 1):
        a = Zi[u % L]
        ndp = {}
        for (st, mask, o0), (c0, c1, c2) in dp.items():
            Tr = trans[st]
            for ci in range(4):
                nv = Tr[ci]
                nm = mask
                for j in outs[nv]:
                    nm |= 1 << (off - j)
                n0 = o0
                nc0, nc1, nc2 = c0, c1, c2
                if (nm >> off) & 1:
                    o = u - off
                    if o == 0:
                        n0 = 1
                    elif -R <= o <= R:
                        nc2 = nc2 + nc1
                        nc1 = nc1 + nc0
                nm = (nm & ((1 << off) - 1)) << 1
                wgt = 57 if ci == a else 1
                key = (nv, nm, n0)
                p0, p1, p2 = ndp.get(key, (0, 0, 0))
                ndp[key] = (p0 + nc0 * wgt, p1 + nc1 * wgt, p2 + nc2 * wgt)
        dp = ndp
    t0 = t2 = 0
    for (st, mask, o0), (c0, c1, c2) in dp.items():
        if o0:
            t0 += c0
            t2 += c2
    den = Fr(60) ** (hi - start + 1)
    return Fr(t2, den), Fr(t0, den), len(dp)


# ----------------------------------------------------------------- [0]
def block_constants():
    check(P_LOC == (Fr(19, 20)) ** 16 * Fr(7, 4), "[0] p_loc = q^16 (7/4)")
    q = Fr(19, 20)
    check(P_LOC == 16 * q ** 16 - 15 * q ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
    check(Fr(693147, 1000000) < LN2_LO and LN2_HI < Fr(693148, 1000000),
          "[0] ln 2 in (0.693147, 0.693148)")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets")
    check(Fr(29435, 1000000) < S400_LO and S400_HI < Fr(29436, 1000000),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 1000000) < C_THR < Fr(559557, 1000000),
          "[0] c in (0.559556, 0.559557)")
    check(Fr(101949, 1000000) < GATE_LO and GATE_HI < Fr(101950, 1000000),
          "[0] gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(Fr(1, 10) < GATE_LO, "[0] 1/10 < (7/30 - s)/2")
    for sb in (S400_LO, S400_HI):
        zn = (C_THR + sb - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - sb) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2")
    check(Fr(127829, 1000000) < Z_NEED_LO and Z_NEED_HI < Fr(127830, 1000000),
          "[0] z_need in (0.127829, 0.127830)")


# ----------------------------------------------------------------- [F]
def block_fj():
    check(FS.Mval(15, 15) == 169, "[F] M(15,15) = 169 (audited)")
    check(FS.Mval(15, 0) == 292 and FS.Mval(0, 15) == 292,
          "[F] M(15,0) = M(0,15) = 292 (audited)")


# ----------------------------------------------------------------- [A]
def brute_origins(wd, y):
    L = wd.L
    origins = set()
    for t in range(L):
        for j, pat in enumerate(wd.W):
            if all(y[(t + i) % L] == pat[i] for i in range(wd.w)):
                origins.add((t + j) % L)
    return origins


def read_prob(wd, y):
    r = Fr(1)
    for i in range(wd.L):
        r *= Fr(19, 20) if y[i] == wd.Z[i] else Fr(1, 60)
    return r


def ploc(w):
    q = Fr(19, 20)
    return w * q ** w - (w - 1) * q ** (w + 1)


def block_toys():
    for S in ("AACGTAACG", "AACGTACGA"):
        wd = Word(S, 2)
        L = wd.L
        mass = {}
        for y in itertools.product(ALPH, repeat=L):
            mass[y] = read_prob(wd, y)
        for a, b in [(1, 2), (1, 3), (2, 3), (0, 1), (2, 7)]:
            if max(a, b) - min(a, b) + 2 * wd.w > L:
                continue
            bf = sum(pr for y, pr in mass.items() if {a % L, b % L} <= brute_origins(wd, y))
            check(pair_prob(wd, a, b) == bf, "[A] toy %s pair (%d,%d)" % (S, a, b))
        for a, b, c in [(1, 2, 3), (0, 1, 2)]:
            if max(a, b, c) - min(a, b, c) + 2 * wd.w > L:
                continue
            bf = sum(pr for y, pr in mass.items() if {a % L, b % L, c % L} <= brute_origins(wd, y))
            num, sp = joint_mask(wd, [a, b, c])
            check(Fr(num, Fr(60) ** sp) == bf,
                  "[A] toy %s triple (%d,%d,%d)" % (S, a, b, c))
        f0 = sum(pr for y, pr in mass.items() if 0 in brute_origins(wd, y))
        check(hit_prob(wd, 0, {}) == f0, "[A] toy %s f(0) brute" % S)
        check(f0 == ploc(wd.w), "[A] toy %s f(0) = w q^w - (w-1) q^(w+1)" % S)
    # pending-mask DP against the per-pair mask DPs (scan below L)
    wd = Word(TOY60)
    for R in (2, 3):
        nn_dp, p0_dp, nstates = near_near(wd, R)
        nn_sum = Fr(0)
        for a, b in itertools.combinations([d for d in range(-R, R + 1) if d != 0], 2):
            nn_sum += j3(wd, a, b)
        check(nn_dp == nn_sum, "[A] toy60 near-near R=%d" % R)
        check(p0_dp == P_LOC, "[A] toy60 pending DP P[O_0] = p_loc R=%d" % R)
        check(nstates > 0, "[A] toy60 pending DP has states R=%d" % R)
    # the exact three-event atom algebra: alpha = Sigma - Sum_pairs + mu3
    for atoms in [{(0, 1, 2): Fr(1, 100), (0, 1): Fr(1, 10), (1, 2): Fr(1, 20), (0, 2): Fr(1, 50),
                   (0,): Fr(1, 5), (1,): Fr(1, 10), (2,): Fr(1, 25), (): Fr(12, 25)},
                  {(0, 1, 2): Fr(0), (0, 1): Fr(1, 3), (1, 2): Fr(1, 3), (0, 2): Fr(0),
                   (0,): Fr(1, 6), (): Fr(1, 6)}]:
        check(sum(atoms.values()) == 1, "[A] atom masses sum to one")
        m = [sum(mu for B, mu in atoms.items() if i in B) for i in range(3)]
        t = {(i, j): sum(mu for B, mu in atoms.items() if i in B and j in B)
             for i in range(3) for j in range(i + 1, 3)}
        mu3 = sum(mu for B, mu in atoms.items() if 0 in B and 1 in B and 2 in B)
        alpha = sum(mu for B, mu in atoms.items() if B)
        check(alpha == sum(m) - sum(t.values()) + mu3,
              "[A] three-event union identity alpha = Sigma - Sum_pairs + mu3")
        check(sum(m) - sum(t.values()) <= alpha,
              "[A] Bonferroni-2 lower bound for the union")
        Ktoy = sum(t.values()) - mu3
        for tree in [[(0, 1), (1, 2)], [(0, 1), (0, 2)], [(0, 2), (1, 2)]]:
            wtree = sum(t[e] for e in tree)
            check(wtree <= Ktoy, "[A] tree cap w(T) <= K")
            check(sum(m) - wtree >= alpha, "[A] Hunter bound at a tree")


# ----------------------------------------------------------------- [B]
def cyclic_runs(S):
    L = len(S)
    runs = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        runs[0] = (runs[0][0], runs[0][1] + runs[-1][1])
        runs.pop()
    return runs


def rotate_runs(runs):
    n = len(runs)
    return min(tuple(runs[k:] + runs[:k]) for k in range(n))


def primitive(S):
    L = len(S)
    for k in range(1, L):
        if L % k == 0 and S == S[:k] * (L // k):
            return False
    return True


def block_family():
    for S, runs in [(F1_140, [("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
                    (B_139, [("C", 1), ("A", 139), ("G", 1), ("T", 358), ("A", 1)])]:
        wd = Word(S)
        L = wd.L
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        check(ones == ["C", "G"], "[B] singletons are C and G")
        check(wd.c == "C" and wd.p == 1, "[B] c* = C at p = 1")
        check(primitive(S), "[B] primitive")
        check(rotate_runs(cyclic_runs(S)) == rotate_runs(runs), "[B] exact cyclic runs")
        t = next(i for i in range(L) if cnt[wd.Z[i]] == 1 and min(i, L - i) >= 16)
        check(wd.Z[t] == "G", "[B] far singleton is G")
        check(L in (400, 500), "[B] length")


# ----------------------------------------------------------------- [C]
def block_masses():
    wd = Word(F1_140)
    L = wd.L
    cache = {}
    f = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    S_sum = sum(f.values())
    near = [d for d in range(1, L) if min(d, L - d) <= 30]
    S_near = sum(f[d] for d in near)
    S_far = S_sum - S_near
    Jn = {}
    for s in range(1, 31):
        Jn[s] = pair_prob(wd, 0, s)
        Jn[-s] = pair_prob(wd, 0, -s)
        check(Jn[s] <= f[s] and Jn[-s] <= f[L - s], "[C] J(0,+-%d) <= f" % s)
        check(Jn[s] <= P_LOC and Jn[-s] <= P_LOC, "[C] J(0,+-%d) <= p_loc" % s)
    Sig0 = sum(Jn.values()) + P_LOC * S_far
    check(FS.dec_ok("0.790838286", Sig0), "[C] Sigma0 reproduces the audited display")
    check(FS.dec_ok("1.055170553", S_sum), "[C] S_sum reproduces the audited display")
    alpha = P_LOC - P0_140
    K = Sig0 - alpha
    check(abs(K - K_140) <= ROUND9 + ROUND, "[C] K reproduces the audited display")
    check(abs(2 * P0_140 - P_140 - Fr(1, 10) - PSI0_140) <= Fr(1, 10 ** 14),
          "[C] Psi_0 = 2 P_0 - P - 1/10")
    check(abs(Sig0 - SIG0_140) <= ROUND9, "[C] Sigma0 9-decimal cell")
    check(P_140 > Fr(1, 3), "[C] F1_140 above the gate")
    # X6080 control against the audited displays
    wd2 = Word(X6080)
    cache2 = {}
    f2 = {sig: hit_prob(wd2, sig, cache2) for sig in range(1, wd2.L)}
    S_sum2 = sum(f2.values())
    near2 = [d for d in range(1, wd2.L) if min(d, wd2.L - d) <= 30]
    Jn2 = sum(pair_prob(wd2, 0, s) + pair_prob(wd2, 0, -s) for s in range(1, 31))
    Sig02 = Jn2 + P_LOC * (S_sum2 - sum(f2[d] for d in near2))
    check(FS.dec_ok("0.850870194", S_sum2), "[C] X6080 S_sum audited")
    check(FS.dec_ok("0.614381772331950", Sig02), "[C] X6080 Sigma0 audited")
    check(FS.dec_ok("0.236488421773056", S_sum2 - Sig02), "[C] X6080 S1 audited")


# ----------------------------------------------------------------- [D]
def block_nearnear():
    global NEARNEAR_F1, NEARNEAR_X
    wd = Word(F1_140)
    v, p0, ns = near_near(wd)
    NEARNEAR_F1 = v
    check(p0 == P_LOC, "[D] pending DP P[O_0] = p_loc")
    check(ns > 1000, "[D] the pending DP has more than a thousand states")
    check(FS.dec_ok("0.004772078", v), "[D] F1_140 near-near 9-decimal cell")
    check(v < Fr("0.019253682"), "[D] F1_140 near-near below the jointlaw requirement")
    check(Fr(24, 100) < v / Fr("0.019253682") < Fr(26, 100),
          "[D] F1_140 near-near is 24.x% of the requirement")
    wd2 = Word(B_139)
    v2, p02, _ = near_near(wd2)
    check(v2 == v, "[D] B_139 near-near equals F1_140's (same 91-letter neighbourhood)")
    check(p02 == P_LOC, "[D] B_139 pending DP P[O_0] = p_loc")
    wd3 = Word(X6080)
    v3, p03, _ = near_near(wd3)
    NEARNEAR_X = v3
    check(FS.dec_ok("0.036409243", v3), "[D] X6080 near-near 9-decimal cell")
    check(p03 == P_LOC, "[D] X6080 pending DP P[O_0] = p_loc")
    check(v3 > v, "[D] the control's near-near exceeds F1_140's")


# ----------------------------------------------------------------- [E]
def block_tree():
    global STAR_TOTAL, STAR_NEAR, J0_16
    wd = Word(F1_140)
    L = wd.L
    cache = {}
    f = {sig: hit_prob(wd, sig, cache) for sig in range(1, L)}
    J0_16 = pair_prob(wd, 0, 16)
    near_edges = Fr(0)
    for d in range(-30, 31):
        if d in (0, 16):
            continue
        near_edges += j3(wd, 16, d)
    STAR_NEAR = near_edges
    far_edges = Fr(0)
    n_prod = 0
    for d in range(31, L - 30):
        if min(abs(d - 16), L - abs(d - 16)) > 30:
            far_edges += J0_16 * f[d]
            n_prod += 1
        else:
            far_edges += j3(wd, 16, d)
    check(n_prod == 323, "[E] 323 far edges are disjoint products")
    check(j3(wd, 16, 31) != J0_16 * f[31],
          "[E] the far edge at 31 is not a disjoint product")
    STAR_TOTAL = near_edges + far_edges
    check(FS.dec_ok("0.005069709", STAR_TOTAL), "[E] star tree total 9-decimal cell")
    check(FS.dec_ok("0.000023", near_edges), "[E] near edges 6-decimal cell")
    check(FS.dec_ok("0.006250", J0_16), "[E] J(0,16) 6-decimal cell")
    check(STAR_TOTAL <= K_140 + ROUND9, "[E] cap: the tree weight is at most K")
    check(STAR_TOTAL < KREQ_140 / 40, "[E] the tree is below K_req/40")


# ----------------------------------------------------------------- [G]
def block_obstruction():
    global SHORTFALL
    check(KREQ_140 < K_140, "[G] K_req < K at F1_140")
    check(K_140 - KREQ_140 > Fr(9, 1000), "[G] K - K_req > 0.009")
    check(KREQ_140 / K_140 > Fr(964, 1000), "[G] K_req/K > 0.964")
    pair_far = Fr("0.126308236")
    near_far = Fr("0.113648232")
    triple_far = Fr("0.006261563")
    have = pair_far + near_far + NEARNEAR_F1
    need = KREQ_140 + triple_far
    SHORTFALL = need - have
    check(SHORTFALL > Fr(14, 1000), "[G] the three-term route is short by > 0.014")
    check(SHORTFALL < Fr(15, 1000), "[G] the three-term route is short by < 0.015")
    check(have < Fr(25, 100), "[G] the computable pair sum stays below 0.25")


# ----------------------------------------------------------------- [P]
def dec_ok(cell, exact):
    tok = cell.strip().strip("`").lstrip("+")
    if "." not in tok:
        return False
    ip, fp = tok.split(".")
    k = len(fp)
    return Fr(int(ip + fp), 10 ** k) == Fr(round(exact * 10 ** k), 10 ** k)


def note_rows(text, label):
    label = label.strip("`")
    rows = []
    for line in text.splitlines():
        if line.startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells and cells[0].strip("`") == label:
                rows.append(cells)
    return rows


def mutate(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


def gap_para(text, marker):
    for para in text.split("\n\n"):
        if marker in para:
            return para
    return ""


def block_pins():
    note = open(os.path.join(HERE, "x10-o5-order3-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    rows = note_rows(note, "`F1_140`")
    check(len(rows) == 1, "[P] exactly one F1_140 row")
    row = rows[0]
    check(len(row) == 5, "[P] the F1_140 row has five cells")
    check(row[1] == "400", "[P] F1_140 length cell")
    check(dec_ok(row[2], NEARNEAR_F1), "[P] F1_140 near-near cell")
    check(dec_ok(row[3], P_LOC), "[P] F1_140 P[O_0] cell")
    check(row[4] == "yes", "[P] F1_140 below-requirement decision")
    rows = note_rows(note, "`B_139`")
    check(len(rows) == 1, "[P] exactly one B_139 row")
    check(rows[0][1] == "500", "[P] B_139 length cell")
    check(dec_ok(rows[0][2], NEARNEAR_F1), "[P] B_139 near-near cell")
    rows = note_rows(note, "`X6080`")
    check(len(rows) == 1, "[P] exactly one X6080 row")
    check(dec_ok(rows[0][2], NEARNEAR_X), "[P] X6080 near-near cell")
    rows = note_rows(note, "`T_star`")
    check(len(rows) == 1, "[P] exactly one T_star row")
    check(rows[0][1] == "398", "[P] T_star edge count")
    check(dec_ok(rows[0][2], STAR_TOTAL), "[P] T_star weight cell")
    rows = note_rows(note, "`K`")
    check(len(rows) == 1, "[P] exactly one K row")
    check(dec_ok(rows[0][1], K_140), "[P] K cell")
    rows = note_rows(note, "`K_req`")
    check(len(rows) == 1, "[P] exactly one K_req row")
    check(dec_ok(rows[0][1], KREQ_140), "[P] K_req cell")
    rows = note_rows(note, "`K_req/K`")
    check(len(rows) == 1, "[P] exactly one K_req/K row")
    check(dec_ok(rows[0][1], KREQ_140 / K_140), "[P] K_req/K cell")
    para = gap_para(gap, "O5 order-3")
    check(para != "", "[P] the O5 order-3 paragraph exists")
    check("O5 stays **OPEN**" in para, "[P] the gap-map paragraph keeps O5 OPEN")
    check("0.004772078" in para, "[P] the gap-map paragraph carries the near-near value")
    cases = [
        (mutate(note, "| `F1_140` | 400 | 0.004772078", "| `F1_140` | 400 | 0.004772079"), "near-near cell"),
        (mutate(note, "| `F1_140` | 400 | 0.004772078 | 0.770221670 | yes", "| `F1_140` | 401 | 0.004772078 | 0.770221670 | yes"), "length cell"),
        (mutate(note, "| `F1_140` | 400 | 0.004772078 | 0.770221670 | yes", "| `F1_140` | 400 | 0.004772078 | 0.770221670 | no"), "decision cell"),
        (mutate(note, "| `X6080` | 400 | 0.036409243", "| `X6080` | 400 | 0.036409244"), "control cell"),
        (mutate(note, "| `T_star` | 398 | 0.005069709", "| `T_star` | 398 | 0.005069710"), "tree cell"),
        (mutate(note, "| `K_req` | 0.252948587", "| `K_req` | 0.252948588"), "K_req cell"),
        (mutate(gap_para(gap, "O5 order-3"), "O5 stays **OPEN**", "O5 is CLOSED"), "gap-map label"),
        (mutate(gap_para(gap, "O5 order-3"), "0.004772078", "0.004772079"), "gap-map decimal"),
    ]
    for text, name in cases:
        caught = False
        try:
            if name == "near-near cell":
                caught = not dec_ok(note_rows(text, "`F1_140`")[0][2], NEARNEAR_F1)
            elif name == "length cell":
                caught = note_rows(text, "`F1_140`")[0][1] != "400"
            elif name == "decision cell":
                caught = note_rows(text, "`F1_140`")[0][4] != "yes"
            elif name == "control cell":
                caught = not dec_ok(note_rows(text, "`X6080`")[0][2], NEARNEAR_X)
            elif name == "tree cell":
                caught = not dec_ok(note_rows(text, "`T_star`")[0][2], STAR_TOTAL)
            elif name == "K_req cell":
                caught = not dec_ok(note_rows(text, "`K_req`")[0][1], KREQ_140)
            elif name == "gap-map label":
                caught = "O5 stays **OPEN**" not in text
            elif name == "gap-map decimal":
                caught = "0.004772078" not in text
        except Exception:
            caught = True
        check(caught, "[P] mutation caught: " + name)


def main():
    block_constants()
    block_fj()
    block_toys()
    block_family()
    block_masses()
    block_nearnear()
    block_tree()
    block_obstruction()
    block_pins()
    if CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
