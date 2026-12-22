#!/usr/bin/env python3
"""Exact verifier for x10-o5-order3c-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, the rigorous ln 2 / s(400) brackets of the
      merged O5 verifier, c, z_need, the gate constant (7/30 - s)/2;
  [A] the alternating expansion as exact algebra for every j >= 1 and every
      m in 2..8, the remainder sign, and the j = 0 correction;
  [B] the structural facts of F1_140 (length, SING, c*, p, primitivity, runs,
      far singleton);
  [C] the exact located masses at F1_140: f(d) for every origin, the pair
      values J(0,+-s), S_sum and Sigma0 against the audited displays;
  [D] the exact far sums Pair_far, Triple_far (against the audited displays),
      Quad_far and Quint_far, and their strict decrease;
  [E] the complete pair-edge set (all C(399,2) pairs of nonzero origins):
      the five geometric classes with their exact counts, the near-near sum
      against the audited display, the near-far and far-far spread sums
      against the audited displays, the near-far close sum and the far-far
      close sum;
  [F] the two Kruskal trees over the same sorted edge list: the repaired
      baseline edge set reproduces W_tree = 0.006366676148, the complete
      edge set gives W_full, and the cap W_full <= K;
  [G] the S_2 ledger, the order-2 upper certificate K <= S_2, the
      three-term window [Triple_far, S_2 - K_req), and the exact gaps
      K_req - W_full and (Q bound) - (7/30 - s)/2;
  [P] the note tables and the O5 gap-map paragraph, pinned by exact parsing
      of the cells (a cell is compared with the exact value at its printed
      precision, never by substring), with real semantic mutations shown to
      be caught.

Standard library only; exact Fraction/integer arithmetic in every exact
decision; no randomness; one process.
"""

import math
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_x10_o5_fs as FS
from verify_506_x10_o5_fs import AID, Word
from verify_506_x10_o5_order3 import F1_140, hit_prob, near_near

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 560

P_LOC = FS.P_LOC
LN2_LO, LN2_HI = FS.LN2_LO, FS.LN2_HI
S400_LO, S400_HI = FS.S400_LO, FS.S400_HI
C_THR = FS.C_THR
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
Z_NEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2

# audited displays (imported), 15 decimals unless noted
P_140 = Fr("0.335228692430462")
P0_140 = Fr("0.241562960123128")
SIG0_140 = Fr("0.790838286")        # 9 decimals
K_140 = Fr("0.262179576")           # 9 decimals
KREQ_140 = Fr("0.252948587")        # 9 decimals
SSUM_DISP = Fr("1.055170553")       # 9 decimals
NFAR_DISP = Fr("0.113648232")       # 9 decimals
PFAR_DISP = Fr("0.126308236")       # 9 decimals
NN_DISP = Fr("0.004772078")         # 9 decimals
CLASS3_DISP = Fr("0.017251919")     # 9 decimals, repaired order3b display
ROUND15 = Fr(5, 10 ** 16)
ROUND9 = Fr(5, 10 ** 10)

# exact values computed by the blocks below
F = {}
J = {}
SIG0 = None
SSUM = None
SFAR = None
QUAD = QUINT = None
PAIRFAR = TRIPLEFAR = None
NNSUM = None
NFFAR = None
NFCLOSE = None
FFFAR = None
FFCLOSE = None
WTREE_BASE = None
WTREE_FULL = None
STAR = None
S2 = None


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


def dec_ok(disp, exact, direction="nearest"):
    """Does the decimal display `disp` represent `exact` at its precision?"""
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
    # nearest: the displayed grid point must be the nearest one, not merely
    # one of the two neighbours of exact (audit R-O5O3C-4)
    return lo <= v <= hi and abs(exact - v) <= Fr(1, 2 * scale)


def floor_disp(x, k):
    scale = 10 ** k
    return Fr(math.floor(x * scale), scale)


def ceil_disp(x, k):
    scale = 10 ** k
    return Fr(math.ceil(x * scale), scale)


# ----------------------------------------------------------------- [0]
def block_constants():
    q = Fr(19, 20)
    check(P_LOC == q ** 16 * Fr(7, 4), "[0] p_loc = q^16 (7/4)")
    check(P_LOC == 16 * q ** 16 - 15 * q ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI, "[0] ln 2 bracket ordered")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets")
    check(Fr(29435, 10 ** 6) < S400_LO and S400_HI < Fr(29436, 10 ** 6),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6), "[0] c bracket")
    check(Fr(101949, 10 ** 6) < GATE_LO < GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(Fr(1, 10) < GATE_LO, "[0] 1/10 < (7/30 - s)/2")
    for sb in (S400_LO, S400_HI):
        zn = (C_THR + sb - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - sb) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2")
    check(Fr(127829, 10 ** 6) < Z_NEED_LO < Z_NEED_HI < Fr(127830, 10 ** 6),
          "[0] z_need bracket")


# ----------------------------------------------------------------- [A]
def binom(n, k):
    if k < 0:
        return 0
    if n >= 0:
        if k > n:
            return 0
        return Fr(math.comb(n, k))
    if n == -1:
        return Fr((-1) ** k)
    raise ValueError(n)


def block_algebra():
    for j in range(1, 31):
        for m in range(2, 9):
            am = sum(((-1) ** k) * binom(j, k) for k in range(2, m + 1))
            rem = ((-1) ** (m + 1)) * binom(j - 1, m)
            check(am + rem == j - 1, "[A] alternating expansion j=%d m=%d" % (j, m))
            check(binom(j - 1, m) >= 0, "[A] remainder sign j=%d m=%d" % (j, m))
    for m in range(2, 9):
        am0 = sum(((-1) ** k) * binom(0, k) for k in range(2, m + 1))
        check(am0 == 0 and ((-1) ** (m + 1)) * binom(-1, m) + 1 == 0,
              "[A] j = 0 correction m=%d" % m)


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
    wd = Word(F1_140)
    check(len(F1_140) == 400 and wd.L == 400, "[B] length 400")
    cnt = {}
    for ch in F1_140:
        cnt[ch] = cnt.get(ch, 0) + 1
    check(sorted(ch for ch in cnt if cnt[ch] == 1) == ["C", "G"],
          "[B] singletons C and G")
    check(wd.c == "C" and wd.p == 1, "[B] c* = C at p = 1")
    check(primitive(F1_140), "[B] primitive")
    check(rotate_runs(cyclic_runs(F1_140))
          == rotate_runs([("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
          "[B] exact cyclic runs")
    far = [t for t in range(wd.L) if cnt[wd.Z[t]] == 1 and min(t, wd.L - t) >= 16]
    check(len(far) == 1 and wd.Z[far[0]] == "G", "[B] far singleton is G")


# ----------------------------------------------------------------- joint DP
JCACHE = {}


def normalize(origins, L):
    """Choose representatives of the origins mod L with the smallest span."""
    res = [o % L for o in origins]
    k = len(res)
    best = None
    bestspan = None
    for combo in range(3 ** k):
        cand = []
        cc = combo
        for r in res:
            cand.append(r + (cc % 3 - 1) * L)
            cc //= 3
        span = max(cand) - min(cand)
        if bestspan is None or span < bestspan:
            best, bestspan = cand, span
    return best


def joint(origins):
    """Exact P[hit at every origin] = num/60^span by a mask DP."""
    wd = WD
    L = wd.L
    w = wd.w
    off = w - 1
    trans, outs = wd.trans, wd.outs
    Zi = ZI
    origins = normalize(origins, L)
    lo = min(origins) - off
    hi = max(origins) + off
    k = len(origins)
    assert len(set(origins)) == k
    assert hi - lo + 1 <= L
    key = (tuple(sorted(o - lo for o in origins)),
           tuple(Zi[(lo + i) % L] for i in range(hi - lo + 1)))
    if key in JCACHE:
        return JCACHE[key], hi - lo + 1
    n = len(trans)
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
                                        nmask |= 1 << idx
                    ndp[nv][nmask] += base * (57 if ci == a else 1)
        dp = ndp
    tot = sum(dp[v][full] for v in range(n))
    JCACHE[key] = tot
    return tot, hi - lo + 1


def jprob(origins):
    num, span = joint(origins)
    return Fr(num, Fr(60) ** span)


# ----------------------------------------------------------------- [C]
def block_masses():
    global F, J, SIG0, SSUM, SFAR
    wd = WD
    L = wd.L
    cache = {}
    F = {d: hit_prob(wd, d, cache) for d in range(1, L)}
    J = {}
    for s in range(1, 31):
        J[s] = jprob([0, s])
        J[-s] = jprob([0, -s])
        check(J[s] <= F[s] and J[-s] <= F[L - s], "[C] J(0,+-%d) <= f" % s)
        check(J[s] <= P_LOC and J[-s] <= P_LOC, "[C] J(0,+-%d) <= p_loc" % s)
    SSUM = sum(F.values())
    near = [d for d in range(1, L) if min(d, L - d) <= 30]
    SFAR = SSUM - sum(F[d] for d in near)
    SIG0 = sum(J.values()) + P_LOC * SFAR
    check(FS.dec_ok("0.790838286", SIG0), "[C] Sigma0 reproduces the audited display")
    check(FS.dec_ok("1.055170553", SSUM), "[C] S_sum reproduces the audited display")
    check(abs(SIG0 - SIG0_140) <= ROUND9, "[C] Sigma0 9-decimal cell")
    check(hit_prob(wd, 0, {}) == P_LOC, "[C] f(0) = p_loc")


# ----------------------------------------------------------------- [D]
def far_chain_sums(kmax):
    wd = WD
    L = wd.L
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    dp = [[Fr(0)] * (kmax + 1) for _ in range(len(far))]
    for i, a in enumerate(far):
        dp[i][1] = F[a]
    for i in range(len(far)):
        for j in range(i):
            if cyc(far[j], far[i], L) >= 31:
                for k in range(1, kmax):
                    if dp[j][k]:
                        dp[i][k + 1] += dp[j][k] * F[far[i]]
    res = [Fr(0)] * (kmax + 1)
    for i in range(len(far)):
        for k in range(1, kmax + 1):
            res[k] += dp[i][k]
    return [P_LOC * r for r in res], far


def block_farsums():
    global QUAD, QUINT, PAIRFAR, TRIPLEFAR
    sums, far = far_chain_sums(5)
    check(len(far) == 339, "[D] far origin count 339")
    check(FS.dec_ok("0.126308236", sums[2]), "[D] Pair_far audited display")
    check(FS.dec_ok("0.006261563", sums[3]), "[D] Triple_far audited display")
    PAIRFAR = sums[2]
    TRIPLEFAR = sums[3]
    QUAD, QUINT = sums[4], sums[5]
    check(sums[3] > sums[4] > sums[5] > 0, "[D] far sums strictly decreasing")
    check(sums[2] > sums[3], "[D] pair far exceeds triple far")


# ----------------------------------------------------------------- [E]
def kruskal(edges, nvert, allowed):
    parent = list(range(nvert))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    w = Fr(0)
    used = 0
    for wt, a, b, cls in edges:
        if cls not in allowed:
            continue
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            w += wt
            used += 1
            if used == nvert - 2:
                break
    return w, used


def block_edges():
    global NNSUM, NFFAR, NFCLOSE, FFFAR, FFCLOSE
    wd = WD
    L = wd.L
    near = [d for d in range(-30, 31) if d != 0]
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    edges = []
    t0 = time.time()
    NNSUM = Fr(0)
    for i, a in enumerate(near):
        for b in near[i + 1:]:
            wt = jprob([0, a, b])
            NNSUM += wt
            edges.append((wt, a % L, b % L, 0))
    check(FS.dec_ok("0.004772078", NNSUM), "[E] near-near sum audited display")
    print("# [E] near-near done (%.1f s)" % (time.time() - t0), flush=True)
    NFCLOSE = Fr(0)
    nf_far = 0
    nf_close = 0
    nf_far_sum = Fr(0)
    for a in near:
        for b in far:
            if cyc(a, b, L) >= 31:
                wt = J[a] * F[b]
                nf_far_sum += wt
                nf_far += 1
                edges.append((wt, a % L, b, 1))
            else:
                wt = jprob([0, a, b])
                NFCLOSE += wt
                nf_close += 1
                edges.append((wt, a % L, b, 2))
    NFFAR = nf_far_sum
    check(nf_far == 19410, "[E] 19410 near-far spread edges")
    check(nf_close == 930, "[E] 930 near-far close edges")
    check(FS.dec_ok("0.113648232", nf_far_sum), "[E] near-far spread audited display")
    check(dec_ok("0.017251919", NFCLOSE), "[E] near-far close 9-decimal cell")
    print("# [E] near-far done (%.1f s)" % (time.time() - t0), flush=True)
    FFFAR = Fr(0)
    FFCLOSE = Fr(0)
    ff_far = 0
    ff_close = 0
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cyc(a, b, L) >= 31:
                wt = P_LOC * F[a] * F[b]
                FFFAR += wt
                ff_far += 1
                edges.append((wt, a, b, 3))
            else:
                wt = P_LOC * jprob([a, b])
                FFCLOSE += wt
                ff_close += 1
                edges.append((wt, a, b, 4))
    check(ff_far == 47586, "[E] 47586 far-far spread edges")
    check(ff_close == 9705, "[E] 9705 far-far close edges")
    check(FS.dec_ok("0.126308236", FFFAR), "[E] far-far spread audited display")
    check(dec_ok("0.059550519", FFCLOSE), "[E] far-far close 9-decimal cell")
    check(len(edges) == 79401 and len(edges) == (L - 1) * (L - 2) // 2,
          "[E] all C(399,2) = 79401 pair edges")
    print("# [E] far-far done (%.1f s)" % (time.time() - t0), flush=True)
    edges.sort(key=lambda e: e[0], reverse=True)
    return edges, far


# ----------------------------------------------------------------- [F]
def block_trees(edges):
    global WTREE_BASE, WTREE_FULL
    L = WD.L
    WTREE_FULL, used = kruskal(edges, L, {0, 1, 2, 3, 4})
    check(used == L - 2, "[F] the complete tree spans all 399 vertices")
    WTREE_BASE, used = kruskal(edges, L, {0, 1, 3})
    check(used == L - 2, "[F] the baseline tree spans all 399 vertices")
    check(dec_ok("0.006366676148", WTREE_BASE, "down"),
          "[F] repaired baseline W_tree = 0.006366676148")
    check(dec_ok("0.006366766338", WTREE_FULL), "[F] W_full 12-decimal cell")
    check(WTREE_FULL >= WTREE_BASE, "[F] completing the edge set cannot lower the tree")
    alpha = P_LOC - P0_140
    K = SIG0 - alpha
    check(abs(K - K_140) <= ROUND9 + ROUND15, "[F] K reproduces the audited display")
    check(WTREE_FULL <= K + ROUND9 + ROUND15, "[F] cap: the complete tree is at most K")
    print("# [F] W_base %.15f W_full %.15f K %.15f"
          % (float(WTREE_BASE), float(WTREE_FULL), float(K)), flush=True)


def block_star():
    global STAR
    wd = WD
    L = wd.L
    j0_16 = jprob([0, 16])
    total = Fr(0)
    nprod = 0
    for d in range(1, L):
        if d == 16:
            continue
        if cyc(d, 0, L) >= 31 and cyc(d, 16, L) >= 31:
            total += j0_16 * F[d]
            nprod += 1
        else:
            total += jprob([0, 16, d])
    STAR = total
    check(nprod == 323, "[F] 323 far star edges are disjoint products")
    check(FS.dec_ok("0.005069709", STAR), "[F] recorded star T_star reproduced")
    check(dec_ok("0.006250", j0_16), "[F] J(0,16) 6-decimal cell")


# ----------------------------------------------------------------- [G]
def block_gaps(edges):
    global S2
    S2 = sum(e[0] for e in edges)
    check(dec_ok("0.321530984", S2), "[G] S_2 9-decimal cell")
    check(S2 == NNSUM + NFCLOSE + FFFAR + FFCLOSE + NFFAR,
          "[G] S_2 ledger adds up")
    check(S2 > WTREE_FULL, "[G] S_2 exceeds the tree certificate")
    K = SIG0 - (P_LOC - P0_140)
    check(K <= S2 + ROUND9 + ROUND15, "[G] order-2 upper certificate K <= S_2")
    kreq_lo = (SIG0_140 - ROUND9) + (P_140 - ROUND15 + Fr(1, 10) + S400_LO
                                     - 2 * P_LOC) / 2
    kreq_hi = (SIG0_140 + ROUND9) + (P_140 + ROUND15 + Fr(1, 10) + S400_HI
                                     - 2 * P_LOC) / 2
    check(kreq_lo <= KREQ_140 <= kreq_hi, "[G] K_req bracket contains its display")
    check(kreq_lo - WTREE_FULL > Fr(24, 100), "[G] tree gap to K_req > 0.24")
    q_ub = P_140 + ROUND15 - P_LOC + SIG0_140 + ROUND9 - WTREE_FULL
    check(q_ub - GATE_HI > Fr(24, 100), "[G] Q-side gap to the gate constant > 0.24")
    check(WTREE_FULL / kreq_hi < Fr(3, 100), "[G] complete tree below 3% of K_req")
    check(S2 - kreq_hi > TRIPLEFAR, "[G] the three-term window is nonempty")
    q_ub_exact = P_140 - P_LOC + SIG0 - WTREE_FULL
    print("# [G] S2 %.15f" % float(S2))
    print("# [G] NFclose %.15f FFclose %.15f" % (float(NFCLOSE), float(FFCLOSE)))
    print("# [G] K_req-W_full %.15f" % float(KREQ_140 - WTREE_FULL))
    print("# [G] Q_ub %.15f gate %.15f Qgap %.15f"
          % (float(q_ub_exact), float(GATE_LO), float(q_ub_exact - GATE_LO)))
    print("# [G] S2-K_req %.15f" % float(S2 - KREQ_140))


# ----------------------------------------------------------------- [P]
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


def decimals(para):
    import re
    return re.findall(r"\d+\.\d+", para)


GAP_TOKENS = ["0.006366676148", "0.006366766338", "0.000000090",
              "0.321530984", "0.246581821", "0.247529500", "0.101949041",
              "0.262179576", "0.009230988", "0.006261563", "0.068582397"]

REQUIRED_PHRASES = [
    "Goal 1 is not closed",
    "No general lower bound is claimed",
    "O5 stays **OPEN**",
    "The universal O5 statement stays **OPEN**",
    "Exactly `eps = 1/20`",
    "no milestone completion is claimed",
    "Theorem 3.3 (the exact maximum spanning tree; computed exact).",
    "Proposition 4.4 (the next higher-order terms; proved here from (I-O3B)",
    "Lemma 3.1 (the five pair classes; class 1-4 imported audited (I-O3B)",
]
FORBIDDEN_PHRASES = [
    "O5 is **CLOSED**",
    "milestone 2 is complete",
    "Goal 1 is closed",
    "eps = 1/10",
]


def pin_tables(note):
    ok = True
    for label, exact in [("`Pair_far`", PAIRFAR), ("`Triple_far`", TRIPLEFAR),
                         ("`Quad_far`", QUAD), ("`Quint_far`", QUINT),
                         ("`T_star`", STAR), ("`W_tree`", WTREE_BASE),
                         ("`W_full`", WTREE_FULL), ("`K`", K_140),
                         ("`K_req`", KREQ_140)]:
        rows = note_rows(note, label)
        ok &= len(rows) == 1 and len(rows[0]) == 2 and dec_ok(rows[0][1], exact)
    for label, cnt, exact in [
            ("`NearNear`", 1770, NNSUM),
            ("`NearFarSpread`", 19410, NFFAR),
            ("`NearFarClose`", 930, NFCLOSE),
            ("`FarFarSpread`", 47586, FFFAR),
            ("`FarFarClose`", 9705, FFCLOSE),
            ("`S_2`", 79401, S2)]:
        rows = note_rows(note, label)
        ok &= (len(rows) == 1 and len(rows[0]) == 3
               and rows[0][1] == str(cnt) and dec_ok(rows[0][2], exact))
    return ok


def pin_gap(gap):
    para = gap_para(gap, "O5 order-3 completion")
    return (para != "" and "O5 stays **OPEN**" in para
            and "universal far-singleton statement stays **OPEN**" in para
            and decimals(para) == GAP_TOKENS)


def flat(text):
    return " ".join(text.split())


def pin_statements(note):
    note = flat(note)
    return (all(p in note for p in REQUIRED_PHRASES)
            and not any(p in note for p in FORBIDDEN_PHRASES))


def block_pins():
    note = open(os.path.join(HERE, "x10-o5-order3c-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    check(pin_tables(note), "[P] note tables pinned")
    check(pin_gap(gap), "[P] gap-map paragraph pinned")
    check(pin_statements(note), "[P] statement-level claims pinned")
    cases = [
        (mutate(note, "| `W_full` | 0.006366766338 |",
                "| `W_full` | 0.006366766339 |"),
         lambda t: not pin_tables(t), "W_full cell"),
        (mutate(note, "| `S_2` | 79401 | 0.321530984 |",
                "| `S_2` | 79401 | 0.321530985 |"),
         lambda t: not pin_tables(t), "S_2 cell"),
        (mutate(note, "| `FarFarClose` | 9705 | 0.059550519 |",
                "| `FarFarClose` | 9705 | 0.059550520 |"),
         lambda t: not pin_tables(t), "FarFarClose cell"),
        (mutate(note, "| `FarFarClose` | 9705 |",
                "| `FarFarClose` | 9706 |"),
         lambda t: not pin_tables(t), "pair count cell"),
        (mutate(note, "| `NearNear` | 1770 |", "| `NearNearX` | 1770 |"),
         lambda t: not pin_tables(t), "row label"),
        (mutate(note, "Goal 1 is not closed", "Goal 1 is closed"),
         lambda t: not pin_statements(t), "statement: goal closed"),
        (mutate(note, "Theorem 3.3 (the exact maximum spanning tree; computed exact).",
                "Theorem 3.3 (the exact maximum spanning tree; conjectured)."),
         lambda t: not pin_statements(t), "statement: computed -> conjectured"),
        (mutate(note, "O5 stays **OPEN**", "O5 is **CLOSED**"),
         lambda t: not pin_statements(t), "statement: O5 closed"),
        (mutate(note, "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
         lambda t: not pin_statements(t), "statement: noise rate"),
        (mutate(note, "no milestone completion is claimed",
                "milestone 2 is complete"),
         lambda t: not pin_statements(t), "statement: milestone complete"),
        (mutate(gap, "0.006366766338", "0.006366766339"),
         lambda t: not pin_gap(t), "gap-map W_full decimal"),
        (mutate(gap, "0.321530984", "0.321530985"),
         lambda t: not pin_gap(t), "gap-map S_2 decimal"),
        (mutate(gap_para(gap, "O5 order-3 completion"), "O5 stays **OPEN**",
                "O5 is CLOSED"),
         lambda t: not pin_gap(t), "gap-map OPEN label"),
    ]
    for text, broken, name in cases:
        check(broken(text), "[P] mutation caught: " + name)


def main():
    t0 = time.time()
    block_constants()
    block_algebra()
    block_family()
    block_masses()
    block_farsums()
    edges, far = block_edges()
    block_trees(edges)
    block_star()
    block_gaps(edges)
    block_pins()
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed (%.1f s)" % (CHECKS, len(FAILS), time.time() - t0))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


WD = None
ZI = None

if __name__ == "__main__":
    WD = Word(F1_140)
    ZI = [AID[ch] for ch in WD.Z]
    sys.exit(main())
