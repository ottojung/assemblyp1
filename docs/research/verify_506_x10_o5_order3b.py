#!/usr/bin/env python3
"""Exact verifier for x10-o5-order3b-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, the rigorous ln 2 / s(400) brackets of the
      merged O5 verifier, c, z_need, the gate constant (7/30 - s)/2 and the
      identity 1 - p_loc - z_need = (7/30 - s)/2 at both brackets of s;
  [A] the alternating expansion, as exact algebra: for every j >= 1 and every
      m in 2..8, (j-1) = sum_{k=2}^m (-1)^k C(j,k) + (-1)^(m+1) C(j-1,m), and
      C(j-1,m) >= 0; the j = 0 correction is 1; and the binomial identity
      C(j,2) - (j-1) = C(j-1,2) used for the S_2 floor;
  [B] the structural facts of F1_140 (length, SING, c*, p, primitivity, runs);
  [C] the exact located masses at F1_140: f(d) for every origin, J(0,+-d),
      S_sum and Sigma0 against the audited displays, and the audited P, P_0
      carried with their rounding radius for the K ledger;
  [D] the exact far sums: Pair_far, Triple_far (both against the audited
      displays), Quad_far and Quint_far by a chain DP over the far origins;
  [E] the max spanning tree over the exact edge set (near-near joint DPs,
      near-far products, far-far spread products): Kruskal, the exact tree
      weight, the recorded star T_star reproduced, and the cap w(T) <= K;
  [F] the near-far close pair sum by the R = 60 category DP, the spread part
      by exact products, and the resulting exact S_2 lower bound;
  [G] the gap arithmetic: K_req brackets, the exact gap to the tree, and the
      Q-side gap to the gate constant;
  [P] the note tables and the O5 gap-map paragraph, pinned by exact parsing of
      the cells (a cell is compared with the exact value at its printed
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
from verify_506_x10_o5_fs import Word
from verify_506_x10_o5_order3 import F1_140, hit_prob, pair_prob, j3, near_near

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 582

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
ROUND15 = Fr(5, 10 ** 16)
ROUND9 = Fr(5, 10 ** 10)

# exact values computed by the blocks below
NN = None
CLASS3 = None
QUAD = QUINT = None
WTREE = STAR = None
S2_LB = None


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def cyc(a, b, L):
    return min((a - b) % L, (b - a) % L)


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
        check(binom(j, 2) - (j - 1) == binom(j - 1, 2), "[A] C(j,2)-(j-1)=C(j-1,2) j=%d" % j)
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
    check(sorted(ch for ch in cnt if cnt[ch] == 1) == ["C", "G"], "[B] singletons C and G")
    check(wd.c == "C" and wd.p == 1, "[B] c* = C at p = 1")
    check(primitive(F1_140), "[B] primitive")
    check(rotate_runs(cyclic_runs(F1_140))
          == rotate_runs([("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
          "[B] exact cyclic runs")
    far = [t for t in range(wd.L) if cnt[wd.Z[t]] == 1 and min(t, wd.L - t) >= 16]
    check(len(far) == 1 and wd.Z[far[0]] == "G", "[B] far singleton is G")


# ----------------------------------------------------------------- [C]
def block_masses():
    global J, f, NEARFAR
    wd = Word(F1_140)
    L = wd.L
    cache = {}
    f = {d: hit_prob(wd, d, cache) for d in range(1, L)}
    J = {}
    for s in range(1, 31):
        J[s] = pair_prob(wd, 0, s)
        J[-s] = pair_prob(wd, 0, -s)
        check(J[s] <= f[s] and J[-s] <= f[L - s], "[C] J(0,+-%d) <= f" % s)
        check(J[s] <= P_LOC and J[-s] <= P_LOC, "[C] J(0,+-%d) <= p_loc" % s)
    S_sum = sum(f.values())
    near = [d for d in range(1, L) if min(d, L - d) <= 30]
    S_far = S_sum - sum(f[d] for d in near)
    Sig0 = sum(J.values()) + P_LOC * S_far
    check(FS.dec_ok("0.790838286", Sig0), "[C] Sigma0 reproduces the audited display")
    check(FS.dec_ok("1.055170553", S_sum), "[C] S_sum reproduces the audited display")
    check(abs(Sig0 - SIG0_140) <= ROUND9, "[C] Sigma0 9-decimal cell")
    alpha = P_LOC - P0_140
    K = Sig0 - alpha
    check(abs(K - K_140) <= ROUND9 + ROUND15, "[C] K reproduces the audited display")
    check(P_140 > Fr(1, 3), "[C] F1_140 above the gate")
    # NearFar = sum_{|a|<=30} J(0,a) sum_{b far from 0 and a} f(b)
    NEARFAR = Fr(0)
    for a in [d for d in range(-30, 31) if d]:
        for b in range(1, L):
            if cyc(b, 0, L) >= 31 and cyc(b, a, L) >= 31:
                NEARFAR += J[a] * f[b]
    check(FS.dec_ok("0.113648232", NEARFAR), "[C] NearFar reproduces the audited display")


# ----------------------------------------------------------------- [D]
def far_chain_sums(kmax):
    """p_loc * sum over k-subsets of far origins, pairwise >= 31 apart, of prod f."""
    L = len(f) + 1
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
def star_weight(wd):
    L = wd.L
    j0_16 = pair_prob(wd, 0, 16)
    near_edges = Fr(0)
    for d in range(-30, 31):
        if d in (0, 16):
            continue
        near_edges += j3(wd, 16, d)
    far_edges = Fr(0)
    n_prod = 0
    for d in range(31, L - 30):
        if min(abs(d - 16), L - abs(d - 16)) > 30:
            far_edges += j0_16 * f[d]
            n_prod += 1
        else:
            far_edges += j3(wd, 16, d)
    check(n_prod == 323, "[E] 323 far star edges are disjoint products")
    return near_edges + far_edges, j0_16


def kruskal(edges, nvert):
    parent = list(range(nvert))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    edges = sorted(edges, key=lambda e: e[0], reverse=True)
    w = Fr(0)
    used = 0
    for wt, a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            w += wt
            used += 1
            if used == nvert - 2:
                break
    return w, used


def block_tree():
    global WTREE, STAR
    wd = Word(F1_140)
    L = wd.L
    near = [d for d in range(-30, 31) if d != 0]
    near_set = set(near)
    far = [d for d in range(1, L) if cyc(d, 0, L) >= 31]
    t0 = time.time()
    edges = []
    nn_weights = []
    for i, a in enumerate(near):
        for b in near[i + 1:]:
            wt = j3(wd, a, b)
            nn_weights.append(wt)
            edges.append((wt, a % L, b % L))
    n_nn = len(edges)
    check(max(nn_weights) < Fr(5, 100000), "[E] largest near-near edge below 5e-5")
    for a in near:
        for b in range(1, L):
            if b in near_set or b >= L - 30:
                continue
            if cyc(a, b, L) >= 31:
                edges.append((J[a] * f[b], a % L, b))
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cyc(a, b, L) >= 31:
                edges.append((P_LOC * f[a] * f[b], a, b))
    check(n_nn == 1770, "[E] 1770 near-near edges")
    WTREE, used = kruskal(edges, L)
    check(used == L - 2, "[E] the tree spans all 399 vertices")
    check(WTREE <= K_140 + ROUND9, "[E] cap: the tree weight is at most K")
    STAR, j0_16 = star_weight(wd)
    check(FS.dec_ok("0.005069709", STAR), "[E] recorded star T_star reproduced")
    check(FS.dec_ok("0.006250", j0_16), "[E] J(0,16) 6-decimal cell")
    check(WTREE >= STAR, "[E] the max tree dominates the star")
    print("# [E] tree %.15f star %.15f (%.1f s)" % (float(WTREE), float(STAR), time.time() - t0))


# ----------------------------------------------------------------- [F]
def close_category_dp(wd, R=60):
    """Exact (c0, c1n, c1f, c2nn, c2nf, c2ff) over the window [-R-2off, R+off]."""
    L = wd.L
    off = wd.w - 1
    trans, outs = wd.trans, wd.outs
    Zi = [FS.AID[ch] for ch in wd.Z]
    start = -R - 2 * off
    hi = R + off

    def near(o):
        return min(o % L, L - o % L) <= 30

    dp = {(0, 0, 0): (1, 0, 0, 0, 0, 0)}
    for u in range(start, hi + 1):
        a = Zi[u % L]
        ndp = {}
        for (st, mask, o0), vals in dp.items():
            c0, c1n, c1f, c2nn, c2nf, c2ff = vals
            for ci in range(4):
                nv = trans[st][ci]
                w = 57 if ci == a else 1
                nm = mask
                no0 = o0
                n1n, n1f, n2nn, n2nf, n2ff = c1n, c1f, c2nn, c2nf, c2ff
                for j in outs[nv]:
                    b = off - j
                    if (nm >> b) & 1:
                        continue
                    o = u - b
                    if o % L == 0:
                        no0 = 1
                    elif -R <= o <= R:
                        if near(o):
                            n2nn += c1n
                            n2nf += c1f
                            n1n += c0
                        else:
                            n2nf += c1n
                            n2ff += c1f
                            n1f += c0
                    nm |= 1 << b
                nm2 = (nm & ((1 << off) - 1)) << 1
                key = (nv, nm2, no0)
                add = (w * c0, w * n1n, w * n1f, w * n2nn, w * n2nf, w * n2ff)
                r = ndp.get(key)
                if r is None:
                    ndp[key] = add
                else:
                    ndp[key] = tuple(r[i] + add[i] for i in range(6))
        dp = ndp
    den = Fr(60) ** (hi - start + 1)
    out = [0] * 6
    for (st, mask, o0), vals in dp.items():
        if o0:
            for k in range(6):
                out[k] += vals[k]
    return [Fr(x, den) for x in out]


def block_pairlower():
    global CLASS3, NN, S2_LB
    wd = Word(F1_140)
    L = wd.L
    NN, p0, ns = near_near(wd)
    check(p0 == P_LOC, "[F] near-near DP P[O_0] = p_loc")
    check(ns > 1000, "[F] near-near DP state count")
    c0, c1n, c1f, c2nn, c2nf, c2ff = close_category_dp(wd)
    check(c0 == P_LOC, "[F] R=60 category DP P[O_0] = p_loc")
    check(c2nn == NN, "[F] R=60 near-near moment equals the R=30 DP")
    spread = Fr(0)
    for a in [d for d in range(-30, 31) if d]:
        for b in list(range(31, 61)) + list(range(-60, -30)):
            if cyc(a, b, L) >= 31:
                spread += J[a] * f[b % L]
    CLASS3 = c2nf - spread
    check(CLASS3 > 0, "[F] near-far close sum positive")
    S2_LB = NN + NEARFAR + PAIRFAR + CLASS3
    check(S2_LB > KREQ_140, "[F] the exact pair lower bound exceeds K_req")
    print("# [F] class3 %.15f  S2_lb %.15f" % (float(CLASS3), float(S2_LB)))


# ----------------------------------------------------------------- [G]
KREQ_140_EXACT = Fr("0.252948587147")  # audited ledger value (jointlaw audit)


def block_gaps():
    kreq_lo = (SIG0_140 - ROUND9) + (P_140 - ROUND15 + Fr(1, 10) + S400_LO - 2 * P_LOC) / 2
    kreq_hi = (SIG0_140 + ROUND9) + (P_140 + ROUND15 + Fr(1, 10) + S400_HI - 2 * P_LOC) / 2
    check(kreq_lo <= KREQ_140_EXACT <= kreq_hi, "[G] audited K_req ledger value inside the bracket")
    check(KREQ_140 == Fr(round(KREQ_140_EXACT * 10 ** 9), 10 ** 9),
          "[G] K_req 9-decimal cell is the rounding of the ledger value")
    check(kreq_lo - WTREE > Fr(24, 100), "[G] tree gap to K_req > 0.24")
    q_ub = P_140 + ROUND15 - P_LOC + SIG0_140 + ROUND9 - WTREE
    check(q_ub - GATE_HI > Fr(24, 100), "[G] Q-side gap to the gate constant > 0.24")
    check(WTREE / kreq_hi < Fr(3, 100), "[G] tree below 3% of K_req")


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


GAP_TOKENS = ["0.000119026881", "0.000001061094151", "0.006366676148",
              "0.005069709", "0.262179576", "2.52", "0.252948587",
              "0.246581911", "0.261980464819", "0.006261562", "0.009031877"]

REQUIRED_PHRASES = [
    "Goal 1 is not closed",
    "No general lower bound is claimed",
    "O5 stays **OPEN**",
    "The universal O5 statement stays **OPEN**",
    "Exactly `eps = 1/20`",
    "no milestone completion is claimed",
    "Theorem 2.1 (the alternating expansion; proved here from Lemma 2.1).",
    "Theorem 3.1 (order 4 is an upper term only; proved here).",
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
                         ("`T_star`", STAR), ("`W_tree`", WTREE),
                         ("`K`", K_140), ("`K_req`", KREQ_140),
                         ("`NearNear`", NN), ("`NearFar`", NEARFAR),
                         ("`NearFarClose`", CLASS3), ("`S_2 lower`", S2_LB)]:
        rows = note_rows(note, label)
        ok &= len(rows) == 1 and len(rows[0]) == 2 and FS.dec_ok(rows[0][1], exact)
    return ok


def pin_gap(gap):
    para = gap_para(gap, "O5 alternating-order")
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
    note = open(os.path.join(HERE, "x10-o5-order3b-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    check(pin_tables(note), "[P] note tables pinned")
    check(pin_gap(gap), "[P] gap-map paragraph pinned")
    check(pin_statements(note), "[P] statement-level claims pinned")
    # real semantic mutations, each shown to break its pin
    cases = [
        (mutate(note, "| `Pair_far` | 0.126308236 |", "| `Pair_far` | 0.126308237 |"),
         lambda t: not pin_tables(t), "Pair_far cell"),
        (mutate(note, "| `W_tree` | 0.006366676148 |", "| `W_tree` | 0.006366676149 |"),
         lambda t: not pin_tables(t), "W_tree cell"),
        (mutate(note, "| `K_req` | 0.252948587 |", "| `K_req` | 0.252948588 |"),
         lambda t: not pin_tables(t), "K_req cell"),
        (mutate(note, "| `NearFarClose` | 0.017251919 |", "| `NearFarClose` | 0.017251920 |"),
         lambda t: not pin_tables(t), "NearFarClose cell"),
        (mutate(note, "| `NearNear` | 0.004772078 |", "| `NearNearX` | 0.004772078 |"),
         lambda t: not pin_tables(t), "row label"),
        (mutate(note, "Goal 1 is not closed", "Goal 1 is closed"),
         lambda t: not pin_statements(t), "statement: goal closed"),
        (mutate(note, "Theorem 2.1 (the alternating expansion; proved here from Lemma 2.1).",
                "Theorem 2.1 (the alternating expansion; conjectured here from Lemma 2.1)."),
         lambda t: not pin_statements(t), "statement: proved -> conjectured"),
        (mutate(note, "O5 stays **OPEN**", "O5 is **CLOSED**"),
         lambda t: not pin_statements(t), "statement: O5 closed"),
        (mutate(note, "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
         lambda t: not pin_statements(t), "statement: noise rate"),
        (mutate(note, "no milestone completion is claimed", "milestone 2 is complete"),
         lambda t: not pin_statements(t), "statement: milestone complete"),
        (mutate(gap, "0.006366676148", "0.006366676149"),
         lambda t: not pin_gap(t), "gap-map W_tree decimal"),
        (mutate(gap, "0.261980464819", "0.261980464538"),
         lambda t: not pin_gap(t), "gap-map S_2 decimal"),
        (mutate(gap_para(gap, "O5 alternating-order"), "O5 stays **OPEN**", "O5 is CLOSED"),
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
    block_tree()
    block_pairlower()
    block_gaps()
    block_pins()
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed (%.1f s)" % (CHECKS, len(FAILS), time.time() - t0))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
