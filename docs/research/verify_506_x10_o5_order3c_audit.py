#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-order3c-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Written from the definitions for this audit.  It imports no repository module
and shares no code with the packet verifier verify_506_x10_o5_order3c.py or with
the O5 machinery it imports: the word structure, the exact joint law, the
chain sums, Kruskal and Prim, the rigorous ln 2 / sqrt brackets, the note
parsers and the mutation harness are all written here.

What it checks:

  [0] constants: p_loc three ways, the rigorous ln 2 and s(400) brackets, c,
      z_need, the gate constant and the identity 1 - p_loc - z_need =
      (7/30 - s)/2 at both s brackets;
  [A] the alternating identity of Lemma 2.1 (order3b) as exact algebra for
      every j = 1..30 and m = 2..8, the remainder sign and the j = 0 row;
  [B] the structure of F1_140 (length, singleton set, c* = C at p = 1,
      primitivity, exact cyclic runs, far singleton G);
  [C] the exact masses: P[O_0] = p_loc exactly, f for every origin, the pair
       values J(0, +-s) <= f, S_sum and Sigma0 against their audited displays,
      and the far product J(0,d) = p_loc f(d) on a sample;
  [D] the far chain sums Pair_far, Triple_far against the audited displays,
      Quad_far, Quint_far, the strict decrease and a direct pair double loop;
  [E] the complete pair set: the five classes, their exact counts, all five
      class sums, the total 79401 = C(399,2) with no duplicate, the class-3
      span, and the product identities of classes 2, 4 and 5 on samples;
  [F] the two Kruskal trees over the same sorted edge list (the repaired
      baseline and the complete set), a Prim cross-check of the complete
      maximum, the cap W_full <= K, the recorded star, and every tree display;
  [G] the S_2 ledger, K <= S_2, the K_req bracket, the cap above K_req, the
      exact tree and Q-side gaps with their safe displays, the P = 1/3
      requirement and its 39.6 ratio, the Y105 Q gap, and the three-term
      window;
  [P] the note tables, the Result decimals and the O5 gap-map paragraph by
      exact cell/token parsing (never substring), with statement-level pins
      and real semantic mutations each required to be caught.

Every block failure is fatal: check() appends to FAILS and main() returns 1
when it is non-empty.  The total check count is pinned at the end.
"""

import math
import os
import re
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 628  # pinned after the final block count is known

# ------------------------------------------------------------------ constants
Q = Fr(19, 20)
P_LOC = Q ** 16 * Fr(7, 4)


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def atanh_bounds(z, terms):
    """Rigorous (lo, hi) for atanh(z), 0 < z < 1, by the positive series."""
    lo = Fr(0)
    z2 = z * z
    for k in range(terms + 1):
        lo += z ** (2 * k + 1) / (2 * k + 1)
    nxt = z ** (2 * terms + 3) / (2 * terms + 3)
    return lo, lo + nxt / (1 - z2)


def ln2_bounds(terms=120):
    """Rigorous (lo, hi) for ln 2 = 2 atanh(1/3)."""
    lo, hi = atanh_bounds(Fr(1, 3), terms)
    return 2 * lo, 2 * hi


def sqrt_bracket(x, digits=30):
    """Rigorous (lo, hi) with lo^2 <= x <= hi^2 for a positive Fraction x."""
    num, den = x.numerator, x.denominator
    scale = 10 ** (2 * digits)
    t = math.isqrt((num * scale) // den)
    return Fr(t, 10 ** digits), Fr(t + 1, 10 ** digits)


LN2_LO, LN2_HI = ln2_bounds()
S400_LO, _ = sqrt_bracket(LN2_LO / 800)
_, S400_HI = sqrt_bracket(LN2_HI / 800)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
Z_NEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2

# Audited displays imported by the note (15 decimals for P, P_0; 9 otherwise).
P_140 = Fr("0.335228692430462")
P0_140 = Fr("0.241562960123128")
SIG0_DISP = Fr("0.790838286")
K_DISP = Fr("0.262179576")
KREQ_DISP = Fr("0.252948587")
SSUM_DISP = Fr("1.055170553")
Y105_Q = Fr("0.097855853182032")
ROUND15 = Fr(5, 10 ** 16)
ROUND9 = Fr(5, 10 ** 10)

S_WORD = "A" + "C" + "A" * 140 + "G" + "T" * 257
AID = {a: i for i, a in enumerate("ACGT")}


def dec_ok(disp, exact, direction="nearest"):
    """Does the decimal display represent exact at its own printed precision?"""
    d = str(disp)
    if "." not in d:
        return Fr(d) == exact
    k = len(d.split(".")[1])
    scale = 10 ** k
    v = Fr(d)
    lo = Fr(math.floor(exact * scale), scale)
    hi = Fr(math.ceil(exact * scale), scale)
    if direction == "down":
        return v <= exact and exact - v < Fr(1, scale)
    if direction == "up":
        return v >= exact and v - exact < Fr(1, scale)
    # nearest: the displayed grid point must be the nearest one, not merely
    # one of the two neighbours of exact
    return lo <= v <= hi and abs(exact - v) <= Fr(1, 2 * scale)


# ------------------------------------------------------------------ the word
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
    return min(tuple(runs[k:] + runs[:k]) for k in range(len(runs)))


def primitive(S):
    L = len(S)
    for k in range(1, L):
        if L % k == 0 and S == S[:k] * (L // k):
            return False
    return True


class Truth:
    """F1_140 in Z coordinates: Z[t] = S[(p+t) % L], c* the least singleton at p."""

    def __init__(self, S):
        self.S = S
        self.L = L = len(S)
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        ones = sorted(ch for ch in cnt if cnt[ch] == 1)
        assert ones, "not SING"
        self.c = ones[0]
        self.p = S.index(self.c)
        self.Z = [S[(self.p + t) % L] for t in range(L)]
        self.Zi = [AID[a] for a in self.Z]


# ------------------------------------------------------- the exact joint law
# O_d is the event "origin d is hit": there is a read 16-window Y[v..v+15]
# equal to the truth window Z[v-d..v-d+15] with v <= d <= v+15.  For a set A of
# origins, P[O_A] is computed by scanning read positions u and tracking, for
# each d in A, the length m_d of the current run u' with Y[u'] = Z[u'-d]
# (capped at 16); d is hit once m_d = 16 at some u in [d, d+15].  The read is a
# noisy copy of Z (iid substitution, 57/60 for the truth letter, 1/60 for each
# other), so the unnormalised weight of a read letter is 57 or 1 and the answer
# is an integer over 60^(window length).  This is the literal definition, not
# the packet's automaton formulation.


class Joint:
    def __init__(self, truth):
        self.T = truth
        self.L = truth.L
        self.Zi = truth.Zi
        self.cache = {}

    def normalize(self, origins):
        L = self.L
        res = [o % L for o in origins]
        k = len(res)
        best = bestspan = None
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

    def numerator(self, origins):
        """(integer numerator, window span) with P = numerator / 60^span."""
        L = self.L
        Zi = self.Zi
        origins = self.normalize(origins)
        k = len(origins)
        lo, hi = min(origins) - 15, max(origins) + 15
        assert hi - lo + 1 <= L
        key = (tuple(sorted(o - lo for o in origins)),
               tuple(Zi[(lo + i) % L] for i in range(hi - lo + 1)))
        if key in self.cache:
            return self.cache[key], hi - lo + 1
        full = (1 << k) - 1
        dp = {tuple([0] * k + [0]): 1}
        for u in range(lo, hi + 1):
            au = Zi[u % L]
            ndp = {}
            done = 0
            for st, wt in dp.items():
                ms = st[:k]
                sm = st[k]
                for ci in range(4):
                    wgt = 57 if ci == au else 1
                    nms = []
                    nsm = sm
                    for idx, o in enumerate(origins):
                        if Zi[(u - o) % L] == ci:
                            m = ms[idx] + 1
                            if m > 16:
                                m = 16
                        else:
                            m = 0
                        nms.append(m)
                        if m == 16 and not (sm >> idx) & 1 and o <= u <= o + 15:
                            nsm |= 1 << idx
                    w2 = wt * wgt
                    if nsm == full:
                        done += w2
                    else:
                        st2 = tuple(nms + [nsm])
                        ndp[st2] = ndp.get(st2, 0) + w2
            if done:
                key2 = tuple([0] * k + [full])
                ndp[key2] = ndp.get(key2, 0) + done
            dp = ndp
        tot = sum(wt for st, wt in dp.items() if st[k] == full)
        self.cache[key] = tot
        return tot, hi - lo + 1

    def prob(self, origins):
        num, span = self.numerator(origins)
        return Fr(num, Fr(60) ** span)


# ------------------------------------------------------------------ blocks
def block_constants():
    check(P_LOC == Q ** 16 * Fr(7, 4), "[0] p_loc = (19/20)^16 (7/4)")
    check(P_LOC == 16 * Q ** 16 - 15 * Q ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI, "[0] ln 2 bracket ordered")
    check(Fr(693147, 10 ** 6) < LN2_LO and LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 inside (0.693147, 0.693148)")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets: lo^2 <= ln2/800 <= hi^2")
    check(Fr(29435, 10 ** 6) < S400_LO and S400_HI < Fr(29436, 10 ** 6),
          "[0] s(400) inside (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * P_LOC + Fr(1, 10), "[0] c = 2 - 2 p_loc + 1/10")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6), "[0] c bracket")
    check(Fr(101949, 10 ** 6) < GATE_LO < GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate (7/30 - s)/2 inside (0.101949, 0.101950)")
    check(Fr(1, 10) < GATE_LO, "[0] 1/10 < (7/30 - s)/2")
    for sb in (S400_LO, S400_HI):
        zn = (C_THR + sb - Fr(1, 3)) / 2
        check(1 - P_LOC - zn == (Fr(7, 30) - sb) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2 at an s bracket")
    check(Fr(127829, 10 ** 6) < Z_NEED_LO and Z_NEED_HI < Fr(127830, 10 ** 6),
          "[0] z_need bracket")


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
            check(am + rem == j - 1,
                  "[A] alternating identity j=%d m=%d" % (j, m))
            check(binom(j - 1, m) >= 0, "[A] remainder sign j=%d m=%d" % (j, m))
    for m in range(2, 9):
        am0 = sum(((-1) ** k) * binom(0, k) for k in range(2, m + 1))
        check(am0 == 0 and ((-1) ** (m + 1)) * binom(-1, m) + 1 == 0,
              "[A] j = 0 row m=%d" % m)


def block_family(truth):
    S = truth.S
    check(len(S) == 400 and truth.L == 400, "[B] length 400")
    check(sorted(ch for ch in truth.cnt if truth.cnt[ch] == 1) == ["C", "G"],
          "[B] singleton letters are C and G")
    check(truth.c == "C" and truth.p == 1, "[B] c* = C at p = 1")
    check(primitive(S), "[B] primitive")
    check(rotate_runs(cyclic_runs(S))
          == rotate_runs([("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
          "[B] exact cyclic runs")
    far = [t for t in range(truth.L)
           if truth.cnt[truth.Z[t]] == 1 and min(t, truth.L - t) >= 16]
    check(len(far) == 1 and truth.Z[far[0]] == "G", "[B] far singleton is G")


def block_masses(truth, joint):
    """Exact one- and two-origin masses; returns (F, J, Sigma0, S_sum)."""
    L = truth.L
    F = {d: joint.prob([d]) for d in range(1, L)}
    check(joint.prob([0]) == P_LOC, "[C] P[O_0] = p_loc exactly")
    J = {}
    for s in range(1, 31):
        J[s] = joint.prob([0, s])
        J[-s] = joint.prob([0, -s])
        check(J[s] <= F[s] and J[-s] <= F[L - s],
              "[C] J(0,+-%d) <= f" % s)
        check(J[s] <= P_LOC and J[-s] <= P_LOC,
              "[C] J(0,+-%d) <= p_loc" % s)
    S_sum = sum(F.values())
    S_far = S_sum - sum(F[d] for d in range(1, L) if min(d, L - d) <= 30)
    Sig0 = sum(J.values()) + P_LOC * S_far
    check(dec_ok("1.055170553", S_sum), "[C] S_sum reproduces the audited display")
    check(dec_ok("0.790838286", Sig0), "[C] Sigma0 reproduces the audited display")
    # the far product used for class 2/4: O_d is disjoint from O_0
    for d in (31, 45, 100, 200, 300, 369):
        check(joint.prob([0, d]) == P_LOC * F[d],
              "[C] J(0,%d) = p_loc f(%d)" % (d, d))
    return F, J, Sig0, S_sum


def far_chain(truth, joint, F, kmax=5):
    """Sums of p_loc prod f over far k-subsets with pairwise distance >= 31."""
    L = truth.L
    far = [d for d in range(1, L) if min(d, L - d) >= 31]
    dp = [[Fr(0)] * (kmax + 1) for _ in range(len(far))]
    for i, a in enumerate(far):
        dp[i][1] = F[a]
    for i in range(len(far)):
        for j in range(i):
            if min((far[i] - far[j]) % L, (far[j] - far[i]) % L) >= 31:
                for k in range(1, kmax):
                    if dp[j][k]:
                        dp[i][k + 1] += dp[j][k] * F[far[i]]
    res = [sum(dp[i][k] for i in range(len(far))) for k in range(kmax + 1)]
    return [P_LOC * r for r in res], far


def block_farsums(truth, joint, F):
    sums, far = far_chain(truth, joint, F, 5)
    check(len(far) == 339, "[D] far origin count 339")
    check(dec_ok("0.126308236", sums[2]), "[D] Pair_far audited display")
    check(dec_ok("0.006261563", sums[3]), "[D] Triple_far audited display")
    check(dec_ok("0.000119026881", sums[4]), "[D] Quad_far 12-decimal cell")
    check(dec_ok("0.000001061094151", sums[5]),
          "[D] Quint_far 12-decimal cell")
    check(sums[3] > sums[4] > sums[5] > 0, "[D] far sums strictly decreasing")
    direct = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if min((a - b) % truth.L, (b - a) % truth.L) >= 31:
                direct += F[a] * F[b]
    check(P_LOC * direct == sums[2],
          "[D] Pair_far agrees with the direct double loop")
    return sums, far


def kruskal(edges, nvert, allowed):
    parent = list(range(nvert))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    w = Fr(0)
    used = 0
    for wt, a, b, cls in sorted(edges, key=lambda e: e[0], reverse=True):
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


def prim(edges, vertices):
    """Independent maximum spanning tree by Prim on an adjacency list."""
    verts = list(vertices)
    nvert = max(verts) + 1
    adj = [[] for _ in range(nvert)]
    for wt, a, b, cls in edges:
        adj[a].append((wt, b))
        adj[b].append((wt, a))
    real = set(verts)
    best = [None] * nvert
    seen = [False] * nvert
    start = verts[0]
    best[start] = Fr(0)
    seen[start] = True
    for wt, b in adj[start]:
        if b in real and (best[b] is None or wt > best[b]):
            best[b] = wt
    total = Fr(0)
    for _ in range(len(verts) - 1):
        v = max((i for i in verts if not seen[i] and best[i] is not None),
                key=lambda i: best[i])
        seen[v] = True
        total += best[v]
        for wt, b in adj[v]:
            if b in real and not seen[b] and (best[b] is None or wt > best[b]):
                best[b] = wt
    return total


def block_edges(truth, joint, F, J):
    """Builds all C(399,2) pair edges; returns the exact class sums and list."""
    L = truth.L
    near = [d for d in range(-30, 31) if d != 0]
    far = [d for d in range(1, L) if min(d, L - d) >= 31]
    check(sorted(d % L for d in near)
          == list(range(1, 31)) + list(range(L - 30, L)),
          "[E] near signed set is 1..30 and L-30..L-1")
    check(all(d not in far for d in range(L - 30, L)),
          "[E] R-O5O3B-1: near residues L-30..L-1 are not far")
    check(all(d in far for d in range(31, L - 30)),
          "[E] every origin 31..L-31 is far")
    edges = []
    NN = Fr(0)
    for i, a in enumerate(near):
        for b in near[i + 1:]:
            wt = joint.prob([0, a, b])
            NN += wt
            edges.append((wt, a % L, b % L, 1))
    check(dec_ok("0.004772078", NN), "[E] near-near sum audited display")
    NF = Fr(0)
    NFSPREAD = Fr(0)
    nf_far = nf_close = 0
    max3span = 0
    for a in near:
        for b in far:
            if min((a - b) % L, (b - a) % L) >= 31:
                wt = J[a] * F[b]
                NFSPREAD += wt
                nf_far += 1
                edges.append((wt, a % L, b, 2))
            else:
                wt = joint.prob([0, a, b])
                NF += wt
                nf_close += 1
                norm = joint.normalize([0, a, b])
                max3span = max(max3span, max(norm) - min(norm) + 31)
                edges.append((wt, a % L, b, 3))
    check(nf_far == 19410, "[E] 19410 near-far spread edges")
    check(nf_close == 930, "[E] 930 near-far close edges")
    check(dec_ok("0.113648232", NFSPREAD),
          "[E] near-far spread audited display")
    check(dec_ok("0.017251919", NF), "[E] near-far close 9-decimal cell")
    check(max3span <= 91, "[E] class 3 spans at most 91 positions")
    FFS = Fr(0)
    FFC = Fr(0)
    ff_far = ff_close = 0
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if min((a - b) % L, (b - a) % L) >= 31:
                wt = P_LOC * F[a] * F[b]
                FFS += wt
                ff_far += 1
                edges.append((wt, a, b, 4))
            else:
                wt = P_LOC * joint.prob([a, b])
                FFC += wt
                ff_close += 1
                edges.append((wt, a, b, 5))
    check(ff_far == 47586, "[E] 47586 far-far spread edges")
    check(ff_close == 9705, "[E] 9705 far-far close edges")
    check(dec_ok("0.126308236", FFS), "[E] far-far spread audited display")
    check(dec_ok("0.059550519", FFC), "[E] far-far close 9-decimal cell")
    check(len(edges) == (L - 1) * (L - 2) // 2,
          "[E] one edge per unordered pair of nonzero origins")
    check(len({(min(a, b), max(a, b)) for _, a, b, _ in edges}) == len(edges),
          "[E] no duplicate pair")
    # the product identities on samples (classes 2, 4 and the new class 5)
    samples = [(1, 31), (5, 40), (17, 60), (30, 61), (12, 200)]
    for a, b in samples:
        if a in near and b in far and min((a - b) % L, (b - a) % L) >= 31:
            check(joint.prob([0, a, b]) == J[a] * F[b],
                  "[E] class 2 sample (%d,%d)" % (a, b))
    for a, b in [(31, 62), (45, 100), (100, 200)]:
        check(joint.prob([0, a, b]) == P_LOC * F[a] * F[b],
              "[E] class 4 sample (%d,%d)" % (a, b))
    class5 = [(e[1], e[2]) for e in edges if e[3] == 5][:8]
    for a, b in class5:
        check(joint.prob([0, a, b]) == P_LOC * joint.prob([a, b]),
              "[E] class 5 sample (%d,%d): p_loc P[O_a O_b]" % (a, b))
    return edges, NN, NF, NFSPREAD, FFS, FFC


def block_trees(truth, joint, edges, Sig0, F):
    L = truth.L
    W_full, used_full = kruskal(edges, L, {1, 2, 3, 4, 5})
    check(used_full == L - 2, "[F] complete tree spans all 399 vertices")
    W_tree, used_base = kruskal(edges, L, {1, 2, 4})
    check(used_base == L - 2, "[F] baseline tree spans all 399 vertices")
    check(prim(edges, range(1, L)) == W_full,
          "[F] Prim reproduces the complete maximum")
    check(dec_ok("0.006366676148", W_tree, "down"),
          "[F] repaired baseline W_tree = 0.006366676148 (down)")
    check(dec_ok("0.006366676148367", W_tree),
          "[F] baseline W_tree 15-decimal display")
    check(dec_ok("0.006366766338", W_full), "[F] W_full 12-decimal cell")
    check(dec_ok("0.006366766337923", W_full), "[F] W_full 15-decimal display")
    check(dec_ok("0.000000090189556", W_full - W_tree),
          "[F] W_full - W_tree 15-decimal display")
    check(W_full >= W_tree, "[F] completing the edge set cannot lower the tree")
    K = Sig0 - (P_LOC - P0_140)
    check(abs(K - K_DISP) <= ROUND9 + ROUND15,
          "[F] K reproduces the audited display")
    check(Fr("0.262179575773") <= K < Fr("0.262179575774"),
          "[F] K = 0.262179575773...")
    check(W_full <= K + ROUND9 + ROUND15, "[F] cap: complete tree at most K")
    check(W_full < K, "[F] complete tree strictly below the cap")
    # the recorded star
    j0_16 = joint.prob([0, 16])
    star = Fr(0)
    nprod = 0
    for d in range(1, L):
        if d == 16:
            continue
        if min(d, L - d) >= 31 and min((d - 16) % L, (16 - d) % L) >= 31:
            star += j0_16 * F[d]
            nprod += 1
        else:
            star += joint.prob([0, 16, d])
    check(nprod == 323, "[F] 323 star edges are disjoint products")
    check(dec_ok("0.005069709", star), "[F] recorded star T_star reproduced")
    check(dec_ok("0.006250", j0_16), "[F] J(0,16) 6-decimal cell")
    check(star < W_tree, "[F] the tree dominates the recorded star")
    return W_tree, W_full, K, star


def block_gaps(truth, joint, edges, Sig0, W_tree, W_full, K, F):
    S2 = sum(e[0] for e in edges)
    check(dec_ok("0.321530984", S2), "[G] S_2 9-decimal cell")
    check(dec_ok("0.321530983717791", S2), "[G] S_2 15-decimal display")
    check(S2 == sum(e[0] for e in edges if e[3] == 1)
          + sum(e[0] for e in edges if e[3] == 3)
          + sum(e[0] for e in edges if e[3] == 2)
          + sum(e[0] for e in edges if e[3] == 5)
          + sum(e[0] for e in edges if e[3] == 4),
          "[G] S_2 is the five-class ledger")
    check(S2 > W_full, "[G] S_2 exceeds the tree certificate")
    check(K <= S2 + ROUND9 + ROUND15, "[G] order-2 upper certificate K <= S_2")
    kreq_lo = Sig0 + (P_140 - ROUND15 + Fr(1, 10) + S400_LO - 2 * P_LOC) / 2
    kreq_hi = Sig0 + (P_140 + ROUND15 + Fr(1, 10) + S400_HI - 2 * P_LOC) / 2
    check(dec_ok("0.252948587", (kreq_lo + kreq_hi) / 2),
          "[G] K_req 9-decimal display")
    check(kreq_hi < K, "[G] cap K does not exclude the tree route a priori")
    diff_lo, diff_hi = K - kreq_hi, K - kreq_lo
    check(Fr("0.009230988") <= diff_lo, "[G] K - K_req = 0.009230988... (floor)")
    check(diff_hi < Fr("0.009230989"), "[G] K - K_req below 0.009230989")
    gap_lo, gap_hi = kreq_lo - W_full, kreq_hi - W_full
    check(Fr("0.246581820809") <= gap_lo,
          "[G] K_req - W_full = 0.246581820809... (safe floor)")
    check(gap_hi < Fr("0.246581820810"), "[G] K_req - W_full below ...810")
    check(dec_ok("0.246581821", (gap_lo + gap_hi) / 2),
          "[G] K_req - W_full 9-decimal display")
    check(Fr("0.246581820") <= gap_lo,
          "[G] 0.246581820 is a safe floor of K_req - W_full")
    check(Fr("0.246581820662077") < gap_lo,
          "[G] the unrepaired display was below the exact gap (conservative)")
    q_lo = P_140 - ROUND15 + Sig0 - P_LOC - W_full
    q_hi = P_140 + ROUND15 + Sig0 - P_LOC - W_full
    check(q_hi <= Fr("0.349478541742891"),
          "[G] Q <= 0.349478541742891 is a safe upper display")
    check(Fr("0.349478541742891") - q_hi < Fr(1, 10 ** 15),
          "[G] the Q upper display is tight")
    check(GATE_HI <= Fr("0.101949042"),
          "[G] (7/30 - s)/2 <= 0.101949042 is a safe upper display")
    qgap_lo, qgap_hi = q_lo - GATE_HI, q_hi - GATE_LO
    check(qgap_lo <= Fr("0.247529500357667") <= qgap_hi,
          "[G] exact Q-side gap 0.247529500357667")
    check(qgap_lo > Fr(24, 100), "[G] Q-side gap > 0.24")
    # at P = 1/3 the requirement
    p13_lo = Sig0 + (Fr(1, 3) + Fr(1, 10) + S400_LO - 2 * P_LOC) / 2
    p13_hi = Sig0 + (Fr(1, 3) + Fr(1, 10) + S400_HI - 2 * P_LOC) / 2
    check(Fr("0.252000") <= p13_lo, "[G] at P = 1/3 the tree must reach 0.252000...")
    ratio_lo, ratio_hi = p13_lo / W_full, p13_hi / W_full
    check(Fr("39.55") < ratio_lo and ratio_hi < Fr("39.65"),
          "[G] the requirement is 39.6 times W_full")
    # the nearest exact Q on the recorded frontier
    check(Y105_Q + ROUND15 + Fr("0.004093188203") <= GATE_LO,
          "[G] Y105 Q is 0.004093188203 below the gate (safe)")
    check(GATE_LO - (Y105_Q + ROUND15) - Fr("0.004093188203") < Fr(1, 10 ** 11),
          "[G] the Y105 gap display is tight")
    # the three-term window
    win_lo, win_hi = S2 - kreq_hi, S2 - kreq_lo
    check(Fr("0.006261562929") <= TRIPLE_FAR < Fr("0.006261562930"),
          "[G] Triple_far = 0.006261562929... (the repaired lower display)")
    check(Fr("0.006261562930") > TRIPLE_FAR,
          "[G] the unrepaired 0.006261562930 is above Triple_far")
    check(win_hi > 0, "[G] the three-term window is nonempty")
    check(Fr("0.068582396570") <= win_lo,
          "[G] 0.068582396570 is a safe S_3 upper end")
    check(win_hi < Fr("0.068582396571"), "[G] the S_3 upper end is tight")
    check(Fr("0.068582396718") > win_hi,
          "[G] the unrepaired window end was above the exact bound")
    check(TRIPLE_FAR < win_lo, "[G] Triple_far is below the window end")
    return S2, win_lo, win_hi


# ------------------------------------------------------------- [P] parsing
def table(text, label):
    """All markdown table rows whose first cell is exactly `label` (backticks stripped)."""
    lab = label.strip("`")
    rows = []
    for line in text.splitlines():
        if line.startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells and cells[0].strip("`") == lab:
                rows.append(cells)
    return rows


def cell(text, label, col=1):
    rows = table(text, label)
    return rows[0][col] if len(rows) == 1 and len(rows[0]) > col else None


def decimals(para):
    return re.findall(r"\d+\.\d+", para)


def result_para(note, letter):
    start = note.index("* **(%s)" % letter)
    nxt = "abcdef"
    pos = nxt.index(letter) + 1
    end = len(note)
    if pos < len(nxt):
        try:
            end = note.index("* **(%s)" % nxt[pos])
        except ValueError:
            pass
    return note[start:end]


RESULT_PINS = {
    "a": [
        "Goal 1 is not closed",
        "W_tree = 0.006366676148367",
        "C(399,2) = 79401",
        "W_full = 0.006366766337923",
        "W_full - W_tree = 0.000000090189556",
        "no Hunter tree",
    ],
    "b": [
        "S_2 = 0.321530983717791",
        "K <= S_2",
        "K_req =",
    ],
    "c": [
        "K_req - W_full = 0.246581820809...",
        "0.246581821",
        "0.246581820",
        "Q <= 0.349478541742891",
        "(7/30 - s)/2 <= 0.101949042",
        "0.247529500357667",
        "0.252000",
        "39.6",
        "0.097855853182032",
        "0.004093188203",
    ],
    "d": [
        "A_4 = A_3 + S_4",
        "S_4 >= Quad_far = 0.000119026880",
        "S_5 >= Quint_far = 0.000001061094150",
        "[0.006261562929..., S_2 - K_req) = [0.006261562929..., 0.068582396570...)",
    ],
    "e": [
        "O5 stays **OPEN**",
        "no milestone is completed",
    ],
}

STATEMENT_PINS = [
    "Theorem 3.3 (the exact maximum spanning tree; computed exact).",
    "Proposition 4.4 (the next higher-order terms; proved here from (I-O3B)",
    "Lemma 3.1 (the five pair classes; class 1-4 imported audited (I-O3B)",
    "Exactly `eps = 1/20`",
    "no milestone completion is claimed",
    "No general lower bound is claimed",
    "The universal O5 statement stays **OPEN**",
    "O5 stays **OPEN**",
    "Lemma 3.1 (far singleton: `T_exact = 0`, `Psi = Psi_0`)",
]

FORBIDDEN_PHRASES = [
    "O5 is **CLOSED**",
    "milestone 2 is complete",
    "Goal 1 is closed",
    "eps = 1/10",
]

GAP_TOKENS = ["0.006366676148", "0.006366766338", "0.000000090",
              "0.321530984", "0.246581821", "0.247529500", "0.101949041",
              "0.262179576", "0.009230988", "0.006261563", "0.068582397"]


def gap_para(text):
    for para in text.split("\n\n"):
        if "O5 order-3 completion" in para:
            return para
    return ""


def pin_tables(note):
    ok = True
    for label, exact in [("Pair_far", PAIRFAR), ("Triple_far", TRIPLE_FAR),
                         ("Quad_far", QUAD_FAR), ("Quint_far", QUINT_FAR),
                         ("T_star", STAR), ("W_full", W_FULL), ("K", K_DISP),
                         ("K_req", KREQ_DISP)]:
        v = cell(note, label)
        ok &= v is not None and dec_ok(v, exact)
    v = cell(note, "W_tree")
    ok &= v is not None and dec_ok(v, W_TREE, "down")
    for label, cnt, exact in [("NearNear", 1770, NN_SUM),
                              ("NearFarSpread", 19410, NF_SPREAD),
                              ("NearFarClose", 930, NF_CLOSE),
                              ("FarFarSpread", 47586, FF_SPREAD),
                              ("FarFarClose", 9705, FF_CLOSE),
                              ("S_2", 79401, S2_FINAL)]:
        rows = table(note, label)
        ok &= (len(rows) == 1 and len(rows[0]) == 3
               and rows[0][1] == str(cnt) and dec_ok(rows[0][2], exact))
    return ok


def pin_result(note):
    ok = True
    for letter, pins in RESULT_PINS.items():
        para = " ".join(result_para(note, letter).split())
        ok &= all(p in para for p in pins)
    return ok


def pin_statements(note):
    return (all(p in note for p in STATEMENT_PINS)
            and not any(p in note for p in FORBIDDEN_PHRASES))


PROP_PINS = [
    "S_4 >= Quad_far = 0.000119026880... > 0",
    "S_5 >= Quint_far = 0.000001061094150...",
    "S_3 < S_2 - K_req = 0.068582396570...",
    "S_3 >= Triple_far = 0.006261562929...",
]


def pin_prop(note):
    start = note.index("**Proposition 4.4")
    end = note.index("## 5.", start)
    para = " ".join(note[start:end].split())
    return all(p in para for p in PROP_PINS)


def pin_gap(gap):
    para = gap_para(gap)
    return (para != "" and "unaudited" in para
            and "O5 stays **OPEN**" in para
            and "universal far-singleton statement stays **OPEN**" in para
            and decimals(para) == GAP_TOKENS)


def mutate(text, old, new):
    if old not in text:
        raise AssertionError("stale mutation: " + old)
    return text.replace(old, new, 1)


def block_pins():
    note = open(os.path.join(HERE, "x10-o5-order3c-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    check(pin_tables(note), "[P] note tables pinned by exact cells")
    check(pin_result(note), "[P] Result decimals and statements pinned")
    check(pin_statements(note), "[P] statement-level claims pinned")
    check(pin_prop(note), "[P] Proposition 4.4 repaired displays pinned")
    check(pin_gap(gap), "[P] O5 gap-map paragraph pinned")
    cases = [
        (mutate(note, "| `Triple_far` | 0.006261563 |",
                "| `Triple_far` | 0.006261562 |"),
         pin_tables, "one-ulp Triple_far cell"),
        (mutate(note, "| `NearFarSpread` | 19410 | 0.113648232 |",
                "| `NearFarSpread` | 19410 | 0.113648233 |"),
         pin_tables, "one-ulp NearFarSpread cell"),
        (mutate(note, "| `FarFarSpread` | 47586 | 0.126308236 |",
                "| `FarFarSpread` | 47586 | 0.126308237 |"),
         pin_tables, "one-ulp FarFarSpread cell"),
        (mutate(note, "S_3 < S_2 - K_req = 0.068582396570...",
                "S_3 < S_2 - K_req = 0.068582396718"),
         pin_prop, "Proposition 4.4 window end"),
        (mutate(note, "| `W_full` | 0.006366766338 |",
                "| `W_full` | 0.006366766339 |"),
         pin_tables, "W_full cell"),
        (mutate(note, "| `W_tree` | 0.006366676148 |",
                "| `W_tree` | 0.006366676149 |"),
         pin_tables, "W_tree cell"),
        (mutate(note, "| `S_2` | 79401 | 0.321530984 |",
                "| `S_2` | 79401 | 0.321530985 |"),
         pin_tables, "S_2 cell"),
        (mutate(note, "| `FarFarClose` | 9705 | 0.059550519 |",
                "| `FarFarClose` | 9705 | 0.059550520 |"),
         pin_tables, "FarFarClose cell"),
        (mutate(note, "| `FarFarClose` | 9705 |", "| `FarFarClose` | 9706 |"),
         pin_tables, "pair count cell"),
        (mutate(note, "| `NearNear` | 1770 |", "| `NearNearX` | 1770 |"),
         pin_tables, "row label"),
        (mutate(note, "W_full = 0.006366766337923", "W_full = 0.006366766337922"),
         pin_result, "Result W_full decimal"),
        (mutate(note, "S_2 = 0.321530983717791", "S_2 = 0.321530983717790"),
         pin_result, "Result S_2 decimal"),
        (mutate(note, "Goal 1 is not closed", "Goal 1 is closed"),
         pin_result, "statement: goal closed"),
        (mutate(note, "K <= S_2", "K >= S_2"),
         pin_result, "statement: certificate direction"),
        (mutate(note, "Theorem 3.3 (the exact maximum spanning tree; computed exact).",
                "Theorem 3.3 (the exact maximum spanning tree; conjectured)."),
         pin_statements, "statement: computed -> conjectured"),
        (mutate(note, "O5 stays **OPEN**", "O5 is **CLOSED**"),
         pin_statements, "statement: O5 closed"),
        (mutate(note, "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
         pin_statements, "statement: noise rate"),
        (mutate(note, "no milestone completion is claimed",
                "milestone 2 is complete"),
         pin_statements, "statement: milestone complete"),
        (mutate(note, "Proposition 4.4 (the next higher-order terms; proved here from (I-O3B)",
                "Proposition 4.4 (the next higher-order terms; conjectured from (I-O3B)"),
         pin_statements, "statement: Proposition 4.4 proof status"),
        (mutate(note, "Lemma 3.1 (the five pair classes; class 1-4 imported audited (I-O3B)",
                "Lemma 3.1 (the five pair classes; class 1-4 proved here"),
         pin_statements, "statement: class 1-4 provenance"),
        (mutate(gap, "0.006366766338", "0.006366766339"),
         pin_gap, "gap-map W_full decimal"),
        (mutate(gap, "0.321530984", "0.321530985"),
         pin_gap, "gap-map S_2 decimal"),
        (mutate(gap_para(gap), "O5 stays **OPEN**", "O5 is CLOSED"),
         pin_gap, "gap-map OPEN label"),
    ]
    for text, pin, name in cases:
        check(not pin(text), "[P] mutation caught: " + name)


def main():
    t0 = time.time()
    global PAIRFAR, TRIPLE_FAR, QUAD_FAR, QUINT_FAR, NN_SUM, NF_SPREAD
    global NF_CLOSE, FF_SPREAD, FF_CLOSE, W_TREE, W_FULL, STAR, S2_FINAL
    global TRIPLE_DISP
    block_constants()
    block_algebra()
    truth = Truth(S_WORD)
    block_family(truth)
    joint = Joint(truth)
    F, J, Sig0, S_sum = block_masses(truth, joint)
    sums, far = block_farsums(truth, joint, F)
    PAIRFAR, TRIPLE_FAR, QUAD_FAR, QUINT_FAR = sums[2], sums[3], sums[4], sums[5]
    TRIPLE_DISP = Fr("0.006261562930")
    edges, NN, NF, NFSP, FFS, FFC = block_edges(truth, joint, F, J)
    NN_SUM, NF_CLOSE, NF_SPREAD, FF_SPREAD, FF_CLOSE = NN, NF, NFSP, FFS, FFC
    W_tree, W_full, K, star = block_trees(truth, joint, edges, Sig0, F)
    W_TREE, W_FULL, STAR = W_tree, W_full, star
    S2, win_lo, win_hi = block_gaps(truth, joint, edges, Sig0, W_tree, W_full,
                                   K, F)
    S2_FINAL = S2
    block_pins()
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed (%.1f s)" % (CHECKS, len(FAILS), time.time() - t0))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


# exact values filled by the blocks and read by the [P] pins
PAIRFAR = TRIPLE_FAR = QUAD_FAR = QUINT_FAR = None
STAR = W_TREE = W_FULL = None
NN_SUM = NF_SPREAD = NF_CLOSE = FF_SPREAD = FF_CLOSE = S2_FINAL = None
TRIPLE_DISP = None

if __name__ == "__main__":
    sys.exit(main())

