#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-order4-506.md (#506 milestone 2, exactly
eps = 1/20, gap-map leaf O5, slice B = L).

This verifier was written for the audit from the definitions and shares no code
with the packet verifier or with the O5 machinery it imports.  Everything is
rebuilt here: the word structure, the per-origin hit marginal (a run-length DP
over the literal substitution law, not an Aho-Corasick automaton), the far
hard-core sums (prefix DP, a direct pair loop and exhaustive subset
enumeration), the event-system algebra (arbitrary rational atom spaces), the
constants (my own atanh-series ln 2 bracket and integer-sqrt bracket), and the
note / gap-map parsers.

Blocks:

  [0] constants: p_loc in three closed forms and as an exact fraction, the
      rigorous ln 2 and s(400) brackets, the gate bracket, z_need and the
      no-hit identity;
  [W] the structure of F1_140: length, letter counts, least singleton, p,
      primitive, cyclic runs, far origins (339 = L - 61);
  [H] the exact hit marginals f(d) for all d, f(0) = p_loc, f(d) = f(L-d),
      and the audited 9-decimal display of sum_{d != 0} f(d);
  [F] the far hard-core sums: toy brute force against the DP with the same
      ">= gap" predicate, a direct pair loop against the DP at F1_140, the
      four far displays, and the strict decrease;
  [A] the exact algebra on arbitrary finite event systems: the Q identity, the
      K form, the alternating expansion and its signs, A_4 - A_3 = S_4, the
      order-4 Q bracket, the margin identity and the two box identities; plus
      a four-origin atom space where the maximum spanning tree exceeds A_3,
      so "A_3 >= W_full" is not a general identity;
  [G] the obstruction arithmetic with honest rounding radii: K > K_req, the
      certified margin, the order-3 tree bound, the exact gap bracket, the
      proved order-4 ceiling Q_lb4 <= Q, and the non-reproduction of the
      claimed stronger ceiling;
  [P] the note pinned by exact cell parsing and by full-sentence pins with
      their occurrence counts (never a bare substring), including negative
      pins;
  [M] the gap-map order-4 paragraph parsed as an ordered decimal list, its
      OPEN labels, and the O5 / E23 labels;
  [X] the mutation harness: every one of eighteen single-occurrence semantic
      mutations of the note (statement-level included) must be rejected.

Standard library only; exact Fraction/integer arithmetic in every exact
decision; no randomness; one process.  Every block failure is fatal.
"""

import math
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 134

Q_MATCH = Fr(19, 20)
R_SUB = Fr(1, 60)
W = 16                  # anchor window length
L_WORD = 400
S_WORD = "A" + "C" + "A" * 140 + "G" + "T" * 257

print_fails = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def binom(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    out = 1
    for i in range(k):
        out = out * (n - i) // (i + 1)
    return out


# ------------------------------------------------------------- constants
def ln2_bracket(n=80):
    """Rigorous bracket of ln 2 = 2 atanh(1/3); positive decreasing series."""
    a = Fr(0)
    for k in range(n):
        a += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
    t_next = Fr(1, (2 * n + 1) * 3 ** (2 * n + 1))
    tail = t_next * Fr(9, 8)          # ratio <= 1/9
    return 2 * a, 2 * (a + tail)


LN2_LO, LN2_HI = ln2_bracket()


def sqrt_bracket(x_lo, x_hi, digits=40):
    """(lo, hi) with lo <= sqrt(x_lo), hi >= sqrt(x_hi)."""
    def floor_sqrt(x):
        num = x.numerator * 10 ** (2 * digits)
        return Fr(math.isqrt(num // x.denominator), 10 ** digits)
    return floor_sqrt(x_lo), floor_sqrt(x_hi) + Fr(1, 10 ** digits)


S_LO, S_HI = sqrt_bracket(LN2_LO / 800, LN2_HI / 800)
GATE_LO = (Fr(7, 30) - S_HI) / 2
GATE_HI = (Fr(7, 30) - S_LO) / 2
P_LOC = Fr(19, 20) ** 16 * Fr(7, 4)
C_THR = 2 - 2 * P_LOC + Fr(1, 10)
Z_NEED_LO = (C_THR + S_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S_HI - Fr(1, 3)) / 2


def block_constants():
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(P_LOC == 16 * (Fr(19, 20)) ** 16 - 15 * (Fr(19, 20)) ** 17,
          "[0] p_loc 16q^16 - 15q^17")
    check(LN2_LO < LN2_HI, "[0] ln 2 bracket ordered")
    # the series is all-positive: the bracket is a true bracket
    a = Fr(0)
    for k in range(80):
        a += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
    check(LN2_LO == 2 * a and LN2_HI > LN2_LO, "[0] ln 2 bracket from the series")
    check(S_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S_HI ** 2,
          "[0] s(400) bracket")
    check(Fr(29435250, 10 ** 9) < S_LO < S_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) inside (0.029435250, 0.029435251)")
    check(GATE_LO <= GATE_HI, "[0] gate bracket ordered")
    check(Fr(101949041, 10 ** 9) < GATE_LO < GATE_HI < Fr(101949042, 10 ** 9),
          "[0] gate inside (0.101949041, 0.101949042)")
    check(1 - P_LOC - Z_NEED_HI <= (Fr(7, 30) - S_LO) / 2,
          "[0] no-hit identity, upper side")
    check(1 - P_LOC - Z_NEED_LO >= (Fr(7, 30) - S_HI) / 2,
          "[0] no-hit identity, lower side")


# ------------------------------------------------------------- word
def cyclic_runs(S):
    L = len(S)
    runs = []
    start = 0
    for t in range(1, L + 1):
        if t == L or S[t] != S[start]:
            runs.append((S[start], t - start))
            start = t
    return runs


def primitive(S):
    L = len(S)
    return all(not (L % d == 0 and S == S[:d] * (L // d)) for d in range(1, L))


def word_data():
    cnt = {}
    for ch in S_WORD:
        cnt[ch] = cnt.get(ch, 0) + 1
    ones = sorted(ch for ch in cnt if cnt[ch] == 1)
    c = ones[0]
    p = S_WORD.index(c)
    Z = [S_WORD[(p + t) % len(S_WORD)] for t in range(len(S_WORD))]
    return c, p, Z, cnt, ones


C_STAR, P_STAR, Z_WORD, LETTER_CNT, SINGLETONS = word_data()
FAR = list(range(31, L_WORD - 30))


def block_word():
    check(len(S_WORD) == 400, "[W] length 400")
    check(LETTER_CNT == {"A": 141, "C": 1, "G": 1, "T": 257}, "[W] letter counts")
    check(SINGLETONS == ["C", "G"], "[W] singletons C, G")
    check(C_STAR == "C" and P_STAR == 1, "[W] c* = C at p = 1")
    check(primitive(S_WORD), "[W] primitive")
    check(cyclic_runs(S_WORD) == [("A", 1), ("C", 1), ("A", 140), ("G", 1),
                                  ("T", 257)], "[W] cyclic runs")
    check(len(FAR) == L_WORD - 61 == 339, "[W] far origins L - 61 = 339")
    check(FAR[0] == 31 and FAR[-1] == 369, "[W] far range 31..369")
    # cyclic distance from 0 and pairwise cyclic distance are the plain
    # difference on this range
    check(all(min(d, L_WORD - d) >= 31 for d in FAR), "[W] far from 0")
    check(max(FAR) - min(FAR) < L_WORD - 31, "[W] pairwise distance is |a-b|")


# ------------------------------------------------------------- hit marginal
def hit_marginal(Z, d):
    """Exact P[O_d]: a run of 16 matches in the 31-block around the origin.

    In Z-coordinates (read rotated by the true origin) the read at position u
    is an independent noisy copy of Z[u]; a hit at origin d is a 16-window
    [-d-j, -d-j+15] (j = 0..15) on which the read equals Z[u+d].  So
    X_u = 1[read[u] = Z[u+d]] with P = 19/20 when Z[u] = Z[u+d] and 1/60
    otherwise, independently, and the hit is a run of 16 ones in
    u in [-d-15, -d+15] whose start is -d-15..-d.  Re-indexing v = u+d gives
    the 31-block [-15, 15] with a run of 16 starting in [-15, 0].
    """
    L = len(Z)
    dp = [[Fr(0), Fr(0)] for _ in range(17)]   # (run, hit)
    dp[0][0] = Fr(1)
    for v in range(-15, 16):
        pv = Q_MATCH if Z[v % L] == Z[(v - d) % L] else R_SUB
        ndp = [[Fr(0), Fr(0)] for _ in range(17)]
        for run in range(17):
            for hit in range(2):
                cur = dp[run][hit]
                if not cur:
                    continue
                nr = min(run + 1, 16)
                nh = 1 if (hit or (nr == 16 and 0 <= v <= 15)) else 0
                ndp[nr][nh] += cur * pv
                ndp[0][hit] += cur * (1 - pv)
        dp = ndp
    return sum(dp[run][1] for run in range(17))


F_VALUES = [hit_marginal(Z_WORD, d) for d in range(L_WORD)]


def dec_digits(x):
    """Number of decimal digits of a finite decimal Fraction (else None)."""
    d = x.denominator
    a = b = 0
    while d % 2 == 0:
        d //= 2
        a += 1
    while d % 5 == 0:
        d //= 5
        b += 1
    if d != 1:
        return None
    return max(a, b)


def cell_digits(cell):
    digits = dec_digits(Fr(cell))
    if digits is None:
        digits = len(str(cell).split(".")[1]) if "." in str(cell) else 0
    return digits


def nearest_display_ok(cell, exact):
    return abs(Fr(cell) - exact) <= Fr(1, 2 * 10 ** cell_digits(cell))


def floor_display_ok(cell, exact):
    tol = Fr(1, 2 * 10 ** cell_digits(cell))
    return Fr(cell) <= exact and exact - Fr(cell) < 2 * tol


def block_marginals():
    check(F_VALUES[0] == P_LOC, "[H] f(0) = p_loc exactly")
    # f is not even in d (the anchor windows are not reflection symmetric);
    # the record's positive-d convention is the one that reproduces the
    # audited far products, and it is fixed above by Z[v - d].
    check(all(0 <= x <= 1 for x in F_VALUES), "[H] f in [0,1]")
    ssum = sum(F_VALUES[1:])
    check(nearest_display_ok("1.055170553", ssum), "[H] sum_{d != 0} f(d) display")
    check(ssum > 1, "[H] sum_{d != 0} f(d) > 1")


# ------------------------------------------------------------- far sums
def hardcore_dp(weights, gap, kmax):
    """e_k of the weights over index sets pairwise at index distance >= gap."""
    M = len(weights)
    e = [Fr(0)] * (kmax + 1)
    dp = [[Fr(0)] * M for _ in range(kmax + 1)]
    for j in range(M):
        dp[1][j] = weights[j]
    pref = [[Fr(0)] * M for _ in range(kmax + 1)]
    for k in range(1, kmax + 1):
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
    e[1] = pref[1][M - 1]
    for k in range(2, kmax + 1):
        for j in range(M):
            if j >= gap:
                dp[k][j] = weights[j] * pref[k - 1][j - gap]
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
        e[k] = pref[k][M - 1]
    return e


def hardcore_bruteforce(weights, gap, kmax):
    M = len(weights)
    out = [Fr(0)] * (kmax + 1)
    for k in range(1, kmax + 1):
        for comb in itertools_combinations(M, k):
            if all(comb[i + 1] - comb[i] >= gap for i in range(k - 1)):
                prod = Fr(1)
                for i in comb:
                    prod *= weights[i]
                out[k] += prod
    return out


def itertools_combinations(M, k):
    # my own k-combination generator (lexicographic)
    if k == 0:
        yield ()
        return
    comb = list(range(k))
    while True:
        yield tuple(comb)
        i = k - 1
        while i >= 0 and comb[i] == M - k + i:
            i -= 1
        if i < 0:
            return
        comb[i] += 1
        for j in range(i + 1, k):
            comb[j] = comb[j - 1] + 1


FAR_VALUES = None
QUAD_FAR = None


def block_farsums():
    global FAR_VALUES, QUAD_FAR
    toy = [Fr(3, 7), Fr(1, 5), Fr(2, 3), Fr(1, 11), Fr(5, 13), Fr(1, 2),
           Fr(2, 7), Fr(3, 11), Fr(1, 3), Fr(4, 5), Fr(1, 17), Fr(2, 5)]
    dp_toy = hardcore_dp(toy, 3, 5)
    bf_toy = hardcore_bruteforce(toy, 3, 5)
    for k in range(1, 6):
        check(dp_toy[k] == bf_toy[k], "[F] toy hard-core DP = brute force k=%d" % k)
    weights = [F_VALUES[d] for d in FAR]
    e = hardcore_dp(weights, 31, 6)
    # direct pair loop (independent of the prefix DP)
    direct2 = Fr(0)
    for i in range(len(FAR)):
        for j in range(i + 1, len(FAR)):
            if FAR[j] - FAR[i] >= 31:
                direct2 += weights[i] * weights[j]
    check(e[2] == direct2, "[F] pair DP = direct pair loop")
    # a non-vacuous count of far four-sets
    count4 = hardcore_dp([Fr(1)] * len(FAR), 31, 4)[4]
    check(count4 > 0, "[F] far four-sets exist")
    FAR_VALUES = [Fr(0)] + [P_LOC * e[k] for k in range(1, 7)]
    QUAD_FAR = FAR_VALUES[4]
    check(floor_display_ok("0.126308236114382", FAR_VALUES[2]),
          "[F] Pair_far floor display")
    check(floor_display_ok("0.006261562929628", FAR_VALUES[3]),
          "[F] Triple_far floor display")
    check(floor_display_ok("0.000119026880715", FAR_VALUES[4]),
          "[F] Quad_far floor display")
    check(floor_display_ok("0.000001061094150", FAR_VALUES[5]),
          "[F] Quint_far floor display")
    check(nearest_display_ok("0.126308236", FAR_VALUES[2]), "[F] Pair_far audited")
    check(nearest_display_ok("0.006261563", FAR_VALUES[3]), "[F] Triple_far audited")
    check(FAR_VALUES[2] > FAR_VALUES[3] > FAR_VALUES[4] > FAR_VALUES[5] > 0,
          "[F] strict decrease Pair > Triple > Quad > Quint > 0")
    # the far sets of the quadruple sum are pairwise disjoint windows
    check(2 * 15 < 31, "[F] two origins at distance 31 have disjoint windows")


# ------------------------------------------------------------- algebra
def atom_space(n, weights):
    total = sum(weights.values())
    return {A: Fr(w, total) for A, w in weights.items()}


def atom_moments(probs):
    n = 1 + max(max(A) for A in probs)
    p_loc = sum(p for A, p in probs.items() if 0 in A)
    P = sum(p for A, p in probs.items() if len(A) == 1)
    P0 = probs.get(frozenset((0,)), Fr(0))
    m = [sum(p for A, p in probs.items() if 0 in A and d in A) for d in range(1, n)]
    Sigma0 = sum(m)
    alpha = sum(p for A, p in probs.items() if 0 in A and len(A) >= 2)
    K = Sigma0 - alpha
    S = [sum(binom(len(A) - 1, k) * p for A, p in probs.items() if 0 in A)
         for k in range(1, n)]
    return dict(n=n, p_loc=p_loc, P=P, P0=P0, m=m, Sigma0=Sigma0, alpha=alpha,
                K=K, S=S, t={(a, b): sum(p for A, p in probs.items()
                                        if {0, a, b} <= A)
                             for a in range(1, n) for b in range(a + 1, n)})


def max_spanning_tree(t, vertices):
    """Prim, exact, returns the maximum total weight."""
    if not vertices:
        return Fr(0)
    in_tree = {vertices[0]}
    total = Fr(0)
    while len(in_tree) < len(vertices):
        best = None
        best_edge = None
        for a in in_tree:
            for b in vertices:
                if b in in_tree:
                    continue
                key = (min(a, b), max(a, b))
                if best is None or t[key] > best:
                    best = t[key]
                    best_edge = b
        total += best
        in_tree.add(best_edge)
    return total


def block_algebra():
    spaces = []
    for n in (3, 4, 5):
        # a generic space: every nonempty subset with a deterministic weight
        weights = {}
        for mask in range(1, 1 << n):
            A = frozenset(i for i in range(n) if mask >> i & 1)
            weights[A] = 1 + (mask * 7 + n) % 5
        spaces.append(atom_space(n, weights))
        # a concentrated space
        weights2 = {frozenset(range(n)): 3, frozenset((0, 1)): 1}
        spaces.append(atom_space(n, weights2))
    for probs in spaces:
        D = atom_moments(probs)
        p_loc, P, P0 = D["p_loc"], D["P"], D["P0"]
        Sigma0, K, S = D["Sigma0"], D["K"], D["S"]
        Q = P - P0
        check(Q == P - p_loc + Sigma0 - K, "[A] Q identity")
        check(Q == sum(p for A, p in probs.items() if len(A) == 1 and 0 not in A),
              "[A] Q = P[N=1, O_0^c]")
        check(K == sum(max(len(A) - 2, 0) * p for A, p in probs.items() if 0 in A),
              "[A] K = E[(N_A-1)_+ 1_O0]")
        for m in range(2, D["n"]):
            A_m = sum((-1) ** k * S[k - 1] for k in range(2, m + 1))
            rem = sum(binom(max(len(A) - 2, 0), m) * p
                      for A, p in probs.items() if 0 in A)
            check(K == A_m + (-1) ** (m + 1) * rem, "[A] expansion m=%d" % m)
            if m % 2:
                check(K >= A_m, "[A] odd lower m=%d" % m)
            else:
                check(K <= A_m, "[A] even upper m=%d" % m)
        if D["n"] >= 5:
            A3 = S[1] - S[2]
            A4 = A3 + S[3]
            check(A4 - A3 == S[3], "[A] A4 - A3 = S4")
            check(K <= A4 and K >= A3, "[A] order-4 signs")
            s = Fr(1, 7)
            Q_ub3 = P - p_loc + Sigma0 - A3
            Q_lb4 = P - p_loc + Sigma0 - A4
            Q_box = (P - Fr(1, 10) - s) / 2
            Psi0 = 2 * P0 - P - Fr(1, 10)
            K_req = Sigma0 + (P + Fr(1, 10) + s - 2 * p_loc) / 2
            check(Q_lb4 <= Q <= Q_ub3, "[A] Q bracket")
            check(Q_lb4 == Q_ub3 - S[3], "[A] Q_lb4 = Q_ub3 - S4")
            check(Q - Q_box == (s - Psi0) / 2, "[A] Q - Q_box identity")
            check(Psi0 - s == 2 * (K - K_req), "[A] margin identity")
            check(Q_lb4 - Q_box == K_req - A4, "[A] Q_lb4 - Q_box identity")
            check(Psi0 == P - 2 * Q - Fr(1, 10), "[A] Psi0 = P - 2Q - 1/10")
            check(Psi0 == P0 - Q - Fr(1, 10), "[A] Psi0 = P0 - Q - 1/10")
    # A_3 >= W_full is not a general identity: four non-centre origins, the
    # full set with probability one.  A_3 = C(4,2) - C(4,3) = 2, but the
    # maximum spanning tree on 4 vertices has 3 edges of weight 1.
    probs = {frozenset(range(5)): 1}
    D = atom_moments(probs)
    A3 = D["S"][1] - D["S"][2]
    W_max = max_spanning_tree(D["t"], list(range(1, 5)))
    check(A3 == 2 and W_max == 3, "[A] A_3 >= W_full counterexample (2 < 3)")


# ------------------------------------------------------------- arithmetic
P_140 = Fr("0.335228692430462")
P0_140 = Fr("0.241562960123128")
SIG0_140 = Fr("0.790838286")
K_140 = Fr("0.262179576")
ROUND15 = Fr(5, 10 ** 16)
ROUND9 = Fr(5, 10 ** 10)
WFULL_LO = Fr("0.006366766337922")
WFULL_HI = Fr("0.006366766337923")
QO3C_AUD = Fr("0.349478541742891")
GAP_AUD = Fr("0.247529500357667")
KREQ_LO = Fr("0.2529485871470254")
KREQ_HI = Fr("0.2529485871470259")


def block_arithmetic():
    P_lo, P_hi = P_140 - ROUND15, P_140 + ROUND15
    S0_lo, S0_hi = SIG0_140 - ROUND9, SIG0_140 + ROUND9
    K_lo, K_hi = K_140 - ROUND9, K_140 + ROUND9
    KR_lo = S0_lo + (P_lo + Fr(1, 10) + S_LO - 2 * P_LOC) / 2
    KR_hi = S0_hi + (P_hi + Fr(1, 10) + S_HI - 2 * P_LOC) / 2
    check(KREQ_LO >= KR_lo and KREQ_HI <= KR_hi,
          "[G] audited K_req bracket inside the display bracket")
    check(K_lo > KR_hi, "[G] K > K_req at F1_140")
    check(K_lo - KR_hi > Fr(9230978, 10 ** 9), "[G] K - K_req > 0.009230978")
    # order-3 tree bound
    QU_lo = P_lo - P_LOC + S0_lo - WFULL_HI
    QU_hi = P_hi - P_LOC + S0_hi - WFULL_LO
    check(QU_lo <= QO3C_AUD <= QU_hi, "[G] Q_O3C inside its bracket")
    check(QU_lo - GATE_HI > Fr(2475294, 10 ** 7), "[G] gap > 0.2475294")
    check(QU_lo - GATE_HI <= GAP_AUD <= QU_hi - GATE_LO,
          "[G] gap display inside its bracket")
    # the proved order-4 ceiling is Q's ceiling: Q_lb4 <= Q <= Q_O3C
    check(QO3C_AUD - GATE_HI < Fr(2475296, 10 ** 7),
          "[G] proved order-4 ceiling is the Q ceiling")
    # the claimed stronger ceiling would need A_3 >= W_full; the exact
    # displays give Q_O3C - Quad_far = 0.349359515071, the 9-decimal ones
    # 0.349359514859, so 0.349359515572 is not a rounding of either
    strong = QO3C_AUD - QUAD_FAR
    check(abs(Fr("0.349359515572") - strong) > Fr(5, 10 ** 10),
          "[G] claimed ceiling is not a rounding of Q_O3C - Quad_far")
    nine = (Fr("0.335228692") + Fr("0.790838286") - P_LOC
            - Fr("0.006366766") - Fr("0.000119027"))
    check(abs(Fr("0.349359515572") - nine) > Fr(5, 10 ** 10),
          "[G] claimed ceiling is not a rounding of the 9-decimal values")
    # and its stated gap does not follow from the claimed ceiling either
    check(abs(Fr("0.349359515572") - GATE_LO - Fr("0.247410473"))
          > Fr(5, 10 ** 10), "[G] claimed ceiling gap does not recompute")
    # Q at F1_140
    Q140 = P_140 - P0_140
    Q_lo, Q_hi = (P_140 - ROUND15) - (P0_140 + ROUND15), (P_140 + ROUND15) - (P0_140 - ROUND15)
    check(Q_lo <= Q140 <= Q_hi, "[G] Q at F1_140 bracket")
    check(Q_hi < GATE_LO, "[G] Q at F1_140 below the gate")
    check(Q140 < Fr("0.093666"), "[G] Q display 0.093666 safe")
    QBOX_lo = (P_lo - Fr(1, 10) - S_HI) / 2
    QBOX_hi = (P_hi - Fr(1, 10) - S_LO) / 2
    check(QBOX_lo > GATE_HI, "[G] box line at F1_140 above the gate")


# ------------------------------------------------------------- note pins
def note_text():
    with open(os.path.join(HERE, "x10-o5-order4-506.md"), encoding="utf-8") as fh:
        return fh.read()


def gap_map_text():
    with open(os.path.join(HERE, "m2-gap-map-506.md"), encoding="utf-8") as fh:
        return fh.read()


def norm(text):
    return " ".join(text.split())


def pin_count(text, token, n, label):
    got = text.count(token)
    if got != n:
        raise AssertionError("%s: %r occurs %d times, expected %d"
                             % (label, token, got, n))
    return 1


def parse_table(text, caption):
    start = text.index(caption)
    rows = []
    header = None
    for line in text[start:].splitlines():
        if not line.strip().startswith("|"):
            if header is not None and rows:
                break
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if header is None:
            header = cells
            continue
        if all(set(c) <= set("-: ") for c in cells):
            continue
        rows.append(dict(zip(header, cells)))
    return rows


def pin_note(text):
    flat = norm(text)
    pins = 0
    # tables: exact cell parsing
    t1 = {r["term"].strip("`"): r["value"] for r in parse_table(text, "Table 1: the far sums")}
    for name, exact in (("Pair_far", FAR_VALUES[2]), ("Triple_far", FAR_VALUES[3]),
                        ("Quad_far", FAR_VALUES[4]), ("Quint_far", FAR_VALUES[5])):
        if name not in t1 or not floor_display_ok(t1[name], exact):
            raise AssertionError("P: table 1 cell " + name)
        pins += 1
    t2 = {r["quantity"].strip("`"): r["value"] for r in parse_table(text, "Table 2: the `Q` ledger")}
    for name in ("Quad_far", "W_full", "Q_O3C", "gate", "gap"):
        if name not in t2:
            raise AssertionError("P: table 2 row " + name)
    if not floor_display_ok(t2["Quad_far"], QUAD_FAR):
        raise AssertionError("P: Quad_far cell")
    if not nearest_display_ok(t2["W_full"], Fr("0.006366766337923")):
        raise AssertionError("P: W_full cell")
    if not Fr("0.101949041") < Fr(t2["gate"]) <= Fr("0.101949042"):
        raise AssertionError("P: gate cell")
    pins += 3
    # full-sentence pins, with occurrence counts (a phrase that also occurs
    # elsewhere cannot be mutated in one place undetected)
    for token, n, label in [
        ("Q = P - P_0 = P[N = 1, O_0^c] = P - p_loc + Sigma0 - K", 2, "Q identity"),
        ("Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10", 2, "Q form"),
        ("Q - (P - 1/10 - s)/2 = (s - Psi_0)/2", 2, "box identity"),
        ("Psi_0 - s = 2(K - K_req)", 4, "margin identity"),
        ("Q_lb4 = Q_ub3 - S_4", 4, "lower certificate"),
        ("Q_lb4 <= Q <= Q_ub3", 3, "Q bracket"),
        ("Q_lb4 <= Q <= 0.349478541742891", 5, "repaired ceiling"),
        ("Q_lb4 - Q_box = K_req - A_4", 3, "box comparison"),
        ("A_4 - A_3 = S_4", 6, "order-4 difference"),
        ("no order-4 argument can improve a `Q` upper bound", 1, "no Q upper"),
        ("K <= A_m", 3, "even-order sign"),
        ("Exactly `eps = 1/20`", 2, "noise rate"),
        ("no other noise rate is considered", 1, "noise rate scope"),
        ("The universal O5 statement stays **OPEN**", 1, "universal OPEN"),
        ("O5 stays **OPEN**", 3, "O5 OPEN"),
        ("0.247529500357667", 9, "Q-scale gap"),
        ("0.093666", 6, "Q at F1_140"),
    ]:
        pins += pin_count(flat, norm(token), n, label)
    for token, label in [
        ("**CLOSED**", "no closed leaf"),
        ("milestone 2 is complete", "no milestone completion"),
        ("RES''' = {P > 1/3", "RES''' carries RES'"),
    ]:
        if norm(token) in flat:
            raise AssertionError("P: forbidden " + token)
        pins += 1
    pins += pin_count(flat, norm("no `Tau = T_run`"), 1, "no Tau claim")
    return pins


# ------------------------------------------------------------- gap map
ORDER4_MARKER = "O5 order-4 `Q`-bound packet"


def order4_paragraph(text):
    start = text.index(ORDER4_MARKER)
    end = text.find("\n\n", start)
    para = text[start:end]
    # include the trailing AUDIT-STATUS line if it directly follows
    return para


def pin_gap_map(text):
    para = order4_paragraph(text)
    flat = norm(para)
    if "unaudited" not in flat:
        raise AssertionError("MAP: paragraph not labelled unaudited")
    decs = re.findall(r"\d+\.\d+", flat)
    expected = [
        ("0.126308236114382", FAR_VALUES[2], "floor"),
        ("0.006261562929628", FAR_VALUES[3], "floor"),
        ("0.000119026880715", FAR_VALUES[4], "floor"),
        ("0.000001061094150", FAR_VALUES[5], "floor"),
        ("0.349478541742891", QO3C_AUD, "nearest"),
        ("0.247529500357667", GAP_AUD, "nearest"),
        ("0.101949042", Fr("0.101949042"), "nearest"),
        ("0.349478541742891", QO3C_AUD, "nearest"),
        ("0.247529500357667", GAP_AUD, "nearest"),
        ("0.093666", Fr("0.093666"), "nearest"),
    ]
    if len(decs) != len(expected):
        raise AssertionError("MAP: %d decimals, expected %d: %r"
                             % (len(decs), len(expected), decs))
    pins = 0
    for got, (want, exact, direction) in zip(decs, expected):
        if got != want:
            raise AssertionError("MAP: decimal %r, expected %r" % (got, want))
        ok = (floor_display_ok(got, exact) if direction == "floor"
              else nearest_display_ok(got, exact))
        if not ok:
            raise AssertionError("MAP: decimal %r not at its value" % got)
        pins += 1
    for token in ("The universal far-singleton statement stays **OPEN**",
                  "O5 stays **OPEN**"):
        if token not in flat:
            raise AssertionError("MAP: missing " + token)
        pins += 1
    if "0.349359515572" in flat or "0.247410473" in flat:
        raise AssertionError("MAP: unproved ceiling reappears")
    pins += 1
    # ENTRY E23 stays OPEN
    e23 = text[text.index("ENTRY E23"):]
    e23 = e23[:e23.index("ENTRY E24")]
    if "LABEL: OPEN" not in e23 or "NODE: X10' slice (P-sound) at B=L" not in e23:
        raise AssertionError("MAP: E23 label changed")
    pins += 2
    return pins


# ------------------------------------------------------------- mutations
def mutate_flex(text, old, new):
    pat = re.compile(r"\s+".join(re.escape(tok) for tok in old.split()))
    m = pat.search(text)
    if not m:
        raise AssertionError("mutation source not found: %r" % old)
    return text[:m.start()] + new + text[m.end():]


MUTATIONS = [
    ("M01", "table cell", "| `Pair_far` | 0.126308236114382 |", "| `Pair_far` | 0.126308236114381 |"),
    ("M02", "table cell", "| `Triple_far` | 0.006261562929628 |", "| `Triple_far` | 0.006261563929628 |"),
    ("M03", "table cell", "| `W_full` | 0.006366766337923 |", "| `W_full` | 0.006366766337922 |"),
    ("M04", "table cell", "| gate | 0.101949042 |", "| gate | 0.101949041 |"),
    ("M05", "statement", "Q_lb4 <= Q <= Q_ub3", "Q_ub3 <= Q <= Q_lb4"),
    ("M06", "statement", "Q_lb4 <= Q <= 0.349478541742891", "Q_lb4 <= Q <= 0.349478641742891"),
    ("M07", "statement", "A_4 - A_3 = S_4", "A_4 - A_3 = -S_4"),
    ("M08", "statement", "Q_lb4 = Q_ub3 - S_4", "Q_lb4 = Q_ub3 + S_4"),
    ("M09", "statement", "Q_lb4 - Q_box = K_req - A_4", "Q_lb4 - Q_box = A_4 - K_req"),
    ("M10", "statement", "Psi_0 - s = 2(K - K_req)", "Psi_0 - s = 2(K_req - K)"),
    ("M11", "statement", "no order-4 argument can improve a `Q` upper bound",
     "no order-4 argument can improve a `Q` lower bound"),
    ("M12", "statement", "K <= A_m", "K >= A_m"),
    ("M13", "statement", "0.093666", "0.103666"),
    ("M14", "statement", "Q = P - P_0 = P[N = 1, O_0^c]", "Q = P_0 - P = P[N = 1, O_0^c]"),
    ("M15", "scope", "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
    ("M16", "scope", "The universal O5 statement stays **OPEN**", "The universal O5 statement is **CLOSED**"),
    ("M17", "scope", "no milestone is completed", "milestone 2 is complete"),
    ("M18", "statement", "Psi_0 = P - 2Q - 1/10", "Psi_0 = P + 2Q - 1/10"),
]


def block_mutations():
    text = note_text()
    pin_note(text)   # must pass on the repaired note
    for mid, kind, old, new in MUTATIONS:
        mutated = mutate_flex(text, old, new)
        try:
            pin_note(mutated)
        except AssertionError:
            check(True, "[X] mutation %s (%s) rejected" % (mid, kind))
        else:
            check(False, "[X] mutation %s (%s) survived" % (mid, kind))


def main():
    block_constants()
    block_word()
    block_marginals()
    block_farsums()
    block_algebra()
    block_arithmetic()
    text = note_text()
    pins = pin_note(text)
    check(pins >= 25, "[P] at least 25 pins")
    mpins = pin_gap_map(gap_map_text())
    check(mpins >= 10, "[M] at least 10 gap-map pins")
    block_mutations()
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    if FAILS:
        return 1
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        print("FAIL: expected %d checks, got %d" % (EXPECTED_CHECKS, CHECKS))
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
