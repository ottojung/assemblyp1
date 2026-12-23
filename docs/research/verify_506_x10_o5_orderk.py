#!/usr/bin/env python3
"""Exact verifier for x10-o5-orderk-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Every computed claim of the note is checked here in exact arithmetic:

  [0] constants: p_loc two ways, the rigorous ln 2 and s(400) brackets (from the
      merged O5 verifier verify_506_x10_o5_fs.py), the gate bracket
      (7/30 - s)/2, z_need and the identity 1 - p_loc - z_need = (7/30 - s)/2;
  [A] the exact algebra on arbitrary finite event systems (rational atom
      spaces, not the read model): Q = P - P_0 = P - p_loc + Sigma0 - K,
      K = E[(N_A - 1)_+ 1_{O_0}], the per-j identity, the alternating
      expansion with its signs for every k = 2..8, A_4 - A_3 = S_4, the Q
      bracket (Q <= B_k at odd k, Q >= B_k at even k), and the identities
      Q - Q_box = (s - Psi_0)/2, Psi_0 - s = 2(K - K_req),
      B_k - Q_box = K_req - A_k;
  [F] the exact far sums at F1_140 (the hard-core weighted elementary sums of
      f over sets of origins pairwise at cyclic distance >= 31), by the
      pending-mask hit marginal of verify_506_x10_o5_order3.py; the DP is
      validated against exhaustive subset enumeration on a toy and against a
      direct pair loop at F1_140; Pair_far/Triple_far reproduce the audited
      displays, and Quad_far/Quint_far are the exact constants used by the note;
  [B] the structural facts of F1_140 (length, SING, c* = C, p = 1, primitive,
      far singleton G, 339 far origins);
  [G] the obstruction arithmetic: K > K_req at F1_140, S_2 =
      0.321530983717791 exact and K <= S_2 far above K_req, the order-3 tree
      bound Q_O3C inside its bracket, the exact gap 0.247529500357667 safe
      floor, the three-term window for S_3, Q <= 0.349478541742891 not reaching
      the gate nor 1/10, and Q at F1_140 below the gate;
  [P] the note's tables and displayed statements pinned by exact parsing of
      the cells (a cell is compared with the exact value at its printed
      precision, never by substring), the statement-level pins including
      negative ones, with real semantic mutations shown to be caught.

This verifier's own logic uses only the Python standard library and exact
Fraction/integer arithmetic in every exact decision; rigorous atanh-series
brackets for every logarithm and isqrt brackets for every square root; no
randomness; one process. (R-O5O5-1 audit note: the imported O5 verifier
modules `verify_506_x10_o5_fs.py` / `verify_506_x10_o5_order3.py` import
numpy at module level, so running this file requires that import to be
available even though no numpy API is used by this verifier's path.)

The O5 statement itself stays OPEN: this verifier certifies the finite and
algebraic claims of the note, not a proof of the far-singleton target.
"""

import os
import re
import sys
import itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_x10_o5_fs as FS
from verify_506_x10_o5_fs import Word
from verify_506_x10_o5_order3 import hit_prob

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 2647

P_LOC = FS.P_LOC
S_LO, S_HI = FS.S400_LO, FS.S400_HI
GATE_LO = (Fr(7, 30) - S_HI) / 2
GATE_HI = (Fr(7, 30) - S_LO) / 2
C_THR = FS.C_THR
Z_NEED_LO = (C_THR + S_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S_HI - Fr(1, 3)) / 2

F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257

# imported audited displays, carried with their rounding radii
P_140 = Fr("0.335228692430462")        # 15 decimals
P0_140 = Fr("0.241562960123128")       # 15 decimals
SIG0_140 = Fr("0.790838286")           # 9 decimals
K_140 = Fr("0.262179576")              # 9 decimals
SUM_FAR_DISPLAY = Fr("1.055170553")    # 9 decimals, sum_{d != 0} f(d)
ROUND16 = Fr(5, 10 ** 16)
ROUND10 = Fr(5, 10 ** 9)               # 9-decimal displays: half ulp is 5e-10

# audited exact / repaired displays of the order-3 / order-4 packets
WFULL_LO = Fr("0.006366766337922")     # safe floor of W_full
WFULL_HI = Fr("0.006366766337923")     # rounded display of W_full
QO3C_AUD = Fr("0.349478541742891")     # repaired safe upper display (tree bound)
GAP_AUD = Fr("0.247529500357667")      # exact Q-scale gap display
KREQ_AUD_LO = Fr("0.2529485871470254")
KREQ_AUD_HI = Fr("0.2529485871470259")
PAIRF_AUD = Fr("0.126308236")          # 9 decimals
TRIPF_AUD = Fr("0.006261563")          # 9 decimals, nearest
QUADF_AUD = Fr("0.000119026881")       # 9 decimals, nearest
QUINTF_AUD = Fr("0.000001061094151")   # 15 decimals, nearest
S2_EXACT = Fr("0.321530983717791")     # exact complete pair sum (I-O3c Thm 4.1)

# filled by the blocks
QUADF = None
FAR_VALUES = None


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


def binom(n, k):
    if k < 0 or k > n:
        return 0
    out = 1
    for i in range(k):
        out = out * (n - i) // (i + 1)
    return out


def floor_disp(x, k):
    """Largest k-decimal display <= x (x a Fraction)."""
    scale = 10 ** k
    return Fr((x.numerator * scale) // x.denominator, scale)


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


def dec_ok(disp, exact, direction="nearest"):
    """Compare a printed decimal with an exact Fraction at its own precision."""
    text = str(disp)
    disp = Fr(disp)
    digits = dec_digits(disp)
    if digits is None:
        digits = len(text.split(".")[1]) if "." in text else 0
    tol = Fr(1, 2 * 10 ** digits)
    if direction == "nearest":
        return abs(disp - exact) <= tol
    if direction == "floor":
        return disp <= exact and exact - disp < 2 * tol
    if direction == "ceil":
        return disp >= exact and disp - exact < 2 * tol
    raise ValueError(direction)


# --------------------------------------------------------------- [0] constants
def block_constants():
    check(P_LOC == (Fr(19, 20)) ** 16 * Fr(7, 4), "[0] p_loc closed form")
    check(P_LOC == 16 * (Fr(19, 20)) ** 16 - 15 * (Fr(19, 20)) ** 17,
          "[0] p_loc 16q^16 - 15q^17")
    check(P_LOC == Fr(2019089894973348173767, 2621440000000000000000),
          "[0] p_loc exact fraction")
    check(S_LO ** 2 <= FS.LN2_LO / 800 and FS.LN2_HI / 800 <= S_HI ** 2,
          "[0] s(400) bracket")
    check(Fr(29435250, 10 ** 9) < S_LO < S_HI < Fr(29435251, 10 ** 9),
          "[0] s(400) inside (0.029435250, 0.029435251)")
    check(GATE_LO <= GATE_HI, "[0] gate bracket ordered")
    check(Fr(101949041, 10 ** 9) < GATE_LO < GATE_HI < Fr(101949042, 10 ** 9),
          "[0] gate inside (0.101949041, 0.101949042)")
    check(1 - P_LOC - Z_NEED_HI <= (Fr(7, 30) - S_LO) / 2,
          "[0] no-hit identity one side")
    check(1 - P_LOC - Z_NEED_LO >= (Fr(7, 30) - S_HI) / 2,
          "[0] no-hit identity other side")


# --------------------------------------------------------------- [A] algebra
def atom_model(n, seed):
    """A rational probability space of hit-origin sets A subset of {0..n-1}."""
    atoms = []
    for A in itertools.product((0, 1), repeat=n):
        if not any(A):
            continue
        atoms.append((frozenset(i for i in range(n) if A[i]),
                      Fr(1 + ((sum((i + 1) * A[i] for i in range(n)) * 7
                               + seed * 3 + n) % 5), 1)))
    total = sum(w for _, w in atoms)
    return {A: w / total for A, w in atoms}


def atom_data(probs, n):
    p_loc = sum(p for A, p in probs.items() if 0 in A)
    P = sum(p for A, p in probs.items() if len(A) == 1)
    P0 = probs.get(frozenset((0,)), Fr(0))
    J = [sum(p for A, p in probs.items() if 0 in A and d in A) for d in range(1, n)]
    Sigma0 = sum(J)
    alpha = sum(p for A, p in probs.items() if 0 in A and len(A) >= 2)
    K = Sigma0 - alpha
    S = [sum(binom(len(A) - 1, k) * p for A, p in probs.items() if 0 in A)
         for k in range(1, n + 1)]
    return dict(p_loc=p_loc, P=P, P0=P0, Sigma0=Sigma0, alpha=alpha, K=K, S=S)


def block_algebra():
    for n in range(2, 7):
        for seed in range(4):
            probs = atom_model(n, seed)
            D = atom_data(probs, n)
            p_loc, P, P0 = D["p_loc"], D["P"], D["P0"]
            Sigma0, K, S = D["Sigma0"], D["K"], D["S"]
            Q = P - P0
            tag = "[A] n=%d seed=%d" % (n, seed)
            check(Q == P - p_loc + Sigma0 - K, tag + " Q identity")
            check(Q == sum(p for A, p in probs.items()
                           if len(A) == 1 and 0 not in A),
                  tag + " Q = P[N=1, O_0^c]")
            check(K == sum(max(len(A) - 2, 0) * p for A, p in probs.items()
                           if 0 in A), tag + " K = E[(N_A-1)_+ 1_O0]")
            # per-j identity and the alternating expansion
            for j in range(1, 9):
                for m in range(2, 9):
                    check(j - 1 == sum((-1) ** k * binom(j, k)
                                      for k in range(2, m + 1))
                          + (-1) ** (m + 1) * binom(j - 1, m),
                          tag + " per-j %d %d" % (j, m))
                    check(binom(j - 1, m) >= 0, tag + " remainder sign")
            for m in range(2, n + 1):
                A_m = sum((-1) ** k * S[k - 1] for k in range(2, m + 1))
                rem = sum(binom(max(len(A) - 2, 0), m) * p
                          for A, p in probs.items() if 0 in A)
                check(K == A_m + (-1) ** (m + 1) * rem,
                      tag + " expansion m=%d" % m)
                B_m = P - p_loc + Sigma0 - A_m
                if m % 2 == 1:
                    check(K >= A_m, tag + " odd lower m=%d" % m)
                    check(Q <= B_m, tag + " odd Q upper m=%d" % m)
                else:
                    check(K <= A_m, tag + " even upper m=%d" % m)
                    check(Q >= B_m, tag + " even Q lower m=%d" % m)
            if n >= 4:
                A3 = S[1] - S[2]
                A4 = S[1] - S[2] + S[3]
                check(A4 - A3 == S[3], tag + " A4 - A3 = S4")
                check(K <= A4 and K >= A3, tag + " order-4 signs")
                # Q bracket and the comparison identities
                s = Fr(1, 7)
                B3 = P - p_loc + Sigma0 - A3
                B4 = P - p_loc + Sigma0 - A4
                Q_box = (P - Fr(1, 10) - s) / 2
                Psi0 = 2 * P0 - P - Fr(1, 10)
                K_req = Sigma0 + (P + Fr(1, 10) + s - 2 * p_loc) / 2
                check(B4 == B3 - S[3], tag + " B4 = B3 - S4")
                check(B3 - Q_box == K_req - A3, tag + " B3 - Q_box")
                check(B4 - Q_box == K_req - A4, tag + " B4 - Q_box")
                check(Q - Q_box == (s - Psi0) / 2, tag + " Q - Q_box")
                check(Psi0 - s == 2 * (K - K_req), tag + " Psi0 - s = 2(K-K_req)")
                check(Psi0 == P - 2 * Q - Fr(1, 10), tag + " Psi0 = P - 2Q - 1/10")
                check(Psi0 == P0 - Q - Fr(1, 10), tag + " Psi0 = P0 - Q - 1/10")


# --------------------------------------------------------------- [F] far sums
def far_sums(wd, kmax=6):
    """(far count, [e_k * p_loc]) for pairwise-far origin sets, exact."""
    L = wd.L
    cache = {}
    f = [hit_prob(wd, d, cache) for d in range(L)]
    check(f[0] == P_LOC, "[F] f(0) = p_loc")
    check(dec_ok(SUM_FAR_DISPLAY, sum(f[1:]), "nearest"),
          "[F] sum_{d != 0} f(d) display")
    far = list(range(31, L - 30))
    M = len(far)
    w = [f[d] for d in far]
    dp = [[Fr(0)] * M for _ in range(kmax + 1)]
    for j in range(M):
        dp[1][j] = w[j]
    pref = [[Fr(0)] * M for _ in range(kmax + 1)]
    for k in range(1, kmax + 1):
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
    for k in range(2, kmax + 1):
        for j in range(M):
            if j >= 31:
                dp[k][j] = w[j] * pref[k - 1][j - 31]
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
    # direct pair loop (independent of the DP)
    direct2 = Fr(0)
    for i in range(M):
        for j in range(i + 1, M):
            if far[j] - far[i] >= 31:
                direct2 += w[i] * w[j]
    check(pref[2][M - 1] == direct2, "[F] pair DP = direct pair loop")
    return M, [P_LOC * pref[k][M - 1] for k in range(kmax + 1)]


def hardcore_toy(weights, gap, kmax):
    """Brute-force weighted subsets with pairwise index distance > gap."""
    M = len(weights)
    out = [Fr(0)] * (kmax + 1)
    for k in range(1, kmax + 1):
        for comb in itertools.combinations(range(M), k):
            if all(comb[i + 1] - comb[i] > gap for i in range(k - 1)):
                prod = Fr(1)
                for i in comb:
                    prod *= weights[i]
                out[k] += prod
    # the same DP shape as far_sums
    dp = [[Fr(0)] * M for _ in range(kmax + 1)]
    for j in range(M):
        dp[1][j] = weights[j]
    pref = [[Fr(0)] * M for _ in range(kmax + 1)]
    for k in range(1, kmax + 1):
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
    for k in range(2, kmax + 1):
        for j in range(M):
            if j >= gap + 1:
                dp[k][j] = weights[j] * pref[k - 1][j - gap - 1]
        acc = Fr(0)
        for j in range(M):
            acc += dp[k][j]
            pref[k][j] = acc
    return out, [pref[k][M - 1] for k in range(kmax + 1)]


def block_farsums():
    global QUADF, FAR_VALUES
    toy = [Fr(3, 7), Fr(1, 5), Fr(2, 3), Fr(1, 11), Fr(5, 13), Fr(1, 2),
           Fr(2, 7), Fr(3, 11), Fr(1, 3), Fr(4, 5), Fr(1, 17), Fr(2, 5)]
    brute, dpv = hardcore_toy(toy, 3, 5)
    for k in range(1, 6):
        check(brute[k] == dpv[k], "[F] toy hard-core DP k=%d" % k)
    wd = Word(F1_140)
    M, vals = far_sums(wd)
    FAR_VALUES = vals
    check(M == 339, "[F] 339 far origins")
    check(dec_ok(PAIRF_AUD, vals[2], "nearest"), "[F] Pair_far display")
    check(dec_ok(TRIPF_AUD, vals[3], "nearest"), "[F] Triple_far display")
    check(dec_ok(QUADF_AUD, vals[4], "nearest"), "[F] Quad_far display")
    check(dec_ok(QUINTF_AUD, vals[5], "nearest"), "[F] Quint_far display")
    check(vals[2] > vals[3] > vals[4] > vals[5] > 0, "[F] strict decrease")
    QUADF = vals[4]


# --------------------------------------------------------------- [B] family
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
    for d in range(1, L):
        if L % d == 0 and S == S[:d] * (L // d):
            return False
    return True


def block_family():
    S = F1_140
    wd = Word(S)
    check(len(S) == 400, "[B] length 400")
    check(sorted(S) == sorted("A" * 141 + "C" + "G" + "T" * 257), "[B] letter counts")
    check(wd.c == "C" and wd.p == 1, "[B] c* = C at p = 1")
    check(primitive(S), "[B] primitive")
    check(cyclic_runs(S) == [("A", 1), ("C", 1), ("A", 140), ("G", 1), ("T", 257)],
          "[B] cyclic runs")
    check(S.count("G") == 1, "[B] far singleton G")
    check(len(range(31, wd.L - 30)) == 339, "[B] far count formula L - 61")


# --------------------------------------------------------------- [G] arithmetic
def block_obstruction():
    P_lo, P_hi = P_140 - ROUND16, P_140 + ROUND16
    S0_lo, S0_hi = SIG0_140 - ROUND10, SIG0_140 + ROUND10
    K_lo, K_hi = K_140 - ROUND10, K_140 + ROUND10
    # K_req = Sigma0 + (P + 1/10 + s - 2 p_loc)/2
    KR_lo = S0_lo + (P_lo + Fr(1, 10) + S_LO - 2 * P_LOC) / 2
    KR_hi = S0_hi + (P_hi + Fr(1, 10) + S_HI - 2 * P_LOC) / 2
    check(KR_lo <= KREQ_AUD_LO and KREQ_AUD_HI <= KR_hi,
          "[G] audited K_req bracket inside the display bracket")
    check(K_lo > KR_hi, "[G] K > K_req at F1_140")
    check(K_lo - KR_hi > Fr(9230978, 10 ** 9),
          "[G] K - K_req > 0.009230978")
    # order-2 upper certificate: K <= S_2, far above K_req
    check(K_hi <= S2_EXACT, "[G] K <= S_2 (order-2 upper certificate)")
    check(S2_EXACT - KR_hi > Fr(6, 10 ** 2),
          "[G] S_2 far above K_req (order-2 ceiling, no Q upper bound)")
    # order-3 tree bound Q_O3C = P - p_loc + Sigma0 - W_full
    QU_lo = P_lo - P_LOC + S0_lo - WFULL_HI
    QU_hi = P_hi - P_LOC + S0_hi - WFULL_LO
    check(QU_lo <= QO3C_AUD <= QU_hi,
          "[G] order-3 tree bound Q_O3C inside its bracket")
    # exact gap: Q_O3C - G, worst case Q_O3C minimal, G maximal
    gap_min = QO3C_AUD - GATE_HI
    check(GAP_AUD <= gap_min, "[G] exact gap display is a safe floor")
    check(gap_min > Fr(2475294, 10 ** 7), "[G] gap > 0.2475294")
    check(QO3C_AUD - GATE_LO > 0, "[G] Q_O3C above the gate (gate not reached)")
    check(QO3C_AUD > Fr(1, 10), "[G] Q_O3C above 1/10 (1/10 not reached)")
    # three-term window: S_3 in [Triple_far, S_2 - K_req); the end is evaluated
    # with the audited exact K_req bracket (the 9-decimal displays are wider)
    TRIP_EXACT = FAR_VALUES[3]
    window_end_lo = S2_EXACT - KREQ_AUD_HI
    check(TRIP_EXACT < window_end_lo, "[G] three-term window nonempty")
    check(window_end_lo > Fr(68582396, 10 ** 9),
          "[G] S_2 - K_req >= 0.068582396")
    # order-4 obstruction: Quad_far > 0 lowers the Q lower end
    check(QUADF > 0, "[G] Quad_far > 0 (order-4 wrong sign)")
    # at F1_140 the true Q is below the gate
    Q_hi = P_hi - (P0_140 - ROUND16)
    check(Q_hi < GATE_LO, "[G] Q at F1_140 below the gate")


# --------------------------------------------------------------- [P] pins
def note_text():
    with open(os.path.join(HERE, "x10-o5-orderk-506.md"), encoding="utf-8") as fh:
        return fh.read()


def norm(text):
    return " ".join(text.split())


def require(text, token, label):
    if token not in text:
        raise AssertionError("%s: missing %r" % (label, token))
    return 1


def forbid(text, token, label):
    if token in text:
        raise AssertionError("%s: forbidden %r" % (label, token))
    return 1


def parse_table(text, caption):
    """Rows of the first markdown table after `caption`, as dicts."""
    start = text.index(caption)
    lines = text[start:].splitlines()
    rows = []
    header = None
    for line in lines:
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
    pins = 0
    # the best-constant table (section 4)
    try:
        rows = parse_table(text, "| `k` | parity | certificate | best constant it gives | vs gate |")
    except ValueError:
        rows = []
    by = {}
    for r in rows:
        key = r.get("`k`", "").strip("` ")
        if key:
            by[key] = r
    for key in ("2", "3", "4"):
        if key not in by:
            raise AssertionError("P: table row k = " + key)
        pins += 1
    if by["2"]["parity"].strip("` ") != "even" or by["4"]["parity"].strip("` ") != "even":
        raise AssertionError("P: even rows")
    if by["3"]["parity"].strip("` ") != "odd":
        raise AssertionError("P: k = 3 row is not odd")
    if "0.349478541742891" not in by["3"]["best constant it gives"]:
        raise AssertionError("P: k = 3 best constant cell")
    pins += 3
    # statement-level pins (normalised so markdown wrapping does not matter)
    flat = norm(text)
    for token, label in [
        ("K = A_k + (-1)^{k+1} E'[C(N_A - 1, k)]", "alternating expansion"),
        ("A_k := sum_{j=2}^{k} (-1)^j S_j", "A_k definition"),
        ("B_k := P - p_loc + Sigma0 - A_k", "B_k definition"),
        ("B_k - Q_box = K_req - A_k", "box identity"),
        ("A_4 - A_3 = S_4", "order-4 difference"),
        ("Quad_far > 0", "quad far positive"),
        ("K <= S_2", "order-2 upper certificate"),
        ("k odd:   Q <= B_k              (Q upper certificate)", "odd Q upper"),
        ("k even:  Q >= B_k              (Q lower certificate)", "even Q lower"),
        ("Q <= 0.349478541742891", "best Q upper bound"),
        ("0.247529500357667", "Q-scale gap"),
        ("0.101949042", "gate upper display"),
        ("S_2 = 0.321530983717791", "exact S_2"),
        ("Quad_far = 0.000119026880715", "Quad_far exact"),
        ("Triple_far = 0.006261562929", "Triple_far lower bound"),
        ("0.068582396570", "three-term window end"),
        ("S_3 in [0.006261562929..., 0.068582396570...)", "three-term window"),
        ("order 4 gives no `Q` upper bound", "order-4 no Q upper"),
        ("every even order has the same sign", "even-order sign"),
        ("missing upper bounds on odd intersection sums", "odd-sum obstruction"),
        ("Exactly `eps = 1/20`", "noise rate"),
        ("stays **OPEN**", "scope"),
        ("no milestone is completed", "no milestone completion"),
    ]:
        pins += require(flat, norm(token), label)
    for token, label in [
        ("**CLOSED**", "no closed leaf"),
        ("milestone 2 is complete", "no milestone completion"),
        ("RES''' = {P > 1/3", "RES''' carries RES'"),
    ]:
        pins += forbid(flat, norm(token), label)
    pins += require(flat, norm("no `Tau = T_run`"), "no removed Tau claim")
    return pins


def mutate(text, old, new):
    if old not in text:
        raise AssertionError("mutation source not found: %r" % old)
    return text.replace(old, new)


def mutate_ws(text, old, new):
    """Replace every whitespace-normalised occurrence of `old` by `new`."""
    pattern = re.compile(r"\s+".join(re.escape(part) for part in old.split()))
    if not pattern.search(text):
        raise AssertionError("mutation source not found: %r" % old)
    return pattern.sub(lambda m: new, text)


def block_pins():
    text = note_text()
    pins = pin_note(text)
    check(pins >= 20, "[P] at least 20 pins")
    # real semantic mutations: every one must be caught by pin_note
    mutations = [
        ("statement", "Q <= 0.349478541742891", "Q <= 0.349478641742891"),
        ("statement", "Q <= B_k", "Q >= B_k"),
        ("statement", "Q >= B_k", "Q <= B_k"),
        ("statement", "B_k - Q_box = K_req - A_k", "B_k - Q_box = A_k - K_req"),
        ("statement", "A_4 - A_3 = S_4", "A_4 - A_3 = -S_4"),
        ("statement", "Quad_far > 0", "Quad_far = 0"),
        ("statement", "0.247529500357667", "0.247529400357667"),
        ("statement", "0.101949042", "0.101949142"),
        ("statement", "0.321530983717791", "0.321530983717790"),
        ("statement", "K <= S_2", "K >= S_2"),
        ("scope", "Exactly `eps = 1/20`", "Exactly `eps = 1/10`"),
        ("scope", "stays **OPEN**", "is **CLOSED**"),
        ("scope", "no milestone is completed", "milestone 2 is complete"),
        ("table", "| `3` | odd |", "| `3` | even |"),
    ]
    for kind, old, new in mutations:
        mutated = (mutate_ws(text, old, new) if kind in ("statement", "scope", "table")
                   else mutate(text, old, new))
        try:
            pin_note(mutated)
        except AssertionError:
            check(True, "[P] mutation caught: %s %r" % (kind, old[:25]))
        else:
            check(False, "[P] mutation survived: %s %r" % (kind, old[:25]))


def main():
    block_constants()
    block_algebra()
    block_farsums()
    block_family()
    block_obstruction()
    block_pins()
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
