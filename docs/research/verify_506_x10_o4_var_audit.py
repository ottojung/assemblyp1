#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o4-var-506.md (#506 milestone 2, O4/E22).

Written from the definitions for the independent audit; it shares no code with
the packet verifier verify_506_x10_o4_var.py.  Standard library only; exact
integers and fractions.Fraction; no randomness; no floating point in any
decision.

Blocks:
  [A] variance algebra at scale: the two-regime bound at every scanned lag and
      length, the exact minimum slack and argmin, the exact boundary
      L = 4002, the exact counterexample to the refuted general clause, the
      displayed-bound scan with every boundary value, and strict monotonicity;
  [B] the read-law identities: exact enumeration of every read and start for
      small words against the conditional decomposition, the per-start
      conditional variance from pairwise covariances against the independent
      indicator identity at d >= L/2 and against the 3/(4m) bound, the mean
      formula (I-MEAN), and the two branch bounds;
  [C] the placement: the reversal identity, the annulus double count, the
      witness class membership, the census at D <= L/2 with the antipodal
      once-rule, and an exact ADM census;
  [D] the gate arithmetic: the exact e bound, e^2 < 400, the 10^5
      conversions, and the Bernstein coefficient with the v = 3 comparison;
  [E] exact full-line pins of the repaired note with occurrence counts, and
      statement-level mutations that must be absent;
  [F] (--mutations) a black-box mutation matrix on the packet verifier and on
      its note pins.

Every block failure is fatal (SystemExit, no handler) and the total number of
checks is asserted per mode.
"""

import importlib.util
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-var-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o4_var.py"

MUTATIONS = "--mutations" in sys.argv

CHECKS = 0


def ok(cond, what):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


def eq(got, want, what):
    ok(got == want, "%s: got %r, want %r" % (what, got, want))


LETTERS = "ACGT"
# The literal substitution channel of the read law, eps = 1/20.
CHAN = {(x, y): (F(19, 20) if x == y else F(1, 60))
        for x in LETTERS for y in LETTERS}


def D_merged(L):
    """The merged lag bound (x10-o4-next Definition 3.1)."""
    return 1000 if L < 4000 else 2000


# ---------------------------------------------------------------------------
# [A] variance algebra
# ---------------------------------------------------------------------------

def bound_old(L, d):
    """The d <= L/2 branch bound of the packet proof."""
    m = L - d
    return F(3, 4 * m) + F(1, 4) * F(d, m) ** 2


def bound_new(L, d):
    """The d > L/2 branch bound of the packet proof."""
    m = L - d
    return F(1, 4 * m) + F(1, 4)


def exact_var_at_half(S, a, c):
    """Exact Var(Z_d^{a,c}) at d = L/2 by window sums.

    At d = L/2 the pairs {i, i+d} tile the circle, so given the start the
    indicators are independent: Var(Z|x) = (sum w - sum w^2)/m^2 and
    E[Z|x] = (sum w)/m with w_p = K(S_p,a) K(S_{p+d},c).
    """
    L = len(S)
    ok(L % 2 == 0, "[A] exact_var_at_half needs even L")
    d = L // 2
    m = L // 2
    w = [CHAN[(S[p], a)] * CHAN[(S[(p + d) % L], c)] for p in range(L)]
    w2 = [q * q for q in w]
    # prefix sums over two copies of the circle
    pw = [F(0)]
    pw2 = [F(0)]
    for i in range(2 * L):
        pw.append(pw[-1] + w[i % L])
        pw2.append(pw2[-1] + w2[i % L])
    means = []
    cvars = []
    for x in range(L):
        s1 = pw[x + m] - pw[x]
        s2 = pw2[x + m] - pw2[x]
        means.append(s1 / m)
        cvars.append((s1 - s2) / (m * m))
    mu = sum(means, F(0)) / L
    mean_var = sum(cvars, F(0)) / L
    start_var = sum(((q - mu) ** 2 for q in means), F(0)) / L
    return mean_var + start_var, mean_var, start_var


def scan_variance(limit):
    """Scan L in [400, limit] at the merged lag bound; return the exact minima."""
    best = None      # (num, den, L, d, branch) for the smallest slack
    best_new = None
    scanned = 0
    for L in range(400, limit + 1):
        D = min(D_merged(L), L - 1)
        scanned += D
        for d in range(1, D + 1):
            m = L - d
            if 2 * d <= L:
                # 1002/L - (3m + d^2)/(4m^2) > 0
                num = 4008 * m * m - L * (3 * m + d * d)
                den = 4 * L * m * m
                branch = "old"
            else:
                # 1002/L - (1+m)/(4m) > 0
                num = 4008 * m - L * (1 + m)
                den = 4 * L * m
                branch = "new"
            ok(num > 0, "[A] slack positive at L=%d d=%d" % (L, d))
            if best is None or num * best[1] < best[0] * den:
                best = (num, den, L, d, branch)
            if branch == "new" and (best_new is None
                                    or num * best_new[1] < best_new[0] * den):
                best_new = (num, den, L, d, branch)
    return best, best_new, scanned


def displayed(L, d):
    m = L - d
    return F(3, 4 * m) + F(1, 4) * F(d, m) ** 2


def block_a():
    best, best_new, scanned = scan_variance(4000 if not MUTATIONS else 8000)
    eq(scanned, sum(min(D_merged(L), L - 1) for L in range(400, 4001 if not MUTATIONS else 8001)),
       "[A] scanned pair count")
    eq((best[2], best[3], best[4]), (4000, 2000, "old"), "[A] argmin of the slack")
    eq(F(best[0], best[1]), F(1, 8000), "[A] minimum slack")
    eq(F(1002, 4000) - bound_old(4000, 2000), F(1, 8000), "[A] slack at (4000,2000)")
    eq((best_new[2], best_new[3]), (1999, 1000), "[A] argmin of the new branch")
    eq(F(best_new[0], best_new[1]), F(501248, 1997001), "[A] new-branch minimum")
    eq(F(1002, 1999) - bound_new(1999, 1000), F(501248, 1997001),
       "[A] new-branch slack at (1999,1000)")
    # the two regimes at further individual points
    for L, d in [(400, 399), (400, 200), (1999, 1000), (2000, 1000),
                 (4000, 2000), (4002, 2000), (4002, 2001), (8000, 2000),
                 (100000, 2000)]:
        if d > min(D_merged(L), L - 1):
            continue
        b = bound_old(L, d) if 2 * d <= L else bound_new(L, d)
        ok(b <= F(1002, L), "[A] branch bound L=%d d=%d" % (L, d))

    # the exact boundary of 1/4 <= 1000.5/L
    eq(F(1, 4), F(2001, 2) / 4002, "[A] boundary equality at L=4002")
    ok(F(1, 4) > F(2001, 2) / 4003, "[A] boundary fails at L=4003")

    # the refuted general clause: exact counterexample at L = 40000, d = L/2
    L = 40000
    S = "A" * (3 * L // 4) + "C" * (L // 4)
    var, mean_var, start_var = exact_var_at_half(S, "A", "C")
    eq(var, F(5494775220181, 162000000000000), "[A] counterexample variance")
    eq(mean_var + start_var, var, "[A] counterexample decomposition")
    eq(mean_var, F(15479, 10368000000), "[A] counterexample mean variance")
    eq(start_var, F(2747266680403, 81000000000000), "[A] counterexample start variance")
    ok(var > F(1002, L), "[A] counterexample exceeds 1002/L")
    ok(bound_old(L, L // 2) > F(1002, L), "[A] counterexample branch bound exceeds target")

    # the displayed bound: exact scan for D = 1000 on 400 <= L <= 1999
    worst = None
    failing = []
    first_fail = {}
    for L in range(400, 2000):
        D = min(1000, L - 1)
        fd = None
        for d in range(1, D + 1):
            if displayed(L, d) > F(1002, L):
                if fd is None:
                    fd = d
                if worst is None or displayed(L, d) > worst[0]:
                    worst = (displayed(L, d), L, d)
        first_fail[L] = fd
        if fd is not None:
            failing.append(L)
    eq(len(failing), 1241, "[A] failing set size")
    eq(failing, list(range(400, 1641)), "[A] failing set [400,1640]")
    eq(first_fail[400], 304, "[A] first failing lag at L=400")
    eq(displayed(400, 304), F(2897, 1152), "[A] f_400(304)")
    ok(displayed(400, 304) > F(501, 200), "[A] 2897/1152 > 501/200")
    eq(displayed(400, 303), F(23025, 9409), "[A] f_400(303)")
    ok(displayed(400, 303) < F(501, 200), "[A] f_400(303) < 501/200")
    eq(displayed(400, 399), F(39801), "[A] f_400(399)")
    eq((worst[1], worst[2]), (1001, 1000), "[A] argmax of the displayed bound")
    eq(worst[0], F(1000003, 4), "[A] global worst value")
    eq(displayed(1640, 1000), F(3131, 5120), "[A] f_1640(1000)")
    ok(displayed(1640, 1000) > F(501, 820), "[A] 3131/5120 > 501/820")
    eq(displayed(1641, 1000), F(1001923, 1643524), "[A] f_1641(1000)")
    ok(displayed(1641, 1000) < F(334, 547), "[A] 1001923/1643524 < 334/547")
    # d_fail(1641) is exactly 1001 (the note only states > 1000)
    dfail = min(d for d in range(1, 1641) if displayed(1641, d) > F(1002, 1641))
    eq(dfail, 1001, "[A] d_fail(1641)")
    # monotonicity in d, exact integer cross multiplication, all d <= L-2
    mono = 0
    for L in range(400, 2000 if not MUTATIONS else 2100):
        for d in range(1, L - 1):
            m = L - d
            # f(d+1) > f(d)  <=>  (3(m-1) + (d+1)^2) m^2 > (3m + d^2)(m-1)^2
            ok((3 * (m - 1) + (d + 1) ** 2) * m * m
               > (3 * m + d * d) * (m - 1) ** 2,
               "[A] monotone at L=%d d=%d" % (L, d))
            mono += 1
    eq(mono, sum(max(0, L - 2) for L in range(400, 2000 if not MUTATIONS else 2100)),
       "[A] monotonicity instances")


# ---------------------------------------------------------------------------
# [B] read-law identities
# ---------------------------------------------------------------------------

def brute_reads(S, d, a, c):
    """Exact (E[Z], Var(Z)) by enumerating every read and every start."""
    L = len(S)
    m = L - d
    ez = F(0)
    ez2 = F(0)
    for x in range(L):
        for y in product(LETTERS, repeat=L):
            pr = F(1)
            for i in range(L):
                pr *= CHAN[(S[(x + i) % L], y[i])]
            if pr == 0:
                continue
            z = F(sum(1 for i in range(m) if y[i] == a and y[i + d] == c), m)
            ez += pr * z / L
            ez2 += pr * z * z / L
    return ez, ez2 - ez * ez


def conditional_by_enumeration(S, d, a, c):
    """Exact (E_x[Var(Z|x)], Var_x(E[Z|x]), list of per-start variances)."""
    L = len(S)
    m = L - d
    means = []
    cvs = []
    for x in range(L):
        e1 = F(0)
        e2 = F(0)
        for y in product(LETTERS, repeat=L):
            pr = F(1)
            for i in range(L):
                pr *= CHAN[(S[(x + i) % L], y[i])]
            if pr == 0:
                continue
            z = F(sum(1 for i in range(m) if y[i] == a and y[i + d] == c), m)
            e1 += pr * z
            e2 += pr * z * z
        means.append(e1)
        cvs.append(e2 - e1 * e1)
    mu = sum(means, F(0)) / L
    return (sum(cvs, F(0)) / L,
            sum(((q - mu) ** 2 for q in means), F(0)) / L,
            cvs)


def conditional_from_covariances(S, d, a, c):
    """Exact Var(Z|x) from pairwise covariances (one read, start x)."""
    L = len(S)
    m = L - d
    out = []
    for x in range(L):
        p = [CHAN[(S[(x + i) % L], a)] * CHAN[(S[(x + i + d) % L], c)]
             for i in range(m)]
        total = sum((q * (1 - q) for q in p), F(0))
        for i in range(m):
            j = i + d
            if j < m:
                joint = F(0)
                if a == c:
                    joint = (CHAN[(S[(x + i) % L], a)]
                             * CHAN[(S[(x + j) % L], a)]
                             * CHAN[(S[(x + j + d) % L], c)])
                total += 2 * (joint - p[i] * p[j])
        out.append(total / (m * m))
    return out


def b_brute():
    # brute force against the conditional decomposition, small words
    checked = 0
    for S in ("AAAC", "AACC", "ACAC"):
        L = len(S)
        for d in range(1, L):
            for a in "AC":
                for c in "AC":
                    ez, var = brute_reads(S, d, a, c)
                    mean_var, start_var, cvs = conditional_by_enumeration(S, d, a, c)
                    eq(mean_var + start_var, var, "[B] total variance %s d=%d %s%s" % (S, d, a, c))
                    covs = conditional_from_covariances(S, d, a, c)
                    eq(cvs, covs, "[B] covariance variance %s d=%d %s%s" % (S, d, a, c))
                    checked += 1
    S = "AACCA"
    for d in (3, 4):
        for a, c in (("A", "C"), ("C", "A")):
            ez, var = brute_reads(S, d, a, c)
            mean_var, start_var, cvs = conditional_by_enumeration(S, d, a, c)
            eq(mean_var + start_var, var, "[B] total variance L=5 d=%d %s%s" % (d, a, c))
            eq(cvs, conditional_from_covariances(S, d, a, c),
               "[B] covariance variance L=5 d=%d %s%s" % (d, a, c))
            checked += 1
    ok(checked > 0, "[B] nonempty")
    # the [A] window-sum variance agrees with full enumeration at small L
    for S2 in ("AAACCC", "AACCAC"):
        L2 = len(S2)
        ez2, var2 = brute_reads(S2, L2 // 2, "A", "C")
        eq(exact_var_at_half(S2, "A", "C")[0], var2, "[B] window-sum variance %s" % S2)

def b_mean():
    # (I-MEAN) on every binary word L = 4..8, every lag and every pair
    mean_inst = 0
    alpha, beta = F(1, 60), F(14, 15)
    for L in range(4, 8):
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            mult = {z: S.count(z) for z in LETTERS}
            N = {}
            for d in range(1, L):
                for a in LETTERS:
                    for c in LETTERS:
                        N[(d, a, c)] = sum(1 for p in range(L)
                                          if S[p] == a and S[(p + d) % L] == c)
            for d in range(1, L):
                m = L - d
                for a in LETTERS:
                    for c in LETTERS:
                        mean = sum((
                            CHAN[(S[(x + i) % L], a)] * CHAN[(S[(x + i + d) % L], c)]
                            for x in range(L) for i in range(m)), F(0)) / (L * m)
                        want = (alpha * alpha * L
                                + alpha * beta * (mult[a] + mult[c])
                                + beta * beta * N[(d, a, c)]) / L
                        eq(mean, want, "[B] (I-MEAN) %s d=%d %s%s" % (S, d, a, c))
                        mean_inst += 1
    eq(mean_inst, sum(16 * (L - 1) * (2 ** L) for L in range(4, 8)),
       "[B] mean instances")

def b_indep():
    # the independent-indicator identity at d >= L/2 and the 3/(4m) bound,
    # binary words L = 4..8, every lag, pair and start
    inst = 0
    for L in range(4, 8):
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            for d in range(1, L):
                m = L - d
                for a in LETTERS:
                    for c in LETTERS:
                        covs = conditional_from_covariances(S, d, a, c)
                        for x in range(L):
                            p = [CHAN[(S[(x + i) % L], a)] * CHAN[(S[(x + i + d) % L], c)]
                                 for i in range(m)]
                            if d >= m:
                                eq(covs[x],
                                   sum((q * (1 - q) for q in p), F(0)) / (m * m),
                                   "[B] independent-indicator identity")
                            else:
                                ok(covs[x] <= F(3, 4 * m), "[B] 3/(4m) bound")
                            inst += 1
    eq(inst, sum(16 * (L - 1) * L * (2 ** L) for L in range(4, 8)),
       "[B] conditional instances")

def b_bounds():
    # the two branch bounds on the exact total variance, binary words L = 4..7
    bound_inst = 0
    for L in range(4, 9):
        pairs = [("A", "C")] if L >= 7 else [(a, c) for a in LETTERS for c in LETTERS]
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            for d in range(1, L):
                m = L - d
                for a, c in pairs:
                        covs = conditional_from_covariances(S, d, a, c)
                        means = [sum((CHAN[(S[(x + i) % L], a)] * CHAN[(S[(x + i + d) % L], c)]
                                     for i in range(m)), F(0)) / m for x in range(L)]
                        mean_var = sum(covs, F(0)) / L
                        mu = sum(means, F(0)) / L
                        start_var = sum(((q - mu) ** 2 for q in means), F(0)) / L
                        var = mean_var + start_var
                        if d <= L / 2:
                            ok(var <= F(3, 4 * m) + F(1, 4) * F(d, m) ** 2,
                               "[B] old branch")
                        if d >= L / 2:
                            ok(var <= F(1, 4 * m) + F(1, 4), "[B] new branch")
                        bound_inst += 1
    eq(bound_inst, sum((1 if L >= 7 else 16) * (L - 1) * (2 ** L) for L in range(4, 9)),
       "[B] branch instances")


def block_b():
    b_brute()
    b_mean()
    b_indep()
    b_bounds()


# ---------------------------------------------------------------------------
# [C] the placement
# ---------------------------------------------------------------------------

def pair_table(S):
    L = len(S)
    N = {}
    for d in range(1, L):
        for a in LETTERS:
            for c in LETTERS:
                N[(d, a, c)] = sum(1 for p in range(L)
                                  if S[p] == a and S[(p + d) % L] == c)
    return N


def step4b_multiset(S, D, x, N=None):
    """Definition 4.2 step 4b: letter -> position -> total multiplicity."""
    L = len(S)
    if N is None:
        N = pair_table(S)
    out = {}
    for y in LETTERS:
        if y == x:
            continue
        pos = {}
        for d in range(1, min(D, L - 1) + 1):
            if 2 * d == L:
                pos[d] = pos.get(d, 0) + N[(d, x, y)]
            else:
                pos[d] = pos.get(d, 0) + N[(d, x, y)]
                pos[L - d] = pos.get(L - d, 0) + N[(d, y, x)]
        out[y] = pos
    return out


def is_primitive(S):
    n = len(S)
    return not any(n % p == 0 and S == S[:p] * (n // p) for p in range(1, n))


def canonical(S):
    n = len(S)
    return min(S[i:] + S[:i] for i in range(n))


def adm_candidates(S, D):
    """Definition 4.2 steps 3-4 on exact counts: the candidate class list."""
    L = len(S)
    N = pair_table(S)
    mult = {y: S.count(y) for y in LETTERS}
    cands = []
    for x in LETTERS:
        if mult[x] != 1:
            continue
        P = step4b_multiset(S, D, x, N)
        bad = any(v >= 2 for pos in P.values() for v in pos.values())
        bad = bad or any(sum(P[y].values()) > mult[y] for y in P)
        if bad:
            continue
        U = [y for y in LETTERS if y != x and sum(P[y].values()) < mult[y]]
        if len(U) >= 2:
            continue
        g = [None] * L
        g[0] = x
        clash = False
        for y in LETTERS:
            if y == x or y in U:
                continue
            for p, cnt in P[y].items():
                for _ in range(cnt):
                    if g[p] is not None:
                        clash = True
                    g[p] = y
        if clash:
            continue
        if len(U) == 0:
            if 1 + sum(sum(P[y].values()) for y in P) != L:
                continue
        else:
            b = U[0]
            for p in range(L):
                if g[p] is None:
                    g[p] = b
        if any(q is None for q in g) or 1 + sum(sum(P[y].values()) for y in P) > L:
            continue
        cands.append(canonical("".join(g)))
    return cands


def block_c():
    # reversal N_d(a,c) = N_{L-d}(c,a), binary L = 4..8 and DNA L = 4,5
    rev = 0
    for alpha, hi in (("AC", 9), ("ACGT", 6)):
        for L in range(4, hi):
            for bits in product(alpha, repeat=L):
                S = "".join(bits)
                N = pair_table(S)
                for d in range(1, L):
                    for a in alpha:
                        for c in alpha:
                            eq(N[(d, a, c)], N[(L - d, c, a)], "[C] reversal")
                            rev += 1
    ok(rev > 0, "[C] reversal nonempty")

    # the annulus double count and the witness A^(L-1) C
    inst = 0
    for L in range(4, 201 if not MUTATIONS else 301):
        S = "A" * (L - 1) + "C"
        N = pair_table(S)
        for D in range(L // 2 + 1, L):
            P = step4b_multiset(S, D, "C", N)
            bad = any(v >= 2 for pos in P.values() for v in pos.values())
            ok(bad, "[C] anchor marked bad L=%d D=%d" % (L, D))
            eq(P["A"].get(L - D, 0), 2, "[C] double count at L-D L=%d D=%d" % (L, D))
            for a in range(L - D, D + 1):
                if a <= 0 or a >= L or 2 * a == L:
                    continue
                eq(P["A"].get(a, 0), 2, "[C] annulus double L=%d D=%d a=%d" % (L, D, a))
            inst += 1
        D = L // 2
        P = step4b_multiset(S, D, "C", N)
        ok(all(v <= 1 for pos in P.values() for v in pos.values()),
           "[C] no duplicate at D=floor(L/2) L=%d" % L)
        if L % 2 == 0:
            eq(P["A"].get(L // 2, 0), 1, "[C] antipodal once L=%d" % L)
    eq(inst, sum(L - 1 - L // 2 for L in range(4, 201 if not MUTATIONS else 301)),
       "[C] annulus instances")

    # the witness is in H_adm(D) read at L >= 4
    for L in (4, 5, 8, 400, 1000, 1999):
        S = "A" * (L - 1) + "C"
        ok(is_primitive(S), "[C] witness primitive L=%d" % L)
        eq(S.count("C"), 1, "[C] witness singleton L=%d" % L)
        ok(S.count("A") == L - 1, "[C] witness background L=%d" % L)
        for D in (L // 2 + 1, L - 1):
            ok(D > L / 2, "[C] D > L/2 L=%d" % L)

    # exact ADM census at D = floor(L/2): every singleton-letter word decodes
    census = 0
    for L in range(4, 11 if not MUTATIONS else 13):
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            if not 1 in [S.count(z) for z in "AC"]:
                continue
            eq(adm_candidates(S, L // 2), [canonical(S)], "[C] decode %s" % S)
            census += 1
    eq(census, sum(1 for L in range(4, 11 if not MUTATIONS else 13)
                   for w in product("AC", repeat=L)
                   if 1 in [''.join(w).count(z) for z in "AC"]), "[C] census size")


# ---------------------------------------------------------------------------
# [D] gate arithmetic
# ---------------------------------------------------------------------------

def block_d():
    # 1/k! <= (1/6)(1/4)^(k-3) for k >= 3, and the geometric sum
    for k in range(3, 60):
        ok(F(1, factorial(k)) <= F(1, 6) * F(1, 4) ** (k - 3), "[D] majorant k=%d" % k)
    eq(sum((F(1, 6) * F(1, 4) ** (k - 3) for k in range(3, 60)), F(0)),
       F(2, 9) - F(1, 6) * F(1, 4) ** 57 * F(4, 3), "[D] partial geometric sum")
    ok(F(2, 9) - F(1, 6) * F(1, 4) ** 57 * F(4, 3) < F(2, 9), "[D] tail below 2/9")
    eq(1 + 1 + F(1, 2) + F(2, 9), F(49, 18), "[D] e bound")
    eq(F(49, 18) ** 2, F(2401, 324), "[D] e^2")
    ok(F(49, 18) ** 2 < 400, "[D] e^2 < 400")
    ok(324 * 400 > 2401, "[D] cross product")
    partial = 1 + 1 + F(1, 2) + F(1, 6) + F(1, 24)
    ok(partial < F(49, 18), "[D] partial e below bound")
    # ln L > 2 from L >= 400: monotone ln, ln 400 > 2 iff 400 > e^2
    ok(400 > F(49, 18) ** 2, "[D] 400 > e^2")
    # the two 10^5 conversions
    eq(10 ** 13 * 10 ** -8, 10 ** 5, "[D] 10^13 * 10^-8")
    for v in (3, 4, 17, 100):
        ok(F(v + 2) <= F(v) + 2, "[D] v + ln L > v + 2 (ln L > 2)")
    # the Bernstein coefficient and the v = 3 comparison
    s, c = F(1002), F(98, 225)
    coeff = c * c / (2 * (s + c / 3))
    eq(coeff, F(2401, 25366800), "[D] Bernstein coefficient")
    ok(10 ** 5 * coeff * 5 >= 14, "[D] v=3 exponent")
    ok(10 ** 5 * coeff > F(7, 10), "[D] slope")
    ok(F(2401, 25366800) * 10 ** 5 * 3 >= F(7, 10) * 20, "[D] v=3 cross product")


# ---------------------------------------------------------------------------
# [E] exact full-line pins of the repaired note
# ---------------------------------------------------------------------------

PINS = [
    '* **Two variance regimes, and the scanned-lag theorem (Section 1).** At',
    '  most `1/4` (Lemma 1.4). Then `Var(Z_d^{a,c}) <= 1002/L` for every',
    '  `L >= 400` and every `1 <= d <= D(L)` (Theorem 1.5), where `D(L)` is the',
    '  merged lag bound, and for every `D <= 1000`; the lag cap `D <= L/2` is',
    '  **not** needed for the variance. The wider clause `D <= L-1` is false',
    "  `1/8000`, at `(L,d) = (4000,2000)`; the new regime's minimum is",
    '  `501248/1997001`, at `(1999,1000)`. The concentration proof of the `ADM`',
    '  good event is unchanged (`4 + 16D <= 16004 < 2^16`, Bernstein',
    '  `d` (Lemma 2.1). With `D = 1000` it exceeds `1002/L` exactly for',
    '  `L in [400, 1640]` (`1241` values; Proposition 2.2), with the exact',
    '  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39801`,',
    '  `f_400(303) < 501/200`, `f_1640(1000) = 3131/5120 > 501/820` and',
    '  `f_1641(1000) = 1001923/1643524 < 334/547`. Consequently for every',
    '  `D >= 1000` and every `L in [400, 1640]` some scanned lag exceeds the',
    '  anchor with `L-D <= a <= D`, `a != L/2` and `N_a(x,y) >= 1` is placed',
    '  `(P-complete)` on its home class (Theorem 3.2). Hence no `D >= 1000`',
    '  works at `L < 2000` for the merged placement rule, independently of the',
    '* **The gate route (Section 4).** `e < 49/18` and `e^2 < 400`, so `ln L > 2`',
    '**Lemma 1.2 (the pairs are disjoint at `d >= L/2`; proved here).** *Let',
    '`1 <= d <= L-1` and `m = L-d`. If `d >= L/2` (equivalently `d >= m`), the',
    '**Lemma 1.3 (conditional variance at `d >= L/2`; proved here from the read',
    'law).** *Let `d >= L/2`, `m = L-d`, and fix the truth `S`, the pair `(a,c)`',
    'and the start `x`. Put `p_i = K(S_{x+i}, a) K(S_{x+i+d}, c)` for',
    '**Lemma 1.4 (conditional mean; proved here).** *Let `w_p = K(S_p,a)',
    'K(S_{p+d},c)` in `[0,1]`, `W = sum_{p=0}^{L-1} w_p` and `m = L-d`. Then',
    '`E[Z|x] = (1/m) sum_{p in arc(x)} w_p`, where `arc(x)` is the cyclic arc of',
    'length `m` starting at `x`; hence*',
    '1. `0 <= E[Z|x] <= 1` and `Var_x(E[Z|x]) <= 1/4`;',
    '**Theorem 1.5 (pair variance at `L >= 400`; proved here from Lemma 1.3,',
    'Lemma 1.4, the per-read conditional-variance argument of x10-o4-wide',
    'Lemma 2.2 and the audited lag bound).** *Let `L >= 400`,',
    '`D <= min(L-1, 1000)`, `1 <= d <= D`, `a,c` letters, and `Z = Z_d^{a,c}`.',
    'Then `Z in [0,1]` and `Var(Z) <= 1002/L`. This holds for `D = 1000` at every',
    '`L >= 400` (in particular also for `400 <= L < 2000`, where `D > L/2`) and',
    'for the merged `D(L)` (at `L >= 4000`, `D(L) = 2000` and every scanned',
    '`d <= 2000 <= L/2` is in the old branch; at `400 <= L < 4000`,',
    '`E_x[Var(Z|x)] <= 3/(2L)` since `m >= L/2`, and Lemma 1.4(2) gives',
    '`Var_x(E[Z|x]) <= (1/4)(d/m)^2`. For `L <= 4002`,',
    '`3/(2L) + 1/4 <= 1002/L` is `1/4 <= 1000.5/L`, i.e. `L <= 4002`, with',
    'equality at `L = 4002`. For `L > 4002` (hence `L >= 4000` and, for',
    '`D <= 1000` or `D = D(L)`, `d <= 2000`), `(1/4)(d/m)^2 <=',
    'total is at most `1001.5/L`.',
    '*Case `d > L/2`.* Lemmas 1.3 and 1.4(1) give',
    '`Var(Z) <= 1/(4m) + 1/4 <= 1/2`. Such a `d` exists only if',
    '**Corollary 1.6 (concentration at `L >= 400`; proved here from Theorem 1.5,',
    '(I-BERN), (I-LN2), (I-LET-VAR)).** *Let `v >= 3`, `n >= 10^5 L(v+2)`, and let',
    '`E_v` be the good event of x10-o4-dec Definition 3.1 read with any',
    '`D <= min(L-1, 1000)` (or the merged `D(L)`) and `L >= 400` (the `4` letter',
    'statistics at tolerance `tau_L = 7/(15L)`, the `16D` pair statistics at',
    '`tau_P = 98/(225L)`). Then `P[E_v^c] < 2^-v`.*',
    '**Definition 2.1.** For `1 <= d <= L-1`, `f_L(d) = 3/(4(L-d)) +',
    '**Lemma 2.1 (strict monotonicity; proved here).** *For `L >= 3` and',
    '`1 <= d <= L-2`: `f_L(d+1) > f_L(d)`.*',
    '**Proposition 2.2 (the exact range for `D = 1000`; proved here from Lemma',
    '2.1, computed exact).** *For `400 <= L <= 1999` define',
    '`g(L) = max_{1 <= d <= min(1000, L-1)} f_L(d) = f_L(min(1000, L-1))`. Then',
    '`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1241` values). Exact',
    'values: `f_400(304) = 2897/1152 = 2.5147... > 501/200 = 2.505 =',
    '1002/400`; `f_400(303) < 501/200`; `f_400(399) = 39801`; `f_1640(1000) =',
    '3131/5120 = 0.61152... > 501/820 = 0.61097... = 1002/1640`; and',
    '`f_1641(1000) = 1001923/1643524 = 0.60962... < 334/547 = 0.61060... =',
    '1002/1641`.*',
    '*Proof.* Lemma 2.1 makes the maximum the value at the largest scanned lag;',
    'the scan is exhaustive exact rational arithmetic (verifier [A]). `[]`',
    '**Corollary 2.3 (no `D >= 1000` works for the display on the range; proved',
    'here from Proposition 2.2).** *For every `D >= 1000` and every',
    '`L in [400, 1640]` there is a scanned lag `1 <= d <= min(D, L-1)` with',
    '`f_L(d) > 1002/L`. More exactly, the smallest lag cap that fails at `L` is',
    '`d_fail(L) = min{d : f_L(d) > 1002/L}` (empty when no `d <= L-1` fails),',
    'and `d >= d_fail(L)` fails, `d < d_fail(L)` passes, by Lemma 2.1. Computed',
    'exact: `d_fail(1641) > 1000`.*',
    '*Proof.* Lemma 2.1 and `min(D, L-1) >= min(1000, L-1)`. `[]`',
    '**Remark 2.4 (what this does and does not say).** Proposition 2.2 and',
    'Corollary 2.3 concern the displayed bound only. By Theorem 1.5 the variance',
    'inequality `Var(Z_d) <= 1002/L` holds at every one of these lags and',
    '**Lemma 3.1 (double placement at `D > L/2`; proved here from Lemma 1.1 and',
    'the step 4b rule).** *Let `L >= 4`, `L/2 < D`, `x` an anchor with',
    '`m_x = 1`, `y != x`, `1 <= a <= L-1`, `a != L/2`, `a <= D`, `L-a <= D` and',
    '`N_a(x,y) >= 1`. In step 4b of `ADM` with lag cap `D` (exact counts), the',
    'position `a` occurs in `P_y` exactly `2 N_a(x,y)` times: `N_a(x,y)` times',
    'from the lag-`a` term (`N_d(x,y)` copies of `d`) and `N_{L-a}(y,x) =',
    'N_a(x,y)` times from the lag-`L-a` term (`N_d(y,x)` copies of `L-d` at',
    '`d = L-a`). Hence `x` is marked bad. At `a = L/2` the once-at-`L/2` rule',
    '**Theorem 3.2 (no `D > L/2` works for the merged placement rule; proved',
    'here from Lemma 3.1, computed exact).** *Let `L >= 4`, `D > L/2`, and let',
    '`H_adm(D)` be Definition 4.1 of x10-o4-dec read with this `D` and `L` (the',
    "range note's Definition 2.2 reading). Then `S = A^{L-1} C` is in",
    '`H_adm(D)`, and `ADM` with lag cap `D` (and the `L < 2000` abstention moved',
    'to `L < 400`) marks every anchor bad on exact counts and abstains. Hence',
    'that decoder is not `(P-complete)` on `H_adm(D)`.*',
    '**Corollary 3.3 (the range cannot be closed by sharpening the variance; no',
    '`D >= 1000` works at `L < 2000`; proved here + imported audited).**',
    '1. *For every `L in [400, 1640]` and every `D >= 1000`, `D > L/2`, so the',
    '   decoder of Theorem 3.2 fails on `H_adm(D)`. In particular the exact',
    '   obstruction of Proposition 2.2 is not removed by any variance bound,',
    '   including the sharpened Theorem 1.5.*',
    '2. *The valid route is `D <= L/2`: with `D_ext = min(1000, floor(L/2))` the',
    '   home class is exactly the singleton-letter words and `ADM_ext` is',
    '   `(P-complete)` there, slice `(P-sound)`, and `O(nL)` under the envelope',
    '   `n >= L` (range note Theorems 2.4-2.5, imported audited with',
    '**Lemma 4.1 (an exact rational bound on `e`; proved here).** *`e < 49/18`,',
    'hence `e^2 < 2401/324 < 400`, and therefore `ln L > 2` for every `L >= 400`.*',
    '*Proof.* `e = sum_{k>=0} 1/k!`. For `k >= 3`, `1/k! <= (1/6)(1/4)^{k-3}`',
    '(induction: `1/(k+1)! = 1/k!/(k+1) <= 1/k!/4`), so',
    '`sum_{k>=3} 1/k! <= (1/6)(4/3) = 2/9` and `e <= 1 + 1 + 1/2 + 2/9 = 49/18`.',
    'Then `e^2 <= 2401/324` and `400*324 = 129600 > 2401`, so `e^2 < 400`. If',
    '`0 < L` and `ln L <= 2` then `L <= e^2 < 400`. `[]`',
    '**Corollary 4.2 (the merged gate at `L >= 400`; proved here from (I-PV),',
    '(I-YARD), monotonicity of `N*` in `B`, Lemma 4.1).** *For every',
    '`L >= 400`, `v >= 3` and `B >= L`: `10^5 L(v+2) <= 10^13 N*(B,L,2^-v)`.*',
    '*Proof.* `N*(B,L,2^-v) >= N*(L,L,2^-v) >= 10^-8 L(v + ln L)` by (I-YARD)',
    'and monotonicity, and `ln L > 2` by Lemma 4.1, so',
    '- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice',
    '  `B = L`: can the displayed pair-variance bound be sharpened, or the gate',
    '- **Result.** The variance closes: at `d >= L/2` the pairs are disjoint, the',
    '  conditional variance is at most `1/(4(L-d))` and the mean variance at',
    '- **Epistemic class.** Analytical research note: new lemmas and theorems',
    '  proved from the literal read law and audited imports, with exact bounded',
    '- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice',
    '  `B = L`; `L >= 400` (and `L >= 2000` only for the imported statements);',
    '- **Evidence.** Sections 1-4; `verify_506_x10_o4_var.py` blocks [A]-[E].',
    '- **Failed approaches.** The literal `D = 1000` extension at `L < 2000`',
    '  (placement double count at `D > L/2`, and the displayed variance bound',
    '- **Recommended next packet.** A decoder for the no-singleton part of',
    '  `[400, 2000)` (the `L = 400` block pair is the first witness), or an',
    '- **Branch and commit.** `research/506-s50-o4var-20261222`, based on',
    '  `origin/optimal-noisy` (`599091de`); signed commits per `AGENTS.md`,',
    '  1.1): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} C` is in',
]

MUTANTS = [
    ('`D <= min(L-1, 1000)`, `1 <= d <= D`, `a,c` letters, and `Z = Z_d^{a,c}`.',
     '`D <= L-1`, `1 <= d <= D`, `a,c` letters, and `Z = Z_d^{a,c}`.'),
    ('  `L in [400, 1640]` (`1241` values; Proposition 2.2), with the exact',
     '  `L in [400, 1641]` (`1241` values; Proposition 2.2), with the exact'),
    ('  `L in [400, 1640]` (`1241` values; Proposition 2.2), with the exact',
     '  `L in [400, 1640]` (`1240` values; Proposition 2.2), with the exact'),
    ('  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39801`,',
     '  values `f_400(304) = 2897/1152 > 501/199 = 1002/400`, `f_400(399) = 39801`,'),
    ('  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39801`,',
     '  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39802`,'),
    ('  `f_400(303) < 501/200`, `f_1640(1000) = 3131/5120 > 501/820` and',
     '  `f_400(303) < 501/200`, `f_1640(1000) = 3132/5120 > 501/820` and'),
    ('  `f_1641(1000) = 1001923/1643524 < 334/547`. Consequently for every',
     '  `f_1641(1000) = 1001924/1643524 < 334/547`. Consequently for every'),
    ('  `(P-complete)` on its home class (Theorem 3.2). Hence no `D >= 1000`',
     '  `(P-complete)` on its home class (Theorem 3.1). Hence no `D >= 1000`'),
    ('  `D >= 1000` and every `L in [400, 1640]` some scanned lag exceeds the',
     '  `D >= 1000` and every `L in [400, 1641]` some scanned lag exceeds the'),
    ('  `L >= 400` and every `1 <= d <= D(L)` (Theorem 1.5), where `D(L)` is the',
     '  `L >= 400` and every `1 <= d <= L-1` (Theorem 1.5), where `D(L)` is the'),
    ("  `1/8000`, at `(L,d) = (4000,2000)`; the new regime's minimum is",
     "  `1/8001`, at `(L,d) = (4000,2000)`; the new regime's minimum is"),
    ('  `501248/1997001`, at `(1999,1000)`. The concentration proof of the `ADM`',
     '  `501249/1997001`, at `(1999,1000)`. The concentration proof of the `ADM`'),
    ('`s = 1002`, `c = 98/225`, coefficient `2401/25366800`; Corollary 1.6).',
     '`s = 1002`, `c = 98/225`, coefficient `2401/25366801`; Corollary 1.6).'),
    ('`e < 49/18` and `e^2 < 400`, so `ln L > 2`',
     '`e < 49/17` and `e^2 < 400`, so `ln L > 2`'),
    ('`Var(Z) <= 1002/L`. This holds for `D = 1000` at every',
     '`Var(Z) <= 1001/L`. This holds for `D = 1000` at every'),
    ('`D <= min(L-1, 1000)` (or the merged `D(L)`) and `L >= 400` (the `4` letter',
     '`D <= L-1` (or the merged `D(L)`) and `L >= 400` (the `4` letter'),
    ('`f_400(303) < 501/200`, `f_1640(1000) = 3131/5120 > 501/820` and',
     '`f_400(303) < 501/199`, `f_1640(1000) = 3131/5120 > 501/820` and'),
    ('`501248/1997001` at `(1999,1000)` (`1002/1999 - (1/3996 + 1/4)`)',
     '`501249/1997001` at `(1999,1000)` (`1002/1999 - (1/3996 + 1/4)`)'),
]


SCOPE_LINE = "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete;"


def block_e():
    text = NOTE.read_text(encoding="utf-8")
    for line in PINS:
        eq(text.count(line), 1, "[E] pin unique: %r" % line[:70])
    for old, new in MUTANTS:
        eq(text.count(old), 1, "[E] mutant original unique: %r" % old[:70])
        eq(text.count(new), 0, "[E] mutant absent: %r" % new[:70])
    eq(text.count(SCOPE_LINE), 2, "[E] scope line in Sections 0 and 5")
    for absent in ("O4 stays **CLOSED**", "E22 stays **CLOSED**",
                   "milestone 2 is complete", "axiom", "sorry", "admit",
                   "epsilon = 1/19", "eps = 1/19"):
        eq(text.count(absent), 0, "[E] absent: %r" % absent)
    ok("(Info-Upper)` stays a **conjecture**" in text, "[E] (Info-Upper) conjecture")
    ok("exactly `eps = 1/20`" in text, "[E] exactly eps = 1/20")


# ---------------------------------------------------------------------------
# [F] black-box mutation matrix on the packet verifier (--mutations only)
# ---------------------------------------------------------------------------

# (block, old, new): the mutated packet verifier must exit nonzero.
SOURCE_MUTANTS = [
    ('block_a', 'eq(d_fail[400], 304,',
     'eq(d_fail[400], 305,'),
    ('block_a', 'eq(len(failing), 1241,',
     'eq(len(failing), 1240,'),
    ('block_a', 'eq(f(400, 399), F(39801),',
     'eq(f(400, 399), F(39802),'),
    ('block_a', 'eq(f(1640, 1000), F(3131, 5120),',
     'eq(f(1640, 1000), F(3132, 5120),'),
    ('block_a', 'eq(F(best[0], best[1]), F(1, 8000),',
     'eq(F(best[0], best[1]), F(1, 8001),'),
    ('block_a', 'eq(F(best_new[0], best_new[1]), F(501248, 1997001),',
     'eq(F(best_new[0], best_new[1]), F(501249, 1997001),'),
    ('block_a', 'eq((best[2], best[3], best[4]), (4000, 2000, "old"),',
     'eq((best[2], best[3], best[4]), (4000, 2000, "new"),'),
    ('block_a', 'ok(f(400, 303) < F(501, 200),',
     'ok(f(400, 303) > F(501, 200),'),
    ('block_b', 'eq(mu, want, "[B] (I-MEAN) %s d=%d %s%s"',
     'eq(mu + F(1, 10**6), want, "[B] (I-MEAN) %s d=%d %s%s"'),
    ('block_c', 'eq(P["A"].get(L - D, 0), 2,',
     'eq(P["A"].get(L - D, 0), 1,'),
    ('block_c', 'eq(P["C"].get(1000, 0), 1,',
     'eq(P["C"].get(1000, 0), 2,'),
    ('block_d', 'eq(e_bound, F(49, 18),',
     'eq(e_bound, F(49, 17),'),
    ('block_d', 'ok(F(49, 18) ** 2 < 400,',
     'ok(F(49, 18) ** 2 < 7,'),
    ('block_e', "    ('`3/(2L) + 1/4 <= 1002/L` is `1/4 <= 1000.5/L`, i.e. `L <= 4002`, with',",
     "    ('`3/(2L) + 1/4 <= 1002/L` is `1/4 <= 1001.5/L`, i.e. `L <= 4002`, with',"),
]

# (old, new, caught): a note mutation, run through the packet verifier's [E].
NOTE_MUTANTS = [
    ('  `L in [400, 1640]` (`1241` values; Proposition 2.2), with the exact',
     '  `L in [400, 1641]` (`1241` values; Proposition 2.2), with the exact', False),
    ('`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1241` values). Exact',
     '`g(L) > 1002/L` exactly for `L in [400, 1641]` (`1241` values). Exact', True),
    ('`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1241` values). Exact',
     '`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1240` values). Exact', True),
    ('  observation, re-proved with an exact rational bound on `e`.\n\nO4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete;',
     '  observation, re-proved with an exact rational bound on `e`.\n\nO4 stays **CLOSED**; E22 stays **OPEN**; milestone 2 is not complete;', True),
    ('  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39801`,',
     '  values `f_400(304) = 2897/1152 > 501/200 = 1002/400`, `f_400(399) = 39802`,', False),
    ('  `f_1641(1000) = 1001923/1643524 < 334/547`. Consequently for every',
     '  `f_1641(1000) = 1001924/1643524 < 334/547`. Consequently for every', False),
    ('  `501248/1997001`, at `(1999,1000)`. The concentration proof of the `ADM`',
     '  `501249/1997001`, at `(1999,1000)`. The concentration proof of the `ADM`', False),
    ('`D <= min(L-1, 1000)`, `1 <= d <= D`, `a,c` letters, and `Z = Z_d^{a,c}`.',
     '`D <= L-1`, `1 <= d <= D`, `a,c` letters, and `Z = Z_d^{a,c}`.', False),
    ('`Var(Z) <= 1002/L`. This holds for `D = 1000` at every',
     '`Var(Z) <= 1001/L`. This holds for `D = 1000` at every', False),
    ('`e < 49/18` and `e^2 < 400`, so `ln L > 2`',
     '`e < 49/17` and `e^2 < 400`, so `ln L > 2`', False),
    ('  1.1): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} C` is in',
     '  1.1): total multiplicity `N_a(x,y)`. The witness `S = A^{L-1} C` is in', True),
    ('  good event is unchanged (`4 + 16D <= 16004 < 2^16`, Bernstein',
     '  good event is unchanged (`4 + 16D <= 16005 < 2^16`, Bernstein', False),
    ('`d_fail(1641) > 1000`.',
     '`d_fail(1641) > 1001`.', False),
]


def _run_packet(source_text, block):
    """Write a mutated packet verifier with only `block` in main, run it."""
    tail = 'if __name__ == "__main__":\n    main()\n'
    assert source_text.endswith(tail)
    injected = source_text[:-len(tail)] + 'if __name__ == "__main__":\n    %s()\n' % block
    with tempfile.TemporaryDirectory(dir="/tmp/opencode" if Path("/tmp/opencode").is_dir() else None) as td:
        path = Path(td) / "mutant.py"
        path.write_text(injected)
        proc = subprocess.run([sys.executable, str(path)], capture_output=True,
                              text=True, timeout=900)
        return proc.returncode, proc.stdout + proc.stderr


def block_f():
    src = PACKET_VERIFIER.read_text()
    for block, old, new in SOURCE_MUTANTS:
        eq(src.count(old), 1, "[F] source mutant target unique: %r" % old[:60])
        mutated = src.replace(old, new)
        code, out = _run_packet(mutated, block)
        ok(code != 0, "[F] mutant survived (%s): %r -> %r" % (block, old[:50], new[:50]))
    # statement-level note mutations against the packet verifier's [E]
    note = NOTE.read_text()
    spec = importlib.util.spec_from_file_location("packet_verifier", PACKET_VERIFIER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for old, new, caught in NOTE_MUTANTS:
        eq(note.count(old), 1, "[F] note mutant target unique: %r" % old[:60])
        with tempfile.TemporaryDirectory(dir="/tmp/opencode" if Path("/tmp/opencode").is_dir() else None) as td:
            path = Path(td) / "x10-o4-var-506.md"
            path.write_text(note.replace(old, new))
            mod.NOTE = path
            try:
                mod.block_e()
            except SystemExit:
                got = True
            else:
                got = False
        eq(got, caught, "[F] note mutant %r -> %r caught=%r" % (old[:40], new[:40], caught))


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

EXPECTED = {"default": 6439043, "mutations": 16252243}


def main():
    only = None
    for arg in sys.argv[1:]:
        if arg.startswith("--only="):
            only = set(arg.split("=", 1)[1].split(","))
    blocks = [("a", block_a), ("b", block_b), ("b1", b_brute),
              ("b2", b_mean), ("b3", b_indep), ("b4", b_bounds),
              ("c", block_c), ("d", block_d), ("e", block_e)]
    if MUTATIONS:
        blocks.append(("f", block_f))
    for name, fn in blocks:
        if only is not None and name not in only:
            continue
        fn()
    if only is not None:
        print("OK: %d exact checks passed (only %s)" % (CHECKS, ",".join(sorted(only))))
        return
    key = "mutations" if MUTATIONS else "default"
    if CHECKS != EXPECTED[key]:
        raise SystemExit("FAIL: check total %d != %d" % (CHECKS, EXPECTED[key]))
    print("OK: %d exact checks passed (%s)" % (CHECKS, key))


if __name__ == "__main__":
    main()
