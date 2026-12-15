#!/usr/bin/env python3
"""Independent exact verifier for the audit of x10-o5-gen-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

Written from the definitions for the audit; it shares no code with the
packet's verifier verify_506_x10_o5_gen.py.  Standard library and
fractions.Fraction only; no randomness; no floating point in any decision
(decimal displays are exact truncations of rationals).  Every block decides
by an exact rational comparison.

Blocks:
  [A] the J-active automaton, by an independent state encoding (threshold
      `need` of the pending c* instead of its left run), cross-checked
      against brute-force enumeration (generalised window lengths), against
      an uncapped DP, and against a second tail automaton; the 136-entry
      M(alpha,beta) table with minimality, reversal symmetry, monotonicity,
      the displayed row, the singleton values, and the packet's table
      (parsed, not executed) compared entry by entry;
  [B] the split thresholds and products;
  [C] the R <= 3/8 margin and Hoeffding-union arithmetic, including an
      exact atanh-series bound ln 2 < 7/10 and the p_loc closed forms;
  [D] exact profiles of the six displayed L = 400 words (R by two routes,
      primitivity, H^(16) failure, runs, clean windows, adjacent runs,
      ARC/SPLIT evaluations) and the lambda inequalities;
  [E] the periodic-defect family at L = 400 and the explicit residual word,
      every Definition 6.1 condition, the exact per-shift r_{16t} = 16 lambda
      and R >= 384 lambda, and an example showing RES is conservative with
      respect to the split lemmas;
  [F] note-text and scope checks (Monte Carlo labelled evidence only, O5
      OPEN, nothing upgraded).
"""
import ast
import itertools
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)
    return bool(cond)


THIRD = Fraction(1, 3)


# ---------------------------------------------------------------- [A] ----
def fj_values(J, mmax, K=16):
    """P[#J-active <= 1] on a truth-a segment of length m, m <= mmax.

    Independent state: (run, need, found).
      run  = trailing observed-a count, capped at K-1;
      need = for a pending observed c*, the least trailing-a count that
             activates it (min K-1-j over j in J with j <= left run), K if
             no j fits, -1 if there is no pending c*;
      found = J-active count capped at 2 (2 absorbing).
    Weights per position: a 57, c* 1, other 2 (denominator 60).
    """
    Jset = set(J)
    cap = K - 1
    need = []
    for g in range(K):
        js = [j for j in Jset if j <= g]
        need.append(min(K - 1 - j for j in js) if js else K)
    states = {(0, -1, 0): 1}
    out = [Fraction(1)]
    for pos in range(mmax):
        nxt = {}
        for (run, nd, found), w in states.items():
            if found >= 2:
                key = (0, -1, 2)
                nxt[key] = nxt.get(key, 0) + w * 60
                continue
            # observed a: extends the right run
            nr = run + 1 if run < cap else cap
            key = (nr, nd, found)
            nxt[key] = nxt.get(key, 0) + w * 57
            # observed non-a: decides the pending c*, then resets
            f2 = found + (1 if (nd >= 0 and run >= nd) else 0)
            if f2 >= 2:
                key = (0, -1, 2)
                nxt[key] = nxt.get(key, 0) + w * 3
            else:
                # c*: a new pending with left run = run
                key = (0, need[run], f2)
                nxt[key] = nxt.get(key, 0) + w
                # another letter
                key = (0, -1, f2)
                nxt[key] = nxt.get(key, 0) + w * 2
        states = nxt
        ok = 0
        for (run, nd, found), w in states.items():
            if found >= 2:
                continue
            f = found + (1 if (nd >= 0 and run >= nd) else 0)
            if f <= 1:
                ok += w
        out.append(Fraction(ok, 60 ** (pos + 1)))
    return out


def brute_j(J, m, K):
    """Direct enumeration of the m-position category sequence (3^m)."""
    Jset = set(J)
    ok = 0
    for seq in itertools.product('AQB', repeat=m):
        w = 1
        for c in seq:
            w *= {'A': 57, 'Q': 1, 'B': 2}[c]
        active = 0
        for q, c in enumerate(seq):
            if c != 'Q':
                continue
            good = False
            for j in Jset:
                s = q - j
                if s < 0 or s + K - 1 >= m:
                    continue
                if all(seq[s + t] == 'A' or t == j for t in range(K)):
                    good = True
                    break
            if good:
                active += 1
        if active <= 1:
            ok += w
    return Fraction(ok, 60 ** m)


def fj_uncapped(J, mmax, K=16):
    """Same automaton but with the exact left run (no cap at K-1)."""
    Jset = set(J)
    states = {(0, -1, 0): 1}
    out = [Fraction(1)]
    for pos in range(mmax):
        nxt = {}
        for (run, pend, found), w in states.items():
            if found >= 2:
                key = (0, -1, 2)
                nxt[key] = nxt.get(key, 0) + w * 60
                continue
            key = (run + 1, pend, found)
            nxt[key] = nxt.get(key, 0) + w * 57
            f2 = found + (1 if (pend >= 0 and any(
                run >= K - 1 - j for j in Jset if j <= pend)) else 0)
            if f2 >= 2:
                key = (0, -1, 2)
                nxt[key] = nxt.get(key, 0) + w * 3
            else:
                key = (0, run, f2)
                nxt[key] = nxt.get(key, 0) + w
                key = (0, -1, f2)
                nxt[key] = nxt.get(key, 0) + w * 2
        states = nxt
        ok = 0
        for (run, pend, found), w in states.items():
            if found >= 2:
                continue
            f = found + (1 if (pend >= 0 and any(
                run >= K - 1 - j for j in Jset if j <= pend)) else 0)
            if f <= 1:
                ok += w
        out.append(Fraction(ok, 60 ** (pos + 1)))
    return out


def tail_values(mmax, K=16):
    """The anchor packet's tail automaton (run, count) for J = {K-1}."""
    states = {(0, 0): 1}
    out = [Fraction(1)]
    for pos in range(mmax):
        nxt = {}
        for (run, c), w in states.items():
            if c >= 2:
                key = (0, 2)
                nxt[key] = nxt.get(key, 0) + w * 60
                continue
            key = (min(run + 1, K - 1), c)
            nxt[key] = nxt.get(key, 0) + w * 57
            if run == K - 1:
                key = (0, min(c + 1, 2))
                nxt[key] = nxt.get(key, 0) + w
            else:
                key = (0, c)
                nxt[key] = nxt.get(key, 0) + w
            key = (0, c)
            nxt[key] = nxt.get(key, 0) + w * 2
        states = nxt
        ok = sum(w for (r, c), w in states.items() if c <= 1)
        out.append(Fraction(ok, 60 ** (pos + 1)))
    return out


def block_A():
    print("[A] J-active automaton and the threshold table")
    # brute-force cross-checks at generalised window lengths
    for K in (2, 3, 4):
        for r in range(1, K + 1):
            for J in itertools.combinations(range(K), r):
                vals = fj_values(list(J), 8, K)
                for m in range(1, 9):
                    check(vals[m] == brute_j(list(J), m, K),
                          f"brute K={K} J={J} m={m}")
    # K = 16 brute force at small m
    for J in ([15], [0], list(range(16)), [7], [3, 9], [0, 5, 10, 15]):
        vals = fj_values(J, 9, 16)
        for m in range(6, 10):
            check(vals[m] == brute_j(J, m, 16), f"brute K=16 J={J} m={m}")
    # capping at K-1 is exact
    for J in ([15], [0], list(range(16)), [7], [3, 9], [8]):
        check(fj_values(J, 120, 16) == fj_uncapped(J, 120, 16),
              f"capped == uncapped J={J} at m <= 120")
    # the tail automaton of the anchor packet, third implementation
    check(tail_values(320) == fj_values([15], 320),
          "tail automaton (third implementation) matches J={15}")

    cache = {}

    def F(J):
        key = tuple(J)
        if key not in cache:
            cache[key] = fj_values(list(J), 330, 16)
        return cache[key]

    Fvals = F([15])
    Fclean = F(list(range(16)))
    check(Fvals[291] > THIRD, "F(291) > 1/3")
    check(Fvals[292] <= THIRD, "F(292) <= 1/3")
    check(Fclean[168] > THIRD, "Fclean(168) > 1/3")
    check(Fclean[169] <= THIRD, "Fclean(169) <= 1/3")
    check(Fvals[195] ** 2 > THIRD, "F(195)^2 > 1/3")
    check(Fvals[196] ** 2 <= THIRD, "F(196)^2 <= 1/3")
    check(Fclean[110] ** 2 > THIRD, "Fclean(110)^2 > 1/3")
    check(Fclean[111] ** 2 <= THIRD, "Fclean(111)^2 <= 1/3")

    # the 136-entry table, from scratch
    table = {}
    for alpha in range(16):
        for beta in range(max(0, 15 - alpha), 16):
            vals = F(range(15 - beta, alpha + 1))
            m = next(m for m in range(1, 331) if vals[m] <= THIRD)
            check(vals[m - 1] > THIRD, f"M({alpha},{beta}) minimal")
            table[(alpha, beta)] = m
    check(len(table) == 136, "136 (alpha,beta) pairs with alpha+beta >= 15")
    check(all(table[(a, b)] == table[(b, a)] for (a, b) in table),
          "reversal symmetry M(alpha,beta) = M(beta,alpha)")
    mono = all(table[(a2, b2)] >= table[(a, b)]
               for (a, b) in table for (a2, b2) in table
               if a2 <= a and b2 <= b)
    check(mono, "M nonincreasing in each argument")
    row15 = [table[(15, b)] for b in range(16)]
    check(row15 == [292, 278, 265, 254, 244, 234, 226, 218, 211, 204,
                    197, 191, 185, 179, 174, 169],
          "displayed alpha=15 row")
    check(table[(15, 15)] == 169, "M(15,15) = 169")
    check(table[(10, 15)] == 197, "M(10,15) = 197")
    check(table[(15, 0)] == 292, "M(15,0) = 292")
    check(table[(0, 15)] == 292, "M(0,15) = 292")
    sing = [table[(j, 15 - j)] for j in range(16)]
    check(sing[0] == 292 and sing[15] == 292, "endpoint singletons 292")
    check(max(sing) == 303 and sing.index(303) == 7 and sing[8] == 303,
          "worst singleton 303 at j = 7, 8")
    # the packet's table: parsed with ast (its code is not executed)
    packet = HERE / "verify_506_x10_o5_gen.py"
    if packet.is_file():
        tree = ast.parse(packet.read_text())
        author = None
        for node in tree.body:
            if isinstance(node, ast.Assign) and any(
                    getattr(t, 'id', None) == 'M_TABLE' for t in node.targets):
                author = ast.literal_eval(node.value)
        check(author is not None, "packet M_TABLE found")
        if author is not None:
            check(len(author) == 136, "packet M_TABLE has 136 entries")
            diff = [k for k in set(author) | set(table)
                    if author.get(k) != table.get(k)]
            check(not diff, f"packet M_TABLE equals the recomputed table (diffs: {diff[:5]})")
    return table


# ---------------------------------------------------------------- [B] ----
def block_B():
    print("[B] split thresholds and products")
    F = fj_values([15], 230)
    Fc = fj_values(list(range(16)), 140)
    check(F[199] * F[200] <= THIRD, "F(199) F(200) <= 1/3")
    check(F[80] ** 2 > THIRD, "F(80)^2 > 1/3")
    check(Fc[130] ** 2 <= THIRD, "Fclean(130)^2 <= 1/3")
    check(F[180] * F[220] <= THIRD, "F(180) F(220) <= 1/3")


# ---------------------------------------------------------------- [C] ----
def atanh_log2_bounds(terms=8):
    """ln 2 = 2 atanh(1/3); positive series: lower = partial, upper = partial
    + geometric tail x^(2N+1)/((2N+1)(1-x^2))."""
    x = Fraction(1, 3)
    partial = sum(x ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return 2 * partial, 2 * (partial + tail)


def block_C():
    print("[C] R <= 3/8 margin and union arithmetic")
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    q16 = Fraction(19, 20) ** 16
    check(q16 * Fraction(7, 4) == p_loc, "p_loc = (19/20)^16 (7/4)")
    # closed form of P[0 active] from the product law
    geom = sum(Fraction(s - 1) * Fraction(19, 20) ** (s - 2) / 400
               for s in range(2, 17))
    check(Fraction(57, 60) * (1 - geom) == p_loc,
          "p_loc = (57/60)(1 - sum_{a+b<=16} ...)")
    check(p_loc > Fraction(77, 100), "p_loc > 77/100")
    m0 = Fraction(13, 200)
    check(2 * p_loc - 1 - Fraction(3, 8) - Fraction(1, 10) > m0,
          "margin at R = 3/8 > 13/200")
    lo, hi = atanh_log2_bounds()
    check(lo < hi < Fraction(7, 10), "ln 2 < 7/10 by the atanh series")
    # phi(L,u) = 2L(u+2)m0^2 - ln L - (u+3) ln 2; ln L <= ln 400 + (L-400)/400
    # for the base case use ln 400 < 10 ln 2 and the upper ln 2 bound.
    check(2 * 400 * 5 * m0 * m0 - 10 * hi - 6 * hi > 0,
          "base case phi(400,3) > 0 (ln 400 < 10 ln 2)")
    check(2 * 5 * m0 * m0 > Fraction(1, 400),
          "L-step coefficient 10 m0^2 > 1/400")
    check(2 * 400 * m0 * m0 > hi,
          "u-step coefficient 800 m0^2 > ln 2")
    # the two step inequalities of the note, exact at the boundary
    check(2 * (3 + 2) * m0 * m0 > Fraction(1, 400),
          "ratio decreasing in L: 10 m0^2 > 1/400")
    check(2 * 400 * m0 * m0 > hi,
          "ratio decreasing in u: 800 m0^2 > ln 2")


# --------------------------------------------------------------- [D] ----
K_BY_DIST = [Fraction(19 ** (16 - d), 20 ** (16 - d) * 60 ** d) for d in range(17)]


def kdist(e, w):
    return K_BY_DIST[sum(1 for a, b in zip(e, w) if a != b)]


def profile(S):
    L = len(S)
    cnt = Counter(S)
    singles = [a for a in 'ACGT' if cnt[a] == 1]
    cstar = min(singles) if singles else None
    p = S.index(cstar) if cstar else None
    prim = all(S[i:] + S[:i] != S for i in range(1, L))
    wins = [''.join(S[(i + t) % L] for t in range(16)) for i in range(L)]
    notH16 = len(set(wins)) < L
    W = [''.join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    r_by_d = {}
    for dd in range(1, L):
        r_by_d[dd] = sum(
            kdist(''.join(S[(p - j - dd + t) % L] for t in range(16)), W[j])
            for j in range(16))
    R = sum(r_by_d.values())
    R2 = sum(sum(kdist(e, W[j]) for e in wins) - K_BY_DIST[0]
             for j in range(16))
    maxrun = {}
    for a in 'ACGT':
        best = cur = 0
        for ch in S + S:
            cur = cur + 1 if ch == a else 0
            best = max(best, cur)
        maxrun[a] = min(best, L)
    clean = [(a, j) for a in 'ACGT' if a != cstar for j in range(16)
             if W[j] == a * j + cstar + a * (15 - j)]

    def adj(step, a):
        n = 0
        i = p + step
        while S[i % L] == a and n < L:
            n += 1
            i += step
        return n
    left = {a: adj(-1, a) for a in 'ACGT'}
    right = {a: adj(1, a) for a in 'ACGT'}
    return dict(S=S, L=L, cnt=cnt, cstar=cstar, p=p, prim=prim, notH16=notH16,
                W=W, R=R, R2=R2, r_by_d=r_by_d, maxrun=maxrun, clean=clean,
                left=left, right=right)


def arc_holds(pr, table):
    out = {}
    for a in 'ACGT':
        if a == pr['cstar']:
            continue
        alpha = min(15, pr['left'][a])
        beta = min(15, pr['right'][a])
        out[a] = (alpha + beta >= 15 and
                  pr['maxrun'][a] >= table[(alpha, beta)])
    return out


def splitf_pairs(pr):
    out = []
    for a1 in 'ACGT':
        if a1 == pr['cstar'] or pr['W'][15] != a1 * 15 + pr['cstar']:
            continue
        for a2 in 'ACGT':
            if a2 == pr['cstar'] or pr['W'][0] != pr['cstar'] + a2 * 15:
                continue
            out.append((a1, a2, pr['left'][a1], pr['right'][a2]))
    return out


def splitclean_pairs(pr):
    out = []
    for a in 'ACGT':
        if a == pr['cstar']:
            continue
        if min(15, pr['left'][a]) == 15 and min(15, pr['right'][a]) == 15:
            out.append((a, pr['left'][a], pr['right'][a]))
    return out


def res_conditions(pr, table, F, Fc):
    """Definition 6.1 conditions 1-3; True means the 'fails' clause holds."""
    c1 = True
    for a in 'ACGT':
        if a == pr['cstar']:
            continue
        alpha = min(15, pr['left'][a])
        beta = min(15, pr['right'][a])
        if alpha + beta >= 15 and pr['maxrun'][a] >= table[(alpha, beta)]:
            c1 = False
    c2 = True
    for (a1, a2, ell, r) in splitf_pairs(pr):
        if ell >= 15 and r >= 15 and ell + r < pr['L']:
            if F[ell] * F[r] <= THIRD:
                c2 = False
    c3 = True
    for (a, ell, r) in splitclean_pairs(pr):
        if ell + r < pr['L']:
            if Fc[ell] * Fc[r] <= THIRD:
                c3 = False
    return c1, c2, c3


def block_D(table):
    print("[D] exact profiles of the displayed L = 400 words")
    words = {
        'ARCclean': 'C' + 'A' * 170 + 'G' + 'A' * 228,
        'ARCinter': 'A' * 10 + 'C' + 'A' * 15 + 'G' + 'A' * 197 + 'T' * 176,
        'SPLITF199': 'A' * 199 + 'C' + 'G' * 200,
        'SPLITCLEAN130': 'A' * 130 + 'C' + 'A' * 130 + 'G' + 'T' * 138,
        'PER': ''.join(list(('A' * 15 + 'C') * 25)[:7] + ['G']
                       + list(('A' * 15 + 'C') * 25)[8:]),
        'RUNS80': 'A' * 80 + 'C' + 'G' * 80 + 'T' * 239,
    }
    pr = {}
    for name, S in words.items():
        pr[name] = profile(S)
        check(len(S) == 400, f"{name}: L = 400")
        check(pr[name]['prim'], f"{name}: primitive")
        check(pr[name]['notH16'], f"{name}: not in H^(16)")
        check(pr[name]['R'] == pr[name]['R2'], f"{name}: R by two routes")
        check(pr[name]['R'] > Fraction(3, 8), f"{name}: R > 3/8")
    q = pr['ARCclean']
    check(q['cstar'] == 'C' and q['left']['A'] == 228 and q['right']['A'] == 170,
          "ARCclean: adjacent A runs 228/170")
    check(q['maxrun']['A'] == 228 and all(q['maxrun'][a] < 292 for a in 'ACGT'),
          "ARCclean: run 228 >= 169 but no 292-run")
    check(arc_holds(q, table)['A'], "ARCclean: ARC holds for A")
    q = pr['ARCinter']
    check(q['cstar'] == 'C' and q['left']['A'] == 10 and q['right']['A'] == 15,
          "ARCinter: alpha = 10, beta = 15")
    check(q['maxrun']['A'] == 197 and table[(10, 15)] == 197,
          "ARCinter: run 197 = M(10,15)")
    check(arc_holds(q, table)['A'], "ARCinter: ARC holds for A")
    check(q['left']['A'] < 15, "ARCinter: no A^15 before c*")
    q = pr['SPLITF199']
    check(q['cstar'] == 'C' and q['left']['A'] == 199 and q['right']['G'] == 200,
          "SPLITF199: adjacent runs 199/200")
    check(q['W'][15] == 'A' * 15 + 'C' and q['W'][0] == 'C' + 'G' * 15,
          "SPLITF199: endpoint patterns")
    check(not any(arc_holds(q, table).values()), "SPLITF199: ARC fails everywhere")
    q = pr['SPLITCLEAN130']
    check(q['cstar'] == 'C' and q['left']['A'] == 130 and q['right']['A'] == 130,
          "SPLITCLEAN130: adjacent runs 130/130")
    check(q['maxrun']['A'] == 130, "SPLITCLEAN130: max A run 130")
    check(not arc_holds(q, table)['A'], "SPLITCLEAN130: ARC fails for A")
    q = pr['PER']
    check(q['cstar'] == 'G' and q['p'] == 7, "PER: c* = G at 7")
    check(q['maxrun']['A'] == 15, "PER: longest A run 15")
    check(q['left']['A'] == 7 and q['right']['A'] == 7, "PER: adjacent A runs 7/7")
    check(q['clean'] == [], "PER: no clean anchor window")
    lam = K_BY_DIST[1]
    check(169 * lam > Fraction(3, 8), "169 lambda > 3/8")
    check(384 * lam > Fraction(3, 8), "384 lambda > 3/8")
    return pr


# --------------------------------------------------------------- [E] ----
def block_E(table, pr_D):
    print("[E] RES nonemptiness and the residual class")
    lam = K_BY_DIST[1]
    # the periodic family at k = 25 (L = 400), an instance of the uniform proof
    q = pr_D['PER']
    F = fj_values([15], 400)
    Fc = fj_values(list(range(16)), 400)
    check(all(q['r_by_d'][16 * t] == 16 * lam for t in range(1, 25)),
          "PER: r_{16t} = 16 lambda for every t = 1..24")
    check(q['R'] >= 384 * lam, "PER: R >= 384 lambda")
    check(res_conditions(q, table, F, Fc) == (True, True, True),
          "PER: Definition 6.1 conditions 1-3")
    # the explicit residual word at L = 400
    q = pr_D['RUNS80']
    check(q['cstar'] == 'C' and q['p'] == 80, "RUNS80: c* = C at 80")
    check(res_conditions(q, table, F, Fc) == (True, True, True),
          "RUNS80: Definition 6.1 conditions 1-3")
    # RES is conservative: this word satisfies Definition 6.1 but Lemma 3.1
    # covers it through longer disjoint arcs (F(250)^2 <= 1/3).
    S = 'A' * 15 + 'C' + 'G' * 15 + 'A' * 250 + 'G' * 250 + 'T' * 269
    q = profile(S)
    check(q['L'] == 800 and q['prim'] and q['notH16'] and q['R'] > Fraction(3, 8),
          "conservative example: in T")
    check(res_conditions(q, table, F, Fc) == (True, True, True),
          "conservative example: satisfies Definition 6.1")
    check(F[250] ** 2 <= THIRD,
          "conservative example: covered by Lemma 3.1 (F(250)^2 <= 1/3)")


# --------------------------------------------------------------- [F] ----
def block_F():
    print("[F] note text and scope")
    note = (HERE / "x10-o5-gen-506.md").read_text()
    gap = (HERE / "m2-gap-map-506.md").read_text()
    plan = (HERE / "m2-plan-506.md").read_text()
    for needle in ["Monte Carlo (evidence only)", "no claim depends on it",
                   "RES", "OPEN"]:
        check(needle in note, f"note contains {needle!r}")
    # [G] is cited only in the Monte Carlo / verifier-description contexts
    # (the E[G] vote count of the imports is not the block [G])
    import re
    lines = [ln for ln in note.splitlines()
             if re.search(r'(?<![A-Za-z0-9])\[G\]', ln)]
    check(lines and all(('Monte Carlo' in ln) or ('verifier' in ln)
                        or ('evidence' in ln) for ln in lines),
          "no proof line cites [G]")
    check('x10-o5-gen-506.md' in gap, "gap map cites the gen note")
    o5idx = gap.find('### O5.')
    o5end = gap.find('### O6.', o5idx)
    o5 = gap[o5idx:o5end]
    check('OPEN' in o5, "O5 entry still OPEN")
    check('AUDIT-STATUS' in o5, "O5 entry has an AUDIT-STATUS")
    check('equivalently' in plan and 'not an equivalence' in plan,
          "plan 3.1 carries the dated correction")


def main():
    table = block_A()
    block_B()
    block_C()
    pr = block_D(table)
    block_E(table, pr)
    block_F()
    print(f"{CHECKS} checks, {len(FAILURES)} failed")
    return 1 if FAILURES else 0


if __name__ == '__main__':
    sys.exit(main())
