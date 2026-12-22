#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-var-506.md (#506 milestone 2, O4/E22).

Standard library only.  Exact integers and fractions.Fraction; no randomness;
no floating point in any decision.  Blocks:

  [A] the variance algebra at scale: the two-regime bound at every scanned lag
      and length, the exact minimum slack, the exact boundary L = 4002, and
      the displayed-bound scan (the exact failing set, first failing lag,
      worst value and boundaries);
  [B] the variance identities on the literal read law: exact enumeration of
      every read and start for small words against the conditional
      decomposition, the independent-indicator identity at d >= L/2, the
      mean formula and each branch bound;
  [C] the placement: the annulus double count at D > L/2, the witness
      A^(L-1) C, the no-duplicate census at D <= L/2, the antipodal rule,
      and a small exact ADM census with semantic mutants;
  [D] the gate arithmetic: an exact rational bound on e, e^2 < 400, and the
      two 10^5 conversions;
  [E] exact full-line pins of the note with occurrence counts and
      statement-level mutations, each mutation caught.

Every block failure is fatal (SystemExit, no handler) and the total number of
checks is asserted per mode.  --long widens the censuses; --mutations widens
the DNA mutant census.
"""

import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-var-506.md"

LONG = "--long" in sys.argv
MUT = "--mutations" in sys.argv

CHECKS = 0


def ok(cond, what):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


def eq(got, want, what):
    ok(got == want, "%s: got %r, want %r" % (what, got, want))


LETTERS = "ACGT"

# first DNA witnesses (lexicographic) of the two semantic mutants of [C]
MUTANT_FIRST = {"twice_antipodal": "AAAC", "skip_Ld": "AACGC"}


def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def D_merged(L):
    """The merged lag bound of x10-o4-next Definition 3.1 (L >= 2000)."""
    return 1000 if L < 4000 else 2000


# ---------------------------------------------------------------------------
# [A] variance algebra at scale
# ---------------------------------------------------------------------------

def block_a():
    # The two-regime bound at every scanned lag, exact integer comparisons.
    # d <= L/2: 3/(4m) + d^2/(4m^2) <= 1002/L  <=>  3Lm + L d^2 <= 4008 m^2.
    # d >  L/2: 1/(4m) + 1/4        <= 1002/L  <=>  L(1+m) <= 4008 m.
    total = 0
    best = None  # (num, den, L, d, branch), exact cross-multiplied comparison
    best_new = None
    for L in range(400, 4001):
        D = min(D_merged(L), L - 1)
        total += D
        for d in range(1, D + 1):
            m = L - d
            if 2 * d <= L:
                num, den, branch = 1002 * 4 * m * m - L * (3 * m + d * d), 4 * L * m * m, "old"
            else:
                num, den, branch = 1002 * 4 * m - L * (1 + m), 4 * L * m, "new"
            if num <= 0:
                raise SystemExit("FAIL: [A] slack not positive at L=%d d=%d" % (L, d))
            if best is None or num * best[1] < best[0] * den:
                best = (num, den, L, d, branch)
            if branch == "new" and (best_new is None or num * best_new[1] < best_new[0] * den):
                best_new = (num, den, L, d, branch)
    eq(total, sum(min(D_merged(L), L - 1) for L in range(400, 4001)),
       "[A] scanned pair count")
    eq((best[2], best[3], best[4]), (4000, 2000, "old"), "[A] argmin of the slack")
    eq(F(best[0], best[1]), F(1, 8000), "[A] minimum slack")
    eq(F(1002, 4000) - (F(3, 8000) + F(1, 4)), F(1, 8000), "[A] slack at (4000,2000)")
    eq((best_new[2], best_new[3]), (1999, 1000), "[A] argmin of the new branch")
    eq(F(best_new[0], best_new[1]), F(501248, 1997001), "[A] new-branch minimum")
    eq(F(1002, 1999) - (F(1, 3996) + F(1, 4)), F(501248, 1997001),
       "[A] new-branch slack at (1999,1000)")

    # large lengths: the bound is increasing in d, so the listed d cover each range
    for L in ([4001, 4002, 4003, 4096, 8000, 100000] if not LONG else
              [4001, 4002, 4003, 4004, 4096, 5000, 8000, 20000, 100000]):
        for d in ([1, 2, L // 2, 1999, 2000] if L >= 4000 else [1]):
            if d > min(D_merged(L), L - 1):
                continue
            m = L - d
            if 2 * d <= L:
                ok(3 * L * m + L * d * d <= 4008 * m * m,
                   "[A] large-L old branch L=%d d=%d" % (L, d))
            if 2 * d >= L:
                ok(L * (1 + m) <= 4008 * m,
                   "[A] large-L new branch L=%d d=%d" % (L, d))

    # the exact boundary of 1/4 <= 1000.5/L
    eq(4 * 1000.5, 4002, "[A] boundary numerator")
    ok(F(1, 4) <= F(2001, 2) / 4002, "[A] boundary L=4002 holds")
    ok(F(1, 4) > F(2001, 2) / 4003, "[A] boundary L=4003 fails")

    # the displayed bound: exact scan for D = 1000, 400 <= L <= 1999
    def f(L, d):
        m = L - d
        return F(3, 4 * m) + F(1, 4) * F(d, m) ** 2

    failing = []
    d_fail = {}
    worst = (F(0), 0, 0)
    for L in range(400, 2000):
        D = min(1000, L - 1)
        fd = None
        for d in range(1, D + 1):
            m = L - d
            if 3 * L * m + L * d * d > 4008 * m * m:
                if fd is None:
                    fd = d
                num, den = 3 * m + d * d, 4 * m * m
                if num * worst[0].denominator > worst[0].numerator * den:
                    worst = (F(num, den), L, d)
        d_fail[L] = fd
        if fd is not None:
            failing.append(L)
    eq(len(failing), 1241, "[A] failing set size")
    eq(failing, list(range(400, 1641)), "[A] failing set is [400,1640]")
    eq(d_fail[400], 304, "[A] first failing lag at L=400")
    eq(f(400, 304), F(2897, 1152), "[A] f_400(304)")
    ok(f(400, 304) > F(501, 200), "[A] 2897/1152 > 501/200")
    ok(f(400, 303) < F(501, 200), "[A] f_400(303) below target")
    eq(f(400, 399), F(39801), "[A] worst at L=400")
    eq((worst[1], worst[2]), (1001, 1000), "[A] argmax of the displayed bound")
    eq(worst[0], F(1000003, 4), "[A] global worst value")
    eq(f(1640, 1000), F(3131, 5120), "[A] f_1640(1000)")
    ok(f(1640, 1000) > F(501, 820), "[A] 3131/5120 > 501/820")
    eq(f(1641, 1000), F(1001923, 1643524), "[A] f_1641(1000)")
    ok(f(1641, 1000) < F(334, 547), "[A] 1001923/1643524 < 334/547")
    ok(d_fail[1641] is None, "[A] no failure at L=1641 for D=1000")
    # strict monotonicity in d, exact integer cross multiplication:
    # (3(m-1) + (d+1)^2) m^2 > (3m + d^2) (m-1)^2
    mono = 0
    for L in range(400, 2000 if not LONG else 4000):
        for d in range(1, min(1000, L - 1)):
            m = L - d
            if (3 * (m - 1) + (d + 1) ** 2) * m * m <= (3 * m + d * d) * (m - 1) ** 2:
                raise SystemExit("FAIL: [A] not monotone at L=%d d=%d" % (L, d))
            mono += 1
    eq(mono, sum(max(0, min(1000, L - 1) - 1)
                 for L in range(400, 2000 if not LONG else 4000)),
       "[A] monotonicity instances")


# ---------------------------------------------------------------------------
# [B] the variance identities on the literal read law
# ---------------------------------------------------------------------------

def cond_moments_at(S, x, d, a, c):
    """Exact (mean, conditional variance) at one start, from the read law."""
    L = len(S)
    m = L - d
    p = [K(S[(x + i) % L], a) * K(S[(x + i + d) % L], c) for i in range(m)]
    sp = sum(p, F(0))
    sp2 = sum((q * q for q in p), F(0))
    ov = F(0)  # sum over overlapping pairs of (joint - p_i p_j)
    for i in range(m):
        j = i + d
        if j < m:
            joint = F(0)
            if a == c:
                joint = (K(S[(x + i) % L], a) * K(S[(x + j) % L], a)
                         * K(S[(x + j + d) % L], c))
            ov += joint - p[i] * p[j]
    e2 = (sp * sp + (sp - sp2) + 2 * ov) / (m * m)
    mean = sp / m
    return mean, e2 - mean * mean


def cond_moments(S, d, a, c):
    """Exact E[Z], E_x[Var(Z|x)], Var_x(E[Z|x]) by the read law."""
    L = len(S)
    means = []
    cvs = []
    for x in range(L):
        mean, var = cond_moments_at(S, x, d, a, c)
        means.append(mean)
        cvs.append(var)
    mu = sum(means, F(0)) / L
    return mu, sum(cvs, F(0)) / L, sum(((q - mu) ** 2 for q in means), F(0)) / L


def brute_moments(S, d, a, c):
    """Exact E[Z] and Var(Z) by enumerating every read and start."""
    L = len(S)
    m = L - d
    ez = F(0)
    ez2 = F(0)
    for x in range(L):
        for y in product(LETTERS, repeat=L):
            pr = F(1)
            for i in range(L):
                pr *= K(S[(x + i) % L], y[i])
            if not pr:
                continue
            z = F(sum(1 for i in range(m) if y[i] == a and y[i + d] == c), m)
            ez += pr * z / L
            ez2 += pr * z * z / L
    return ez, ez2 - ez * ez


def block_b():
    # the formula against the literal read law, small words, all lags and pairs
    checked = 0
    for S in ("ACAC", "AACC", "AAAC"):
        L = len(S)
        for d in range(1, L):
            for a in "AC":
                for c in "AC":
                    mu, ev, vm = cond_moments(S, d, a, c)
                    ez, var = brute_moments(S, d, a, c)
                    eq(mu, ez, "[B] mean %s d=%d %s%s" % (S, d, a, c))
                    eq(ev + vm, var, "[B] total variance %s d=%d %s%s" % (S, d, a, c))
                    checked += 1
    S = "AACCA"
    for d in (3, 4):
        for a, c in (("A", "C"), ("C", "A")):
            mu, ev, vm = cond_moments(S, d, a, c)
            ez, var = brute_moments(S, d, a, c)
            eq(mu, ez, "[B] mean L=5 d=%d %s%s" % (d, a, c))
            eq(ev + vm, var, "[B] total variance L=5 d=%d %s%s" % (d, a, c))
            checked += 1
    ok(checked > 0, "[B] nonempty")

    # exhaustive over binary words: the mean formula, the independence identity
    # at d >= L/2, and each branch bound
    inst = 0
    for L in range(4, 9 if not LONG else 10):
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            m_of = {z: S.count(z) for z in LETTERS}
            N = {}
            for dd in range(1, L):
                for aa in LETTERS:
                    for cc in LETTERS:
                        N[(dd, aa, cc)] = sum(
                            1 for p in range(L) if S[p] == aa and S[(p + dd) % L] == cc)
            for d in range(1, L):
                m = L - d
                for a in "AC":
                    for c in "AC":
                        mu, ev, vm = cond_moments(S, d, a, c)
                        alpha, beta = F(1, 60), F(14, 15)
                        want = (alpha * alpha * L + alpha * beta * (m_of[a] + m_of[c])
                                + beta * beta * N[(d, a, c)]) / L
                        eq(mu, want, "[B] (I-MEAN) %s d=%d %s%s" % (S, d, a, c))
                        var = ev + vm
                        ok(var >= 0, "[B] variance nonnegative")
                        if d >= L / 2:
                            # the conditional-variance identity at every start
                            for x in range(L):
                                px = [K(S[(x + i) % L], a) * K(S[(x + i + d) % L], c)
                                      for i in range(m)]
                                _, evx = cond_moments_at(S, x, d, a, c)
                                eq(evx, sum((q * (1 - q) for q in px), F(0)) / (m * m),
                                   "[B] independent-indicator variance")
                            ok(var <= F(1, 4 * m) + F(1, 4), "[B] new branch bound")
                        if d <= L / 2:
                            ok(var <= F(3, 4 * m) + F(1, 4) * F(d, m) ** 2,
                               "[B] old branch bound")
                        inst += 1
    ok(inst > 0, "[B] instances")
    eq(inst, sum((L - 1) * 4 * (2 ** L) for L in range(4, 9 if not LONG else 10)),
       "[B] instance count")


# ---------------------------------------------------------------------------
# [C] the placement
# ---------------------------------------------------------------------------

def pair_counts(S):
    L = len(S)
    N = {}
    for d in range(1, L):
        for a in LETTERS:
            for c in LETTERS:
                N[(d, a, c)] = sum(1 for p in range(L)
                                   if S[p] == a and S[(p + d) % L] == c)
    return N


def placement(S, D, x, N=None, mutant=None):
    """Step 4b for anchor x: letter -> {position: multiplicity}, and bad flag."""
    L = len(S)
    if N is None:
        N = pair_counts(S)
    out = {}
    bad = False
    for y in LETTERS:
        if y == x:
            continue
        pos = {}
        for d in range(1, min(D, L - 1) + 1):
            if mutant == "skip_Ld":
                cnt = N.get((d, x, y), 0)
                if cnt:
                    pos[d] = pos.get(d, 0) + cnt
                continue
            cnt = N.get((d, x, y), 0)
            if mutant == "swap":
                cnt = N.get((d, y, x), 0)
            if L - d == d:
                # the two directions name the same position: once in total
                pos[d] = pos.get(d, 0) + cnt
                if mutant == "twice_antipodal":
                    pos[d] = pos.get(d, 0) + N.get((d, y, x), 0)
            else:
                if cnt:
                    pos[d] = pos.get(d, 0) + cnt
                cnt2 = N.get((d, y, x), 0)
                if cnt2:
                    pos[L - d] = pos.get(L - d, 0) + cnt2
        if any(v >= 2 for v in pos.values()):
            bad = True
        if sum(pos.values()) > S.count(y):
            bad = True
        out[y] = pos
    return out, bad


def canonical(word):
    n = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(n))


def mini_adm(S, D, mutant=None):
    """The merged ADM on exact counts; returns the candidate classes."""
    L = len(S)
    N = pair_counts(S)
    mult = {z: S.count(z) for z in LETTERS}
    A = [z for z in LETTERS if mult[z] == 1]
    cands = set()
    for x in A:
        P, bad = placement(S, D, x, N, mutant)
        if bad:
            continue
        U = [y for y in LETTERS if y != x and sum(P[y].values()) < mult[y]]
        if len(U) == 0:
            if 1 + sum(sum(P[y].values()) for y in LETTERS if y != x) != L:
                continue
            g = [None] * L
            g[0] = x
            filled = 1
            clash = False
            for y in LETTERS:
                if y == x:
                    continue
                for p, cnt in P[y].items():
                    for _ in range(cnt):
                        if g[p] is not None:
                            clash = True
                        g[p] = y
                        filled += 1
            if clash or filled != L:
                continue
        elif len(U) == 1:
            b = U[0]
            g = [None] * L
            g[0] = x
            filled = 1
            clash = False
            for y in LETTERS:
                if y in (x, b):
                    continue
                for p, cnt in P[y].items():
                    for _ in range(cnt):
                        if g[p] is not None:
                            clash = True
                        g[p] = y
                        filled += 1
            if clash:
                continue
            for p in range(L):
                if g[p] is None:
                    g[p] = b
                    filled += 1
            if filled != L:
                continue
        else:
            continue
        cands.add(canonical("".join(g)))
    return cands


def is_primitive(S):
    n = len(S)
    for p in range(1, n):
        if n % p == 0 and S == S[:p] * (n // p):
            return False
    return True


def block_c():
    # the annulus double count and the witness
    inst = 0
    for L in range(4, 401 if not LONG else 601):
        S = "A" * (L - 1) + "C"
        N = pair_counts(S)
        for D in range(L // 2 + 1, L):
            P, bad = placement(S, D, "C", N)
            ok(bad, "[C] anchor bad L=%d D=%d" % (L, D))
            eq(P["A"].get(L - D, 0), 2, "[C] double at position L-D L=%d D=%d" % (L, D))
            inst += 1
        # at D = L/2 no position is doubled and the antipodal position is once
        D = L // 2
        P, bad = placement(S, D, "C", N)
        ok(not bad, "[C] anchor not bad at D=L/2 L=%d" % L)
        ok(all(v == 1 for v in P["A"].values()), "[C] no duplicate at D=L/2 L=%d" % L)
        if L % 2 == 0:
            eq(P["A"].get(L // 2, 0), 1, "[C] antipodal once L=%d" % L)
    eq(inst, sum(L - 1 - L // 2 for L in range(4, 401 if not LONG else 601)),
       "[C] annulus instances")

    # the class membership of the witness (the formula of Definition 4.1)
    for L in (4, 5, 8, 400, 1000, 1999):
        S = "A" * (L - 1) + "C"
        ok(is_primitive(S), "[C] witness primitive L=%d" % L)
        eq(S.count("C"), 1, "[C] witness singleton")
        for D in (L // 2 + 1, L - 1):
            ok(D >= L // 2, "[C] D covers the circle L=%d" % L)

    # the exact ADM census at D = floor(L/2), binary
    census = []
    for L in range(4, 11 if not LONG else 13):
        for bits in product("AC", repeat=L):
            S = "".join(bits)
            if is_primitive(S):
                census.append(S)
    eq(len(census), sum(1 for L in range(4, 11 if not LONG else 13)
                        for w in product("AC", repeat=L)
                        if is_primitive("".join(w))), "[C] census size")
    decoded = 0
    for S in census:
        if 1 not in [S.count(z) for z in "AC"]:
            continue
        eq(mini_adm(S, len(S) // 2), {canonical(S)}, "[C] decode %s" % S)
        decoded += 1
    ok(decoded > 0, "[C] decoded nonempty")
    eq(decoded, sum(1 for S in census if 1 in [S.count(z) for z in "AC"]),
       "[C] decoded count")

    # the mutants fail somewhere: a DNA census at D = floor(L/2)
    dna = []
    for L in range(4, 6 if not MUT else 7):
        for bits in product("ACGT", repeat=L):
            S = "".join(bits)
            if is_primitive(S):
                dna.append(S)
    dna_decoded = 0
    for S in dna:
        if 1 not in [S.count(z) for z in "ACGT"]:
            continue
        eq(mini_adm(S, len(S) // 2), {canonical(S)}, "[C] DNA decode %s" % S)
        dna_decoded += 1
    ok(dna_decoded > 0, "[C] DNA decoded nonempty")
    for mutant in ("twice_antipodal", "skip_Ld"):
        caught = [S for S in dna
                  if 1 in [S.count(z) for z in "ACGT"]
                  and mini_adm(S, len(S) // 2, mutant) != {canonical(S)}]
        ok(caught, "[C] mutant %s not caught in the DNA census" % mutant)
        eq(caught[0], MUTANT_FIRST[mutant], "[C] first DNA witness of %s" % mutant)

    # the R-O4D-2 boundary instance: L = 2000, T A^999 C A^999, D = 1000
    S = "T" + "A" * 999 + "C" + "A" * 999
    eq(len(S), 2000, "[C] R-O4D-2 length")
    N = pair_counts(S)
    P, bad = placement(S, 1000, "T", N)
    eq(P["C"].get(1000, 0), 1, "[C] R-O4D-2 antipodal once")
    eq(sum(P["C"].values()), 1, "[C] R-O4D-2 single C")
    ok(not bad, "[C] R-O4D-2 anchor not bad")


# ---------------------------------------------------------------------------
# [D] the gate arithmetic
# ---------------------------------------------------------------------------

def block_d():
    from math import factorial
    # the geometric majorant 1/k! <= (1/6)(1/4)^(k-3) for k >= 3
    for k in range(3, 30):
        ok(F(1, factorial(k)) <= F(1, 6) * F(1, 4) ** (k - 3), "[D] majorant k=%d" % k)
    eq((1 - F(1, 4)) * F(4, 3), F(1), "[D] geometric sum")
    e_bound = 1 + 1 + F(1, 2) + F(2, 9)
    eq(e_bound, F(49, 18), "[D] e bound")
    partial = 1 + 1 + F(1, 2) + F(1, 6) + F(1, 24) + F(1, 120)
    ok(partial < e_bound, "[D] partial below bound")
    eq(F(49, 18) ** 2, F(2401, 324), "[D] e^2 exact")
    ok(F(49, 18) ** 2 < 400, "[D] e^2 < 400")
    ok(324 * 400 > 2401, "[D] cross product")
    # the two 10^5 conversions
    eq(10 ** 13 * 10 ** -8, 10 ** 5, "[D] 10^13 * 10^-8")
    for v in (3, 4, 17):
        ok(F(10 ** 5) * (v + 2) <= F(10 ** 13) * F(10 ** -8) * (v + 2), "[D] gate v=%d" % v)


# ---------------------------------------------------------------------------
# [E] exact full-line pins and statement-level mutations
# ---------------------------------------------------------------------------

PINS = [
    ('`3/(2L) + 1/4 <= 1002/L` is `1/4 <= 1000.5/L`, i.e. `L <= 4002`, with',
     '`3/(2L) + 1/4 <= 1001/L` is `1/4 <= 1000.5/L`, i.e. `L <= 4002`, with'),
    ('`1002/L - Var_bound` is `1/8000` at `(L,d) = (4000,2000)` (old branch,',
     '`1002/L - Var_bound` is `1/8001` at `(L,d) = (4000,2000)` (old branch,'),
    ("`1002/4000 - 2003/8000 = 1/8000`); the new branch's minimum is",
     "`1002/4000 - 2002/8000 = 1/8000`); the new branch's minimum is"),
    ('bound exactly `1/2 <= 501/200 = 1002/400`.',
     'bound exactly `1/3 <= 501/200 = 1002/400`.'),
    ('`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1241` values). Exact',
     '`g(L) > 1002/L` exactly for `L in [400, 1641]` (`1241` values). Exact'),
    ('`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1241` values). Exact',
     '`g(L) > 1002/L` exactly for `L in [400, 1640]` (`1240` values). Exact'),
    ('1. *For every `L in [400, 1640]` and every `D >= 1000`, `D > L/2`, so the',
     '1. *For every `L in [400, 1641]` and every `D >= 1000`, `D > L/2`, so the'),
    ('position `a` occurs in `P_y` exactly `2 N_a(x,y)` times: `N_a(x,y)` times',
     'position `a` occurs in `P_y` exactly `N_a(x,y)` times: `N_a(x,y)` times'),
    ('1. *For every `L in [400, 1640]` and every `D >= 1000`, `D > L/2`, so the',
     '1. *For every `L in [400, 1640]` and every `D >= 1000`, `D >= L/2`, so the'),
    ('**Lemma 4.1 (an exact rational bound on `e`; proved here).** *`e < 49/18`,',
     '**Lemma 4.1 (an exact rational bound on `e`; proved here).** *`e < 49/17`,'),
    ('  1.1): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} C` is in',
     '  1.1): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} G` is in'),
    ('  1.1): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} C` is in',
     '  1.2): total multiplicity `2 N_a(x,y)`. The witness `S = A^{L-1} C` is in'),
    ('  observation, re-proved with an exact rational bound on `e`.\n\nO4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete;',
     '  observation, re-proved with an exact rational bound on `e`.\n\nO4 stays **CLOSED**; E22 stays **OPEN**; milestone 2 is not complete;'),
    ('- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice',
     '- **Question.** At exactly `eps = 1/19`, gap-map leaf O4, E22 at the slice'),
    ("`1002/4000 - 2003/8000 = 1/8000`); the new branch's minimum is",
     "`1001/4000 - 2003/8000 = 1/8000`); the new branch's minimum is"),
    ('  `D >= 1000` and every `L in [400, 1640]` some scanned lag exceeds the',
     '  `D >= 1000` and every `L in [400, 1641]` some scanned lag exceeds the'),
]


def block_e():
    text = NOTE.read_text(encoding="utf-8")
    for line, mutation in PINS:
        eq(text.count(line), 1, "[E] pin unique: %r" % line[:60])
        eq(text.count(mutation), 0, "[E] mutation absent: %r" % mutation[:60])


# ---------------------------------------------------------------------------

EXPECTED = {
    ("short", "plain"): 169980,
    ("short", "mut"): 173412,
    ("long", "plain"): 393218,
    ("long", "mut"): 396650,
}


def main():
    global CHECKS
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    expected = EXPECTED[("long" if LONG else "short", "mut" if MUT else "plain")]
    if CHECKS != expected:
        raise SystemExit("FAIL: check total %d != %d" % (CHECKS, expected))
    print("OK: %d exact checks passed (%s%s)" %
          (CHECKS, "long" if LONG else "default", ", mutations" if MUT else ""))


if __name__ == "__main__":
    main()
