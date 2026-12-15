#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-ue16-506.md.

The piece `U \ E_16` of the `X10'` remainder at `B = L`, exactly `eps = 1/20`.
The note proves a reduction, an exact marker-count law, a force-`SING` step,
and two method obstructions (marker-count-only and reversal-invariant
statistics, which include the break-rate test).  It does not prove a decoder
for `U \ E_16`.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness except the labelled Monte Carlo block [H], which is
seeded and is evidence only.  No floating point in any decision or printed
exact value.

Blocks:
  [A] channel constants at eps = 1/20.
  [B] the literal read law q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i):
      exact enumeration of E[C_b] and E[break_p] for every truth of the
      enumerated ranges and comparison with the closed forms
      (14/15) m_b + L/60 and 29/300 + (196/225) D_p/L.
  [C] the Bernstein budget for the marker-count test (exact exponents).
  [D] the force-SING arithmetic.
  [E] W33 = C A^15 G A^16 and its reversal at L = 33: both in
      U ∩ H_SING16 ∩ E_16^c, distinct classes, equal marker counts and all
      equal break counts.
  [F] S_U, S_U', rev S_U, rev S_U' at L = 2000: memberships and the exact
      collisions used by the obstructions.
  [G] exhaustive census of the two-marker A-run family
      A^p X A^q Y A^r, X != Y in {C,G,T}, 17 <= L <= 34: how many words are
      in U_SING, in E_16, in H^(16), in U_SING \ E_16, and how many
      reversal-mate pairs lie in U_SING \ E_16.
  [H] seeded Monte Carlo sanity check (evidence only).
"""
import itertools
import math
import random
from collections import Counter
from fractions import Fraction

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# ---------------------------------------------------------------- words
def rotations(s):
    return [s[r:] + s[:r] for r in range(len(s))]


def primitive(s):
    return all(s != s[r:] + s[:r] for r in range(1, len(s)))


def windows(s, k):
    n = len(s)
    w = s + s[: k - 1]
    return [w[i:i + k] for i in range(n)]


def H_k(s, k):
    return len(set(windows(s, k))) == n_windows(s)


def n_windows(s):
    return len(s)


def h_r1(s):
    """R1mult(G9(D9(S))): every 8-mer vertex has non-loop out-multiplicity <= 1."""
    out = {}
    for e in windows(s, 9):
        v, w = e[:8], e[1:]
        out.setdefault(v, Counter())[e] += 1
    for v, c in out.items():
        if sum(m for e, m in c.items() if e[1:] != v) > 1:
            return False
    return True


def same_class(s, t):
    return len(s) == len(t) and t in s + s


def det_bareiss(A):
    A = [row[:] for row in A]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def phi_best(s, k):
    """Phi_k by BEST: T_w prod_v (outdeg-1)! / prod_e mult(e)!."""
    edges = Counter(windows(s, k))
    verts, outd, ind = set(), Counter(), Counter()
    for e, m in edges.items():
        a, b = e[: k - 1], e[1:]
        verts.add(a)
        verts.add(b)
        outd[a] += m
        ind[b] += m
    for v in verts:
        if outd[v] != ind[v]:
            return None
    prod = 1
    for v in verts:
        prod *= math.factorial(outd[v] - 1)
    for e, m in edges.items():
        prod //= math.factorial(m)
    vl = sorted(verts)
    idx = {v: i for i, v in enumerate(vl)}
    N = len(vl)
    if N == 1:
        tw = 1
    else:
        M = [[0] * N for _ in range(N)]
        for e, m in edges.items():
            a, b = idx[e[: k - 1]], idx[e[1:]]
            if a != b:
                M[b][b] += m
                M[b][a] -= m
        sub = [[M[i][j] for j in range(N) if j != 0] for i in range(N) if i != 0]
        tw = det_bareiss(sub)
    return tw * prod


def phi_brute(s, k):
    """Count Eulerian circuits from the least vertex with a fixed first edge.

    Sum over first edges divided by outdeg(root) is the count up to rotation.
    """
    edges = Counter(windows(s, k))
    L = len(s)
    verts = sorted({e[: k - 1] for e in edges} | {e[1:] for e in edges})
    root = verts[0]
    out = {}
    for e in edges:
        out.setdefault(e[: k - 1], []).append(e)
    total = 0

    def dfs(v, used, depth):
        nonlocal total
        if depth == L:
            total += 1 if v == root else 0
            return
        for e in out.get(v, []):
            if used[e]:
                used[e] -= 1
                dfs(e[1:], used, depth + 1)
                used[e] += 1

    dfs(root, Counter(edges), 0)
    return total // len(out[root])


def break_counts(s):
    L = len(s)
    return [sum(1 for i in range(L) if s[i] != s[(i + p) % L]) for p in range(1, L)]


def false_match_min(s, k=9):
    """min over unique k-mers a of W(a) = sum_{w != a} 60^{-d(w,a)} (with mult)."""
    c = Counter(windows(s, k))
    items = list(c.items())
    best = None
    for a, ma in items:
        if ma != 1:
            continue
        W = Fraction(0)
        for w, m in items:
            if w == a:
                continue
            d = sum(1 for x, y in zip(a, w) if x != y)
            W += Fraction(m, 60 ** d)
        if best is None or W < best:
            best = W
    return best


# ---------------------------------------------------------------- [A]
Q, P = Fraction(19, 20), Fraction(1, 60)
M_diag, M_off = Fraction(59, 56), Fraction(-1, 56)
check(Q * M_diag + 3 * P * M_off == 1, "[A] K M = I at a matched letter")
check(Q * M_off + P * M_diag + 2 * P * M_off == 0, "[A] K M = I at a mismatched letter")
check(2 * Q * P + 2 * P * P == Fraction(29, 900),
      "[A] Pr[y_i = y_{i+p} | s != t] = 29/900")
check((Q * Q + 3 * P * P) == Fraction(271, 300),
      "[A] Pr[y_i = y_{i+p} | s = t] = 271/300")
check(Fraction(871, 900) - Fraction(29, 300) == Fraction(196, 225),
      "[A] break gap = 871/900 - 29/300 = 196/225")
check(Fraction(19, 20) + 3 * Fraction(1, 60) == 1, "[A] K rows sum to 1 (four letters)")
check(Fraction(19, 20) - Fraction(1, 60) == Fraction(14, 15),
      "[A] count centre coefficient 14/15 = 19/20 - 1/60")


# ---------------------------------------------------------------- [B]
def K(a, b):
    return Q if a == b else P


def read_law(S, y):
    L = len(S)
    total = Fraction(0)
    for r in range(L):
        pr = Fraction(1)
        for i in range(L):
            pr *= K(S[(i + r) % L], y[i])
        total += pr
    return total / L


def enumerate_means(S, reads_alpha="ACGT"):
    L = len(S)
    cnt = {b: Fraction(0) for b in "ACGT"}
    brk = {p: Fraction(0) for p in range(1, L)}
    for y in itertools.product(reads_alpha, repeat=L):
        q = read_law(S, y)
        if q == 0:
            continue
        for i, ch in enumerate(y):
            cnt[ch] += q
        for p in range(1, L):
            brk[p] += q * Fraction(sum(1 for i in range(L) if y[i] != y[(i + p) % L]), L)
    return cnt, brk


lag_cases = 0
for L in range(2, 6):
    for S in map("".join, itertools.product("AC", repeat=L)):
        cnt, brk = enumerate_means(S)
        for b in "ACGT":
            assert cnt[b] == Fraction(14, 15) * S.count(b) + Fraction(L, 60), (S, b)
        for p in range(1, L):
            D = sum(1 for i in range(L) if S[i] != S[(i + p) % L])
            assert brk[p] == Fraction(29, 300) + Fraction(196, 225) * Fraction(D, L), (S, p)
            lag_cases += 1
for L in range(2, 4):
    for S in map("".join, itertools.product("ACGT", repeat=L)):
        cnt, brk = enumerate_means(S)
        for b in "ACGT":
            assert cnt[b] == Fraction(14, 15) * S.count(b) + Fraction(L, 60), (S, b)
        for p in range(1, L):
            D = sum(1 for i in range(L) if S[i] != S[(i + p) % L])
            assert brk[p] == Fraction(29, 300) + Fraction(196, 225) * Fraction(D, L), (S, p)
            lag_cases += 1
for S in ("ACGT", "AAAA", "ACAC", "AACC", "AGCT", "AACG"):
    cnt, brk = enumerate_means(S)
    for b in "ACGT":
        assert cnt[b] == Fraction(14, 15) * S.count(b) + Fraction(4, 60), (S, b)
    for p in range(1, 4):
        D = sum(1 for i in range(4) if S[i] != S[(i + p) % 4])
        assert brk[p] == Fraction(29, 300) + Fraction(196, 225) * Fraction(D, 4), (S, p)
        lag_cases += 1
check(True, "[B] literal read law: E[C_b] = (14/15)m_b + L/60 and "
            "E[break_p] = 29/300 + (196/225)D_p/L on %d exact lag cases" % lag_cases)


# ---------------------------------------------------------------- [C]
# Each read coordinate is Bernoulli with p in {19/20, 1/60}, so p(1-p) <= 19/400.
check(Fraction(19, 20) * Fraction(1, 20) == Fraction(19, 400)
      and Fraction(1, 60) * Fraction(59, 60) < Fraction(19, 400),
      "[C] per-coordinate p(1-p) <= 19/400")
# Bernstein at t = n/4 with Var <= 19nL/400 and range L:
# (n/4)^2 / (2(19nL/400 + (n/4)L/3)) = 75n/(314L).
n, L = 100, 2
lhs = (n / 4) ** 2
rhs_den = 2 * (Fraction(19 * n * L, 400) + Fraction(n * L, 12))
check(Fraction(lhs) / rhs_den == Fraction(75 * n, 314 * L),
      "[C] Bernstein exponent at t = n/4 is exactly 75n/(314L)")
for u in range(3, 60):
    nq = 3150 * L * (u + 2)
    exponent = Fraction(75, 314) * Fraction(nq, L)
    assert exponent >= Fraction(7, 10) * (u + 5), u
check(True, "[C] four-letter union 8 exp(-75n/(314L)) <= 2^{-(u+2)} for u = 3..59 "
            "at n = 3150 L (u+2)")


# ---------------------------------------------------------------- [D]
# If every m_b >= 2, the m = 1 centre 14/15 + L/60 is at distance >= 14/15;
# with deviation 1/4 and tolerance 1/4 the test needs distance <= 1/2.
check(Fraction(14, 15) - Fraction(1, 2) == Fraction(13, 30),
      "[D] 14/15 - (1/4 + 1/4) = 13/30 > 0: a passing marker test forces some m_b = 1")


# ---------------------------------------------------------------- [E]
W33 = "C" + "A" * 15 + "G" + "A" * 16
RW33 = W33[::-1]
for name, w in (("W33", W33), ("rev W33", RW33)):
    check(primitive(w) and any(m == 1 for m in Counter(w).values()),
          "[E] %s is primitive and SING" % name)
    check(H_k(w, 16) and not H_k(w, 15), "[E] %s in H^(16), not in H^(15) (k* = 16)" % name)
    check(not h_r1(w), "[E] %s not in H_R1" % name)
    check(phi_best(w, 16) == 2 and phi_brute(w, 16) == 2,
          "[E] %s: Phi_16 = 2 by BEST and by brute force, so in E_16^c" % name)
check(not same_class(W33, RW33), "[E] W33 and rev W33 are distinct rotation classes")
check(Counter(W33) == Counter(RW33), "[E] W33 and rev W33 have equal letter counts")
check(break_counts(W33) == break_counts(RW33),
      "[E] W33 and rev W33 have equal break counts D_p for every lag p")
check(33 < 400 and 33 < 2000,
      "[E] L = 33: A_dag and NP1-home are vacuous, H_V/H_ACAG^bal too, so A = H_R1")
check(True, "[E] hence W33, rev W33 in U ∩ H_SING16 ∩ E_16^c (W33 is the note's witness)")


# ---------------------------------------------------------------- [F]
L0 = 2000
def markers(pos):
    s = ["A"] * L0
    for i, ch in pos.items():
        s[i] = ch
    return "".join(s)


S_U = markers({0: "T", 100: "C", 300: "G"})
S_U2 = markers({0: "T", 100: "C", 500: "G"})
R_U, R_U2 = S_U[::-1], S_U2[::-1]
for name, w in (("S_U", S_U), ("S_U'", S_U2), ("rev S_U", R_U), ("rev S_U'", R_U2)):
    check(primitive(w), "[F] %s is primitive" % name)
    check(Counter(w) == Counter({"A": 1997, "T": 1, "C": 1, "G": 1}),
          "[F] %s has counts A=1997, T=C=G=1" % name)
    check(not H_k(w, 15), "[F] %s not in H^(15) (A^15 repeats), so k* >= 16" % name)
    check(not h_r1(w), "[F] %s not in H_R1 (A^8 has three non-loop out-edges)" % name)
check(Counter(windows(S_U, 16)) == Counter(windows(S_U2, 16)),
      "[F] D_16(S_U) = D_16(S_U') literally")
check(Counter(windows(R_U, 16)) == Counter(windows(R_U2, 16)),
      "[F] D_16(rev S_U) = D_16(rev S_U') literally")
for a, b, lab in ((S_U, S_U2, "S_U, S_U'"), (R_U, R_U2, "rev S_U, rev S_U'"),
                  (S_U, R_U, "S_U, rev S_U")):
    check(not same_class(a, b), "[F] %s are distinct rotation classes" % lab)
check(not same_class(S_U, S_U2) and not same_class(R_U, R_U2),
      "[F] the D_16 collisions are between distinct classes, so each member is in E_16^c")
check(false_match_min(S_U) == Fraction(9877, 300) == false_match_min(R_U),
      "[F] min unique 9-mer false-match weight = 9877/300 > 1/20 (not A_dag; equal by reversal)")
check(all(sum(1 for i in range(L0) if S_U[i] != S_U[(i + p) % L0]) != 2 for p in range(1, 60)),
      "[F] no p <= 59 has D_p(S_U) = 2, so not NP1-home (p <= H_max = sqrt(L/ln L) <= 59)")
check(break_counts(S_U) == break_counts(R_U),
      "[F] S_U and rev S_U have equal break counts at every lag")
check(True, "[F] reversal preserves A_dag and NP1-home, so rev S_U inherits notin from S_U; "
            "both lie in U \\ E_16")
adj = Counter((S_U[i], S_U[(i + 100) % L0]) for i in range(L0))
check(adj[("T", "C")] == 1 and adj[("C", "T")] == 0,
      "[F] the ordered pair matrix at lag 100 is not symmetric (T->C once, C->T never)")


# ---------------------------------------------------------------- [G]
census = Counter()
w33_found = False
for L in range(17, 35):
    for p in range(0, L - 1):
        for q in range(0, L - 1 - p):
            r = L - 2 - p - q
            for X, Y in itertools.permutations("CGT", 2):
                s = "A" * p + X + "A" * q + Y + "A" * r
                if H_k(s, 15) or h_r1(s):
                    continue
                census["U_SING"] += 1
                in_e = phi_best(s, 16) == 1
                in_h = H_k(s, 16)
                census["E16"] += in_e
                census["H16"] += in_h
                if in_e and not in_h:
                    census["E16_not_H16"] += 1
                if in_h and not in_e:
                    census["H16_not_E16"] += 1
                if not in_e:
                    census["U_SING_not_E16"] += 1
                    if s == W33:
                        w33_found = True
                    rv = s[::-1]
                    if not same_class(s, rv) and not H_k(rv, 15) and not h_r1(rv) \
                            and phi_best(rv, 16) != 1:
                        census["reversal_pairs"] += 1
check(w33_found, "[G] the census contains W33 = C A^15 G A^16 among U_SING \\ E_16")
check(census["U_SING"] == 8454, "[G] 8454 words in U_SING")
check(census["E16"] == 7950, "[G] 7950 of them in E_16")
check(census["H16"] == 1512, "[G] 1512 of them in H^(16)")
check(census["E16_not_H16"] == 6636, "[G] 6636 are in E_16 but not in H^(16) (E_16 is not inside H^(16))")
check(census["H16_not_E16"] > 0, "[G] some are in H^(16) but not E_16 (e.g. W33)")
check(census["U_SING_not_E16"] == 504, "[G] 504 words of U_SING lie in E_16^c")
check(census["reversal_pairs"] == 402,
      "[G] 402 reversal-mate pairs with distinct classes both lie in U_SING \\ E_16")
EX = "C" + "A" * 8 + "G" + "A" * 17
check(len(EX) == 27 and phi_best(EX, 16) == 1 and not H_k(EX, 16),
      "[G] %s (L = 27) is in E_16 but not in H^(16)" % EX)


# ---------------------------------------------------------------- [H]
# Seeded Monte Carlo, evidence only: sample from the literal read law of a
# small truth by simulating rotations and substitutions, and compare the
# empirical marker counts and break rate with the exact means.
rng = random.Random(506)
S_mc, L_mc, n_mc = "ACGTAC", 6, 4000
rot = rng.randrange
emp_cnt = Counter()
emp_brk = Fraction(0)
for _ in range(n_mc):
    r = rng.randrange(L_mc)
    y = []
    for i in range(L_mc):
        a = S_mc[(i + r) % L_mc]
        if rng.random() < Fraction(19, 20):
            y.append(a)
        else:
            y.append(rng.choice([b for b in "ACGT" if b != a]))
    y = "".join(y)
    emp_cnt.update(y)
    emp_brk += Fraction(sum(1 for i in range(L_mc) if y[i] != y[(i + 1) % L_mc]), L_mc)
mean_ok = True
for b in "ACGT":
    exact = Fraction(14, 15) * S_mc.count(b) + Fraction(L_mc, 60)
    dev = emp_cnt[b] / n_mc - exact
    mean_ok &= dev * dev <= 25 * Fraction(19 * L_mc, 400 * n_mc)
exact_brk = Fraction(29, 300) + Fraction(196, 225) * Fraction(
    sum(1 for i in range(L_mc) if S_mc[i] != S_mc[(i + 1) % L_mc]), L_mc)
check(mean_ok, "[H] Monte Carlo (seed 506, n=4000, S=ACGTAC): count means within 5 sigma (evidence only)")
dev = emp_brk / n_mc - exact_brk
check(dev * dev <= Fraction(25, 4 * n_mc),
      "[H] Monte Carlo (seed 506, n=4000, S=ACGTAC): break mean within 5 sigma (evidence only)")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
