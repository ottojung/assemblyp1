#!/usr/bin/env python3
"""Independent reviewer's finite verifier for the guard-lag review (#506 M3).

Exact integer / Fraction arithmetic only; no randomness; no floating point
in any decision.  This is the reviewer's own recomputation, written from the
definitions, not a copy of verify_506_guard_q_reduction.py.

Read model (AssemblyP1/NoisyReadModel.lean, AssemblyP1/SourceFaithfulIs.lean):
  baseChannel eps x y = if x = y then 1-eps else eps/3
  readChannel eps x y = prod_i baseChannel eps (x i) (y i)
  readLaw S L        = (1/|S|) sum_t delta_{S.window L t}
  noisy5Law S L      = transform (1/20) (readLaw S L)
where S.window L t is the contiguous circular window of length L at start t.

Checks
  [A]  the rotation lag identity of Noisy5BLGuardLag.lagGenome_cyclic /
       lagRead_rotate / hlag_of_rotate, exhaustively over DNA words L=2..4
       (and binary L=5..7, ternary L=2..4), every rotation, every lag
       t=1..L-1 and every ordered letter pair -- at h = L.
  [B]  the AACC/ACAC counterexample to hlag from letter counts alone:
       equal counts, not a rotation, exact failing-coordinate counts, and
       the hand-computed anchor R_g(1;A,C) = 1/2, R_S(3;C,A) = 1/4.
  [C]  the (Q) reduction arithmetic exactly: ||q_i||^2 = 271/300,
       E[Z*] = 29L/300 at h = L, the Chebyshev chain to G/(49(u+2)),
       G/(49(u+2)) <= 1/4 iff 2 <= 25u, and the median union bound.
  [D]  Var(Z*) <= L^2/2 at h = L by exact enumeration over the read law
       (all binary truths L=2..6, all DNA truths L=2..3), and the note's
       claimed explicit bound 0.106 L + 0.0217 L^2, which is refuted.
"""
from fractions import Fraction
from itertools import product
from math import comb

DNA = "ACGT"
# read weight: p(y) = W(y) / (h * 60^L), W(y) = sum_t 19^m 3^m
# (a match contributes 19/20 = 57/60, a mismatch 1/60)
BASE = 60


def window(S, L, t):
    h = len(S)
    return "".join(S[(t + i) % h] for i in range(L))


def read_weight(S, L, y):
    """h * 60^L * noisy5Law S L y, exact integer."""
    h = len(S)
    w = 0
    for t in range(h):
        m = sum(1 for i in range(L) if S[(t + i) % h] == y[i])
        w += 19 ** m * 3 ** m
    return w


def noisy_law_frac(S, L):
    """Exact Fraction law (used only for the self-test at small L)."""
    h = len(S)
    d = {}
    for y in map("".join, product(DNA, repeat=L)):
        d[y] = Fraction(read_weight(S, L, y), h * BASE ** L)
    return d


def cyclic_lag(word, t, a, b):
    h = len(word)
    return Fraction(sum(1 for i in range(h)
                        if word[i] == a and word[(i + t) % h] == b), h)


def rotations(word):
    h = len(word)
    return [word[d:] + word[:d] for d in range(h)]


# ---------------------------------------------------------------- [A]
def check_lag_identity():
    ok = True
    cases = 0
    words = []
    for L in range(2, 5):
        words += ["".join(w) for w in product(DNA, repeat=L)]
    for L in range(5, 8):
        words += ["".join(w) for w in product("AC", repeat=L)]
    for L in range(2, 5):
        words += ["".join(w) for w in product("ACG", repeat=L)]
    for S in words:
        L = len(S)
        for g in rotations(S):
            for t in range(1, L):
                for a in DNA:
                    for b in DNA:
                        cases += 1
                        # hlag: lagRead g t b a = lagGenome S (L-t) a b
                        if cyclic_lag(g, t, b, a) != cyclic_lag(S, L - t, a, b):
                            ok = False
    print(f"[{'ok' if ok else 'FAIL'}] [A] hlag for every rotation pair "
          f"({cases} coordinates, DNA L=2..4, binary L=5..7, ternary L=2..4)")
    return ok


# ---------------------------------------------------------------- [B]
def check_counterexample():
    S, g, L = "AACC", "ACAC", 4
    counts_eq = all(S.count(c) == g.count(c) for c in DNA)
    is_rot = g in rotations(S)
    total = fails = 0
    total_ac = fails_ac = 0
    for t in range(1, L):
        for a in DNA:
            for b in DNA:
                total += 1
                if cyclic_lag(g, t, b, a) != cyclic_lag(S, L - t, a, b):
                    fails += 1
                    if a in "AC" and b in "AC":
                        fails_ac += 1
                if a in "AC" and b in "AC":
                    total_ac += 1
    hand = (cyclic_lag(g, 1, "A", "C"), cyclic_lag(S, 3, "C", "A"))
    ok = counts_eq and not is_rot and fails > 0 and hand[0] != hand[1]
    print(f"[{'ok' if ok else 'FAIL'}] [B] S=AACC g=ACAC: counts equal, not a "
          f"rotation; {fails}/{total} lag coordinates fail "
          f"({fails_ac}/{total_ac} over a,b in {{A,C}}); "
          f"R_g(1;A,C)={hand[0]} != R_S(3;C,A)={hand[1]}")
    return ok


# ---------------------------------------------------------------- [C]
def check_Q_arithmetic():
    ok = True
    # ||q_i||^2 for one position of the 5% channel
    nrm = Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2
    ok &= nrm == Fraction(271, 300) and 1 - nrm == Fraction(29, 300)
    # Chebyshev: (L^2/2)/(n/(2G)) / (49 L^2 (u+2)/n) = G/(49(u+2))
    for u in range(3, 400):
        G = 6 * u + 25
        lhs = (Fraction(1, 2)) / Fraction(1, 2 * G) / (49 * (u + 2))
        ok &= lhs == Fraction(G, 49 * (u + 2))
        ok &= (Fraction(G, 49 * (u + 2)) <= Fraction(1, 4)) == (2 <= 25 * u)
    # median step with q = G/(49(u+2))
    worst = None
    for u in range(3, 201):
        G = 6 * u + 25
        k = G // 2 + 1
        lhs = comb(G, k) * Fraction(G, 49 * (u + 2)) ** k
        rhs = Fraction(1, 2 ** (u + 2))
        ok &= lhs <= rhs
        if worst is None or lhs / rhs > worst[0]:
            worst = (lhs / rhs, u)
    print(f"[{'ok' if ok else 'FAIL'}] [C] (Q) arithmetic: ||q||^2=271/300, "
          f"E[Z*]=29L/300, Chebyshev -> G/(49(u+2))<=1/4 (2<=25u), "
          f"median bound u=3..200 (tightest ratio {float(worst[0]):.2e} at u={worst[1]})")
    return ok


# ---------------------------------------------------------------- [D]
def moments_hL(S):
    """Exact (E[Z*], Var(Z*)) at h = L by integer enumeration."""
    L = len(S)
    assert L >= 1
    c = {a: S.count(a) for a in DNA}
    # mu_a = (56 c_a + L)/60 = E[X_a];  z(y) = Znum(y)/3600
    den = L * BASE ** L
    e1n = e2n = 0
    for y in map("".join, product(DNA, repeat=L)):
        W = read_weight(S, L, y)
        Znum = sum((60 * y.count(a) - 56 * c[a] - L) ** 2 for a in DNA)
        e1n += W * Znum
        e2n += W * Znum * Znum
    e1 = Fraction(e1n, 3600 * den)
    e2 = Fraction(e2n, 3600 ** 2 * den)
    return e1, e2 - e1 * e1


def check_Var():
    ok = True
    c1 = Fraction(29, 300) + Fraction(29, 300) ** 2
    c2 = 2 * (Fraction(29, 300) ** 2 + Fraction(19, 1200) * Fraction(29, 300))
    truths = []
    for L in range(2, 7):
        truths += ["".join(w) for w in product("AC", repeat=L)]
    for L in range(2, 4):
        truths += ["".join(w) for w in product(DNA, repeat=L)]
    rows = []
    for S in truths:
        L = len(S)
        e1, var = moments_hL(S)
        ok &= e1 == Fraction(29 * L, 300)
        ok &= var <= Fraction(L * L, 2)
        rows.append((L, S, var, var <= c1 * L + c2 * L * L))
    bad = [r for r in rows if not r[3]]
    worst = max(rows, key=lambda r: r[2] / Fraction(r[0] ** 2))
    print(f"[{'ok' if ok else 'FAIL'}] [D1] Var(Z*) <= L^2/2 for {len(rows)} truths "
          f"at h=L; max Var/L^2 = {float(worst[2] / Fraction(worst[0] ** 2)):.4f} "
          f"(L={worst[0]} S={worst[1]})")
    # the note's explicit bound is false; report the exact refuting instance
    L, S, var, _ = next(r for r in rows if not r[3])
    print(f"[note bound {float(c1):.6f} L + {float(c2):.6f} L^2 is FALSE] "
          f"L={L} S={S}: exact Var={float(var):.6f} > {float(c1 * L + c2 * L * L):.6f}")
    return ok


def self_test():
    """Cross-check the integer enumeration against a direct Fraction sum."""
    for S in ["AA", "AC", "AAC", "ACGT"]:
        L = len(S)
        law = noisy_law_frac(S, L)
        c = {a: S.count(a) for a in DNA}
        mu = {a: Fraction(56 * c[a] + L, 60) for a in DNA}
        e1 = e2 = Fraction(0)
        for y, p in law.items():
            X = {a: y.count(a) for a in DNA}
            z = sum((X[a] - mu[a]) ** 2 for a in DNA)
            e1 += p * z
            e2 += p * z * z
        e1i, vari = moments_hL(S)
        assert e1i == e1 and vari == e2 - e1 * e1, (S, e1, e1i)
    print("[ok] [self-test] integer enumeration equals direct Fraction sum")


if __name__ == "__main__":
    self_test()
    a = check_lag_identity()
    b = check_counterexample()
    c = check_Q_arithmetic()
    d = check_Var()
    if a and b and c and d:
        print("OK: all independent guard-lag review checks passed")
    else:
        raise SystemExit("FAIL")
