#!/usr/bin/env python3
"""Independent audit checker for x10-r1-gap-fix-506.md (Lemma GAP-R).

Written from the definitions in the merged notes; shares no code with the
branch verifier verify_506_x10_r1_gap_fix.py.  Exact integers/Fractions only,
no floating point in any decision, no randomness.

Conventions (x10-r1-bounded-506.md Sections 2-3, x10-r1-argmax-506.md
Section 2, x10-cand3rest-506.md Section 3):
  C_S = {0, x, x+a0} mod L is the C-set of an R1 (3C) truth with cyclic
        gaps (x, a0, c0), c0 = L-x-a0;
  N_pair(d) = #{(p,q) in C_S^2 : p != q, q-p = d mod L}   (ordered pairs);
  P(a) = N_pair(a) + N_pair(x+a)  for a in A_x = Z_L \\ {0, -x};
  pairsum_J = sum_{a in J} P(a),  N_3(J) = sum_{a in J} N_3(a);
  E X_J = common + y0 d0^2 pairsum_J/|J| + d0^3 N_3(J)/|J|;
  gap_J = E X_{J*} - E X_J.

What this checker tests (independently of the branch verifier):
  [A] exact arithmetic of all three cases for b_max = 1..20000, including
      the equivalences "crude >= 3/5 iff b_max <= 2" and "crude > 0 iff
      b_max <= 9", the exact values 8428/40500 and 343/2250, and the
      monotone pair-mass inequality for every b_max >= 4;
  [B] exhaustive small-L combinatorial facts over ALL primitive three-C
      truths with x < a0, c0 and 2x < L: sum N_pair = 6, N_pair <= 2,
      P(a) <= 6, N_3 <= 1, and N_3(a) = 1 iff a = a0 on A_x; records the
      degenerate cases where the last equivalence needs x < a0, c0 and
      2x < L (so the scope separation is load-bearing);
  [C] exhaustive small-L GAP-R: exact gap_J (including N_3 terms) against
      (3/5)/b_max and against each case bound of the note, for every
      competitor and every b with M >= 2;
  [D] the same on an independent large-L census in the actual setting
      (L > L1, x <= B0, a0, c0 > B0, b_max <= b), with a different
      partition convention from the branch verifier (large classes last);
  [E] boundary realization: (b_max,b_min) = (2,1),(2,2),(3,2),(3,3),
      (4,3),(4,4) actually occur, and each is checked by the case that
      owns it;
  [F] the merged proof's intermediate pairsum_J <= 6 fails somewhere
      (the proof, not the statement, is what was broken).
"""
from fractions import Fraction as F

B0 = 2000
L1 = 5000
y0 = F(1, 60)
x0 = F(19, 20)
d0 = x0 - y0
d02 = d0 * d0
d03 = d02 * d0
checks = 0


def ok(cond, label):
    global checks
    if not cond:
        raise AssertionError("FAILED: " + label)
    checks += 1


# ------------------------------------------------------------------ word model
def c_set(L, x, a0):
    return frozenset({0, x % L, (x + a0) % L})


def primitive(C, L):
    C = set(C)
    return all({(c + t) % L for c in C} != C for t in range(1, L))


def pair_counts(L, C):
    """N_pair(d) for every directed distance d."""
    out = [0] * L
    for p in C:
        for q in C:
            if p != q:
                out[(q - p) % L] += 1
    return out


def triple_count(L, x, a, C):
    """N_3({0,x,x+a}) = #{t : {t,t+x,t+x+a} subset C} (distinct offsets)."""
    C = set(C)
    return sum(1 for t in range(L)
               if t % L in C and (t + x) % L in C and (t + x + a) % L in C)


def partition(L, x, b):
    """Balanced consecutive partition of A_x; larger classes placed LAST
    (the branch verifier interleaves them -- the size multiset is the same)."""
    A = [a for a in range(L) if a != 0 and a != (-x) % L]
    n = len(A)
    M = (n + b - 1) // b
    base, r = divmod(n, M)
    sizes = [base] * (M - r) + [base + 1] * r
    out, i = [], 0
    for s in sizes:
        out.append(A[i:i + s])
        i += s
    return out


def class_data(L, x, a0, b, P=None, n3=None):
    if P is None:
        C = c_set(L, x, a0)
        npd = pair_counts(L, C)
        P = [npd[a] + npd[(x + a) % L] for a in range(L)]
    if n3 is None:
        C = c_set(L, x, a0)
        n3 = [triple_count(L, x, a, C) for a in range(L)]
    classes = partition(L, x, b)
    js = next(i for i, J in enumerate(classes) if a0 in J)
    bstar = len(classes[js])
    bmax = max(len(J) for J in classes)
    bmin = min(len(J) for J in classes)
    ps = [sum(P[a] for a in J) for J in classes]
    n3s = [sum(n3[a] for a in J) for J in classes]
    return classes, js, bstar, bmax, bmin, ps, n3s


def gap(ps, n3s, js, bstar, i, bJ):
    return (y0 * d02 * (F(ps[js], bstar) - F(ps[i], bJ))
            + d03 * (F(n3s[js], bstar) - F(n3s[i], bJ)))


def check_instance(L, x, a0, b, P=None, n3=None):
    """Check every competitor of one (truth, anchor, class size) instance."""
    global checks
    classes, js, bstar, bmax, bmin, ps, n3s = class_data(L, x, a0, b, P, n3)
    ok(bmax <= b, f"b_max <= b (L={L},x={x},a0={a0},b={b})")
    ok(ps[js] >= 2, f"pairsum_J* >= 2 (L={L},x={x},a0={a0},b={b})")
    ok(max(ps) <= 12, f"pairsum_J <= 12 (L={L},x={x},a0={a0},b={b})")
    worst = None
    for i, J in enumerate(classes):
        if i == js:
            continue
        g = gap(ps, n3s, js, bstar, i, len(J))
        need = F(3, 5) / bmax
        ok(g >= need, f"GAP-R (L={L},x={x},a0={a0},b={b},i={i}): {g} >= {need}")
        if worst is None or g < worst:
            worst = g
        if bmax <= 2:
            ok(g >= d03 / bmax - 6 * y0 * d02,
               f"crude case (L={L},x={x},a0={a0},b={b})")
        elif bmax == 3:
            ok(bmin >= 2, f"b_min >= 2 at b_max = 3 (L={L},b={b})")
            ok(ps[i] <= 10, f"pairsum_J <= 10 at b_max = 3 (L={L},b={b})")
            ok(g >= (d03 - 13 * y0 * d02) / 3,
               f"b_max = 3 overlap bound (L={L},x={x},a0={a0},b={b})")
        else:
            ok(bmin >= bmax - 1, f"b_min >= b_max-1 (L={L},b={b})")
            ok(g >= (d03 + 2 * y0 * d02) / bmax - 12 * y0 * d02 / (bmin),
               f"b_max >= 4 pair-mass bound (L={L},x={x},a0={a0},b={b})")
    return bmax, bmin, worst, max(ps)


# ------------------------------------------------------------------------ [A]
def arithmetic():
    ok(d0 == F(14, 15), "d0 = 14/15")
    ok(d03 == F(2744, 3375), "d0^3 = 2744/3375")
    ok(d03 - 6 * y0 * d02 == F(98, 135), "crude at b_max=1 = 98/135")
    ok(d03 / 2 - 6 * y0 * d02 == F(1078, 3375), "crude at b_max=2 = 1078/3375")
    for b in range(1, 20001):
        crude = d03 - 6 * y0 * d02 * b
        ok((crude >= F(3, 5)) == (b <= 2),
           f"crude >= 3/5 iff b <= 2 (b={b})")
        ok((crude > 0) == (b <= 9), f"crude > 0 iff b <= 9 (b={b})")
    mid = (d03 - 13 * y0 * d02) / 3
    ok(mid == F(8428, 40500), "(d0^3-13 y0 d0^2)/3 = 8428/40500")
    ok(mid >= F(1, 5), "8428/40500 >= 1/5")
    ok(F(1, 5) == F(3, 5) / 3, "1/5 = (3/5)/3")
    tight = None
    for b in range(4, 20001):
        lb = (d03 + 2 * y0 * d02) / b - 12 * y0 * d02 / (b - 1)
        ok(lb >= F(3, 5) / b, f"pair-mass >= (3/5)/b (b={b})")
        # relative margin: lb/((3/5)/b) - 1; the absolute slack tends to 0
        # as b -> infinity, so the meaningful tightness is the ratio.
        ratio = lb / (F(3, 5) / b)
        if tight is None or ratio < tight[1]:
            tight = (b, ratio)
    ok(tight[0] == 4, "pair-mass relative margin is smallest at b_max = 4")
    ok((d03 + 2 * y0 * d02) / 4 - 12 * y0 * d02 / 3 == F(343, 2250),
       "pair-mass at b_max=4, b_min=3 is 343/2250")
    ok(F(343, 2250) >= F(3, 20), "343/2250 >= 3/20")
    return tight


# ----------------------------------------------------------------------- [B0]
def mean_formula():
    """Brute-force E[F_a] for tiny L against the imported mean formula
    E[F_a] = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(x) + y0 d0^2 P(a) + d0^3 N_3(a)."""
    x0 = F(19, 20)
    for L in range(4, 9):
        for x in range(1, L):
            for a0 in range(1, L):
                C = c_set(L, x, a0)
                if len(C) != 3:
                    continue
                npd = pair_counts(L, C)
                n3 = [triple_count(L, x, a, C) for a in range(L)]
                common = L * y0 ** 3 + 9 * y0 ** 2 * d0 + y0 * d02 * npd[x % L]
                for a in range(L):
                    if a in (0, (-x) % L):
                        continue
                    exact = F(0)
                    for r in range(L):
                        prod = F(1)
                        for o in (0, x, (x + a) % L):
                            prod *= x0 if (r + o) % L in C else y0
                        exact += prod
                    formula = (common + y0 * d02 * (npd[a] + npd[(x + a) % L])
                               + d03 * n3[a])
                    ok(exact == formula,
                       f"mean formula (L={L},x={x},a0={a0},a={a})")


# ------------------------------------------------------------------------ [B]
def combinatorial():
    seen = 0
    degenerate = []
    for L in range(7, 37):
        for x in range(1, L):
            for a0 in range(1, L):
                c0 = L - x - a0
                if c0 <= 0:
                    continue
                C = c_set(L, x, a0)
                if len(C) != 3 or not primitive(C, L):
                    continue
                seen += 1
                npd = pair_counts(L, C)
                ok(sum(npd) == 6, f"sum N_pair = 6 (L={L},x={x},a0={a0})")
                ok(max(npd) <= 2, f"N_pair <= 2 (L={L},x={x},a0={a0})")
                for a in range(L):
                    if a in (0, (-x) % L):
                        continue
                    ok(npd[a] + npd[(x + a) % L] <= 6,
                       f"P(a) <= 6 (L={L},x={x},a0={a0},a={a})")
                n3 = {a: triple_count(L, x, a, C)
                      for a in range(L) if a not in (0, (-x) % L)}
                ok(max(n3.values()) <= 1,
                   f"N_3 <= 1 (L={L},x={x},a0={a0})")
                ones = {a for a, v in n3.items() if v == 1}
                if x < a0 and x < c0 and 2 * x < L:
                    ok(ones == {a0},
                       f"N_3(a)=1 iff a=a0 on A_x (L={L},x={x},a0={a0})")
                elif ones != {a0}:
                    degenerate.append((L, x, a0, sorted(ones)))
    ok(len(degenerate) > 0,
       "the N_3 equivalence genuinely needs x < a0, c0 and 2x < L")
    return seen, degenerate


# --------------------------------------------------------------------- [C]/[D]
def gap_census():
    global checks
    boundary = {}
    proof_fail = 0
    instances = 0
    # [C] exhaustive small L under the weaker hypotheses the proof uses.
    for L in range(7, 23):
        for x in range(1, L // 2):
            for a0 in range(1, L):
                c0 = L - x - a0
                if not (a0 > x and c0 > x):
                    continue
                C = c_set(L, x, a0)
                if len(C) != 3 or not primitive(C, L):
                    continue
                npd = pair_counts(L, C)
                if any(npd[d] + npd[(x + d) % L] > 6
                       for d in range(L) if d not in (0, (-x) % L)):
                    continue
                P = [npd[a] + npd[(x + a) % L] for a in range(L)]
                n3 = [triple_count(L, x, a, C) for a in range(L)]
                for b in range(1, L - 2):
                    bm, bn, _, mp = check_instance(L, x, a0, b, P, n3)
                    if mp > 6:
                        proof_fail += 1
                    boundary[(bm, bn)] = boundary.get((bm, bn), 0) + 1
                    instances += 1
    # [D] independent large-L census in the actual setting.
    for L in (2029, 4337, 5006, 10009):
        for x in (1, 3, 13, 1999):
            for a0 in (2001, 4999):
                c0 = L - x - a0
                if not (a0 > B0 and c0 > B0):
                    continue
                C = c_set(L, x, a0)
                ok(len(C) == 3 and primitive(C, L),
                   f"R1 truth is primitive with three C (L={L},x={x},a0={a0})")
                npd = pair_counts(L, C)
                P = [npd[a] + npd[(x + a) % L] for a in range(L)]
                n3 = [triple_count(L, x, a, C) for a in range(L)]
                for b in (2, 3, 4, 5, 7, 9, 10, 17, 33, 100, 999):
                    bm, bn, _, mp = check_instance(L, x, a0, b, P, n3)
                    if mp > 6:
                        proof_fail += 1
                    boundary[(bm, bn)] = boundary.get((bm, bn), 0) + 1
                    instances += 1
    # [E] boundary realization.
    for key in ((2, 1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4)):
        ok(boundary.get(key, 0) > 0,
           f"boundary (b_max,b_min)={key} is realized and checked")
    # [F] the merged proof's sum bound fails on some class.
    ok(proof_fail > 0,
       "merged proof's intermediate pairsum_J <= 6 fails somewhere")
    return instances, boundary, proof_fail


def main():
    tight = arithmetic()
    mean_formula()
    seen, degenerate = combinatorial()
    instances, boundary, proof_fail = gap_census()
    print(f"independent gap-fix audit checker: {checks} exact checks passed")
    print(f"  [A] arithmetic b_max = 1..20000; thinnest pair-mass slack at "
          f"b_max={tight[0]}: {tight[1]}")
    print(f"  [B] {seen} primitive small-L three-C truths; "
          f"{len(degenerate)} degenerate N_3 cases outside the scope "
          f"separation (first: {degenerate[0] if degenerate else None})")
    print(f"  [C]/[D] {instances} class-rich instances; "
          f"{proof_fail} with a class carrying pairsum_J > 6")
    print("  [E] boundary sizes realized: " +
          ", ".join(f"{k}:{boundary[k]}" for k in sorted(boundary)))


if __name__ == "__main__":
    main()
