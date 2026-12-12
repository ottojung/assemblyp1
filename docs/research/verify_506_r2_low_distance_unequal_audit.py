#!/usr/bin/env python3
"""Independent verifier for the audit of r2-low-distance-unequal-506.md (#506).

Standard library only; exact int/Fraction arithmetic in every check;
no Monte Carlo; imports neither the audited verifier nor any shipped
verifier.  Re-derives from the definitions:

  A  the counterexample pair: lengths, letter counts, unique G, gcd,
     primitivity, and R2 membership (exact big-integer inequality at
     L = 400 plus the monotone induction factor);
  B  singleton own-length fibre by brute force over ALL words of length
     h at L = 3, 4 (not just de Bruijn degrees), plus the de Bruijn
     degrees at L = 400;
  C  the window-term identity Sum_T = Sum_S + 1 and the explicit
     Sum_S formula;
  D  the exact chi-square / variance bound at small L by full read
     enumeration, and the exact variance at L = 400 by factorised q0
     moments over overlapping term pairs only;
  E  the Bernstein/Chernoff constant: the audited proof's step
     "at most (3/10) V t^2" is wrong (the exact factor at t = 1/(2L)
     is 3/5), but the lemma's constant 1/8 is true by the unrestricted
     optimisation, which is checked here exactly on rational points;
  F  the F_L mismatch constants and the quantisation bound.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


ALPHA = "ACGT"
LAM = Fraction(14, 15)


def words(L):
    S = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    T = "A" * L + "CGT" + "A" * (L - 3) + "C"
    return S, T


def windows(W, L):
    h = len(W)
    WW = W + W[: L - 1]
    return [WW[i : i + L] for i in range(h)]


def is_primitive(W):
    n = len(W)
    return all(not (n % d == 0 and W == W[:d] * (n // d)) for d in range(1, n))


def rotation_class(W):
    return min(W[i:] + W[:i] for i in range(len(W)))


# ------------------------------------------------------------------ A
for L in (400, 401, 500, 1000):
    S, T = words(L)
    check(len(S) == 2 * L, f"|F_L| = 2L at L={L}")
    check(len(T) == 2 * L + 1, f"|T_L| = 2L+1 at L={L}")
    check(S.count("G") == 1 and T.count("G") == 1, f"unique G at L={L}")
    check((S.count("C"), S.count("T")) == (2, 1), f"S letter counts at L={L}")
    check((T.count("C"), T.count("T")) == (2, 1), f"T letter counts at L={L}")
    check(gcd(2 * L, 2 * L + 1) == 1, f"gcd(2L,2L+1)=1 at L={L}")
    check(is_primitive(S) and is_primitive(T), f"primitive at L={L}")
    # unique G => primitive, independently of is_primitive
    check(S.count("G") == 1 and T.count("G") == 1, f"unique-G primitivity at L={L}")
    check(2 * L >= -(-6 * L // 5), f"R2 lower bound at L={L}")
# exact R2 upper inequality at L=400, and the induction factor
L = 400
check((2 * L + 1) ** 2 * 3136 ** L < L ** 2 * 3307 ** L,
      "R2 upper inequality at L=400")
check(Fraction(3307, 3136) * Fraction(801, 803) ** 2 > 1,
      "monotone induction factor > 1")
check(Fraction(801, 803) < Fraction(803, 805),
      "(2L+1)/(2L+3) increasing at L=400")

# ------------------------------------------------------------------ B
# Brute-force full fibre: all words of length h with the same circular
# L-window multiset; check a single rotation class.
for L in (3, 4):
    S, T = words(L)
    for name, W in (("S", S), ("T", T)):
        h = len(W)
        target = Counter(windows(W, L))
        classes = set()
        for tup in product(ALPHA, repeat=h):
            X = "".join(tup)
            if Counter(windows(X, L)) == target:
                classes.add(rotation_class(X))
        check(classes == {rotation_class(W)},
              f"{name} fibre is one rotation class at L={L}")
# De Bruijn degrees at L=400
L = 400
S, T = words(L)
for W, name in ((S, "S"), (T, "T")):
    win = windows(W, L)
    outd = Counter(w[: L - 1] for w in win)
    ind = Counter(w[1:] for w in win)
    verts = set(outd) | set(ind)
    check(set(outd) == verts and set(ind) == verts, f"{name} vertex set at L=400")
    if name == "S":
        check(all(outd[v] == 1 and ind[v] == 1 for v in verts), "S degrees 1/1")
    else:
        check(outd["A" * (L - 1)] == 2 and ind["A" * (L - 1)] == 2,
              "T A^(L-1) degrees 2/2")
        check(all(outd[v] == 1 and ind[v] == 1
                  for v in verts if v != "A" * (L - 1)), "T other degrees 1/1")
        win2 = list(win)
        win2.remove("A" * L)
        out2 = Counter(w[: L - 1] for w in win2)
        in2 = Counter(w[1:] for w in win2)
        check(all(out2[v] == 1 and in2[v] == 1 for v in verts),
              "T minus loop degrees 1/1")

# ------------------------------------------------------------------ C
for L in range(3, 40):
    S, T = words(L)
    sigS = Counter(tuple((i, c) for i, c in enumerate(w) if c != "A")
                   for w in windows(S, L))
    sigT = Counter(tuple((i, c) for i, c in enumerate(w) if c != "A")
                   for w in windows(T, L))
    check(sigT - sigS == Counter({(): 1}), f"Sum_T = Sum_S + 1 at L={L}")
    check(not (sigS - sigT), f"no S-only term at L={L}")
    expected = Counter()
    for t in range(0, L - 2):
        expected[((t, "C"),)] += 1
        expected[((t, "C"), (t + 1, "G"), (t + 2, "T"))] += 1
    expected[((L - 1, "C"),)] += 1
    expected[((L - 2, "C"), (L - 1, "G"))] += 1
    expected[((0, "G"), (1, "T"), (L - 1, "C"))] += 1
    expected[((0, "T"), (L - 2, "C"))] += 1
    check(expected == sigS, f"explicit Sum_S formula at L={L}")
    check(sum(sigS.values()) == 2 * L, f"2L terms at L={L}")

# ------------------------------------------------------------------ D
def K(y, x):
    return Fraction(19, 20) if y == x else Fraction(1, 60)


def readlaw(W, L):
    h = len(W)
    q = Counter()
    WW = W + W[: L - 1]
    for x in range(h):
        w = WW[x : x + L]
        for tup in product(ALPHA, repeat=L):
            y = "".join(tup)
            p = Fraction(1, h)
            for i in range(L):
                p *= K(y[i], w[i])
            q[y] += p
    return q


for L in (3, 4, 5):
    S, T = words(L)
    qS, qT = readlaw(S, L), readlaw(T, L)
    keys = set(qS) | set(qT)
    check(all(qS[y] > 0 and qT[y] > 0 for y in keys), f"positive laws at L={L}")
    chi2 = sum((qT[y] - qS[y]) ** 2 / qS[y] for y in keys)
    # Rbar_S under q0 by full enumeration
    R = {}
    q0 = {}
    for tup in product(ALPHA, repeat=L):
        y = "".join(tup)
        p = Fraction(1)
        for i in range(L):
            p *= K(y[i], "A")
        q0[y] = p
        WW = S + S[: L - 1]
        s = Fraction(0)
        for x in range(2 * L):
            w = WW[x : x + L]
            t = Fraction(1)
            for i in range(L):
                t *= K(y[i], w[i]) / K(y[i], "A")
            s += t
        R[y] = s / (2 * L)
    E = sum(q0[y] * R[y] for y in q0)
    var = sum(q0[y] * R[y] ** 2 for y in q0) - E * E
    check(E == 1, f"E[Rbar]=1 at L={L}")
    check(chi2 <= Fraction(115) * var / (2 * L + 1) ** 2,
          f"chi2 <= 115 Var/(2L+1)^2 at L={L}")
    check(min(R.values()) >= Fraction(L - 2, 114 * L), f"min Rbar bound at L={L}")
    check(var <= Fraction(2495625, 2 * L), f"variance bound at L={L}")

# Exact variance at L=400 by factorised q0 moments, overlapping pairs only.
L = 400
S, _ = words(L)
WW = S + S[: L - 1]
terms = [tuple((i, c) for i, c in enumerate(WW[x : x + L]) if c != "A")
         for x in range(2 * L)]
check(len(terms) == 2 * L, "2L window terms at L=400")
q0 = {"A": Fraction(19, 20), "C": Fraction(1, 60),
      "G": Fraction(1, 60), "T": Fraction(1, 60)}
cache = {}


def moment(letters):
    letters = tuple(sorted(letters))
    if letters not in cache:
        tot = Fraction(0)
        for y in ALPHA:
            p = q0[y]
            for a in letters:
                ky = Fraction(19, 20) if y == a else Fraction(1, 60)
                ka = Fraction(19, 20) if y == "A" else Fraction(1, 60)
                p *= ky / ka
            tot += p
        cache[letters] = tot
    return cache[letters]


pos_terms = {}
for idx, t in enumerate(terms):
    for i, _ in t:
        pos_terms.setdefault(i, []).append(idx)
var_sum = Fraction(0)
overlap = 0
for a in range(2 * L):
    partners = set()
    for i, _ in terms[a]:
        partners.update(pos_terms[i])
    for b in partners:
        merged = {}
        for j, c in terms[a]:
            merged.setdefault(j, []).append(c)
        for j, c in terms[b]:
            merged.setdefault(j, []).append(c)
        pm = prod(moment(tuple(v)) for v in merged.values())
        var_sum += pm - 1
        overlap += 1
var_rbar = var_sum / (2 * L) ** 2
check(var_rbar <= Fraction(2495625, 2 * L), "exact Var(Rbar) <= bound at L=400")
check(overlap <= 30 * L, "ordered overlapping pairs <= 30L")
# term second moments
check(max(prod(moment((c,)) for _, c in t) for t in terms) == 1, "term means 1")

# ------------------------------------------------------------------ E
# The audited Lemma 4.3 proof claims the quadratic term is (3/10)V t^2 at
# t = 1/(2L); the exact Bernstein factor there is 1/(2(1-Lt/3)) = 3/5.
L = 400
t = Fraction(1, 2 * L)
check(1 - L * t / 3 == Fraction(5, 6), "1 - Lt/3 = 5/6 at t=1/(2L)")
check(Fraction(1, 2) / (1 - L * t / 3) == Fraction(3, 5),
      "exact factor is 3/5")
check(Fraction(1, 2) / (1 - L * t / 3) != Fraction(3, 10),
      "the audited 3/10 step is wrong")
# Restricted optimisation gives 5/48 Delta^2/V, not 1/8 Delta^2/(V+L Delta).
r = Fraction(1, 1000)
check(Fraction(5, 48) < Fraction(1, 8), "restricted constant 5/48 < 1/8")
# Unrestricted optimisation: f_max = (9V/(2L^2))(s-1)^2, s = sqrt(1+Delta L/(3V)).
# Claim f_max >= (1/8)Delta^2/(V+L Delta) reduces (r = Delta L/V) to
# 6 sqrt(1+r)(sqrt(1+r/3)-1) >= r, equivalent to (11w+9)(w-1) >= 0, w = sqrt(1+r/3).
# Check the polynomial identity exactly.
for w in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 3)):
    check(4 * (3 * w * w - 2) - (w + 1) ** 2 == (11 * w + 9) * (w - 1),
          f"identity 4(3w^2-2)-(w+1)^2 = (11w+9)(w-1) at w={w}")
    check((11 * w + 9) * (w - 1) >= 0, f"nonnegative at w={w}")
# Exact rational test points: w rational with w^2 = 1 + r/3.
for w in (Fraction(3, 2), Fraction(2), Fraction(5, 3)):
    rr = 3 * (w * w - 1)
    fmax = Fraction(9, 2) * (w - 1) ** 2          # V = 1, L = 1
    claimed = Fraction(1, 8) * rr * rr / (1 + rr)
    check(fmax >= claimed, f"f_max >= (1/8)r^2/(1+r) at r={rr}")

# ------------------------------------------------------------------ F
check(LAM ** 2 / 768 == Fraction(49, 43200), "(1/8)lambda^2/96 = 49/43200")
check(Fraction(5, 216) * LAM ** 2 / 16 == Fraction(49, 38880),
      "repaired case-1 constant 5/48 with V<=4.5L is 49/38880")
check(Fraction(49, 38880) > Fraction(49, 43200), "repair exceeds the claim")
check(Fraction(3, 64) * LAM ** 2 > Fraction(49, 43200), "case-2 constant larger")
# Quantisation: d >= g/(4Lh), attained for the counterexample pair at g=1.
for L in (400, 1000):
    h = 2 * L + 1
    dG = abs(Fraction(1, 2 * L) - Fraction(1, h))
    check(dG == Fraction(1, 2 * L * h), f"G-frequency quantum 1/lcm at L={L}")
    check(dG >= Fraction(1, 4 * L * h), f"d >= 1/(4Lh) at L={L}")
    l1 = abs(Fraction(2 * L - 4, 2 * L) - Fraction(2 * L - 3, h)) \
        + abs(Fraction(1, L) - Fraction(2, h)) \
        + abs(Fraction(1, 2 * L) - Fraction(1, h)) \
        + abs(Fraction(1, 2 * L) - Fraction(1, h))
    check(l1 == Fraction(4, L * h), f"letter L1 = 4/(Lh) at L={L}")
# Theorem 3.4 constant
check(Fraction(115 * 2495625, 2) <= 143498438, "115*2495625/2 <= 143498438")

print(f"r2-low-distance-unequal audit checks passed ({CHECKS} exact checks)")
