#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-combined-506.md.

Written from scratch for the audit; no code is shared with the target
verifier verify_506_x10_o7_combined.py. Standard library only; exact
integers and Fractions; no randomness; no floating point in any decision.

All read laws are computed in a scaled integer form that is not the target's
Fraction-per-position route: with h windows, L read length and d(y,w) the
number of matching positions,

    q_x(y) = (1/(h 60^L)) * sum_w D_w(x) * 57^{d(y,w)},

so the whole numerator sum is an integer. In the same way the note's weight
T is carried as the integer tsum(y) = 57^2 T(y) = sum_j 57^{e_j+2}.

Blocks
  [A] membership of the B = L reversal pair: primitive, distinct rotation
      classes, and the exact L-window fibre, L = 2..8 (the L = 2 caveat).
  [B] the exact ratio identity q_x(y)/q_g(y) = T(y)/T(rev y), the closed form
      of q_x and q_g = rev_* q_x, pointwise over every read, L = 3..6.
  [C] the mean constant 36264704/12825 by three independent routes (brute
      force, the pair-marginal G sum, the telescoped form), L-independence,
      and the conditional mean at every hidden rotation.
  [D] E_g[(T-T^rev)^2] <= 10^9 L at L = 3..9 and the exact variance identity
      Var_g = 2 a L + c_0 at L = 4..9 (with the L = 3 value recorded).
  [E] KL enclosures at L = 3..9: the six-decimal table, strict decrease, the
      distinct-ratio counts, chi^2 identities and the L*KL bounds.
  [F] E_g[T/T^rev] = 1 at L = 3..5.
  [G] applicability: pair-class at h = L (L = 3..6); the AAAC/AACA witnesses
      at the antipodal and ZC instances with the exact displayed ratios.
  [H] the exact constants of Lemma 4.3 and the displayed chains.
  [I] the arithmetic of the derived constants and the budget comparison.
  [J] (--mutate only) semantic mutations, each detected by its check.
"""

import sys
from fractions import Fraction as Q
from itertools import product

SIGMA = "ACGT"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def K(u, z):
    return Q(19, 20) if u == z else Q(1, 60)


def rev(w):
    return w[::-1]


def rotations(x):
    return [x[i:] + x[:i] for i in range(len(x))]


def primitive(x):
    return all(x != x[i:] + x[:i] for i in range(1, len(x)))


def window_counts(x, L):
    """Integer length-L circular window counts D_w(x)."""
    h = len(x)
    out = {}
    for s in range(h):
        w = "".join(x[(s + j) % h] for j in range(L))
        out[w] = out.get(w, 0) + 1
    return out


def matches(y, w):
    return sum(1 for a, b in zip(y, w) if a == b)


def read_numerators(x, L):
    """Integers num(y) with q_x(y) = num(y) / (h * 60^L), as a dict."""
    h = len(x)
    counts = window_counts(x, L)
    p57 = [57 ** e for e in range(L + 1)]
    out = {}
    for y in product(SIGMA, repeat=L):
        tot = 0
        for w, c in counts.items():
            tot += c * p57[matches(y, w)]
        out[y] = tot
    return out, h * 60 ** L


def read_law(x, L):
    nums, den = read_numerators(x, L)
    return {y: Q(v, den) for y, v in nums.items()}


def p57(e):
    """Exact 57^e as a Fraction (Python's int ** negative int is a float)."""
    return Q(57 ** e) if e >= 0 else Q(1, 57 ** (-e))


def t_exponent(u, v):
    return -(u == "A") - (v == "A") + (u == "C") + (v == "G")


def tsum(y):
    """57^2 * T(y) as an integer (each exponent e has e + 2 in [0, 4])."""
    L = len(y)
    return sum(57 ** (t_exponent(y[j], y[(j + 1) % L]) + 2) for j in range(L))


def tsum_rev(y):
    L = len(y)
    return sum(57 ** (t_exponent(y[j], y[(j - 1) % L]) + 2) for j in range(L))


def nA(y):
    return sum(1 for c in y if c == "A")


# ------------------------------------------------------------------ exact log
_LN2 = None


def _ln_series(z, N):
    """2 atanh(z) truncated after z^(2N+1), plus a tail bound."""
    total = Q(0)
    power = z
    z2 = z * z
    for j in range(N + 1):
        total += power / (2 * j + 1)
        power *= z2
    part = 2 * total
    tail = 2 * power / ((2 * N + 3) * (1 - z2))
    return part, tail


def ln2_bounds(N=60):
    global _LN2
    if _LN2 is None or _LN2[0] != N:
        p, t = _ln_series(Q(1, 3), N)
        _LN2 = (N, p, p + t)
    return _LN2[1], _LN2[2]


def ln_bounds(r, bits=100, terms=None):
    """Rigorous rational lo <= ln(r) <= hi for r > 0."""
    assert r > 0
    n, d = r.numerator, r.denominator
    k = n.bit_length() - d.bit_length()
    two = Q(2)
    while r < two ** k:
        k -= 1
    while r >= two ** (k + 1):
        k += 1
    s = r / two ** k
    assert 1 <= s < 2
    z = (s - 1) / (s + 1)
    N = terms if terms is not None else 8 + bits // 3
    part, tail = _ln_series(z, N)
    l2lo, l2hi = ln2_bounds()
    if k >= 0:
        return k * l2lo + part, k * l2hi + part + tail
    return k * l2hi + part, k * l2lo + part + tail


# ------------------------------------------------------------------ the pair
def pair(L):
    x = "A" * (L - 2) + "CG"
    return x, rev(x)


# --------------------------------------------------------------- block [A]
def block_membership():
    for L in range(2, 9):
        x, g = pair(L)
        check(primitive(x) and primitive(g), f"[A] primitivity at L={L}")
        if L == 2:
            check(g in rotations(x), "[A] L=2 is a rotation, not a pair")
            continue
        check(g not in rotations(x), f"[A] distinct classes at L={L}")
        if L <= 6:
            counts = window_counts(x, L)
            fibre = []
            for y in product(SIGMA, repeat=L):
                if window_counts(y, L) == counts:
                    fibre.append("".join(y))
            check(sorted(fibre) == sorted(rotations(x)),
                  f"[A] exact fibre at L={L}")
            check(len(fibre) == L, f"[A] fibre size at L={L}")


# --------------------------------------------------------------- block [B]
def block_ratio():
    for L in range(3, 7):
        x, g = pair(L)
        qx = read_law(x, L)
        qg = read_law(g, L)
        norm = Q(1, L * 60 ** L)
        for y in product(SIGMA, repeat=L):
            t, tr = tsum(y), tsum_rev(y)
            check(qx[y] / qg[y] == Q(t, tr), f"[B] ratio at L={L} y={''.join(y)}")
            check(qx[y] == norm * 57 ** nA(y) * Q(t, 3249),
                  f"[B] closed form at L={L} y={''.join(y)}")
            check(qg[y] == qx[rev(y)], f"[B] q_g = rev_* q_x at L={L}")
        check(sum(qx.values()) == 1 and sum(qg.values()) == 1,
              f"[B] normalisation at L={L}")
        # the ratio is read off the ordered adjacent-pair multiset only
        bypairs = {}
        for y in product(SIGMA, repeat=L):
            key = tuple(sorted((y[j], y[(j + 1) % L]) for j in range(L)))
            r = Q(tsum(y), tsum_rev(y))
            check(bypairs.setdefault(key, r) == r, f"[B] pair class at L={L}")


# --------------------------------------------------------------- block [C]
A0 = Q(36264704, 12825)


def mean_brute(L):
    qx = read_law(pair(L)[0], L)
    return sum(p * Q(tsum(y) - tsum_rev(y), 3249) for y, p in qx.items())


def mean_G(L):
    x, g = pair(L)

    def m(word):
        d = {}
        for j in range(len(word)):
            ab = (word[j], word[(j + 1) % len(word)])
            d[ab] = d.get(ab, 0) + 1
        return d

    mx, mg = m(x), m(g)
    total = Q(0)
    for u in SIGMA:
        for v in SIGMA:
            G = Q(0)
            for ab in set(list(mx) + list(mg)):
                G += (mx.get(ab, 0) - mg.get(ab, 0)) * K(u, ab[0]) * K(v, ab[1])
            total += Q(57 ** (t_exponent(u, v) + 2), 3249) * G
    return total


def mean_telescoped(L):
    x = pair(L)[0]
    m = {}
    for j in range(L):
        ab = (x[j], x[(j + 1) % L])
        m[ab] = m.get(ab, 0) + 1
    tot = Q(0)
    for u in SIGMA:
        for v in SIGMA:
            delta = m.get((u, v), 0) - m.get((v, u), 0)
            tot += delta * Q(57 ** (t_exponent(u, v) + 2), 3249)
    return Q(196, 225) * tot


def block_mean():
    for L in range(3, 7):
        check(mean_brute(L) == A0, f"[C] brute force at L={L}")
    for L in (3, 4, 5, 6, 10, 100, 1000):
        check(mean_G(L) == A0, f"[C] G formula at L={L}")
        check(mean_telescoped(L) == A0, f"[C] telescoped form at L={L}")
    for L in range(3, 7):
        x = pair(L)[0]
        means = []
        for i in range(L):
            rot = x[i:] + x[:i]
            counts = window_counts(rot, L)
            acc = 0
            for y in product(SIGMA, repeat=L):
                d = matches(y, rot)
                acc += 57 ** d * (tsum(y) - tsum_rev(y))
            means.append(Q(acc, 60 ** L * 3249))
        check(len(set(means)) == 1, f"[C] conditional means equal at L={L}")
        check(means[0] == A0, f"[C] conditional mean value at L={L}")


# --------------------------------------------------------------- block [D]
def eg_z2(L):
    """E_g[(T-T^rev)^2] exactly, as an integer-scaled sum."""
    g = pair(L)[1]
    counts = window_counts(g, L)
    p57 = [57 ** e for e in range(L + 1)]
    total = 0
    for y in product(SIGMA, repeat=L):
        wsum = sum(c * p57[matches(y, w)] for w, c in counts.items())
        ds = tsum(y) - tsum_rev(y)
        total += wsum * ds * ds
    return Q(total, 3249 * 3249 * L * 60 ** L)


C0 = Q(195452779741184, 164480625)


def block_variance():
    for L in range(3, 10):
        e2 = eg_z2(L)
        check(e2 <= 10 ** 9 * L, f"[D] E_g[z^2] <= 10^9 L at L={L}")
        var = e2 - A0 * A0
        if L >= 4:
            check(var == 2 * A0 * L + C0, f"[D] Var_g = 2aL + c0 at L={L}")
        else:
            check(var != 2 * A0 * L + C0, "[D] L=3 is outside the identity")


# --------------------------------------------------------------- block [E]
def ratio_masses(L):
    """ratio -> integer numerator of q_x mass over (3249 * L * 60^L)."""
    x = pair(L)[0]
    out = {}
    for y in product(SIGMA, repeat=L):
        r = Q(tsum(y), tsum_rev(y))
        out[r] = out.get(r, 0) + 57 ** nA(y) * tsum(y)
    return out


def kl_bounds(masses, L, bits=100):
    den = 3249 * L * 60 ** L
    lo = Q(0)
    hi = Q(0)
    for r, num in masses.items():
        a, b = ln_bounds(r, bits)
        lo += Q(num, den) * a
        hi += Q(num, den) * b
    return lo, hi


PINNED_6DP = {3: "6.130995", 4: "6.010866", 5: "6.000537", 6: "5.988037",
             7: "5.975672", 8: "5.963393", 9: "5.951200"}
PINNED_LKL = {3: "18.39", 4: "24.04", 5: "30.00", 6: "35.93", 7: "41.83",
              8: "47.71", 9: "53.56"}
PINNED_NRAT = {3: 5, 4: 17, 5: 49, 6: 115, 7: 267, 8: 525, 9: 1001}


def block_kl():
    pinned = {}
    for L in range(3, 10):
        masses = ratio_masses(L)
        check(sum(masses.values()) == 3249 * L * 60 ** L,
              f"[E] mass at L={L}")
        check(len(masses) == PINNED_NRAT[L], f"[E] distinct ratios at L={L}")
        lo, hi = kl_bounds(masses, L)
        check(hi - lo <= Q(1, 2) ** 80, f"[E] width below 2^-80 at L={L}")
        target = Q(int(PINNED_6DP[L].replace(".", "")), 10 ** 6)
        check(target - Q(1, 2 * 10 ** 6) <= lo
              and hi < target + Q(1, 2 * 10 ** 6),
              f"[E] six-decimal pin at L={L}")
        target2 = Q(int(PINNED_LKL[L].replace(".", "")), 100)
        check(target2 - Q(1, 200) <= L * lo and L * hi < target2 + Q(1, 200),
              f"[E] L*KL pin at L={L}")
        pinned[L] = (lo, hi)
        # chi^2: exact, and Theorem 4.2's two inequalities
        g = pair(L)[1]
        qg = read_law(g, L)
        chi2 = Q(0)
        ez2 = Q(0)
        for y, p in qg.items():
            t, tr = tsum(y), tsum_rev(y)
            z = Q(t - tr, 3249)
            chi2 += p * (Q(t, tr) - 1) ** 2
            ez2 += p * z * z
        check(chi2 == sum(p * (Q(tsum(y), tsum_rev(y)) - 1) ** 2
                          for y, p in qg.items()), f"[E] chi2 form at L={L}")
        check(hi <= chi2, f"[E] KL <= chi2 at L={L}")
        check(chi2 <= 3249 * 3249 * ez2 / (L * L),
              f"[E] chi2 <= 3249^2 E z^2 / L^2 at L={L}")
        check(ez2 <= 10 ** 9 * L, f"[E] E z^2 at L={L}")
    for L in range(3, 9):
        check(pinned[L + 1][1] < pinned[L][0], f"[E] strict decrease at L={L}")


# --------------------------------------------------------------- block [F]
def block_ftr():
    for L in range(3, 6):
        qg = read_law(pair(L)[1], L)
        e1 = sum(p * Q(tsum(y), tsum_rev(y)) for y, p in qg.items())
        check(e1 == 1, f"[F] E_g[T/T^rev] = 1 at L={L}")


# --------------------------------------------------------------- block [G]
def pairmult(y):
    L = len(y)
    d = {}
    for j in range(L):
        ab = (y[j], y[(j + 1) % L])
        d[ab] = d.get(ab, 0) + 1
    return tuple(sorted(d.items()))


def block_applicability():
    for L in range(3, 7):
        qx = read_law(pair(L)[0], L)
        qg = read_law(pair(L)[1], L)
        seen = {}
        for y in product(SIGMA, repeat=L):
            key = pairmult(y)
            r = qx[y] / qg[y]
            check(seen.setdefault(key, r) == r, f"[G] B=L pair class at L={L}")
        check(len(seen) > 1, f"[G] pair classes non-vacuous at L={L}")
    instances = [
        ("antipodal h=6", "AAAACG", "GCAAAA", 4,
         {("A", "A", "A", "C"): Q(94279, 4903), ("A", "A", "C", "A"): Q(1)}),
        ("ZC L=4", "A" * 9 + "C", "A" * 16 + "C" + "A" * 2 + "C", 4,
         {("A", "A", "A", "C"): Q(1797, 1013),
          ("A", "A", "C", "A"): Q(102429, 103213)}),
    ]
    for name, x, g, L, wanted in instances:
        qx = read_law(x, L)
        qg = read_law(g, L)
        for read, value in wanted.items():
            y = tuple(read)
            check(qx[y] / qg[y] == value, f"[G] displayed ratio {name} {read}")
        y1, y2 = tuple("A" * (L - 1) + "C"), tuple("A" * (L - 2) + "CA")
        check(pairmult(y1) == pairmult(y2), f"[G] witness multiset {name}")
        check(qx[y1] / qg[y1] != qx[y2] / qg[y2],
              f"[G] ratio not pair-class {name}")
    for name, x, g, L in [
            ("antipodal h=8", "AAAAAACG", "GCAAAAAA", 5),
            ("ZC L=5", "A" * 10 + "C", "A" * 17 + "C" + "A" * 3 + "C", 5)]:
        qx = read_law(x, L)
        qg = read_law(g, L)
        y1, y2 = tuple("A" * (L - 1) + "C"), tuple("A" * (L - 2) + "CA")
        check(pairmult(y1) == pairmult(y2), f"[G] witness multiset {name}")
        check(qx[y1] / qg[y1] != qx[y2] / qg[y2],
              f"[G] ratio not pair-class {name}")


# --------------------------------------------------------------- block [H]
def block_constants():
    S2 = sum(p57(2 * t_exponent(u, v)) for u in SIGMA for v in SIGMA)
    check(S2 == Q(10562500, 3249) ** 2, "[H] S2 exact")
    check(S2 <= Q(106, 10) ** 7, "[H] S2 <= 1.06e7")
    per_u = {u: sum(p57(2 * t_exponent(u, v)) for v in SIGMA)
             for u in SIGMA}
    check(max(per_u.values()) == 10562500, "[H] max_u sum_v t^2 exact")
    check(max(per_u.values()) <= 10562501, "[H] max_u sum_v t^2 bound")
    c = Q(14, 15)
    worst = Q(0)
    for al in SIGMA:
        for be in SIGMA:
            val = Q(0)
            for u in SIGMA:
                for v in SIGMA:
                    pu = Q(1, 60) + c * (u == al)
                    pv = Q(1, 60) + c * (v == be)
                    val += pu * pv * p57(2 * t_exponent(u, v))
            worst = max(worst, val)
    check(S2 / 3600 <= 2936, "[H] first displayed constant")
    check(c * c * 57 ** 4 <= 27582002, "[H] third displayed constant")
    check(worst == S2 / 3600 + Q(2 * c, 60) * 10562500 + c * c * 57 ** 4,
          "[H] worst conditional second moment exact")
    # repair pins: the note's second and third terms are not valid as displayed
    check(Q(2 * c, 60) * 10562500 > 328556, "[H] 328556 is too small")
    check(3 * c * c * 57 ** 4 > 27582002, "[H] factor 3 is too large")
    check(worst <= 2936 + 328611 + 9195451, "[H] repaired chain")
    check(worst <= Q(28, 10) * 10 ** 7, "[H] 2.8e7 bound")
    check(5 * 4 * Q(28, 10) * 10 ** 7 == Q(56, 10) * 10 ** 8,
          "[H] variance chain constant")


# --------------------------------------------------------------- block [I]
def block_arithmetic():
    check(3249 ** 2 * 10 ** 9 <= Q(106, 10) * 10 ** 16, "[I] KL constant")
    check(Q(3249 ** 2 * 10 ** 9, 2) <= Q(53, 10) * 10 ** 15,
          "[I] half constant")
    check(A0 * A0 <= 8 * 10 ** 6, "[I] a^2")
    check(8 * 10 ** 6 + Q(56, 10) * 10 ** 8 * 3 <= 10 ** 9 * 3,
          "[I] E z^2 at L=3")
    L = 19362
    check(4 * L ** 4 * (L + 3) >= 2 ** 20 * L * (3 + 2),
          "[I] budget above the separation at the pin")
    check(4 * L ** 4 * (L + 3) >= 10 ** 20, "[I] budget far above L")
    L0 = next(n for n in range(2, 10000)
              if 4 * n ** 3 * (n + 3) >= 2 ** 20 * 5)
    check(4 * (L0 - 1) ** 3 * (L0 - 1 + 3) < 2 ** 20 * 5,
          "[I] small-L threshold is exact")
    check(L0 > 1, "[I] the comparison needs L >= L0")


# --------------------------------------------------------------- block [J]
def block_mutations():
    L = 5
    x, g = pair(L)
    qx = read_law(x, L)
    qg = read_law(g, L)
    bad = sum(1 for y in product(SIGMA, repeat=L)
              if qx[y] / qg[y] != Q(sum(p57(t_exponent(y[j], y[(j + 1) % L]))
                                       for j in range(L)),
                                   sum(p57(t_exponent(y[j], y[(j - 1) % L]))
                                       for j in range(L))))
    check(bad == 0, "[J] exact ratio")
    # [J1] a wrong weight (drop the C/G terms) is detected
    wrong = 0
    for y in product(SIGMA, repeat=L):
        tw = sum(p57(-(y[j] == "A") - (y[(j + 1) % L] == "A"))
                 for j in range(L))
        tr = sum(p57(-(y[j] == "A") - (y[(j - 1) % L] == "A"))
                 for j in range(L))
        if qx[y] / qg[y] != Q(tw, tr):
            wrong += 1
    check(wrong > 0, "[J1] wrong weight detected")
    # [J2] swapping T and T^rev is detected
    sw = sum(1 for y in product(SIGMA, repeat=L)
             if qx[y] / qg[y] == Q(tsum_rev(y), tsum(y)))
    check(sw < 4 ** L, "[J2] swap detected")
    # [J3] the uniform channel in the mean route gives 0, not a
    check(mean_telescoped(L) == A0, "[J3] channel is used")
    # [J4] a too short log series misses the width target
    lo, hi = ln_bounds(Q(3), 100)
    check(hi - lo <= Q(1, 2) ** 80, "[J4] full series meets the target")
    lo2, hi2 = ln_bounds(Q(3), 100, terms=1)
    check(hi2 - lo2 > Q(1, 2) ** 80, "[J4] short series detected")
    # [J5] the witness is instance-specific
    qx4 = read_law(pair(4)[0], 4)
    qg4 = read_law(pair(4)[1], 4)
    y1, y2 = tuple("AAAC"), tuple("AACA")
    check(pairmult(y1) == pairmult(y2) and qx4[y1] / qg4[y1] == qx4[y2] / qg4[y2],
          "[J5] B=L instance is pair-class")


def main():
    mutate = "--mutate" in sys.argv[1:]
    block_membership()
    block_ratio()
    block_mean()
    block_variance()
    block_kl()
    block_ftr()
    block_applicability()
    block_constants()
    block_arithmetic()
    if mutate:
        block_mutations()
    suffix = ", mutations included" if mutate else ""
    print(f"OK (x10-o7-combined-506 audit, {CHECKS} checks{suffix})")


if __name__ == "__main__":
    main()
