#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-combined-506.md.

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision; no substring tests; own code.

Blocks
  [A] the exact read-law ratio q_x(y)/q_g(y) = T(y)/T(rev y) for the B = L
      reversal pair, pointwise over every read at L = 3..6, plus the exact
      grouped masses (the naive spectrum route vs the T route).
  [B] the closed-form mean constant E_x[T - T^rev] = 36264704/12825,
      against the brute-force value at L = 3..6 and the pair-marginal
      formula at L = 10, 100, 1000 (L-independent).
  [C] the conditional mean E_i[z] is independent of the hidden rotation i
      and equals a; E_g[z^2] <= 10^9 L + a^2 at L = 3..9; and the exact
      identity Var_g(z) = 2 a L + c0 at L = 4..9 (c0 pinned, not proved in
      general).
  [D] rigorous rational enclosures of the exact KL at L = 3..9, the strict
      decrease of the exact value, and the n*KL upper bound.
  [E] the exact identities E_g[T/T^rev] = 1 and E_g[z/T^rev] = 0 at L = 3..5.
  [F] applicability: at h = L the ratio is a function of the adjacent-pair
      multiset; at the antipodal instance and at the ZC instance it is not
      (witness AAAC / AACA: equal pair multisets, different ratios).
  [G] (--mutate only) six semantic mutations, each detected by the check
      it attacks.
"""

import sys
from fractions import Fraction as F
from itertools import product

SIG = "ACGT"
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def K(a, z):
    return F(19, 20) if a == z else F(1, 60)


def spectrum(word, L):
    """Normalised length-L circular window spectrum D_w(x)/|x|."""
    h = len(word)
    d = {}
    for s in range(h):
        w = "".join(word[(s + j) % h] for j in range(L))
        d[w] = d.get(w, 0) + 1
    return {w: F(c, h) for w, c in d.items()}


_CACHE = {}


def readlaw(word, L):
    """Exact noisy read law q_x = K^{tensor L} p_x over all 4^L reads."""
    key = (word, L)
    if key in _CACHE:
        return _CACHE[key]
    p = spectrum(word, L)
    q = {}
    for w, pr in p.items():
        for y in product(SIG, repeat=L):
            val = F(1)
            for j in range(L):
                val *= K(y[j], w[j])
            if val:
                q[y] = q.get(y, F(0)) + pr * val
    _CACHE[key] = q
    return q


def t(u, v, base=57):
    e = -(u == "A") - (v == "A") + (u == "C") + (v == "G")
    return F(base) ** e


def Tval(y, base=57):
    L = len(y)
    f = sum(t(y[j], y[(j + 1) % L], base) for j in range(L))
    b = sum(t(y[j], y[(j - 1) % L], base) for j in range(L))
    return f, b


def rev(y):
    return y[::-1]


def nA(y):
    return sum(1 for c in y if c == "A")


# ---------------------------------------------------------------- exact logs
def _log2_floor(r):
    k = 0
    while r >= 2:
        r /= 2
        k += 1
    while r < 1:
        r *= 2
        k -= 1
    return k


def log_bounds(r, bits=90, terms=None):
    """Rigorous rational lo <= ln(r) <= hi with hi - lo <= 2^-bits."""
    assert r > 0
    k = _log2_floor(r)
    s = r / F(2) ** k
    assert 1 <= s < 2
    z = (s - 1) / (s + 1)
    N = terms if terms is not None else 8 + bits // 2

    def series(z):
        tot = F(0)
        zpow = z
        z2 = z * z
        for j in range(N + 1):
            tot += zpow / (2 * j + 1)
            zpow *= z2
        part = 2 * tot
        tail = 2 * zpow / ((2 * N + 3) * (1 - z2))
        return part, tail

    part, tail = series(z)
    p2, t2 = series(F(1, 3))
    ln2_lo, ln2_hi = p2, p2 + t2
    if k >= 0:
        lo = k * ln2_lo + part
        hi = k * ln2_hi + part + tail
    else:
        lo = k * ln2_hi + part
        hi = k * ln2_lo + part + tail
    assert lo <= hi
    return lo, hi


# ------------------------------------------------------------- the two words
def pair_x(L):
    x = "A" * (L - 2) + "CG"
    return x, x[::-1]


def masses_naive(L):
    """ratio -> exact q_x mass, from the naive read laws."""
    x, g = pair_x(L)
    qx = readlaw(x, L)
    qg = readlaw(g, L)
    out = {}
    for y, p in qx.items():
        r = p / qg[y]
        out[r] = out.get(r, F(0)) + p
    return out


def masses_T(L, swap=False):
    """ratio -> exact q_x mass, from the T formula (Lemma 1)."""
    out = {}
    norm = F(1, L * 60 ** L)
    for y in product(SIG, repeat=L):
        T, Tr = Tval(y)
        r = F(Tr, T) if swap else F(T, Tr)
        out[r] = out.get(r, F(0)) + norm * 57 ** nA(y) * T
    return out


def kl_bounds(masses, bits=90):
    lo = F(0)
    hi = F(0)
    for r, m in masses.items():
        a, b = log_bounds(r, bits)
        lo += m * a
        hi += m * b
    return lo, hi


def mean_a(L, uniform=False):
    """E_x[T - T^rev] by the pair-marginal formula (exact, all L >= 3)."""
    x, g = pair_x(L)

    def kk(a, z):
        return F(1, 4) if uniform else K(a, z)

    a_ = F(0)
    px = [(x[j], x[(j + 1) % L]) for j in range(L)]
    pg = [(g[j], g[(j + 1) % L]) for j in range(L)]
    for u in SIG:
        for v in SIG:
            G = F(0)
            for ab in px:
                G += kk(u, ab[0]) * kk(v, ab[1])
            for ab in pg:
                G -= kk(u, ab[0]) * kk(v, ab[1])
            a_ += t(u, v) * G
    return a_


A0 = F(36264704, 12825)


# ------------------------------------------------------------------- blocks
def block_A():
    for L in range(3, 7):
        x, g = pair_x(L)
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        for y in product(SIG, repeat=L):
            T, Tr = Tval(y)
            check(qx[y] / qg[y] == F(T, Tr),
                  f"[A] ratio at L={L} y={''.join(y)}")
            check(qx[y] == F(1, L * 60 ** L) * 57 ** nA(y) * T,
                  f"[A] q_x closed form at L={L} y={''.join(y)}")
        check(masses_naive(L) == masses_T(L), f"[A] grouped masses at L={L}")
        check(sum(qx.values()) == 1 and sum(qg.values()) == 1,
              f"[A] normalisation at L={L}")


def block_B():
    for L in range(3, 7):
        x, g = pair_x(L)
        qx = readlaw(x, L)
        brute = F(0)
        for y, p in qx.items():
            T, Tr = Tval(y)
            brute += p * (T - Tr)
        check(brute == A0, f"[B] brute force at L={L}")
        check(mean_a(L) == A0, f"[B] pair-marginal formula at L={L}")
    for L in (10, 100, 1000):
        check(mean_a(L) == A0, f"[B] L-independence at L={L}")
    check(A0 > 0, "[B] positivity")


def ez2_naive(L):
    qg = readlaw(pair_x(L)[1], L)
    return sum(qg[y] * (Tval(y)[0] - Tval(y)[1]) ** 2 for y in qg)


def ez2_T(L):
    norm = F(1, L * 60 ** L)
    tot = F(0)
    for y in product(SIG, repeat=L):
        T, Tr = Tval(y)
        tot += norm * 57 ** nA(y) * Tr * (T - Tr) ** 2
    return tot


def block_C():
    c0 = None
    for L in range(3, 10):
        ez2 = ez2_naive(L) if L <= 6 else ez2_T(L)
        check(ez2 <= F(10) ** 9 * L + A0 * A0,
              f"[C] E_g[z^2] bound at L={L}")
        if L >= 4:
            d = ez2 - A0 * A0 - 2 * A0 * L
            if c0 is None:
                c0 = d
            check(d == c0, f"[C] exact linear variance identity at L={L}")
    check(c0 == F(195452779741184, 164480625), "[C] pinned variance constant")
    for L in range(3, 7):
        x, g = pair_x(L)
        means = []
        for i in range(L):
            m = F(0)
            for y in product(SIG, repeat=L):
                p = F(1)
                for j in range(L):
                    p *= K(y[j], x[(i + j) % L])
                T, Tr = Tval(y)
                m += p * (T - Tr)
            means.append(m)
        check(len(set(means)) == 1, f"[C] conditional means equal at L={L}")
        check(means[0] == A0, f"[C] conditional mean value at L={L}")
        check(ez2_naive(L) == ez2_T(L), f"[C] the two routes agree at L={L}")


def block_D():
    pinned = {}
    for L in range(3, 10):
        masses = masses_T(L)
        check(sum(masses.values()) == 1, f"[D] mass at L={L}")
        lo, hi = kl_bounds(masses, bits=90)
        check(0 < lo <= hi, f"[D] enclosure positivity at L={L}")
        ub = F(3249) ** 2 * (F(10)**9 * L + A0 * A0) / L
        check(L * hi <= ub, f"[D] L*KL upper bound at L={L}")
        pinned[L] = (lo, hi)
    for L in range(3, 9):
        check(pinned[L + 1][1] < pinned[L][0], f"[D] strict decrease at L={L}")


def block_E():
    for L in range(3, 6):
        g = pair_x(L)[1]
        qg = readlaw(g, L)
        e1 = F(0)
        e2 = F(0)
        for y in qg:
            T, Tr = Tval(y)
            e1 += qg[y] * F(T, Tr)
            e2 += qg[y] * F(T - Tr, Tr)
        check(e1 == 1, f"[E] E_g[T/T^rev] = 1 at L={L}")
        check(e2 == 0, f"[E] E_g[z/T^rev] = 0 at L={L}")


def pairmult(y):
    L = len(y)
    d = {}
    for j in range(L):
        p = (y[j], y[(j + 1) % L])
        d[p] = d.get(p, 0) + 1
    return tuple(sorted(d.items()))


def block_F():
    # (positive) B = L pair: the ratio is a function of the pair multiset
    for L in range(3, 7):
        x, g = pair_x(L)
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        seen = {}
        for y in product(SIG, repeat=L):
            key = pairmult(y)
            r = qx[y] / qg[y]
            if key in seen:
                check(seen[key] == r, f"[F] B=L pair class at L={L}")
            else:
                seen[key] = r
    # (negative) antipodal and ZC instances: the AAAC / AACA witness
    for name, x, g, L in [
        ("antipodal h=6", "AAAACG", "GCAAAA", 4),
        ("antipodal h=8", "AAAAAACG", "GCAAAAAA", 5),
        ("ZC L=4", "A" * 9 + "C", "A" * 16 + "C" + "A" * 2 + "C", 4),
        ("ZC L=5", "A" * 10 + "C", "A" * 17 + "C" + "A" * 3 + "C", 5),
    ]:
        qx = readlaw(x, L)
        qg = readlaw(g, L)
        y1, y2 = tuple("A" * (L - 1) + "C"), tuple("A" * (L - 2) + "CA")
        check(pairmult(y1) == pairmult(y2), f"[F] witness pair multiset {name}")
        check(qx[y1] / qg[y1] != qx[y2] / qg[y2],
              f"[F] ratio not pair-class {name}")


def block_G():
    """Six semantic mutations; each must be detected by its check."""
    # [G1] base 15 instead of 57 in t: the pointwise identity fails somewhere
    L = 5
    x, g = pair_x(L)
    qx = readlaw(x, L)
    qg = readlaw(g, L)
    bad = 0
    for y in product(SIG, repeat=L):
        T, Tr = Tval(y, base=15)
        if qx[y] / qg[y] != F(T, Tr):
            bad += 1
    check(bad > 0, "[G1] wrong base detected")
    # [G2] T and T^rev swapped
    n_ok = sum(1 for y in product(SIG, repeat=L)
               if qx[y] / qg[y] == F(Tval(y)[0], Tval(y)[1]))
    n_sw = sum(1 for y in product(SIG, repeat=L)
               if qx[y] / qg[y] == F(Tval(y)[1], Tval(y)[0]))
    check(n_ok == 4 ** L and n_sw < 4 ** L, "[G2] swap detected")
    # [G3] the channel replaced by the uniform one in the mean formula
    check(mean_a(L, uniform=True) == 0 and mean_a(L) == A0,
          "[G3] channel mutation detected")
    # [G4] a too short log series breaks the precision requirement
    lo, hi = log_bounds(F(3), 90)
    check(hi - lo <= F(1, 2) ** 90, "[G4] full series meets precision")
    lo2, hi2 = log_bounds(F(3), 90, terms=1)
    check(hi2 - lo2 > F(1, 2) ** 90, "[G4] short series detected")
    # [G5] swapping the truths gives the negative KL
    m = masses_T(4)
    lo, hi = kl_bounds(m, 60)
    lo_s, hi_s = kl_bounds(masses_T(4, swap=True), 60)
    check(0 < lo and hi_s < 0, "[G5] KL sign under truth swap")
    # [G6] the [F] witness is instance-specific: at B = L it is pair-class
    L = 4
    x, g = pair_x(L)
    qx = readlaw(x, L)
    qg = readlaw(g, L)
    y1, y2 = tuple("AAAC"), tuple("AACA")
    check(pairmult(y1) == pairmult(y2), "[G6] witness multiset")
    check(qx[y1] / qg[y1] == qx[y2] / qg[y2],
          "[G6] B=L instance is pair-class")


def main():
    mutations = "--mutate" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if mutations:
        block_G()
    suffix = ", mutations included" if mutations else ""
    print(f"OK (x10-o7-combined-506, {CHECKS} checks{suffix})")


if __name__ == "__main__":
    main()
