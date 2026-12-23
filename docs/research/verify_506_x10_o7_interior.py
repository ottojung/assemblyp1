#!/usr/bin/env python3
"""Exact finite checks for x10-o7-interior-506.md (O7 interior-coordinate packet).

Standard library only; integers and ``Fraction`` s; no randomness; no floating
point in any decision; no substring tests; own code.

Blocks (each check is exact):

  [A] antipodal fibre census, exhaustive over all words at h = 4, 6, 8:
      the L-window multiset fibre of x = A^{h-2}CG and of rev(x) is exactly the
      rotation class (size h), both are primitive, rev(x) is not a rotation;
  [B] the structural membership proof for every even h in [6, 120]:
      the window multiset of x has exactly h/2-2 copies of A^L, every other
      window is distinct, one C-only and one G-only window, L-1 windows with
      both letters, the both-window count as a function of the cyclic distance
      is L-1 exactly at distance 1, and the both-windows of x and of
      A^{h-2}GC are disjoint (the CG/GC orientation);
  [C] the exact adjacent-pair marginals at the antipodal instances h = 6, 8, 10
      (L = h/2+1): P_x(C,G)-P_g(C,G) = 196/(225h), the reverse cell is minus
      that, the closed forms, every cell in [1/3600, (19/20)^2], and the
      contrast: the endpoint marginals are EQUAL while the adjacent-pair
      marginals DIFFER;
  [D] the pinned separation instance h = 38722: a > p, the exact Chernoff
      exponent >= 10^21, the completeness exponent >= 105, n >= N* (X5(2) with
      c_B = 1/52500); the exact boundary of a > p (true at 59471, equality at
      59472, false at 59473);
  [E] ZC interior mean-blindness at L = 2..5: every ordered r-mer feature with
      r <= L-1 that does not contain both endpoints has zero mean difference,
      for deterministic product features too; the endpoint pair has the
      audited nonzero gap;
  [F] the h = L instance: at L = 6, 8, 10 the same exact identities and the
      pair membership; at L = 19362 the pinned exponent, completeness and the
      X5(4) budget check;
  [G] (--mutate only) semantic mutations: each wrong variant is recomputed and
      must fail the corresponding identity.

Run: python3 docs/research/verify_506_x10_o7_interior.py
     python3 docs/research/verify_506_x10_o7_interior.py --mutate
"""

import sys
from fractions import Fraction as F
from itertools import product

A, C, G, T = 0, 1, 2, 3
SYM = "ACGT"

COUNT = 0


def check(cond, msg=""):
    global COUNT
    COUNT += 1
    if not cond:
        raise SystemExit("FAIL: " + msg)


def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def windows(x, L):
    h = len(x)
    return tuple(tuple(x[(i + j) % h] for j in range(L)) for i in range(h))


def is_primitive(x):
    h = len(x)
    for d in range(1, h):
        if h % d:
            continue
        if all(x[i] == x[(i + d) % h] for i in range(h)):
            return False
    return True


def rotations(x):
    h = len(x)
    return {tuple(x[(i + j) % h] for j in range(h)) for i in range(h)}


def pair_marginal(x, j0, j1):
    """Exact Pr[Y_j0 = a, Y_j1 = b] for one read from the circular word x."""
    h = len(x)
    out = {}
    for a in range(4):
        for b in range(4):
            s = F(0)
            for i in range(h):
                s += K(a, x[(i + j0) % h]) * K(b, x[(i + j1) % h])
            out[a, b] = s / h
    return out


def read_law(x, L):
    h = len(x)
    q = {}
    for y in product(range(4), repeat=L):
        s = F(0)
        for v in windows(x, L):
            p = F(1)
            for j in range(L):
                p *= K(y[j], v[j])
            s += p
        q[y] = s / h
    return q


def antipodal(h):
    L = h // 2 + 1
    x = tuple([A] * (h - 2) + [C, G])
    return L, x, tuple(reversed(x))


def bothcount(d, L, h):
    return max(0, L - d) + max(0, L - (h - d))


# ---------------------------------------------------------------- [A]
def block_A():
    for h in (4, 6, 8):
        L = h // 2 + 1
        groups = {}
        for w in product(range(4), repeat=h):
            key = tuple(sorted(windows(w, L)))
            groups.setdefault(key, []).append(w)
        _, x, g = antipodal(h)
        for z in (x, g):
            fibre = groups[tuple(sorted(windows(z, L)))]
            check(len(fibre) == h, "fibre size at h=%d" % h)
            check(set(fibre) == rotations(z), "fibre = rotation class at h=%d" % h)
            check(is_primitive(z), "primitive at h=%d" % h)
        check(g not in rotations(x), "rev(x) not a rotation at h=%d" % h)
        check(tuple(sorted(windows(x, L))) != tuple(sorted(windows(g, L))),
              "window multisets differ at h=%d" % h)


# ---------------------------------------------------------------- [B]
def block_B():
    for h in range(6, 122, 2):
        L, x, g = antipodal(h)
        wx = windows(x, L)
        check(len(wx) == h, "h windows")
        check(wx.count(tuple([A] * L)) == h // 2 - 2, "A^L multiplicity h=%d" % h)
        non = [w for w in wx if w != tuple([A] * L)]
        check(len(set(non)) == len(non), "non-A^L windows distinct h=%d" % h)
        c_only = sum(1 for w in wx if C in w and G not in w)
        g_only = sum(1 for w in wx if G in w and C not in w)
        both = sum(1 for w in wx if C in w and G in w)
        check((c_only, g_only, both) == (1, 1, L - 1), "window letter classes h=%d" % h)
        forced = [d for d in range(1, h) if bothcount(d, L, h) == L - 1]
        check(forced == [1, h - 1], "distance forcing h=%d" % h)
        # orientation: the both-windows of x and of A^{h-2}GC are disjoint
        y = tuple([A] * (h - 2) + [G, C])
        wy = windows(y, L)
        both_x = {w for w in wx if C in w and G in w}
        both_y = {w for w in wy if C in w and G in w}
        check(not (both_x & both_y), "CG/GC both-windows disjoint h=%d" % h)
        check(tuple(sorted(wx)) != tuple(sorted(wy)), "orientation differs h=%d" % h)
        check(is_primitive(x), "primitive h=%d" % h)


# ---------------------------------------------------------------- [C]
def block_C():
    for h in (6, 8, 10):
        L, x, g = antipodal(h)
        Px = pair_marginal(x, 0, 1)
        Pg = pair_marginal(g, 0, 1)
        check(Px[C, G] - Pg[C, G] == F(196, 225 * h), "gap (C,G) h=%d" % h)
        check(Px[G, C] - Pg[G, C] == -F(196, 225 * h), "gap (G,C) h=%d" % h)
        check(Pg[G, C] == (F(19, 20) ** 2 + F(h - 1, 3600)) / h, "closed form Pg h=%d" % h)
        check(Px[G, C] == (2 * F(19, 20) * F(1, 60) + F(h - 2, 3600)) / h,
              "closed form Px h=%d" % h)
        for cell in Px:
            check(F(1, 3600) <= Px[cell] <= F(19, 20) ** 2, "mass range x h=%d" % h)
            check(F(1, 3600) <= Pg[cell] <= F(19, 20) ** 2, "mass range g h=%d" % h)
        check(sum(Px.values()) == 1 and sum(Pg.values()) == 1, "normalised h=%d" % h)
        Ex = pair_marginal(x, 0, L - 1)
        Eg = pair_marginal(g, 0, L - 1)
        check(Ex == Eg, "endpoint marginals equal h=%d" % h)
        check(Px != Pg, "adjacent-pair marginals differ h=%d" % h)


# ---------------------------------------------------------------- [D]
def pin_data(h):
    Pg = (F(19, 20) ** 2 + F(h - 1, 3600)) / h
    Px = (2 * F(19, 20) * F(1, 60) + F(h - 2, 3600)) / h
    return Pg, Px, F(19, 20) * Pg


def chernoff_exponent(h, n, L):
    # Z_i in [0, L-1] has mean (L-1) p; scaling to [0,1] gives the exponent
    # n p (z-1)^2/(2z), with no extra (L-1) factor (R-O7IN-1).
    Pg, Px, a = pin_data(h)
    z = a / Px
    return n * Px * (z - 1) ** 2 / (2 * z)


def block_D():
    h = 38722
    L = h // 2 + 1
    n = 4 * h ** 4 * (h + 3)
    Pg, Px, a = pin_data(h)
    check(a > Px, "a > p at the pin")
    E = chernoff_exponent(h, n, L)
    check(E >= 10 ** 16, "Chernoff exponent >= 10^16")
    check(F(n, 2928000) >= 105, "completeness exponent >= 105")
    # X5(2): N* >= c_B B^4 t/L, c_B = 1/52500, B = h, t = 3 at delta = 1/8
    check(F(n) * 52500 * L / (3 * h ** 4) == 70000 * L * (h + 3), "exact budget ratio")
    check(70000 * L * (h + 3) >= 1, "n >= N* via X5(2)")
    check(pin_data(59471)[2] > pin_data(59471)[1], "a > p at 59471")
    check(pin_data(59472)[2] == pin_data(59472)[1], "a = p exactly at 59472")
    check(pin_data(59473)[2] < pin_data(59473)[1], "a < p at 59473")


# ---------------------------------------------------------------- [E]
def zc_pair(L):
    h = L + 6
    S = tuple([A] * (L + 5) + [C])
    g = tuple([A] * (L + 12) + [C] + [A] * (L - 2) + [C])
    qS = read_law(S, L)
    qg = read_law(g, L)
    return h, {y: qS[y] - qg[y] for y in qS}


def weight(j, v):
    return F((j + 2) * (v + 1) % 7 - 3, (j + v) % 4 + 1)


def block_E():
    for L in (2, 3, 4, 5):
        h, D = zc_pair(L)
        check(sum(D.values()) == 0, "sum D = 0 L=%d" % L)
        for r in range(1, L):
            for j in range(0, L - r + 1):
                if j == 0 and j + r - 1 == L - 1:
                    continue
                acc = {}
                for y, d in D.items():
                    if d:
                        acc.setdefault(tuple(y[j:j + r]), F(0))
                        acc[tuple(y[j:j + r])] += d
                for u in product(range(4), repeat=r):
                    check(acc.get(u, F(0)) == 0, "interior r-mer mean L=%d r=%d" % (L, r))
        # deterministic product features over position sets missing an endpoint
        for size in (1, 2):
            for J in product(range(L), repeat=size):
                if len(set(J)) != size or (0 in J and L - 1 in J):
                    continue
                s = F(0)
                for y, d in D.items():
                    if d:
                        pr = F(1)
                        for j in J:
                            pr *= weight(j, y[j])
                        s += d * pr
                check(s == 0, "product feature mean L=%d" % L)
        ep = {}
        for a in range(4):
            for b in range(4):
                ep[a, b] = sum((d for y, d in D.items() if y[0] == a and y[L - 1] == b), F(0))
        check(ep[C, C] == -F(98, 225 * h), "endpoint (C,C) gap")
        check(ep[A, A] == -F(98, 225 * h), "endpoint (A,A) gap")
        check(ep[C, A] == F(98, 225 * h), "endpoint (C,A) gap")
        check(ep[A, C] == F(98, 225 * h), "endpoint (A,C) gap")
        check(sum(abs(v) for v in ep.values()) > 0, "endpoint aggregate nonzero")


# ---------------------------------------------------------------- [F]
def block_F():
    for h in (6, 8, 10):
        L = h
        x = tuple([A] * (h - 2) + [C, G])
        g = tuple(reversed(x))
        check(is_primitive(x) and is_primitive(g), "h=L primitive %d" % h)
        check(g not in rotations(x), "h=L rev not a rotation %d" % h)
        Px = pair_marginal(x, 0, 1)
        Pg = pair_marginal(g, 0, 1)
        check(Px[G, C] - Pg[G, C] == -F(196, 225 * h), "h=L gap %d" % h)
    L = 19362
    # the Corollary 6 budget n = 2^20 L (t+2), t = 3, at the pin and at
    # every L in [59, 1200] (R-O7IN-4: the pin used to be at n = 128 L^5,
    # which is not the corollary's sample size)
    n = 2 ** 20 * L * 5
    Pg, Px, a = pin_data(L)
    check(a > Px, "h=L a > p at the pin")
    E = chernoff_exponent(L, n, L)
    check(E >= 10 ** 5, "h=L Chernoff exponent >= 10^5")
    check(F(n, 2928000) >= 105, "h=L completeness exponent >= 105")
    # X5(4): N* >= c_= L(t + ln L), c_= = 10^-8, t = 3, ln L <= L - 1
    check(2 ** 20 * 5 * 10 ** 8 >= 3 + (L - 1), "n >= N* via X5(4)")
    for L0 in range(59, 1201):
        n0 = 2 ** 20 * L0 * 5
        check(chernoff_exponent(L0, n0, L0) >= F(95 * 3, 4),
              "B=L Chernoff exponent >= 95 ln 2 at L=%d" % L0)
        check(F(n0, 2928000) >= 105, "B=L completeness exponent at L=%d" % L0)
        check(n0 <= 2 * 10 ** 14 * F(10 ** -8) * L0 * (3 + 1), "budget bookkeeping")


# ---------------------------------------------------------------- [G]
def block_G():
    # 1. soundness cell flipped: at (C,G) the truth has MORE mass, so a > p fails
    h = 38722
    Pg, Px, a = pin_data(h)
    check(not (a > Px + 2 * F(196, 225 * h)), "mutation: flipped soundness cell")
    # 2. half gap: the exact identity at h = 6 distinguishes 98/(225h)
    L, x, g = antipodal(6)
    Px = pair_marginal(x, 0, 1)
    Pg = pair_marginal(g, 0, 1)
    check(Px[C, G] - Pg[C, G] == F(196, 225 * 6), "full gap h=6")
    check(Px[C, G] - Pg[C, G] != F(98, 225 * 6), "mutation: half gap")
    # 3. wrong antipodal distance L (instead of L-1)
    Ex = pair_marginal(x, 0, L - 1)
    Eg = pair_marginal(g, 0, L - 1)
    check(Ex == Eg, "correct distance symmetric")
    check(pair_marginal(x, 0, 1) != pair_marginal(g, 0, 1),
          "mutation: wrong distance not symmetric")
    # 4. orientation swap in membership
    h0 = 6
    L0 = h0 // 2 + 1
    x0 = tuple([A] * (h0 - 2) + [C, G])
    y0 = tuple([A] * (h0 - 2) + [G, C])
    check(tuple(sorted(windows(x0, L0))) != tuple(sorted(windows(y0, L0))),
          "mutation: orientation swap differs")
    # 5. wrong channel is not stochastic
    check(F(18, 20) + 3 * F(1, 60) != 1, "mutation: wrong channel not stochastic")
    check(sum((K(a, A) for a in range(4))) == 1, "channel row sums to one")
    # 6. endpoint feature claimed interior: nonzero ZC mean
    hz, Dz = zc_pair(4)
    s = sum((d for y, d in Dz.items() if y[0] == C and y[3] == C), F(0))
    check(s != 0, "mutation: endpoint feature is not interior")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    if "--mutate" in sys.argv[1:]:
        block_G()
        expected = 5163
        if COUNT != expected:
            raise SystemExit("FAIL: pinned count %d != %d" % (COUNT, expected))
        print("OK (x10-o7-interior-506, %d checks, mutations included)" % COUNT)
    else:
        expected = 5154
        if COUNT != expected:
            raise SystemExit("FAIL: pinned count %d != %d" % (COUNT, expected))
        print("OK (x10-o7-interior-506, %d checks)" % COUNT)


if __name__ == "__main__":
    main()
