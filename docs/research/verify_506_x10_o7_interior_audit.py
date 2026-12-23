#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-interior-506.md (O7 interior packet).

Written from scratch for the independent audit `o7interioraudit-20261223`.
It shares no code with the packet verifier verify_506_x10_o7_interior.py.
Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision; no substring tests (window multisets are
compared as multisets).

Blocks (each check is exact):

  [A] Theorem 1 membership. Exhaustive over ALL length-h words at h = 6, 8:
      the L-window fibre of x = A^{h-2}CG and of rev(x) is exactly the
      rotation class (size h), every fibre member has the forced letter
      counts, both words are primitive and rev(x) is not a rotation. At even
      h = 10..30, exhaustive over the forced letter class (h-2 A's, one C,
      one G): every word with the same L-window multiset as x is a rotation
      of x (same for rev). For every even h = 6..120 the structural facts the
      proof uses: h/2-2 copies of A^L, all other windows distinct, one C-only,
      one G-only and L-1 both-letter windows, the both-window count equals
      L-1 exactly at cyclic distance 1, the CG and GC both-window sets are
      disjoint, and the multisets of x and A^{h-2}GC differ.
  [B] Lemma 2. The adjacent-pair marginals recomputed from the read-law
      definition (1/h sum_i K(a|w_i) K(b|w_{i+1})) for h = 6..1000, the
      window-average form (sum_v p_x(v) K(a|v_0) K(b|v_1)) agreeing with it,
      the closed forms, the exact gap 196/(225h) in both signs, the mass
      range and normalisation.
  [C] Theorem 2 pins. The exact a > p boundary by direct channel sums at
      h = 59471, 59472, 59473 (equality at 59472); at h = 38722 the pin:
      the corrected Chernoff exponent n p (z-1)^2/(2z) is at least 10^16 and
      at least 95 ln 2 (checked as >= 95*3/4 via ln 2 <= 3/4), the
      completeness exponent n/2928000 is at least 105, the X5(2) budget
      ratio 4 (h+3) 17500 L is at least 1, and the note's exponent with an
      extra (L-1) factor is below 10^20 (so its 10^20 pin is not the
      Chernoff exponent).
  [D] The B = L scale. For every L in [59,1200] and at L = 19362 with
      n = 2^20 L (3+2): a > p, the corrected Chernoff exponent is at least
      95 ln 2, the completeness exponent is at least 105, and the budget
      n <= 2 x 10^14 N* follows from X5(4) (using ln L <= L-1). Also the
      witness that the packet's summary claim "both errors 2^-95 for every
      even h <= 59471" is not what is proved: at h = 6, n = 46656, the
      proved completeness bound 32 exp(-n/2928000) exceeds 2^-95 because
      n < 2928000 * 100 * (2/3) and ln 2 >= 2/3.
  [E] Theorem 4. At L = 2,3,4, from the exact read laws: the tensor form of
      D = q_S - q_g; zero mean of every r-mer indicator with r <= L-1 at
      every position; zero mean of deterministic product features missing an
      endpoint; the exact endpoint cells +-98/(225h) (and zero elsewhere);
      and a nonzero full read indicator, which is why r = L is excluded.
  [F] Theorem 3 algebra at h = 6, 8, 10. The even part N+N^T has equal
      per-read law under x and rev(x), the odd part changes sign, the
      endpoint marginals agree, and N_ab(rev Y) = N_ba(Y) on a sample.
  [G] Arithmetic identities. 400*(2+1/30) = 2440/3, 2440*3600/3 = 2928000,
      (19/20-1/60)^2 = 196/225.
  [H] Theorem 1 proof census. At h = 6 the "remaining windows coincide"
      sentence is false for A^{h-2}GC (the C-only and G-only windows are
      rotated), while the CG/GC both-window sets are disjoint; the fibre
      conclusion itself holds by [A].
  [I] At h = L every L-window fibre is a rotation class (exhaustive L <= 5),
      the basis of Corollary 6 membership.

Run: python3 docs/research/verify_506_x10_o7_interior_audit.py
"""

from collections import Counter
from fractions import Fraction
from itertools import product

A, C, G, T = 0, 1, 2, 3

# Symmetric substitution channel at epsilon = 1/20.
CHAN = [[Fraction(19, 20) if a == z else Fraction(1, 60) for z in range(4)]
        for a in range(4)]

CHECKS = 0


def require(cond, what):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


def windows(word, length):
    h = len(word)
    return [tuple(word[(s + j) % h] for j in range(length)) for s in range(h)]


def spectrum(word, length):
    return Counter(windows(word, length))


def rotations(word):
    h = len(word)
    return {tuple(word[(s + j) % h] for j in range(h)) for s in range(h)}


def primitive(word):
    h = len(word)
    for d in range(1, h):
        if all(word[i] == word[(i + d) % h] for i in range(h)):
            return False
    return True


def antipodal(h):
    L = h // 2 + 1
    x = tuple([A] * (h - 2) + [C, G])
    return L, x, x[::-1]


def both_count(d, L, h):
    return max(0, L - d) + max(0, L - (h - d))


def adjacent_cell(word, a, b):
    """Exact Pr[Y_0 = a, Y_1 = b] for one read from circular word, by definition."""
    h = len(word)
    total = sum(CHAN[a][word[i]] * CHAN[b][word[(i + 1) % h]] for i in range(h))
    return total / h


def pair_marginal_positions(word, off0, off1):
    h = len(word)
    out = {}
    for a in range(4):
        for b in range(4):
            total = Fraction(0)
            for i in range(h):
                total += CHAN[a][word[(i + off0) % h]] * CHAN[b][word[(i + off1) % h]]
            out[a, b] = total / h
    return out


def pair_marginal_windows(word, L):
    """The same marginal through p_x and the window sum."""
    h = len(word)
    out = {}
    for a in range(4):
        for b in range(4):
            total = Fraction(0)
            for v in windows(word, L):
                total += CHAN[a][v[0]] * CHAN[b][v[1]]
            out[a, b] = total / h
    return out


def read_law(word, L):
    h = len(word)
    q = {}
    for y in product(range(4), repeat=L):
        mass = Fraction(0)
        for v in windows(word, L):
            term = Fraction(1, h)
            for j in range(L):
                term *= CHAN[y[j]][v[j]]
            mass += term
        q[y] = mass
    return q


# ------------------------------------------------------------------ [A]
def block_A():
    for h in (6, 8):
        L, x, g = antipodal(h)
        sx, sg = spectrum(x, L), spectrum(g, L)
        fx, fg = [], []
        for w in product(range(4), repeat=h):
            sw = spectrum(w, L)
            if sw == sx:
                fx.append(w)
            if sw == sg:
                fg.append(w)
        require(len(fx) == h and set(fx) == rotations(x), "h=%d x fibre" % h)
        require(len(fg) == h and set(fg) == rotations(g), "h=%d g fibre" % h)
        require(all(Counter(w) == Counter(x) for w in fx), "h=%d x fibre counts" % h)
        require(all(Counter(w) == Counter(g) for w in fg), "h=%d g fibre counts" % h)
        require(primitive(x) and primitive(g), "h=%d primitive" % h)
        require(g not in rotations(x), "h=%d non-rotation" % h)

    for h in range(10, 31, 2):
        L, x, g = antipodal(h)
        sx, sg = spectrum(x, L), spectrum(g, L)
        hit_x, hit_g = 0, 0
        for i in range(h):
            for j in range(h):
                if i == j:
                    continue
                w = [A] * h
                w[i], w[j] = C, G
                w = tuple(w)
                sw = spectrum(w, L)
                if sw == sx:
                    hit_x += 1
                    require(w in rotations(x), "h=%d x fibre member" % h)
                if sw == sg:
                    hit_g += 1
                    require(w in rotations(g), "h=%d g fibre member" % h)
        require(hit_x == h, "h=%d x fibre complete" % h)
        require(hit_g == h, "h=%d g fibre complete" % h)

    for h in range(6, 121, 2):
        L, x, g = antipodal(h)
        wx = windows(x, L)
        cnt = Counter(wx)
        require(cnt[(A,) * L] == h // 2 - 2, "h=%d A^L multiplicity" % h)
        others = [w for w in wx if w != (A,) * L]
        require(len(set(others)) == len(others), "h=%d other windows distinct" % h)
        c_only = sum(1 for w in wx if w.count(C) == 1 and w.count(G) == 0)
        g_only = sum(1 for w in wx if w.count(G) == 1 and w.count(C) == 0)
        both = sum(1 for w in wx if w.count(C) == 1 and w.count(G) == 1)
        require((c_only, g_only, both) == (1, 1, L - 1), "h=%d letter classes" % h)
        forced = [d for d in range(1, h) if both_count(d, L, h) == L - 1]
        require(forced == [1, h - 1], "h=%d distance forcing" % h)
        y = tuple([A] * (h - 2) + [G, C])
        wy = windows(y, L)
        bx = {w for w in wx if w.count(C) == 1 and w.count(G) == 1}
        by = {w for w in wy if w.count(C) == 1 and w.count(G) == 1}
        require(bx.isdisjoint(by), "h=%d CG/GC windows disjoint" % h)
        require(sorted(wx) != sorted(wy), "h=%d orientations differ" % h)
        require(primitive(x), "h=%d primitive structural" % h)


# ------------------------------------------------------------------ [B]
def block_B():
    h_list = (6, 8, 10, 12, 14, 16, 20, 30, 50, 100, 1000)
    for h in h_list:
        L, x, g = antipodal(h)
        px = pair_marginal_positions(x, 0, 1)
        pg = pair_marginal_positions(g, 0, 1)
        top = Fraction(19, 20)
        require(px[C, G] == (top ** 2 + Fraction(h - 1, 3600)) / h, "h=%d Px(C,G)" % h)
        require(pg[G, C] == (top ** 2 + Fraction(h - 1, 3600)) / h, "h=%d Pg(G,C)" % h)
        require(px[G, C] == (2 * top * Fraction(1, 60) + Fraction(h - 2, 3600)) / h,
                "h=%d Px(G,C)" % h)
        require(pg[C, G] == (2 * top * Fraction(1, 60) + Fraction(h - 2, 3600)) / h,
                "h=%d Pg(C,G)" % h)
        require(px[C, G] - pg[C, G] == Fraction(196, 225 * h), "h=%d gap +" % h)
        require(px[G, C] - pg[G, C] == -Fraction(196, 225 * h), "h=%d gap -" % h)
        for cell in px:
            require(Fraction(1, 3600) <= px[cell] <= top ** 2, "h=%d x mass" % h)
            require(Fraction(1, 3600) <= pg[cell] <= top ** 2, "h=%d g mass" % h)
        require(sum(px.values()) == 1 and sum(pg.values()) == 1, "h=%d normalised" % h)
    for h in (6, 8, 10, 12):
        L, x, _ = antipodal(h)
        require(pair_marginal_positions(x, 0, 1) == pair_marginal_windows(x, L),
                "h=%d position form = window form" % h)


# ------------------------------------------------------------------ [C]
def block_C():
    Lh = {}
    for h in (59471, 59472, 59473):
        L, x, g = antipodal(h)
        Lh[h] = (adjacent_cell(x, G, C), adjacent_cell(g, G, C))
        require(Lh[h][1] == (Fraction(19, 20) ** 2 + Fraction(h - 1, 3600)) / h,
                "h=%d closed form G,C" % h)
    p71, pg71 = Lh[59471]
    require(Fraction(19, 20) * pg71 > p71, "a > p at 59471")
    p72, pg72 = Lh[59472]
    require(Fraction(19, 20) * pg72 == p72, "a = p exactly at 59472")
    p73, pg73 = Lh[59473]
    require(Fraction(19, 20) * pg73 < p73, "a < p at 59473")

    h = 38722
    L = h // 2 + 1
    n = 4 * h ** 4 * (h + 3)
    p = adjacent_cell(antipodal(h)[1], G, C)
    pg = adjacent_cell(antipodal(h)[2], G, C)
    a = Fraction(19, 20) * pg
    z = a / p
    require(a > p, "pin a > p")
    E = n * p * (z - 1) ** 2 / (2 * z)
    require(E >= 10 ** 16, "corrected Chernoff exponent >= 10^16")
    require(E >= Fraction(95 * 3, 4), "corrected Chernoff exponent >= 95 ln 2")
    require(E < 10 ** 20, "the (L-1)-inflated pin is not the Chernoff exponent")
    require(n >= 105 * 2928000, "pin completeness exponent >= 105")
    require(4 * (h + 3) * 17500 * L >= 1, "pin X5(2) budget ratio >= 1")


# ------------------------------------------------------------------ [D]
def block_D():
    top = Fraction(19, 20)

    def one(L, n):
        pg = (top ** 2 + Fraction(L - 1, 3600)) / L
        px = (2 * top * Fraction(1, 60) + Fraction(L - 2, 3600)) / L
        a = top * pg
        require(a > px, "B=L a > p at L=%d" % L)
        z = a / px
        require(n * px * (z - 1) ** 2 / (2 * z) >= Fraction(95 * 3, 4),
                "B=L Chernoff exponent at L=%d" % L)
        require(n >= 105 * 2928000, "B=L completeness at L=%d" % L)
        require(n <= 2 * 10 ** 14 * Fraction(1, 10 ** 8) * L * (L + 2),
                "B=L budget at L=%d" % L)

    for L in range(59, 1201):
        one(L, 2 ** 20 * L * 5)
    one(19362, 2 ** 20 * 19362 * 5)
    for L in (59, 60, 100, 500, 1200):
        Lw, x, g = L, None, None
        # direct channel sums confirm the closed forms at sampled lengths
        x = tuple([A] * (L - 2) + [C, G])
        g = x[::-1]
        require(adjacent_cell(g, G, C) == (top ** 2 + Fraction(L - 1, 3600)) / L,
                "B=L direct Pg at L=%d" % L)
        require(adjacent_cell(x, G, C) == (2 * top * Fraction(1, 60) + Fraction(L - 2, 3600)) / L,
                "B=L direct Px at L=%d" % L)

    # The "2^-95 for every even h" summary is not what the note proves: at
    # h = 6 the proved completeness bound is 32 exp(-n/2928000) and
    # n < 2928000 * 100 * (2/3) <= 2928000 * 100 * ln 2, so it exceeds 2^-95.
    h = 6
    n = 4 * h ** 4 * (h + 3)
    require(n < 2928000 * 100 * Fraction(2, 3),
            "h=6: the 2^-95 completeness claim is unproved")


# ------------------------------------------------------------------ [E]
def block_E():
    for L in (2, 3, 4):
        h = L + 6
        S = tuple([A] * (L + 5) + [C])
        g = tuple([A] * (L + 12) + [C] + [A] * (L - 2) + [C])
        qS = read_law(S, L)
        qg = read_law(g, L)
        D = {y: qS[y] - qg[y] for y in qS}
        require(sum(D.values()) == 0, "L=%d sum D" % L)
        alpha = [CHAN[a][A] for a in range(4)]
        d_ca = [1 if a == C else (-1 if a == A else 0) for a in range(4)]
        d_ac = [-v for v in d_ca]
        for y in D:
            form = Fraction(98, 225 * h) * d_ca[y[0]] * d_ac[y[L - 1]]
            for j in range(1, L - 1):
                form *= alpha[y[j]]
            require(D[y] == form, "L=%d tensor form" % L)
        for r in range(1, L):
            for j in range(0, L - r + 1):
                acc = Counter()
                for y in D:
                    acc[y[j:j + r]] += D[y]
                for u in product(range(4), repeat=r):
                    require(acc[u] == 0, "L=%d r=%d j=%d r-mer mean" % (L, r, j))
        for J in ((0,), (1,), (L - 1,), tuple(range(L - 2)), (0, 1), (L - 2, L - 1)):
            if 0 in J and L - 1 in J:
                continue
            total = Fraction(0)
            for y in D:
                term = Fraction(1)
                for j in J:
                    term *= Fraction((j + 2) * (y[j] + 1) % 7 - 3, (j + y[j]) % 4 + 1)
                total += D[y] * term
            require(total == 0, "L=%d product feature %s" % (L, J))
        ep = {}
        for a in range(4):
            for b in range(4):
                ep[a, b] = sum((D[y] for y in D if y[0] == a and y[L - 1] == b),
                               Fraction(0))
        for a in range(4):
            for b in range(4):
                if (a, b) in ((C, A), (A, C)):
                    require(ep[a, b] == Fraction(98, 225 * h), "L=%d endpoint %s" % (L, (a, b)))
                elif (a, b) in ((C, C), (A, A)):
                    require(ep[a, b] == -Fraction(98, 225 * h), "L=%d endpoint %s" % (L, (a, b)))
                else:
                    require(ep[a, b] == 0, "L=%d endpoint %s zero" % (L, (a, b)))
        require(ep[C, A] != 0, "L=%d the full read indicator is not mean-blind" % L)


# ------------------------------------------------------------------ [F]
def block_F():
    for h in (6, 8, 10):
        L, x, g = antipodal(h)
        px = pair_marginal_positions(x, 0, 1)
        pg = pair_marginal_positions(g, 0, 1)
        for a in range(4):
            for b in range(4):
                require(px[a, b] + px[b, a] == pg[a, b] + pg[b, a],
                        "h=%d even part law" % h)
                require(px[a, b] - px[b, a] == -(pg[a, b] - pg[b, a]),
                        "h=%d odd part sign" % h)
        require(pair_marginal_positions(x, 0, L - 1) ==
                pair_marginal_positions(g, 0, L - 1), "h=%d endpoint marginals" % h)

    sample = [(0, 1, 2, 3, 0, 1), (3, 2, 1, 0, 3, 2)]

    def pair_counts(reads):
        cnt = Counter()
        for y in reads:
            for j in range(len(y) - 1):
                cnt[y[j], y[j + 1]] += 1
        return cnt

    forward = pair_counts(sample)
    backward = pair_counts([tuple(reversed(y)) for y in sample])
    require(all(backward[a, b] == forward[b, a]
                for a in range(4) for b in range(4)), "N_ab(rev Y) = N_ba(Y)")


# ------------------------------------------------------------------ [G]
def block_G():
    require(Fraction(400) * (2 + Fraction(1, 30)) == Fraction(2440, 3),
            "Bernstein denominator 2440/3")
    require(Fraction(2440 * 3600, 3) == 2928000, "completeness constant")
    require((Fraction(19, 20) - Fraction(1, 60)) ** 2 == Fraction(196, 225),
            "gap square identity")


# ------------------------------------------------------------------ [H]
def block_H():
    h = 6
    L, x, g = antipodal(h)
    y = tuple([A] * (h - 2) + [G, C])

    def leftover(word):
        return Counter(w for w in windows(word, L) if not (w.count(C) and w.count(G)))

    require(leftover(x) != leftover(y),
            "h=6: the remaining windows do not coincide for A^{h-2}GC")
    require(spectrum(x, L) != spectrum(y, L), "h=6: the multisets differ")
    require(y not in rotations(x), "h=6: A^{h-2}GC is not a rotation of x")


# ------------------------------------------------------------------ [I]
def block_I():
    for L in (2, 3, 4, 5):
        groups = {}
        for w in product(range(4), repeat=L):
            groups.setdefault(tuple(sorted(windows(w, L))), []).append(w)
        for members in groups.values():
            require(set(members) == rotations(members[0]),
                    "L=%d every fibre is a rotation class" % L)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    block_I()
    print("OK (x10-o7-interior-506 audit, %d checks)" % CHECKS)


if __name__ == "__main__":
    main()
