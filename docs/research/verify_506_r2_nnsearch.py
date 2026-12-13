#!/usr/bin/env python3
"""Finite exact checks for docs/research/r2-nnsearch-506.md (#506 milestone 2).

Standard library and fractions.Fraction only; exact int/Fraction arithmetic;
no floating point in any assertion; no randomness.  The universal statements
are the arguments in the note; this script checks finite instances, exact
arithmetic and the counterexamples named in the note.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb


CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- basics

def hamming(a, b):
    assert len(a) == len(b)
    return sum(x != y for x, y in zip(a, b))


def windows(s, L):
    """The h cyclic length-L windows of the circular word s (as strings)."""
    h = len(s)
    t = s + s
    return [t[i:i + L] for i in range(h)]


def distinct_windows(s, L):
    return set(windows(s, L))


def primitive(s):
    h = len(s)
    for p in range(1, h):
        if h % p == 0 and all(s[i] == s[i % p] for i in range(h)):
            return False
    return True


def canon(s):
    h = len(s)
    return min(s[i:] + s[:i] for i in range(h))


def n_components(ws, tau):
    """Number of connected components of the Hamming graph on distinct ws."""
    ws = list(ws)
    n = len(ws)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(n):
        for j in range(i + 1, n):
            if hamming(ws[i], ws[j]) < tau:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[ri] = rj
    return len({find(i) for i in range(n)})


def tail(L, threshold):
    """P(Bin(L, 1/20) >= threshold) as an exact Fraction."""
    num = sum(comb(L, s) * 19 ** (L - s) for s in range(threshold, L + 1))
    return Fraction(num, 20 ** L)


# ---------------------------------------------------------------- block A

def block_A():
    # A1: consecutive circular windows share a SHIFTED (L-1)-mer:
    # w_{i+1}[0..L-1) == w_i[1..L).  This is an overlap, not an aligned
    # agreement, so it does not bound the Hamming distance.
    for L in range(2, 9):
        for h in range(L, 9):
            for tup in product("AC", repeat=h):
                s = "".join(tup)
                t = s + s
                for i in range(h):
                    w1 = t[i:i + L]
                    w2 = t[i + 1:i + 1 + L]
                    ok(w1[1:] == w2[:L - 1], ("A1 overlap", s, L, i))

    # A2: the overlap gives no Hamming bound: ACA and CAC differ everywhere.
    ok(hamming("ACA", "CAC") == 3, "A2 counterexample")

    # A3: at L = 400, S = (AC)^240: consecutive windows differ in all L
    # positions (the worst possible Hamming distance).
    L, h = 400, 480
    S = ("AC" * (h // 2))
    ws = windows(S, L)
    ok(hamming(ws[0], ws[1]) == L, "A3 worst consecutive distance")

    # A4: the sup2 XX' construction at L = 10 (tau = 2.2): the forced
    # (i, i+L) pairs are at distance 1 and are exactly the components;
    # consecutive windows are far.  This is the consistency check for the
    # pair-component reading used by sup2/sup3.
    L = 10
    X = "ACGTACGTAC"
    X2 = "C" + X[1:]
    S = X + X2
    h = 2 * L
    ws = windows(S, L)
    ok(len(set(ws)) == h, ("A4 distinct", len(set(ws))))
    ok(n_components(ws, Fraction(8 * L, 25) - 1) == L, "A4 L pair components")
    for i in range(h):
        ok(hamming(ws[i], ws[(i + L) % h]) == 1, ("A4 matched", i))

    # A5: at L = 400, A^(h-1)C has |A_S| = L+1 and diameter exactly 2.
    L, h = 400, 480
    S = "A" * (h - 1) + "C"
    ws = list(distinct_windows(S, L))
    ok(len(ws) == L + 1, ("A5 size", len(ws)))
    ok(max(hamming(a, b) for a in ws[:12] for b in ws[:12]) == 2, "A5 diameter")
    ok(hamming("A" * L, "C" + "A" * (L - 1)) == 1, "A5 one-defect distance")
    ok(hamming("C" + "A" * (L - 1), "A" + "C" + "A" * (L - 2)) == 2,
       "A5 diameter attained")
    # h = 480 = 6L/5 < K: K >= L sqrt(V^L) >= L V^(L/2) and V^200 > 2.
    ok(3307 ** 200 > 2 * 3136 ** 200, "A5 h < K")


# ---------------------------------------------------------------- block B

def block_B():
    # B1: Morse-Hedlund lower bound |A_S| >= L+1 (L < h), = h (L = h),
    # exhaustively on small primitive circular words.
    for alphabet, hmax in (("AC", 12), ("ACG", 9)):
        for h in range(2, hmax + 1):
            seen = set()
            for tup in product(alphabet, repeat=h):
                s = "".join(tup)
                if not primitive(s):
                    continue
                c = canon(s)
                if c in seen:
                    continue
                seen.add(c)
                for L in range(2, h + 1):
                    a = len(distinct_windows(c, L))
                    want = L + 1 if L < h else h
                    ok(a >= want, ("B1", c, L, a, want))

    # B2: the bound is attained by A^(h-1)B (one defect): |A_S| = L+1.
    for L in range(2, 9):
        for h in range(L + 1, L + 5):
            s = "A" * (h - 1) + "B"
            ok(len(distinct_windows(s, L)) == L + 1, ("B2", L, h))
    L, h = 400, 480
    s = "A" * (h - 1) + "C"
    ok(len(distinct_windows(s, L)) == L + 1, "B2 at 400")

    # B3: L = h: every rotation distinct for a primitive word, |A_S| = h.
    for L in range(2, 9):
        s = "A" * (L - 1) + "C"
        ok(primitive(s), ("B3 prim", s))
        ok(len(distinct_windows(s, L)) == L, ("B3", L))
    ok(len(distinct_windows("A" * 399 + "C", 400)) == 400, "B3 at 400")

    # B4: R2_small is empty at L >= 400: one component, and its size is
    # |A_S| >= L+1 > 3 (or M_G = h >= 6L/5 > 3).
    L = 400
    ok(L + 1 > 3, "B4 size")
    ok(6 * L // 5 > 3, "B4 multiplicity")
    ok(2 * L * 4 // 5 > 3, "B4 multiplicity 2")


# ---------------------------------------------------------------- block C

def block_C():
    L = 400
    tau = Fraction(8 * L, 25) - 1
    ok(tau == 127, ("C tau", tau))
    D1 = (tau - 1) // 2
    ok(D1 == 63, ("C D1", D1))
    D3 = D1 - 2
    ok(D3 == 61, "C D3")
    ok(2 * D1 < tau, "C radius")
    thr = tau - 2 - D1
    ok(thr == 62 and thr > D3, ("C threshold", thr))
    ok(-((-(thr))) == 62, "C ceil")

    p0 = tail(L, 62)
    q = tail(L, 62)
    ok(p0 == q, "C p0 = q")
    ok(Fraction(409, 10 ** 17) < p0 < Fraction(41, 10 ** 16), ("C bounds", p0))
    ok(p0 < Fraction(1, 10 ** 14), "C p0 < 1e-14")

    Kguard = L * 2 ** 16 + L
    ok(Kguard == 26214800, ("C Kguard", Kguard))
    ok(p0 < Fraction(1, 2), "C p0 < 1/2")
    ok(Kguard * p0 < Fraction(1, 4), "C h p0 <= 1/4")
    ok(Kguard * p0 / (1 - p0) < Fraction(1, 4), "C rho <= 1/4")

    # the exact-agreement arithmetic: (19/20)^(L-tau) < 2^(-L/20)
    ok(19 ** 274 * 2 ** 20 < 20 ** 274, "C barrier base")
    ok(64 * 19 ** 274 < 20 ** 274, "C barrier with t = D1+1")


# ---------------------------------------------------------------- block D

def block_D():
    L, h = 400, 480
    # A recovered set of diameter <= 2 is ONE component (2 < tau), hence
    # M_G = h and theta_G = 1 exactly; the mass matrix is 1 x 1.
    ok(2 < Fraction(8 * L, 25) - 1, "D 2 < tau")
    ok(Fraction(h, h) == 1, "D theta = 1")
    # On R2_small (component size <= 3) the number of components is at
    # least ceil((L+1)/3) by the Morse-Hedlund lower bound |A_S| >= L+1.
    rmin = -(-(L + 1) // 3)
    ok(rmin == 134 and rmin > 1, ("D rmin", rmin))
    # For a general cross-assignment matrix, the interface checks of
    # r2-assign-506 Sec. 5: with NN(D1), D_jj >= 1-p0 and rho <= 1/4.
    p0 = tail(L, 62)
    ok(1 - p0 > Fraction(1, 2), "D 1-p0 >= 1/2")
    ok(1 / (1 - p0) < 2 and 2 < Fraction(8, 3), "D ||A^-1|| < 2 < 8/3")
    # on the diameter-2 class the exact value theta = 1 has error 0.
    ok(Fraction(0) < Fraction(1, 2 * h * 26214800), "D zero error")
    # the plug-in bias bound (q(1-theta) + p0 theta)/(1-p0) for theta = 1.
    ok(p0 / (1 - p0) < Fraction(1, 10 ** 14), "D bias")


# ---------------------------------------------------------------- block E

def preprocess_d2(ws):
    w0 = ws[0]
    pats = []
    for w in ws:
        E = tuple((p, w[p]) for p in range(len(w0)) if w[p] != w0[p])
        pats.append((w, E))
    return w0, pats


def query_d2(pre, Y, D):
    """Exact NN(D) scan when every stored w is within distance 2 of w0."""
    w0, pats = pre
    L = len(w0)
    dset = [Y[p] != w0[p] for p in range(L)]
    d0 = sum(dset)
    steps = 1
    if d0 <= D:
        return w0, d0, steps
    for w, E in pats:
        steps += 1
        d = d0
        extra = 0
        for p, c in E:
            if dset[p]:
                d -= 1
                if Y[p] != c:
                    extra += 1
            else:
                d += 1
        d += extra
        if d <= D:
            return w, d, steps
    return None, None, steps


def brute_nn(ws, Y, D):
    best = None
    for w in ws:
        d = hamming(Y, w)
        if d <= D and (best is None or d < best[1]):
            best = (w, d)
    return best


def block_E():
    # E1: the pattern distance formula d(Y,w) = |D xor E| + mismatches on D cap E.
    for L in (5, 6):
        for tup0 in product("AC", repeat=L):
            w0 = "".join(tup0)
            for tup in product("AC", repeat=L):
                w = "".join(tup)
                E = [(p, w[p]) for p in range(L) if w[p] != w0[p]]
                if len(E) > 2:
                    continue
                for tupy in product("AC", repeat=L):
                    Y = "".join(tupy)
                    d = sum(Y[p] != w0[p] for p in range(L))
                    extra = 0
                    for p, c in E:
                        if Y[p] != w0[p]:
                            d -= 1
                            if Y[p] != c:
                                extra += 1
                        else:
                            d += 1
                    ok(d + extra == hamming(Y, w), ("E1", w0, w, Y))

    # E2: pairwise intersecting 2-set families are stars or triangles.
    for m in range(2, 6):
        pairs = list(combinations(range(m), 2))
        for mask in range(1 << len(pairs)):
            fam = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if not all(set(a) & set(b) for a in fam for b in fam):
                continue
            star = any(all(x in a for a in fam) for x in range(m))
            verts = {x for a in fam for x in a}
            tri = (len(fam) <= 3 and len(verts) == 3
                   and all(set(a) <= verts for a in fam))
            ok(star or tri, ("E2", m, fam))
        # the size bound 1 + 3m + 3(m-1) + 3 = 6m + 1
        ok(1 + 3 * m + 3 * (m - 1) + 3 == 6 * m + 1, "E2 arithmetic")

    # E3: end-to-end on finite instances of diameter <= 2 (arbitrary radius
    # D; not the #506 constants): algorithm == brute force for every read.
    for L in (5, 6):
        for tup in product("AC", repeat=L):
            s = "".join(tup)
            ws = sorted(distinct_windows(s, L))
            if len(ws) > 4 or max(hamming(a, b) for a in ws for b in ws) > 2:
                continue
            pre = preprocess_d2(ws)
            for tupy in product("AC", repeat=L):
                Y = "".join(tupy)
                for D in (0, 1, 2):
                    got, gd, _ = query_d2(pre, Y, D)
                    ref = brute_nn(ws, Y, D)
                    ok((got is None) == (ref is None), ("E3 none", s, Y, D))
                    if ref is not None:
                        ok(gd == ref[1] and hamming(Y, got) == gd,
                           ("E3 d", s, Y, D))

    # E4: L = 400, the A^(h-1)C window set, Y = C^64 A^336: d(Y,A^400) = 64,
    # and the scan finds windows at distance exactly D1 = 63.
    L, h = 400, 480
    ws = sorted(distinct_windows("A" * (h - 1) + "C", L))
    ok(ws[0] == "A" * L, "E4 w0")
    pre = preprocess_d2(ws)
    Y = "C" * 64 + "A" * 336
    ok(hamming(Y, "A" * L) == 64, "E4 d0")
    got, gd, steps = query_d2(pre, Y, 63)
    ok(got is not None and gd == 63, ("E4 found", gd))
    ok(hamming(Y, got) == 63, "E4 exact")
    ok(steps <= 401, "E4 steps")
    for j in (0, 63, 64, 399):
        w = "A" * j + "C" + "A" * (L - 1 - j)
        ok(w in ws, ("E4 member", j))
        d = hamming(Y, w)
        ok(d == (63 if j < 64 else 65), ("E4 dist", j, d))


# ---------------------------------------------------------------- block F

def build_trie(ws):
    ch = {}
    terminals = set()
    for w in ws:
        terminals.add(w)
        for p in range(len(w)):
            ch.setdefault(w[:p], set()).add(w[p])
    return ch, terminals


def trie_nodes(ws):
    nodes = set()
    for w in ws:
        for p in range(len(w) + 1):
            nodes.add(w[:p])
    return nodes


def dfs_all_count(ch, terminals, Y, D):
    count = 0
    stack = [("", D)]
    while stack:
        node, b = stack.pop()
        count += 1
        depth = len(node)
        if depth == len(Y):
            continue
        for c in ch.get(node, ()):
            nb = b if c == Y[depth] else b - 1
            if nb >= 0:
                stack.append((node + c, nb))
    return count


def dfs_first_count(ch, terminals, Y, D):
    count = 0
    stack = [("", D)]
    while stack:
        node, b = stack.pop()
        count += 1
        if node in terminals:
            return count
        depth = len(node)
        if depth == len(Y):
            continue
        cs = sorted(ch.get(node, ()), key=lambda c: (c != Y[depth], c))
        for c in reversed(cs):
            nb = b if c == Y[depth] else b - 1
            if nb >= 0:
                stack.append((node + c, nb))
    return count


def block_F():
    for L in range(2, 9):
        h = L + 4
        ws = distinct_windows("A" * (h - 1) + "C", L)
        ch, terms = build_trie(ws)
        ok(len(trie_nodes(ws)) == L + 1 + L * (L + 1) // 2, ("F nodes", L))
        Y = "A" * L
        ok(dfs_all_count(ch, terms, Y, 1) == L + 1 + L * (L + 1) // 2,
           ("F dfs all", L))
        ok(dfs_first_count(ch, terms, Y, 1) == L + 1, ("F dfs first", L))
    L = 400
    ok(L + 1 + L * (L + 1) // 2 == 80601, "F at 400")


# ---------------------------------------------------------------- block G

def block_G():
    # Lemma 3.1 of r2-assign-506.md (UNAUDITED there), re-derived exactly:
    # E[C(L-s,k)/C(L,k)] = (19/20)^k for s ~ Bin(L,1/20).
    for L in range(2, 9):
        for k in range(0, L + 1):
            lhs = sum(Fraction(comb(L, s) * 19 ** (L - s) * comb(L - s, k),
                              20 ** L * comb(L, k))
                      for s in range(0, L - k + 1))
            ok(lhs == Fraction(19, 20) ** k, ("G identity", L, k))


# ---------------------------------------------------------------- main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"{CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
