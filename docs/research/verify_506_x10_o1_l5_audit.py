#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-l5-506.md (#506, M2, O1).

Written for the audit on branch research/506-s50-o1l5audit-20261216.  No code
is imported or copied from the packet verifier
(verify_506_x10_o1_l5.py) or from the packet Go searcher: the cycle
enumerator (iterative bytes DFS from the minimum vertex), the signature
grouping (SHA-256 of the exact reduced normalized marginals, followed by
exact cross-multiplied rechecks of every grouped pair), the fibre
enumeration (backtracking over edge-type counts), and the Euler-fibre
quotients (exact rational Gaussian elimination) are all written here from
the definitions in the note.

Standard library only; exact integers and Fractions; no floating point in
any decision.

Sections
--------
[A] Exhibit S (L=3, S=0011001, C=0011, Y=010): window-sum identity,
    marginal additivity at degrees 1,2,3, simplicity, k=3, the two shared
    edges, singleton fibre, primitivity, petals unequal at degrees 1,2,3,
    S not pair-balanced against C, the Y=0010 correction, and the exact
    F/Q/t_w table at 1<=m,m2<=3.
[B] Exhibit P5 (L=5): simplicity, equal normalized marginals at degrees
    1,2,3 over *all* offset sets, separation at degree 4, window multisets
    differing 8+8 with 4 shared edges, all 12 vertices shared, Q(1,1)=32,
    and all four pinning counts at X=0011 equal to 2 in each word.
[C] Break-point arithmetic: triple length 3 equals L-1 (resp. L) exactly
    at L=4 (resp. L=3), and is smaller for every L>=5.
[D] Small-cap censuses B(q,k) at the seven caps of the packet verifier
    section [D]: exact cycle counts, exact (gcd>1) pair counts, shared-one
    counts over *all* equal pairs, and shared-vertex histograms.
[E] Complete B(2,4) (179 cycles, 12 pairs, histogram, equal lengths,
    degree-4 separation, Q(1,1)=32 on every pair) and the partial B(2,6)
    run to length 24 (163225 cycles, 386 pairs, full audited histogram).
[F] Complete B(2,5): degree-3-only equality coincides with (2,3) equality
    (29384 pairs both ways, identical pair sets, all equal lengths, no
    shared-one pair).
[G] Ternary B(3,4) to length 14: degree-3-only equality again coincides
    with (2,3) equality (18 pairs, no shared-one pair), backing ledger
    item (iv) of the note.
[T] Low-window sanity: complete B(2,2), B(2,3) and B(3,2) contain no
    equal-degree-3 pair at all (finite sanity for Theorem 2.1, whose
    proof is universal and is assessed in the review text, not here).
"""
import collections
import hashlib
import itertools
from fractions import Fraction
from math import factorial, gcd

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


# --------------------------------------------------------------- basics
def W(word, L):
    """Window multiset of a circular word (bytes) as a Counter."""
    n = len(word)
    ext = word + word[:L - 1]
    return collections.Counter(ext[i:i + L] for i in range(n))


def Vset(word, L):
    return set(W(word, L - 1))


def marg(word, offs):
    """Marginal T_offs as Counter of byte patterns (all offset sets)."""
    n = len(word)
    cols = [word[o:] + word[:o] if o else word for o in offs]
    return collections.Counter(zip(*cols)) if len(cols) > 1 else \
        collections.Counter((c,) for c in cols[0])


def norm_marg(word, offs):
    n = len(word)
    return {p: Fraction(c, n) for p, c in marg(word, offs).items()}


def eq_deg(a, b, r, L):
    """Equal normalized degree-r marginals over all offset sets."""
    for offs in itertools.combinations(range(L), r):
        if norm_marg(a, offs) != norm_marg(b, offs):
            return False
    return True


def balanced(s, c, r, L):
    """True iff s is r-balanced against c (exact rational equality)."""
    ns, nc = len(s), len(c)
    for offs in itertools.combinations(range(L), r):
        ms, mc = marg(s, offs), marg(c, offs)
        for p in set(ms) | set(mc):
            if Fraction(ms[p]) * nc != Fraction(mc[p]) * ns:
                return False
    return True


def is_simple(word, L):
    n = len(word)
    ext = word + word[:L - 2] if L > 2 else word
    return len({ext[i:i + L - 1] for i in range(n)}) == n


def canon(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def is_primitive(word):
    n = len(word)
    return all(word != word[:d] * (n // d) for d in range(1, n) if n % d == 0)


# ------------------------------------------------- fibre and BEST quotient
def fibre_words(cnt, L):
    """Set of canonical circular words (bytes) with window multiset cnt."""
    adj = collections.defaultdict(collections.Counter)
    for e, c in cnt.items():
        adj[e[:-1]][e[-1]] += c
    total = sum(cnt.values())
    rem = {u: dict(cc) for u, cc in adj.items()}
    start = min(adj)
    out = set()
    path = bytearray()

    def dfs(u, used):
        if used == total:
            if u == start:
                out.add(canon(bytes(path)))
            return
        for b, c in list(rem.get(u, {}).items()):
            if c:
                rem[u][b] -= 1
                path.append(b)
                dfs(bytes(u[1:] + bytes([b])), used + 1)
                path.pop()
                rem[u][b] += 1

    dfs(start, 0)
    return out


def det_fraction(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [row[:] for row in M]
    det = Fraction(1)
    for k in range(n):
        piv = next((i for i in range(k, n) if A[i][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, n):
            if A[i][k]:
                f = A[i][k] / A[k][k]
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
    return det


def quotient(cnt):
    """(Q, t_w) with Q = t_w prod(out-1)! / prod c! (exact)."""
    verts = sorted({e[:-1] for e in cnt} | {e[1:] for e in cnt})
    pos = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    outd = collections.Counter()
    lap = [[Fraction(0)] * nv for _ in range(nv)]
    for e, c in cnt.items():
        u, v = pos[e[:-1]], pos[e[1:]]
        outd[e[:-1]] += c
        lap[v][v] += c
        if u != v:
            lap[v][u] -= c
    rows = [i for i in range(nv) if i != pos[verts[0]]]
    tw = det_fraction([[lap[i][j] for j in rows] for i in rows])
    num = tw
    for v in verts:
        num *= factorial(outd[v] - 1)
    den = 1
    for c in cnt.values():
        den *= factorial(c)
    return num / den, tw


def scaled_sum(c1, m1, c2, m2):
    out = collections.Counter()
    for e, c in c1.items():
        out[e] += m1 * c
    for e, c in c2.items():
        out[e] += m2 * c
    return out


# ------------------------------------------------------- cycle enumeration
def enum_cycles(q, k, cap=None):
    """Yield canonical simple cycles of B(q,k) with length <= cap (or all).

    Iterative DFS from each start vertex s; other vertices must exceed s.
    The letter sequence is the K digits of s followed by appended edge
    letters; a cycle of nd edges closes back to s and its word is the
    first nd letters.
    """
    nv = q ** k
    L = k + 1
    for s in range(nv):
        digs = []
        x = s
        for _ in range(k):
            digs.append(x % q)
            x //= q
        seq0 = bytes(reversed(digs))
        # stack entries: (current vertex, letter sequence, visited mask)
        stack = [(s, seq0, 1 << s)]
        while stack:
            v, seq, mask = stack.pop()
            depth = len(seq) - k  # edges taken so far
            for b in range(q):
                nxt = (v * q + b) % nv
                nd = depth + 1
                if nxt == s:
                    if cap is None or nd <= cap:
                        w = (seq + bytes([b]))[:nd]
                        yield canon(w)
                elif nxt > s and not (mask >> nxt) & 1:
                    if cap is None or nd < cap:
                        stack.append((nxt, seq + bytes([b]), mask | (1 << nxt)))


def rot(w, t):
    return w[t:] + w[:t] if t else w


def sig_digest(w, r, L):
    """SHA-256 of the exact normalized degree-r data (offsets through 0)."""
    n = len(w)
    h = hashlib.sha256()
    for tail in itertools.combinations(range(1, L), r - 1):
        cols = [w] + [rot(w, t) for t in tail]
        cnt = collections.Counter(zip(*cols))
        for pat in sorted(cnt):
            c = cnt[pat]
            g = gcd(c, n)
            h.update(repr((tail, pat, c // g, n // g)).encode())
    return h.digest()


def exact_eq(a, b, r, L):
    """Exact cross-multiplied equality of normalized degree-r marginals."""
    na, nb = len(a), len(b)
    for tail in itertools.combinations(range(1, L), r - 1):
        offs = (0,) + tail
        ca, cb = marg(a, offs), marg(b, offs)
        for p in set(ca) | set(cb):
            if ca[p] * nb != cb[p] * na:
                return False
    return True


def census(q, k, cap):
    """(ncycles, set of (2,3)-pairs, set of deg3-pairs) over B(q,k), len<=cap.

    Pairs are unordered pairs of canonical words kept after exact recheck;
    the second component uses degree-3 equality alone.  Cycle counts rely
    on enum_cycles; grouping uses digests (equal data -> equal digest, so
    no false negatives; collisions only add rechecked candidates).
    """
    L = k + 1
    groups23 = collections.defaultdict(list)
    groups3 = collections.defaultdict(list)
    ncyc = 0
    for w in enum_cycles(q, k, cap):
        ncyc += 1
        d2 = sig_digest(w, 2, L)
        d3 = sig_digest(w, 3, L)
        groups23[(d2, d3)].append(w)
        groups3[d3].append(w)

    def collect(groups, degs):
        pairs = set()
        for g in groups.values():
            for i in range(len(g)):
                for j in range(i + 1, len(g)):
                    a, b = g[i], g[j]
                    if all(exact_eq(a, b, r, L) for r in degs):
                        pairs.add((a, b) if a <= b else (b, a))
        return pairs

    return ncyc, collect(groups23, (2, 3)), collect(groups3, (3,))


def hist_and_sharedone(pairs, L):
    hist = collections.Counter()
    shared_one = 0
    for a, b in pairs:
        s = len(Vset(a, L) & Vset(b, L))
        hist[s] += 1
        if s == 1:
            shared_one += 1
    return dict(sorted(hist.items())), shared_one


def gcd_pairs(pairs):
    return {(a, b) for a, b in pairs if gcd(len(a), len(b)) > 1}


# --------------------------------------------------------------- sections
def sec_A():
    L = 3
    S = bytes([0, 0, 1, 1, 0, 0, 1])
    C = bytes([0, 0, 1, 1])
    Y = bytes([0, 1, 0])
    check(W(S, L) == W(C, L) + W(Y, L), "[A] c_S = 1_C + 1_Y")
    for r in (1, 2, 3):
        ok = True
        for offs in itertools.combinations(range(L), r):
            tot = collections.Counter()
            for cc in (marg(C, offs), marg(Y, offs)):
                tot.update(cc)
            if tot != marg(S, offs):
                ok = False
        check(ok, "[A] marginal additivity at degree %d (Lemma 1.1 base)" % r)
    check(is_simple(C, L) and is_simple(Y, L), "[A] petals simple")
    check(C != Y and canon(C) != canon(Y), "[A] petals distinct")
    sv = Vset(C, L) & Vset(Y, L)
    check(sv == {b"\x00\x00", b"\x00\x01", b"\x01\x00"}, "[A] shared vertices %s" % sorted(sv))
    se = set(W(C, L)) & set(W(Y, L))
    check(se == {b"\x00\x00\x01", b"\x01\x00\x00"}, "[A] shared edges %s" % sorted(se))
    check(canon(S) in fibre_words(W(S, L), L), "[A] S in its fibre")
    check(fibre_words(W(C, L) + W(Y, L), L) == {canon(S)},
          "[A] singleton fibre {S}")
    check(is_primitive(S), "[A] S primitive")
    for r in (1, 2, 3):
        check(not eq_deg(C, Y, r, L), "[A] petals differ at degree %d" % r)
    check(not balanced(S, C, 2, L), "[A] S not pair-balanced against C")
    check(not balanced(S, C, 3, L), "[A] S not triple-balanced against C")
    Ybad = bytes([0, 0, 1, 0])
    check(W(Ybad, L) - W(S, L) == collections.Counter({b"\x00\x00\x00": 1}),
          "[A] Y=0010 has the extra window 000 absent from c_S (R-F1 fix)")
    expected = {(1, 1): (1, Fraction(1), 4), (1, 2): (1, Fraction(1), 9),
                (1, 3): (1, Fraction(1), 16), (2, 1): (1, Fraction(1), 18),
                (2, 2): (2, Fraction(3, 2), 32), (2, 3): (2, Fraction(2), 50),
                (3, 1): (1, Fraction(1), 48), (3, 2): (2, Fraction(2), 75),
                (3, 3): (4, Fraction(10, 3), 108)}
    for (m, m2), (f, qq, tw) in sorted(expected.items()):
        cnt = scaled_sum(W(C, L), m, W(Y, L), m2)
        check(len(fibre_words(cnt, L)) == f, "[A] F(%d,%d)=%d" % (m, m2, f))
        Q, t = quotient(cnt)
        check(Q == qq and t == tw,
              "[A] Q(%d,%d)=%s t_w=%d" % (m, m2, qq, tw))


def sec_B():
    L = 5
    A = bytes(int(ch) for ch in "000110111001")
    B = bytes(int(ch) for ch in "000100111011")
    check(is_simple(A, L) and is_simple(B, L), "[B] P5 words simple")
    check(canon(A) != canon(B), "[B] P5 words distinct")
    check(len(A) == len(B) == 12, "[B] equal lengths 12")
    for r in (1, 2, 3):
        check(eq_deg(A, B, r, L), "[B] equal normalized degree %d (all offsets)" % r)
    check(not eq_deg(A, B, 4, L), "[B] separation at degree 4")
    wa, wb = W(A, L), W(B, L)
    only_a = sum((wa - wb).values())
    only_b = sum((wb - wa).values())
    check(only_a == 8 and only_b == 8, "[B] window multisets differ 8+8")
    check(len(set(wa) & set(wb)) == 4, "[B] 4 shared edges")
    check(len(Vset(A, L) & Vset(B, L)) == 12, "[B] all 12 vertices shared")
    Q, t = quotient(wa + wb)
    check(Q == 32, "[B] Q(1,1)=32 (t_w=%s)" % t)
    X = bytes([0, 0, 1, 1])
    check(X in Vset(A, L) and X in Vset(B, L), "[B] 0011 is a shared vertex")
    for offs in itertools.combinations(range(4), 3):
        phi = bytes(X[o] for o in offs)
        check(marg(A, offs)[tuple(phi)] == 2 and marg(B, offs)[tuple(phi)] == 2,
              "[B] pinning count 2 at %s %s" % (offs, tuple(phi)))
    # every offs-pattern pair: the two displayed patterns with count 2
    seen = {(offs, tuple(X[o] for o in offs)) for offs in itertools.combinations(range(4), 3)}
    check(seen == {((0, 1, 2), (0, 0, 1)), ((1, 2, 3), (0, 1, 1)),
                   ((0, 1, 3), (0, 0, 1)), ((0, 2, 3), (0, 1, 1))},
          "[B] pinning patterns match the note")


def sec_C():
    for L in range(5, 10):
        check(3 < L - 1 and 3 < L, "[C] at L=%d triple length 3 < vertex %d, window %d"
              % (L, L - 1, L))
    check(3 == 4 - 1, "[C] at L=4 the triple length equals the vertex length 3")
    check(3 == 3, "[C] at L=3 the triple length equals the window length 3")
    check(3 != 5 - 1 and 3 != 5, "[C] at L=5 no triple is a vertex or a window")


def sec_D():
    expected = {(3, 4, 10): (6841, 0, {}), (3, 4, 12): (42334, 3, {12: 3}),
                (4, 4, 8): (10804, 0, {}), (3, 5, 10): (8590, 0, {}),
                (3, 5, 12): (59905, 3, {4: 3}), (4, 5, 8): (11296, 0, {}),
                (4, 3, 10): (87828, 0, {})}
    for (q, k, cap), (nc, npairs, hist) in sorted(expected.items()):
        L = k + 1
        n, pairs, _p3 = census(q, k, cap)
        gp = gcd_pairs(pairs)
        h, s1 = hist_and_sharedone(gp, L)
        _ha, s1all = hist_and_sharedone(pairs, L)
        check(n == nc, "[D] B(%d,%d)<=%d cycles=%d" % (q, k, cap, nc))
        check(len(gp) == npairs and h == hist,
              "[D] B(%d,%d)<=%d pairs=%d hist=%s" % (q, k, cap, npairs, hist))
        check(s1 == 0 and s1all == 0,
              "[D] B(%d,%d)<=%d no shared-one pair (gcd>1 and all)"
              % (q, k, cap))
        check(len(pairs) == len(gp),
              "[D] B(%d,%d)<=%d pairsAll==pairsGcd" % (q, k, cap))


def sec_E():
    n, pairs, p3 = census(2, 4, None)
    gp = gcd_pairs(pairs)
    h, s1 = hist_and_sharedone(gp, 5)
    check(n == 179, "[E] complete B(2,4) cycles=179")
    check(len(gp) == 12 and h == {12: 1, 13: 2, 14: 3, 15: 4, 16: 2},
          "[E] complete B(2,4) pairs/histogram")
    check(s1 == 0 and len(pairs) == len(gp), "[E] B(2,4) no shared-one pair")
    _h3, s1d3 = hist_and_sharedone(p3, 5)
    check(p3 == pairs and s1d3 == 0,
          "[E] B(2,4) degree-3-only pairs == (2,3) pairs, none shared-one")
    ok = True
    for a, b in gp:
        if not (len(a) == len(b) and not exact_eq(a, b, 4, 5)
                and quotient(W(a, 5) + W(b, 5))[0] == 32):
            ok = False
    check(ok, "[E] every B(2,4) pair: equal lengths, degree-4 separated, Q=32")
    n, pairs, _p3 = census(2, 6, 24)
    gp = gcd_pairs(pairs)
    h, s1 = hist_and_sharedone(gp, 7)
    full = {0: 1, 2: 1, 4: 6, 5: 2, 6: 5, 8: 18, 9: 4, 10: 13, 11: 18,
            12: 36, 13: 6, 14: 14, 15: 14, 16: 16, 18: 1, 19: 2, 20: 8,
            21: 12, 22: 29, 23: 62, 24: 118}
    check(n == 163225, "[E] partial B(2,6)<=24 cycles=163225")
    check(len(gp) == 386 and h == full, "[E] partial B(2,6) pairs/histogram")
    check(s1 == 0 and len(pairs) == len(gp), "[E] B(2,6)<=24 no shared-one pair")
    check(all(len(a) == len(b) for a, b in gp),
          "[E] every B(2,6)<=24 pair has equal lengths")


def sec_F():
    n, p23, p3 = census(2, 5, None)
    g23, g3 = gcd_pairs(p23), gcd_pairs(p3)
    check(n == 30176, "[F] complete B(2,5) cycles=30176")
    check(len(g23) == 29384 and len(p23) == 29384, "[F] B(2,5) (2,3) pairs=29384")
    check(len(g3) == 29384 and len(p3) == 29384, "[F] B(2,5) degree-3 pairs=29384")
    check(g23 == g3 and p23 == p3, "[F] degree-3 pair set == (2,3) pair set")
    h, s1 = hist_and_sharedone(g3, 6)
    check(s1 == 0, "[F] B(2,5) degree-3: no shared-one pair")
    check(all(len(a) == len(b) for a, b in g3),
          "[F] every B(2,5) degree-3 pair has equal lengths")
    check(min(h) >= 4, "[F] B(2,5) minimum shared vertices >=4 (min=%d)" % min(h))


def sec_G():
    n, p23, p3 = census(3, 4, 14)
    check(n == 261142, "[G] ternary B(3,4)<=14 cycles=261142")
    check(len(p3) == 18 and len(gcd_pairs(p3)) == 18,
          "[G] degree-3-only pairs=18")
    check(p3 == p23, "[G] degree-3 pair set == (2,3) pair set")
    h, s1 = hist_and_sharedone(p3, 5)
    check(s1 == 0 and h == {12: 3, 13: 6, 14: 9},
          "[G] no shared-one pair; histogram matches")


def sec_T():
    for (q, k, ncyc) in [(2, 2, 6), (2, 3, 19)]:
        n, p23, p3 = census(q, k, None)
        check(n == ncyc, "[T] complete B(%d,%d) cycles=%d" % (q, k, ncyc))
        check(len(p3) == 0 and len(p23) == 0,
              "[T] B(%d,%d): no equal-degree-3 pair at all" % (q, k))
    n, p23, p3 = census(3, 2, None)
    check(len(p3) == 0 and len(p23) == 0,
          "[T] complete B(3,2) (L=3): no equal-degree-3 pair at all")


def main():
    sec_A()
    sec_B()
    sec_C()
    sec_D()
    sec_T()
    sec_E()
    sec_F()
    sec_G()
    if FAILS:
        print("FAILED", len(FAILS), "of", CHECKS, "checks")
        for f in FAILS:
            print("  FAIL:", f)
        raise SystemExit(1)
    print("OK", CHECKS, "checks passed")


if __name__ == "__main__":
    main()
