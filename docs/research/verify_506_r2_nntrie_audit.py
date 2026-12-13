#!/usr/bin/env python3
"""Independent exact checks for the nntrie audit of r2-nnsearch-506.md and
r2-trie-506.md (#506 milestone 2, exactly epsilon = 1/20).

Standard library and fractions.Fraction only.  Every decision is an exact
integer or Fraction comparison; there is no floating point in any check, no
randomness, and no import of the audited notes' own verifiers (the code here
is written independently).  The universal statements are the arguments in
docs/research/r2-nntrie-audit-506.md; this script checks their finite
instances, the exact counts and the exact arithmetic.

Run: python3 docs/research/verify_506_r2_nntrie_audit.py
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from math import comb

CHECKS = 0


def ok(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(label)


# ------------------------------------------------------------------ basics

def hamming(a, b) -> int:
    assert len(a) == len(b)
    return sum(x != y for x, y in zip(a, b))


def windows(s, L: int) -> list:
    h = len(s)
    t = s + s
    return [t[i:i + L] for i in range(h)]


def distinct_windows(s, L: int) -> set:
    return set(windows(s, L))


def spectrum(s, L: int) -> tuple:
    """The length-L window multiset of the circular word s, as a sorted tuple."""
    return tuple(sorted(windows(s, L)))


def rotations(s) -> set:
    h = len(s)
    return {s[r:] + s[:r] for r in range(h)} if isinstance(s, str) else {
        tuple(s[(r + i) % h] for i in range(h)) for r in range(h)}


def primitive(s) -> bool:
    h = len(s)
    for d in range(1, h):
        if h % d == 0 and all(s[i] == s[i % d] for i in range(h)):
            return False
    return True


def canon(s):
    h = len(s)
    return min(s[i:] + s[:i] for i in range(h))


def de_bruijn_binary(n: int) -> list[int]:
    """Binary de Bruijn sequence of order n, length 2^n.

    Independent implementation: concatenation of the Lyndon words whose
    length divides n (Fredricksen-Maiorana-Kessler), a different code path
    from the recursive FKM used by verify_506_r2_trie.py and
    verify_506_r2_nnsearch.py.
    """
    def lyndon_words(n: int):
        w = [0]
        while w:
            yield list(w)
            x = (w * (n // len(w) + 1))[:n]
            while x and x[-1] == 1:
                x.pop()
            if x:
                x[-1] = 1
            w = x

    seq: list[int] = []
    for word in lyndon_words(n):
        if n % len(word) == 0:
            seq.extend(word)
    return seq


def m_of_L(L: int) -> int:
    m = 0
    while (1 << m) * 5 < 6 * L:  # 2^m >= 6L/5
        m += 1
    return m + -((-L) // 100)


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def tail(L: int, threshold: int) -> Fraction:
    """P(Bin(L, 1/20) >= threshold), exact."""
    num = sum(comb(L, s) * 19 ** (L - s) for s in range(threshold, L + 1))
    return Fraction(num, 20 ** L)


def D1_of(L: int) -> int:
    return (4 * L) // 25 - 1


# ------------------------------------------------------------------ [A]
# Morse-Hedlund floor and the A^(h-1)C fibre.

def block_A() -> None:
    # A1: exhaustive Morse-Hedlund floor on primitive circular words.
    for alphabet, hmax in (("AC", 10), ("ACG", 8)):
        for h in range(2, hmax + 1):
            seen = set()
            for tup in itertools.product(alphabet, repeat=h):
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
                    ok(a >= want, ("A1 Morse-Hedlund", c, L, a, want))

    # A2: the floor is attained by A^(h-1)C: |A_S| = L+1 for h > L,
    # and the exact window set has the displayed form.
    for L in range(2, 8):
        for h in range(L + 1, L + 5):
            S = "A" * (h - 1) + "C"
            ws = distinct_windows(S, L)
            ok(len(ws) == L + 1, ("A2 size", L, h))
            want = {"A" * L} | {
                "A" * j + "C" + "A" * (L - 1 - j) for j in range(L)}
            ok(ws == want, ("A2 exact set", L, h))

    # A3: own-length L-spectrum fibre of A^(h-1)C is a singleton rotation
    # class (the cited open-problem statement, checked exhaustively small).
    for L in range(2, 6):
        for h in range(L + 1, 9):
            S = "A" * (h - 1) + "C"
            spec = spectrum(S, L)
            rots = rotations(S)
            hits = 0
            for tup in itertools.product("AC", repeat=h):
                T = "".join(tup)
                if spectrum(T, L) == spec:
                    hits += 1
                    ok(T in rots, ("A3 fibre non-rotation", L, h, T))
            ok(hits == h, ("A3 fibre count", L, h, hits))

    # A4: the consecutive-window overlap is shifted, not aligned.
    for L in range(2, 8):
        for h in range(L, 8):
            for tup in itertools.product("AC", repeat=h):
                s = "".join(tup)
                t = s + s
                for i in range(h):
                    w1 = t[i:i + L]
                    w2 = t[i + 1:i + 1 + L]
                    ok(w1[1:] == w2[:L - 1], ("A4 overlap", s, L, i))
    ok(hamming("ACA", "CAC") == 3, "A4 ACA vs CAC")
    S = "AC" * 240
    ok(hamming(windows(S, 400)[0], windows(S, 400)[1]) == 400, "A4 (AC)^240")


# ------------------------------------------------------------------ [B]
# De Bruijn facts, factor complexity, singleton fibre.

SEQS: dict[int, list[int]] = {}


def block_B() -> None:
    for m in range(1, 14):
        s = de_bruijn_binary(m)
        SEQS[m] = s
        h = 2 ** m
        ok(len(s) == h, ("B1 length", m, len(s)))
        ok(len({tuple(s[(i + j) % h] for j in range(m))
                for i in range(h)}) == h, ("B1 m-mers", m))
        ok(primitive(tuple(s)), ("B1 primitive", m))

    # B2: factor complexity p(k) = min(2^k, 2^m).
    for m in (1, 2, 3, 4, 5):
        s = SEQS[m]
        h = 2 ** m
        for L in range(m + 1, min(h, 8) + 1):
            for k in range(0, L + 1):
                a = len({tuple(s[(i + j) % h] for j in range(k))
                         for i in range(h)})
                ok(a == min(2 ** k, h), ("B2 p(k)", m, L, k, a))

    # B3: singleton own-length L-spectrum fibre, exhaustive small.
    for (m, L) in ((3, 4), (3, 5), (3, 6), (4, 5)):
        s = SEQS[m]
        h = 2 ** m
        spec = tuple(sorted(tuple(s[(i + j) % h] for j in range(L))
                            for i in range(h)))
        rots = rotations(tuple(s))
        hits = 0
        for tup in itertools.product((0, 1), repeat=h):
            if tuple(sorted(tuple(tup[(i + j) % h] for j in range(L))
                            for i in range(h))) == spec:
                hits += 1
                ok(tup in rots, ("B3 non-rotation", m, L, tup))
        ok(hits == h, ("B3 count", m, L, hits))


# ------------------------------------------------------------------ [C]
# R2 arithmetic of the de Bruijn family.

def block_C() -> None:
    for L in range(400, 801):
        m = m_of_L(L)
        h = 1 << m
        D1 = D1_of(L)
        ok(5 * h >= 6 * L, ("C R2 lower", L))
        ok(h * h * 3136 ** L < L * L * 3307 ** L, ("C R2 upper", L))
        ok(m <= D1, ("C m<=D1", L))
        ok(m < L, ("C m<L", L))
        ok(h >= L, ("C h>=L", L))
        # Lemma 3.1 needs L >= m+1.
        ok(L >= m + 1, ("C L>=m+1", L))

    # exact K at L = 400 and the L=400 instance
    L = 400
    m = m_of_L(L)
    h = 1 << m
    num = L * 3307 ** (L // 2)
    den = 3136 ** (L // 2)
    K = (num + den - 1) // den
    ok(m == 13 and h == 8192, "C m(400)")
    ok(K > h, "C h<K at 400")
    ok(5 * h >= 6 * L, "C lower at 400")
    # Kguard definition and the h < K <= Kguard bound are separate imports;
    # here only the arithmetic K > h is checked exactly.

    # the two exact integer inequalities used for the h<K proof
    ok(3307 ** 250 > (1 << 19) * 3136 ** 250, "C V^250 > 2^19")
    ok(24 ** 8 < (1 << 19) * 5 ** 8, "C log2(24/5) < 19/8")

    # the Hamming ball at (L, D1) = (400, 63)
    D1 = D1_of(L)
    ball = sum(comb(400, i) * 3 ** i for i in range(D1 + 1))
    ok(ball < 2 ** 353, "C ball < 2^353")
    ok(h * ball < 4 ** L, "C h*ball < 4^L")


# ------------------------------------------------------------------ [D]
# L = 400 parameters, tails, counts.

def block_D() -> None:
    L = 400
    tau = Fraction(8 * L, 25) - 1
    ok(tau == 127, "D tau")
    D1 = (tau - 1) // 2
    ok(D1 == 63, "D D1")
    D3 = D1 - 2
    ok(D3 == 61, "D D3")
    ok(2 * D1 < tau, "D 2D1<tau")
    ok(tau - D1 - 1 >= D1, "D NN radius D1")
    ok(tau - 2 - D1 == 62 and tau - 2 - D1 == D3 + 1, "D threshold")
    ok(tau - D1 == 64 and tau - D1 >= tau / 2, "D sharp threshold")

    p0 = tail(L, 62)
    q = tail(L, 62)
    q_rep = tail(L, 64)
    ok(p0 == q, "D p0=q")
    ok(q_rep <= q, "D q_rep<=q")
    ok(Fraction(409, 10 ** 17) < p0 < Fraction(41, 10 ** 16), "D p0 bracket")
    ok(p0 < Fraction(1, 10 ** 14), "D p0<1e-14")
    ok(q_rep < p0 and 12 * q_rep < q, "D q > 12 q_rep")
    ok(p0 < Fraction(1, 2), "D p0<1/2")
    Kguard = L * 2 ** 16 + L
    ok(Kguard == 26214800, "D Kguard")
    ok(Kguard * p0 < Fraction(1, 4), "D Kguard p0 < 1/4")
    ok(Kguard * p0 / (1 - p0) < Fraction(1, 4), "D rho < 1/4")
    ok(4 * Kguard * p0 <= 1 - p0, "D 4hq <= 1-p0")
    ok(1 / (1 - p0) < 2 and 2 < Fraction(8, 3), "D ||A^-1|| < 8/3")
    ok(p0 / (1 - p0) < Fraction(1, 10 ** 14), "D bias < 1e-14")

    # counts
    ok(-((-401) // 3) == 134, "D 134 components")
    ok(401 + 400 * 401 // 2 == 80601, "D 80601 trie nodes")
    ok((63 - 13 + 2) * 8192 - 1 == 425983, "D 425983 lower bound")

    # exact-agreement barrier arithmetic
    ok(19 ** 274 * 2 ** 20 < 20 ** 274, "D (19/20)^274 < 2^-20")
    ok(64 * 19 ** 274 < 20 ** 274, "D 64*(19/20)^274 < 1")
    ok(192 * 19 ** 274 < 20 ** 274, "D 3*64*(19/20)^274 < 1")

    # The read model: a no-terminal read must have more than D1
    # substitutions, so its probability is at most this tail.  The
    # worst-case trie lower bound times that probability is negligible.
    p_no = tail(L, D1 + 1)
    ok(p_no <= p0, "D P(no terminal) <= p0")
    ok(p_no < Fraction(1, 10 ** 15), "D P(no terminal) < 1e-15")
    ok(p_no * (8192 * 401) < Fraction(1, 10 ** 6), "D expected trie excess negligible")
    # Under the uniform word measure, in contrast, all but h*ball/4^L of
    # the length-L words have no window within D1.
    ball = sum(comb(L, i) * 3 ** i for i in range(D1 + 1))
    ok(Fraction(8192 * ball, 4 ** L) < Fraction(1, 2 ** 400), "D words without terminal")


# ------------------------------------------------------------------ [E]
# Diameter-2 scan against brute force, and the size bound.

def preprocess_d2(ws):
    w0 = ws[0]
    pats = []
    for w in ws:
        E = tuple((p, w[p]) for p in range(len(w0)) if w[p] != w0[p])
        pats.append((w, E))
    return w0, pats


def query_d2(pre, Y, D):
    w0, pats = pre
    L = len(w0)
    dset = [Y[p] != w0[p] for p in range(L)]
    d0 = sum(dset)
    if d0 <= D:
        return w0, d0
    for w, E in pats:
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
            return w, d
    return None, None


def brute_nn(ws, Y, D):
    best = None
    for w in ws:
        d = hamming(Y, w)
        if d <= D and (best is None or d < best[1]):
            best = (w, d)
    return best


def block_E() -> None:
    # E1: end-to-end on every small diameter-2 set (binary alphabet).
    for L in (3, 4):
        words = ["".join(t) for t in itertools.product("AC", repeat=L)]
        count = 0
        for mask in range(1, 1 << len(words)):
            ws = [words[i] for i in range(len(words)) if mask >> i & 1]
            if max(hamming(a, b) for a in ws for b in ws) > 2:
                continue
            count += 1
            pre = preprocess_d2(ws)
            for Y in words:
                for D in (0, 1, 2):
                    got, gd = query_d2(pre, Y, D)
                    ref = brute_nn(ws, Y, D)
                    ok((got is None) == (ref is None), ("E1 none", L, ws, Y, D))
                    if ref is not None:
                        ok(got is not None and hamming(Y, got) == gd and gd <= D,
                           ("E1 distance", L, ws, Y, D))
        ok(count > 0, ("E1 instances", L))

    # E2: Lemma 4.1's size bound, exact max clique over the four-letter DNA
    # alphabet.  At L = 2 the bound is FALSE (all 16 words have diameter 2
    # > 6L+1 = 13); at L = 3 it holds (16 <= 19).  The audited note works at
    # L >= 400, where the corrected case count gives the bound.
    DNA = "ACGT"
    for L in (2, 3):
        words = ["".join(t) for t in itertools.product(DNA, repeat=L)]
        adj = [[hamming(a, b) <= 2 for b in words] for a in words]

        def max_clique(cands: list[int], size: int) -> int:
            best = size
            while cands:
                if size + len(cands) <= best:
                    return best
                v = cands.pop()
                nxt = [x for x in cands if adj[v][x]]
                best = max(best, max_clique(nxt, size + 1))
            return best

        best = max_clique(list(range(len(words))), 0)
        if L == 2:
            ok(best == 16 and best > 6 * L + 1, ("E2 L=2 refutes", best))
        else:
            ok(best <= 6 * L + 1, ("E2 size bound", L, best))

    # E3: the A^(h-1)C instance at L = 400: |A_S| = 401, diameter 2;
    # Y = C^64 A^336 has d(Y,A^400) = 64 and the scan finds distance 63.
    L, h = 400, 480
    ws = sorted(distinct_windows("A" * (h - 1) + "C", L))
    ok(len(ws) == L + 1, "E3 size")
    ok(max(hamming(a, b) for a in ws for b in ws) == 2, "E3 diameter")
    pre = preprocess_d2(ws)
    Y = "C" * 64 + "A" * 336
    ok(hamming(Y, "A" * L) == 64, "E3 d0")
    got, gd = query_d2(pre, Y, 63)
    ok(got is not None and gd == 63 and hamming(Y, got) == 63, "E3 found 63")


# ------------------------------------------------------------------ [F]
# Trie counts: small explicit tries, then the L=400 exact total.

def build_trie(ws):
    children: dict = {}
    for w in ws:
        for p in range(len(w)):
            children.setdefault(w[:p], set()).add(w[p])
    return children


def dfs_enum_count(children, Y, D):
    count = 0
    stack = [("", D)]
    while stack:
        node, b = stack.pop()
        count += 1
        depth = len(node)
        if depth == len(Y):
            continue
        for c in children.get(node, ()):
            nb = b if c == Y[depth] else b - 1
            if nb >= 0:
                stack.append((node + c, nb))
    return count


def dfs_first_count(children, terminals, Y, D):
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
        ordered = sorted(children.get(node, ()), key=lambda c: (c != Y[depth], c))
        for c in reversed(ordered):
            nb = b if c == Y[depth] else b - 1
            if nb >= 0:
                stack.append((node + c, nb))
    return count


def block_F() -> None:
    # F1: A^(h-1)C, D = 1, Y = A^L: enumeration visits every node; the
    # early-terminating search reaches A^L in L+1 nodes.
    for L in range(2, 9):
        h = L + 4
        ws = distinct_windows("A" * (h - 1) + "C", L)
        ch = build_trie(ws)
        nodes = set()
        for w in ws:
            for p in range(L + 1):
                nodes.add(w[:p])
        ok(len(nodes) == L + 1 + L * (L + 1) // 2, ("F nodes", L))
        Y = "A" * L
        ok(dfs_enum_count(ch, Y, 1) == L + 1 + L * (L + 1) // 2,
           ("F enum", L))
        ok(dfs_first_count(ch, ws, Y, 1) == L + 1, ("F first", L))

    # F2: the per-read lower bound fails with a terminal: exhibit a small
    # de Bruijn instance where a shallow node is skipped.
    m, L, D = 3, 10, 2
    s = tuple(SEQS[m])
    h = 2 ** m
    wsl = [tuple(s[(i + j) % h] for j in range(L)) for i in range(h)]
    ch = build_trie(wsl)
    terminals = set(wsl)
    depth_sizes = [len({w[:p] for w in wsl}) for p in range(L + 1)]
    skipped = 0
    for read in itertools.product((0, 1), repeat=L):
        visited = [0] * (L + 1)

        def rec(node, depth, b):
            visited[depth] += 1
            if node in terminals:
                return True
            if depth == L:
                return False
            for c in sorted(ch.get(node, ()), key=lambda x: (x != read[depth], x)):
                nb = b if c == read[depth] else b - 1
                if nb >= 0 and rec(node + (c,), depth + 1, nb):
                    return True
            return False

        rec((), 0, D)
        if any(visited[p] < depth_sizes[p] for p in range(D + 1)):
            skipped += 1
    ok(skipped > 0, "F2 per-read bound false with a terminal")

    # F3: the L=400 exact total, computed independently of the note's
    # prefix-sum code: incremental C-counts over the doubled FKM word.
    L = 400
    s13 = SEQS[13]
    h13 = 2 ** 13
    counts = [0] * h13
    total = 0
    for p in range(0, 64):
        total += min(2 ** p, h13)
    for p in range(1, L + 1):
        for i in range(h13):
            if s13[(i + p - 1) % h13] == 1:  # letter C is 1
                counts[i] += 1
        if p >= 64:
            total += sum(1 for c in counts if c <= 63)
    n_L = sum(1 for c in counts if c <= 63)
    ok(n_L == 0, "F3 no terminal for Y=A^400")
    ok(total == 1004559, ("F3 exact total", total))
    ok(total >= 425983, "F3 total dominates the bound")
    # p(k) = min(2^k, h) checked at selected depths by explicit prefixes.
    for p in (0, 1, 5, 12, 13, 14, 20, 40, 63):
        a = len({tuple(s13[(i + j) % h13] for j in range(p))
                 for i in range(h13)})
        ok(a == min(2 ** p, h13), ("F3 p(k)", p, a))


# ------------------------------------------------------------------ [G]
# Exact-agreement identity.

def block_G() -> None:
    for L in range(2, 9):
        for k in range(0, L + 1):
            lhs = sum(Fraction(comb(L, s) * 19 ** (L - s) * comb(L - s, k),
                               20 ** L * comb(L, k))
                      for s in range(0, L - k + 1))
            ok(lhs == Fraction(19, 20) ** k, ("G identity", L, k))


def main() -> int:
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"all audit checks passed: {CHECKS}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
