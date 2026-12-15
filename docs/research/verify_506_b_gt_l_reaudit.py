#!/usr/bin/env python3
"""Independent re-audit checks for the #506 B > L audit repairs.

Written from scratch for docs/research/b-gt-l-reaudit-506.md; it imports no
branch verifier and shares no code with them.  Standard library and
fractions.Fraction only; exact integers and rationals; no randomness; no
floating point in any decision.

Blocks:

  A  channel: K and its exact inverse M (diagonal 59/56, off-diagonal -1/56);
  B  h-identifiability: the literal read law collides for CACAAA (h=6) vs
     CACACAAAA (m=9) and for AACC vs AAACCCAC at L=2, all primitive, and
     class membership of each word is decided by exhaustive fibre search;
     plus a small-range check that no two distinct-length class words have
     the same read law (finite evidence for Theorem R(3), not a proof);
  C  Lemma A: E[p_hat_w] = D_w/h and the variance upper bound
     beta_k/(L-k+1) + D_w/h on an exhaustive binary range, with the number
     of strict cases;
  D  union bound: exact rational ln 2 brackets; the corrected condition
     k ln4 + (u+1) ln2 holds for k <= 9, u <= 64, ti >= 3, L <= 1.6e6 (the
     LHS is decreasing in L, so the endpoint is the whole range), and it
     fails at ti=3, u=200, L=1.6e6 and at L=1e9, ti=u=3;
  E  h_min: h_min(S_L) = h_min(g_L) = L+6 for L = 10..30, and the old
     gcd-of-spectrum numbers 1 and 2 (which do not give h_min);
  F  the mass argument and the acceptance chain of Theorem C: on every
     binary primitive pair h,m <= 10, agreement on supp(g) forces agreement
     everywhere, and the normalized-spectrum gap is 0 or >= 1/lcm(h,m);
  G  the N* restatements: (B-1)^4/B^4 >= 0.998 for B >= 2001, and
     B >= 1000L+1 with L >= 2 implies B >= 2001; c_B = 1/52500 is below
     (ln2)/(684 v5).
"""

import math
from fractions import Fraction as F
from itertools import product

DNA = "ACGT"
IDX = {c: i for i, c in enumerate(DNA)}
CHECKS = 0
GOOD = True


def count(n=1):
    global CHECKS
    CHECKS += n


def ok(msg):
    print("OK:", msg)


def fail(msg):
    global GOOD
    GOOD = False
    print("FAIL:", msg)


# ---------------------------------------------------------------- channel
K = [[F(19, 20) if a == b else F(1, 60) for b in range(4)] for a in range(4)]


def invert(mat):
    n = len(mat)
    A = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(mat)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        d = A[c][c]
        A[c] = [x / d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


M = invert(K)


def block_a():
    for a in range(4):
        for b in range(4):
            want = F(59, 56) if a == b else F(-1, 56)
            if M[a][b] != want:
                fail("M[%d][%d] = %s" % (a, b, M[a][b]))
            else:
                count()
    for a in range(4):
        for b in range(4):
            if sum(M[a][c] * K[c][b] for c in range(4)) != F(int(a == b)):
                fail("M K != I at %d,%d" % (a, b))
            else:
                count()
    ok("block A: M = K^-1 exactly (diagonal 59/56, off-diagonal -1/56)")


# ---------------------------------------------------------------- words
def kmers(word, k):
    """Cyclic length-k window multiset of a circular word."""
    n = len(word)
    d = {}
    for i in range(n):
        w = "".join(word[(i + j) % n] for j in range(k))
        d[w] = d.get(w, 0) + 1
    return d


def primitive(word):
    n = len(word)
    return all(word != word[:d] * (n // d) for d in range(1, n) if n % d == 0)


def rotation_class(word):
    n = len(word)
    return {"".join(word[(i + j) % n] for j in range(n)) for i in range(n)}


def multiset_permutations(chars):
    """All distinct words with the given multiset of letters."""
    if not chars:
        yield ""
        return
    seen = set()
    for i, c in enumerate(chars):
        if c in seen:
            continue
        seen.add(c)
        rest = chars[:i] + chars[i + 1:]
        for tail in multiset_permutations(rest):
            yield c + tail


def fibre(word, L):
    """All length-|word| words with the same cyclic L-spectrum as `word`."""
    target = kmers(word, L)
    out = []
    for cand in multiset_permutations(sorted(word)):
        if kmers(cand, L) == target:
            out.append(cand)
    return out


def in_class(word, L):
    f = fibre(word, L)
    return set(f) == rotation_class(word), f


# ---------------------------------------------------------------- read law
def read_law(word, L):
    """Exact law of one read: q(y) = (1/h) sum_r prod_i K(S_{r+i}, y_i)."""
    h = len(word)
    law = {}
    for r in range(h):
        dist = {(): F(1)}
        for i in range(L):
            a = IDX[word[(r + i) % h]]
            nd = {}
            for pre, p in dist.items():
                for yi in range(4):
                    key = pre + (yi,)
                    nd[key] = nd.get(key, F(0)) + p * K[a][yi]
            dist = nd
        for y, p in dist.items():
            law[y] = law.get(y, F(0)) + p / h
    return law


def law_vector(word, L):
    law = read_law(word, L)
    return [law.get(y, F(0)) for y in product(range(4), repeat=L)]


# ---------------------------------------------------------------- block B
def block_b():
    # (i) CACAAA (h=6) vs CACACAAAA (m=9) at L=2
    S, g = "CACAAA", "CACACAAAA"
    if not (primitive(S) and primitive(g)):
        fail("collision words not primitive")
    qS, qg = read_law(S, 2), read_law(g, 2)
    if qS != qg:
        fail("CACAAA / CACACAAAA read laws differ at L=2")
    else:
        count(16)
    okS, fS = in_class(S, 2)
    okg, fg = in_class(g, 2)
    print("    CACAAA in C_506(2): %s (fibre size %d, rotations %d)"
          % (okS, len(fS), len(rotation_class(S))))
    print("    CACACAAAA in C_506(2): %s (fibre size %d, rotations %d)"
          % (okg, len(fg), len(rotation_class(g))))
    if okS and okg:
        fail("both collision words in class: contradicts Theorem R(3)")
    else:
        count()

    # (ii) AACC vs AAACCCAC at L=2, and S^2 in g's fibre
    S, g = "AACC", "AAACCCAC"
    if read_law(S, 2) != read_law(g, 2):
        fail("AACC / AAACCCAC read laws differ at L=2")
    else:
        count(16)
    okS, fS = in_class(S, 2)
    if not okS:
        fail("AACC not in C_506(2)")
    else:
        count()
    okg, fg = in_class(g, 2)
    if okg:
        fail("AAACCCAC in C_506(2)")
    else:
        count()
    if S + S not in fg:
        fail("S^2 not in g's fibre")
    else:
        count()
    print("    AACC in C_506(2): %s; AAACCCAC in C_506(2): %s" % (okS, okg))

    # (iii) small-range Theorem R(3) evidence: no two distinct-length class
    # words of length <= 7 share a read law at L = 2.
    by_law = {}
    for h in range(2, 8):
        for tup in product(DNA, repeat=h):
            w = "".join(tup)
            if not primitive(w):
                continue
            if not in_class(w, 2)[0]:
                continue
            key = tuple(law_vector(w, 2))
            by_law.setdefault(key, set()).add(h)
    bad = [v for v in by_law.values() if len(v) > 1]
    if bad:
        fail("distinct-length class words with equal read law: %r" % bad[:3])
    else:
        count()
    ok("block B: literal read-law collisions reproduced; %d class laws over h <= 7 at L=2"
       % len(by_law))


# ---------------------------------------------------------------- block C
def T_of(read, w):
    L, k = len(read), len(w)
    s = F(0)
    for j in range(L - k + 1):
        p = F(1)
        for i in range(k):
            p *= M[IDX[w[i]]][read[j + i]]
        s += p
    return s / (L - k + 1)


def block_c():
    alpha = F(59, 56)
    total = strict = 0
    for L in (2, 3):
        for h in range(L, 7):
            for tup in product("AC", repeat=h):
                S = "".join(tup)
                law = read_law(S, L)
                reads = list(law.items())
                for k in range(1, L + 1):
                    Dw = kmers(S, k)
                    beta = (2 * k - 1) * alpha ** (2 * k)
                    for w in ("".join(x) for x in product(DNA, repeat=k)):
                        ts = [(T_of(list(y), w), p) for y, p in reads]
                        e = sum(p * t for t, p in ts)
                        e2 = sum(p * t * t for t, p in ts)
                        var = e2 - e * e
                        d = Dw.get(w, 0)
                        want = F(d, h)
                        if e != want:
                            fail("E[T] != D_w/h at S=%s L=%d k=%d w=%s" % (S, L, k, w))
                        bound = beta / (L - k + 1) + want
                        if var > bound:
                            fail("variance bound violated at S=%s L=%d k=%d w=%s"
                                 % (S, L, k, w))
                        total += 1
                        if var < bound:
                            strict += 1
    ok("block C: %d cases, variance bound strict in %d, E[T] = D_w/h exact"
       % (total, strict))


# ---------------------------------------------------------------- block D
def ln2_brackets(terms=40):
    """ln 2 = 2 atanh(1/3); rigorous rational lower/upper partial sums."""
    x = F(1, 3)
    s = F(0)
    for j in range(terms):
        s += x ** (2 * j + 1) / (2 * j + 1)
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return 2 * s, 2 * s + tail


def block_d():
    G = 10 ** 9
    alpha = F(59, 56)
    lo, hi = ln2_brackets()
    if not (lo < hi and abs(float(hi - lo)) < 1e-20):
        fail("ln 2 bracket invalid")
    else:
        count()
    # holds in the stated range: worst case ti = 3, L = 1.6e6 (LHS decreasing
    # in L), u = 64 (RHS increasing in u), all k <= 9.
    Lend = F(1600000)
    held = True
    for k in range(1, 10):
        beta = (2 * k - 1) * alpha ** (2 * k)
        bk = alpha ** k
        lhs = F(G * 3) / (32 * (9 * beta + Lend + bk / 12))
        for u in range(3, 65):
            if lhs <= (2 * k + u + 1) * hi:
                fail("union bound fails in range at k=%d u=%d" % (k, u))
                held = False
                break
        if not held:
            break
    if held:
        count(9 * 62)
    # fails beyond: ti=3, u=200, L=1.6e6
    k, beta, bk = 9, (2 * 9 - 1) * alpha ** 18, alpha ** 9
    lhs = F(G * 3) / (32 * (9 * beta + Lend + bk / 12))
    if lhs < (2 * k + 200 + 1) * lo:
        count()
    else:
        fail("claimed failure at u=200 does not reproduce")
    # fails beyond: L = 1e9, ti = u = 3
    lhs = F(G * 3) / (32 * (9 * beta + F(1000000000) + bk / 12))
    if lhs < (2 * k + 3 + 1) * lo:
        count()
    else:
        fail("claimed failure at L=1e9 does not reproduce")
    # the ti = u family passes at every u: base u=3 and slope > ln 2
    slope = F(G) / (32 * (9 * beta + Lend + bk / 12))
    lhs3 = F(G * 3) / (32 * (9 * beta + Lend + bk / 12))
    if lhs3 > (2 * k + 3 + 1) * hi and slope > hi:
        count(2)
    else:
        fail("ti = u family argument fails")
    ok("block D: union bound holds for L <= 1.6e6, u <= 64; fails at "
       "u=200,L=1.6e6 and L=1e9; ti=u family passes every u")


# ---------------------------------------------------------------- block E
def h_min(word, k):
    m = len(word)
    l = 1
    for c in kmers(word, k).values():
        d = F(c, m).denominator
        l = l * d // math.gcd(l, d)
    return l


def block_e():
    for L in range(10, 31):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        if kmers(g, 9) != {w: 2 * c for w, c in kmers(S, 9).items()}:
            fail("normalized 9-spectra differ at L=%d" % L)
            continue
        hs, hg = h_min(S, 9), h_min(g, 9)
        if hs != L + 6 or hg != L + 6:
            fail("h_min at L=%d: S %d, g %d, expected %d" % (L, hs, hg, L + 6))
        else:
            count()
        if L == 10:
            gs = math.gcd(*kmers(S, 9).values())
            gg = math.gcd(*kmers(g, 9).values())
            if (gs, gg) != (1, 2):
                fail("gcd of spectrum at L=10: %d, %d" % (gs, gg))
            else:
                count()
    ok("block E: h_min(S_L) = h_min(g_L) = L+6 for L = 10..30 "
       "(gcd of the spectra is 1 and 2, not h_min)")


# ---------------------------------------------------------------- block F
def spectrum(word, k):
    m = len(word)
    return {w: F(c, m) for w, c in kmers(word, k).items()}


def block_f():
    pairs = 0
    words = {}
    for h in range(2, 11):
        words[h] = [w for w in ("".join(a) for a in product("AC", repeat=h))
                    if primitive(w)]
    for h in range(2, 11):
        for m in range(2, 11):
            if h == m:
                continue
            U = max(h, m)
            for S in words[h]:
                pS = spectrum(S, 2)
                for g in words[m]:
                    pg = spectrum(g, 2)
                    # agreement on supp(g) forces agreement everywhere
                    if all(pS.get(w, F(0)) == pg[w] for w in pg):
                        if any(pS.get(w, F(0)) != pg.get(w, F(0)) for w in pS):
                            fail("mass argument fails at %s %s" % (S, g))
                    # the gap is 0 or >= 1/lcm(h,m) > 1/(2U^2)
                    for w in pg:
                        d = abs(pS.get(w, F(0)) - pg[w])
                        if d != 0 and d < F(1, h * m // math.gcd(h, m)):
                            fail("gap too small at %s %s w=%s" % (S, g, w))
                    if F(1, h * m // math.gcd(h, m)) <= 1 / F(2 * U * U):
                        fail("gap chain fails at %d %d" % (h, m))
                    pairs += 1
    ok("block F: mass argument and gap chain on %d binary primitive pairs" % pairs)


# ---------------------------------------------------------------- block G
def block_g():
    B = 2001
    if F((B - 1) ** 4, B ** 4) >= F(998, 1000):
        count()
    else:
        fail("(B-1)^4/B^4 < 0.998 at B=2001")
    # B >= 1000L+1 and L >= 2 imply B >= 2001
    if 1000 * 2 + 1 == 2001:
        count()
    v5 = F(45472, 855)
    lo, _ = ln2_brackets()
    if F(1, 52500) < lo / (684 * v5):
        count()
    else:
        fail("c_B = 1/52500 not below (ln2)/(684 v5)")
    ok("block G: (B-1)^4/B^4 >= 0.998 at B=2001; 1000*2+1 = 2001; "
       "1/52500 < (ln2)/(684 v5)")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    if not GOOD:
        print("FAILED")
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
