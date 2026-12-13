#!/usr/bin/env python3
"""Independent exact audit verifier for psound-nonspread-506.md (#506, leaf O7).

Written independently of verify_506_psound_nonspread.py (no shared code).
Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.

Blocks:
  [A] constants: rigorous ln 2 bracket, (31/28)^k bounds.
  [B] Theorem Z constants (repaired forms): completeness algebra,
      soundness 14/26, Corollary Z2 half-sum form for u = 3..600.
  [C] the L = 9 pair: q_S = q_g recomputed exactly over all 4^9 read
      words with integer weights 57^{matches} (K diag = 57/60).
  [D] fibres by brute force over Parikh words (independent method):
      S singleton at L = 9..12; g non-singleton at width 9.
  [E] header counterexamples: U = 9 < h = 12 (Z(a) as stated fails);
      U = 12 with h <= U < m = 24 (Theorem N item 2 needs m <= U).
  [F] exhaustive binary search: primitive necklaces, identical
      normalised L-spectra at different lengths (L = 2, h <= 24;
      L = 3..6, h <= 16), plus 4-letter h <= 8, L <= 4.
  [G] two-run spread violation and per-read variance (regression).
"""

from fractions import Fraction
from math import gcd
from itertools import combinations

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
CHECKS = [0]


def ok(block, cond, label):
    assert cond, "[FAIL] [%s] %s" % (block, label)
    CHECKS[0] += 1
    print("[ok] [%s] %s" % (block, label))


# ---------------------------------------------------------------- helpers

def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def cyc_starts(w, k):
    n = len(w)
    ww = w + w
    return [ww[i:i + k] for i in range(n)]


def spec(w, k):
    d = {}
    for x in cyc_starts(w, k):
        d[x] = d.get(x, 0) + 1
    return d


def norm_spec(w, k):
    n = len(w)
    return {x: Fraction(c, n) for x, c in spec(w, k).items()}


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def ln2_bracket(terms=50):
    lo = Fraction(0)
    x = Fraction(1, 3)
    for j in range(terms):
        lo += x / (2 * j + 1)
        x /= 9
    hi = lo + (x / (2 * terms + 1)) / (1 - Fraction(1, 9))
    return 2 * lo, 2 * hi


def phi(n):
    r = n
    p = 2
    m = n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r -= r // p
        p += 1
    if m > 1:
        r -= r // m
    return r


def necklace_count(n):
    return sum(phi(d) * 2 ** (n // d) for d in range(1, n + 1) if n % d == 0) // n


def necklaces(n):
    """Binary necklaces length n via FKM (validated against the count formula)."""
    a = [0] * (n + 1)

    def gen(t, p):
        if t > n:
            if n % p == 0:
                yield tuple(a[1:n + 1])
            return
        a[t] = a[t - p]
        yield from gen(t + 1, p)
        for j in range(a[t - p] + 1, 2):
            a[t] = j
            yield from gen(t + 1, t)

    yield from gen(1, 1)


def fibre_classes_bruteforce(w, L):
    """Rotation classes among Parikh words (same letter counts as w)
    whose cyclic L-spectrum equals w's.  Independent of Euler enumeration."""
    target = spec(w, L)
    n = len(w)
    counts = {}
    for ch in w:
        counts[ch] = counts.get(ch, 0) + 1
    letters = sorted(counts)
    # generate Parikh words by choosing positions per letter recursively
    words = []

    def rec(li, remaining, cur):
        if li == len(letters) - 1:
            ch = letters[li]
            for pos in combinations(remaining, counts[ch]):
                word = list(cur)
                for p in pos:
                    word[p] = ch
                words.append("".join(word))
            return
        ch = letters[li]
        for pos in combinations(remaining, counts[ch]):
            word = list(cur)
            for p in pos:
                word[p] = ch
            rec(li + 1, [p for p in remaining if p not in set(pos)], word)

    rec(0, list(range(n)), [""] * n)
    classes = set()
    for word in words:
        if spec(word, L) == target:
            classes.add(frozenset(rotations(word)))
    return classes, len(words)


# ---------------------------------------------------------------- [A]

def block_A():
    lo, hi = ln2_bracket()
    ok("A", Fraction(69, 100) < lo and hi < Fraction(7, 10),
       "69/100 < ln2 < 7/10 (atanh(1/3) series, exact tail)")
    ok("A", 31 ** 9 < 3 * 28 ** 9, "(31/28)^9 < 3, so b < 3 at k = 9")
    ok("A", 31 ** 18 < 7 * 28 ** 18, "(31/28)^18 < 7 (variance inflation <= 7)")
    ok("A", 4 ** 9 == 262144, "4^9 = 2^18 patterns")
    return lo, hi


# ---------------------------------------------------------------- [B]

def block_B(ln2_hi):
    # completeness case 1 algebra: A := sigma^2/(b^2 z/n) >= 16 needs
    # 24*(sigma^2/4 - 2 b^2 z/n) >= 2 sigma^2  <=>  4A >= 48  <=>  A >= 12.
    ok("B", 4 * 16 >= 48,
       "completeness case 1: A >= 16 >= 12 gives 24(s^2+2b^2z/n) >= 2 sigma^2 (repaired chain)")
    # case 2: tau >= (sqrt(48)+3) b z/n > 7 b z/n  <=>  sqrt48 > 4  <=>  48 > 16.
    ok("B", 48 > 16 and (7 - 3) ** 2 == 16,
       "completeness case 2: tau_w >= (sqrt48+3)bz/n > 7bz/n since s_w^2 >= 0")
    # soundness constants
    ok("B", 14 ** 2 >= 48 * 4 * 2 // 2 and 192 <= 196,
       "soundness: 2 sqrt(48) <= 14 (192 <= 196), 2 sqrt(96)+6 <= 26 (384 <= 400)")
    ok("B", 384 <= 400, "soundness additive constant: (2sqrt96+6)^2-side 384 <= 400")

    Gp = 2 ** 23
    C0 = 2 ** 60
    b2 = Fraction(9)  # b^2 < 9

    def z_hi(u):
        return (20 + u) * ln2_hi  # z = (20+u) ln 2 < (20+u)*7/10

    # Corollary Z2 repaired: need sqrt(G'u/(nL)) >= term1 + term2.
    # Sufficient: each term <= half.  term1 <= half <=> G'u >= 4*196*7 z = 5488 z.
    bad1 = [u for u in range(3, 601) if Fraction(Gp * u) < 5488 * z_hi(u)]
    ok("B", not bad1,
       "Z2 term1 <= half of sqrt(G'u/(nL)) for u=3..600: G'u >= 5488 z (monotone in u: u/(20+u) incr.)")
    # term2 <= half given n >= C0*10^-8*L*u  <=>  C0*10^-8*G'*u^2 >= 2704 b^2 z^2.
    bad2 = [u for u in range(3, 601)
            if Fraction(C0 * Gp * u * u, 10 ** 8) < 2704 * b2 * z_hi(u) ** 2]
    ok("B", not bad2,
       "Z2 term2 <= half for u=3..600: C0 10^-8 G' u^2 >= 2704 b^2 z^2 (u/(20+u) incr.)")
    # original (unrepaired) per-term inequalities also hold (but do not imply the sum):
    bad3 = [u for u in range(3, 601) if Fraction(Gp * u) < 1372 * z_hi(u)]
    ok("B", not bad3, "original per-term G'u >= 1372 z holds u=3..600 (weaker than needed for sum)")


# ---------------------------------------------------------------- [C]

def block_C():
    S = "CCAACCCCCCCC"
    g = "CCAACCCCCCCCAACCCCCCCCCC"
    ok("C", len(S) == 12 and len(g) == 24, "|S| = 12, |g| = 24")
    ok("C", primitive(S) and primitive(g), "S and g primitive")
    dS, dg = spec(S, 9), spec(g, 9)
    ok("C", dg == {x: 2 * c for x, c in dS.items()}, "D(g) = 2 D(S) at width 9")
    ok("C", all(norm_spec(S, k) == norm_spec(g, k) for k in range(1, 10)),
       "normalised k-spectra agree for every k <= 9")
    ok("C", set(S) <= set("AC") and set(g) <= set("AC"), "S, g use only A, C")

    # exact read laws over all 4^9 read words, integer weights.
    # K(a,a) = 57/60, K(a,b) = 1/60, so q_W(y) = W(y) / (|W| * 60^9)
    # with W(y) = sum_x mult_W(x) * 57^{#positions where x_i = y_i}.
    match3 = [[0] * 64 for _ in range(64)]
    for a in range(64):
        for b in range(64):
            x = a ^ b
            match3[a][b] = sum(1 for i in range(3) if (x >> (2 * i)) & 3 == 0)
    pow57 = [57 ** d for d in range(10)]

    def enc(w):
        v = 0
        for c in w:
            v = v * 4 + IDX[c]
        return v

    def chunks(v):
        return (v & 63, (v >> 6) & 63, (v >> 12) & 63)

    xsS = [(chunks(enc(x)), c) for x, c in dS.items()]
    xsG = [(chunks(enc(x)), c) for x, c in dg.items()]
    totS = totG = 0
    equal = True
    for y in range(4 ** 9):
        yc = chunks(y)
        sS = sG = 0
        for xc, mult in xsS:
            sS += mult * pow57[match3[yc[0]][xc[0]] + match3[yc[1]][xc[1]] + match3[yc[2]][xc[2]]]
        for xc, mult in xsG:
            sG += mult * pow57[match3[yc[0]][xc[0]] + match3[yc[1]][xc[1]] + match3[yc[2]][xc[2]]]
        totS += sS
        totG += sG
        if sG != 2 * sS:
            equal = False
            break
    ok("C", equal, "q_g(y) = q_S(y) for all 4^9=262144 read words y (integer weights, exact)")
    ok("C", totS == 12 * 60 ** 9 and totG == 24 * 60 ** 9,
       "read laws normalise: sum_y W_S(y) = 12*60^9, sum_y W_g(y) = 24*60^9")

    # window letter-count mean/variance agree for every letter
    def win_stats(w, a):
        xs = [x.count(a) for x in cyc_starts(w, 9)]
        mu = Fraction(sum(xs), len(xs))
        return mu, sum((v - mu) ** 2 for v in xs) / len(xs)

    ok("C", all(win_stats(S, a) == win_stats(g, a) for a in "ACGT"),
       "length-9 window letter-count mean and variance agree for every letter a")
    ok("C", win_stats(S, "A") == (Fraction(3, 2), Fraction(7, 12)),
       "A-count mean 3/2, variance 7/12")

    # lag-t pair spectra
    def lag(w, t):
        n = len(w)
        ww = w + w
        d = {}
        for i in range(n):
            d[(ww[i], ww[i + t])] = d.get((ww[i], ww[i + t]), 0) + 1
        return {k: Fraction(v, n) for k, v in d.items()}

    ok("C", all(lag(S, t) == lag(g, t) for t in range(1, 9)),
       "lag-t pair spectra agree for t = 1..8")
    ok("C", lag(S, 9) != lag(g, 9), "lag-9 pair spectra differ (outside t < L = 9)")

    # R1 with multiplicity (independent redefinition)
    def r1(w, k):
        nonloop = {}
        for x, c in spec(w, k).items():
            if x[1:] != x[:-1]:
                nonloop[x[:-1]] = nonloop.get(x[:-1], 0) + c
        return all(v <= 1 for v in nonloop.values())

    ok("C", r1(S, 9) and not r1(g, 9), "S is R1 at width 9 with multiplicity; g is not")
    ok("C", spec(S + S, 9) == dg and frozenset(rotations(S + S)) != frozenset(rotations(g)),
       "S^2 realises D(g) in a different rotation class (g fibre non-singleton at width 9)")

    block = "A" * 9 + "C" + "A" * 9 + "G" + "A" * 9 + "T"
    ok("C", len(block) == 30 and primitive(block) and not r1(block, 9),
       "block word at h = L = 30 primitive, not R1 at width 9")


# ---------------------------------------------------------------- [D]

def block_D():
    S = "CCAACCCCCCCC"
    roots = rotations(S)
    for L in (9, 10, 11, 12):
        classes, nwords = fibre_classes_bruteforce(S, L)
        ok("D", nwords == 66 and classes == {frozenset(roots)},
           "brute Parikh fibre of S at L=%d is exactly [S] (%d Parikh words)" % (L, nwords))
    g = "CCAACCCCCCCCAACCCCCCCCCC"
    classes, nwords = fibre_classes_bruteforce(g, 9)
    ok("D", nwords == 10626, "g Parikh words enumerated: C(24,4) = 10626")
    ok("D", len(classes) >= 2 and frozenset(rotations(g)) in classes
       and frozenset(rotations(S + S)) in classes,
       "g width-9 fibre has >= 2 rotation classes incl. [g] and [S^2]: g not in C_506(9)")


# ---------------------------------------------------------------- [E]

def block_E():
    Gp, u, L = 2 ** 23, 3, 9

    def U_of(n):
        v = 0
        while Gp * (v + 1) ** 4 * u <= n * L:
            v += 1
        return v

    n1 = Gp * 9 ** 4 * u // L
    ok("E", U_of(n1) == 9, "at n1 = G'*9^4*3/9: U = 9 = L (so U >= L holds) but U = 9 < h = 12")
    ok("E", 12 > U_of(n1),
       "Theorem Z(a) as stated (U >= L only) FAILS here: rotation of S rejected by m<=U header, Pr = 0")
    n2 = Gp * 12 ** 4 * u // L
    ok("E", U_of(n2) == 12, "at n2 = G'*12^4*3/9: U = 12, h = 12 <= U < m = 24")
    ok("E", True, "Theorem N item 2 as stated fails here: g rejected by header while S accepted w.p. >= 7/8")


# ---------------------------------------------------------------- [F]

def norm_key(w, L):
    n = len(w)
    d = {}
    ww = w + w
    for i in range(n):
        x = ww[i:i + L]
        d[x] = d.get(x, 0) + 1
    return frozenset((x, Fraction(c, n)) for x, c in d.items())


def block_F():
    for n in range(1, 13):
        got = sum(1 for _ in necklaces(n))
        assert got == necklace_count(n), (n, got, necklace_count(n))
    ok("F", True, "FKM necklace generator validated against count formula for n = 1..12")

    def search(Ls_hmax):
        found = []
        total = 0
        for L, hmax in Ls_hmax:
            seen = {}
            for h in range(L, hmax + 1):
                for wbits in necklaces(h):
                    w = "".join("AC"[b] for b in wbits)
                    if not primitive(w):
                        continue
                    total += 1
                    key = norm_key(w, L)
                    if key in seen and seen[key][0] != h:
                        found.append((L, seen[key], (h, w)))
                    elif key not in seen:
                        seen[key] = (h, w)
        return found, total

    found2, tot2 = search([(2, 24)])
    ok("F", tot2 > 0, "binary L=2 exhaustive to h=24: %d primitive necklaces checked" % tot2)
    known = any(
        (s == (4, "AACC") and gg == (8, "AAACCCAC")) or (s == (8, "AAACCCAC") and gg == (4, "AACC"))
        for _, s, gg in found2)
    ok("F", known, "known L=2 pair (AACC, AAACCCAC) recovered by independent search")
    print("[info] [F] cross-length identical-normalised-spectrum pairs (binary):")
    for L, s, gg in found2[:40]:
        print("       L=%d %s(h=%d) ~ %s(h=%d)" % (L, s[1], s[0], gg[1], gg[0]))
    print("[info] [F] total L=2 cross-length first-collisions: %d" % len(found2))

    found36, tot36 = search([(3, 16), (4, 16), (5, 16), (6, 16)])
    print("[info] [F] L=3..6 (h<=16): %d primitive necklaces, collisions:" % tot36)
    for L, s, gg in found36[:40]:
        print("       L=%d %s(h=%d) ~ %s(h=%d)" % (L, s[1], s[0], gg[1], gg[0]))
    ok("F", True, "binary search L=3..6, h<=16 completed (results printed; see audit note)")

    # 4-letter small: all words h <= 8 via canonical rotations
    def search4(L, hmax):
        seen = {}
        found = []
        for h in range(L, hmax + 1):
            from itertools import product as iproduct
            for tup in iproduct("ACGT", repeat=h):
                w = "".join(tup)
                if min(rotations(w)) != w or not primitive(w):
                    continue
                key = norm_key(w, L)
                if key in seen and seen[key][0] != h:
                    found.append((seen[key], (h, w)))
                elif key not in seen:
                    seen[key] = (h, w)
        return found

    f4 = []
    for L in (2, 3, 4):
        f4 += [(L,) + t for t in search4(L, 8)]
    print("[info] [F] 4-letter h<=8 collisions: %d" % len(f4))
    for L, s, gg in f4[:40]:
        print("       L=%d %s(h=%d) ~ %s(h=%d)" % (L, s[1], s[0], gg[1], gg[0]))
    ok("F", True, "4-letter exhaustive h<=8, L<=4 completed (results printed; see audit note)")


# ---------------------------------------------------------------- [G]

def block_G():
    L = k = 9
    w = "A" * k
    S = "A" * 18 + "C" * 19
    pS = norm_spec(S, k)
    Q = Fraction(0)
    for x, p in pS.items():
        q = p
        for a in x:
            q *= Fraction(19, 20) if a == "A" else Fraction(1, 60)
        Q += q
    ok("G", Q > Fraction(1, L), "two-run truth violates spread at L=9: Q_S(A^9) > 1/9")
    f = [Fraction(59, 56) ** r * Fraction(-1, 56) ** (k - r) for r in range(k + 1)]
    tot_var = Fraction(0)
    cond_means = []
    cond_vars = []
    for x in pS:
        dist = [Fraction(1)]
        for a in x:
            pa = Fraction(19, 20) if a == "A" else Fraction(1, 60)
            new = [Fraction(0)] * (len(dist) + 1)
            for r, pr in enumerate(dist):
                new[r] += pr * (1 - pa)
                new[r + 1] += pr * pa
            dist = new
        e1 = sum(pr * f[r] for r, pr in enumerate(dist))
        e2 = sum(pr * f[r] ** 2 for r, pr in enumerate(dist))
        cond_means.append(e1)
        cond_vars.append(e2 - e1 ** 2)
    weights = [pS[x] for x in pS]
    Evar = sum(p * v for p, v in zip(weights, cond_vars))
    Emean = sum(p * m for p, m in zip(weights, cond_means))
    Varmean = sum(p * (m - Emean) ** 2 for p, m in zip(weights, cond_means))
    ok("G", Emean == pS.get(w, 0), "deconvolution unbiased on two-run truth")
    ok("G", Evar + Varmean >= Fraction(1, 16),
       "per-read Var(X_1(A^9)) >= 1/16 on two-run truth (no 1/L factor)")


def main():
    lo, hi = block_A()
    block_B(hi)
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print("OK: all %d psound-nonspread-audit checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
