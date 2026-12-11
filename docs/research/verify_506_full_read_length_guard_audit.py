#!/usr/bin/env python3
"""Independent finite verifier for full-read-length-guard-audit-506.md (#506).

Standard library only.  Written from scratch by the auditor; it imports
neither the audited verifier nor any other shipped verifier.  Exact
Fraction/integer arithmetic throughout; logarithms only through rigorous
rational atanh brackets for ln.  The checks are finite evidence for the
statements the audit labels "verified finite"; they do not prove the
all-parameter claims, which are proofs in the audit note.
"""
from collections import Counter
from fractions import Fraction
import itertools

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def ln_bounds(x, terms=48):
    """Rigorous [lo, hi] for ln(x), x > 0, via ln x = 2 atanh((x-1)/(x+1))."""
    x = Fraction(x)
    z = (x - 1) / (x + 1)
    z2 = z * z
    zp = z
    s = Fraction(0)
    for j in range(terms):
        s += zp / (2 * j + 1)
        zp *= z2
    tail = abs(zp) / ((2 * terms + 1) * (1 - z2))
    return 2 * (s - tail), 2 * (s + tail)


def circ_windows(word, k):
    h = len(word)
    ww = word * 2
    return [ww[i:i + k] for i in range(h)]


def min_rotation(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def is_primitive(word):
    n = len(word)
    return all(word != word[:d] * (n // d) for d in range(1, n) if n % d == 0)


def euler_classes(word, k):
    """All rotation classes of words with the same cyclic k-spectrum as word.

    Independent implementation: DFS over edge types with multiplicities,
    spelling the circuit by the last letters of the edges.
    """
    h = len(word)
    edge_mult = Counter(circ_windows(word, k))
    start = word[:k - 1]
    adj = {}
    for e, m in edge_mult.items():
        adj.setdefault(e[:-1], Counter())[e] += m
    classes = set()

    def dfs(v, remaining, tail):
        if len(tail) == h:
            if v == start:
                classes.add(min_rotation((start + tail)[:h]))
            return
        for e in sorted(remaining.get(v, ())):
            if remaining[v][e] == 0:
                continue
            remaining[v][e] -= 1
            dfs(e[1:], remaining, tail + e[-1])
            remaining[v][e] += 1

    dfs(start, adj, "")
    return classes


def window_law(word, k):
    h = len(word)
    return {w: Fraction(c, h) for w, c in Counter(circ_windows(word, k)).items()}


def pair_law(word, d):
    h = len(word)
    return {p: Fraction(c, h) for p, c in
            Counter((word[x], word[(x + d) % h]) for x in range(h)).items()}


def pattern_freq(word, offs, labels):
    h = len(word)
    c = sum(1 for x in range(h)
            if all(word[(x + o) % h] == ch for o, ch in zip(offs, labels)))
    return Fraction(c, h)


def cyclic_front_mean(S, L, c):
    """Mean over starts of the audited cyclic-index front-end statistic
    (1/L) sum_{x in Z_L} prod_i 1[S_{start + (x+i) mod L} = c_i] (clean)."""
    h = len(S)
    r = len(c)
    total = Fraction(0)
    for x in range(L):
        cnt = sum(1 for st in range(h)
                  if all(S[(st + (x + i) % L) % h] == c[i] for i in range(r)))
        total += Fraction(cnt, h)
    return total / L


def linear_front_mean(S, L, c):
    """Same with linear placements x = 0..L-r, averaged over placements."""
    h = len(S)
    r = len(c)
    m = L - r + 1
    total = Fraction(0)
    for x in range(m):
        cnt = sum(1 for st in range(h)
                  if all(S[(st + x + i) % h] == c[i] for i in range(r)))
        total += Fraction(cnt, h)
    return total / m


def main():
    # ---------- [A] channel constants ----------
    alpha = Fraction(59, 56)
    lam = Fraction(14, 15)
    M = lambda a, y: alpha if a == y else -Fraction(1, 56)
    ok(lam * lam == Fraction(196, 225), "lambda^2 = 196/225 (exact)")
    ok(Fraction(19, 20) * alpha ** 2 + Fraction(1, 20) * Fraction(1, 56) ** 2
       == Fraction(3307, 3136), "V = E[M^2|match] = 3307/3136 (exact)")
    ok(sum(M(a, 'A') ** 2 for a in 'ACGT') == Fraction(871, 784),
       "sum_a M(a,A)^2 = 871/784 (exact)")
    ok(2 * (Fraction(1, 20) - Fraction(1, 40)) ** 2 == Fraction(1, 800),
       "Hoeffding spike exponent 2(1/40)^2 = 1/800 (exact)")
    ok(alpha ** 9 < Fraction(17, 10), "alpha^9 < 1.7 (exact)")

    # ---------- [B] ln brackets and the spike coefficient ----------
    ln2_lo, ln2_hi = ln_bounds(2)
    ok(Fraction(693147, 1000000) < ln2_lo and ln2_hi < Fraction(693148, 1000000),
       "ln 2 in (0.693147, 0.693148) (rigorous atanh bracket)")
    ln59_lo = 6 * ln2_lo + ln_bounds(Fraction(59, 64))[0]
    ln59_hi = 6 * ln2_hi + ln_bounds(Fraction(59, 64))[1]
    lna_lo, lna_hi = ln_bounds(Fraction(59, 56))
    ln56_lo = ln59_lo - lna_hi
    ln56_hi = ln59_hi - lna_lo
    ok(ln59_lo / 40 - lna_hi >= Fraction(49, 1000),
       "spike coefficient ln59/40 - ln(59/56) >= 0.049 (rigorous bracket)")

    # ---------- [C] polynomial N* upper bound arithmetic ----------
    dcoef = Fraction(1, 8) * 4 * lam * lam
    ok(dcoef == Fraction(98, 225), "Dmin coefficient (1/8)(4 lambda^2) = 98/225")
    ok(all(dcoef / (L * L * (L + 1) ** 2) >= Fraction(1, 10 * L ** 4)
           for L in range(2, 300)),
       "B=L+1: (98/225)/(L^2(L+1)^2) >= 1/(10 L^4) for L=2..299 (exact)")
    ok(Fraction(49, 1800) >= Fraction(1, 37), "B=2L: 49/1800 >= 1/37 (exact)")
    ok(all(Fraction(36, 10) * L >= (2 * L + 6) * ln2_hi for L in (2, 3, 10, 1000))
       and Fraction(36, 10) > 2 * ln2_hi,
       "B=L+1 exponent: (36/10)L >= (2L+6) ln 2 (endpoint + slope, exact)")
    ok(all(Fraction(160, 37) * L >= (4 * L + 4) * ln2_hi for L in (2, 3, 10, 1000))
       and Fraction(160, 37) > 4 * ln2_hi,
       "B=2L exponent: (160/37)L >= (4L+4) ln 2 (endpoint + slope, exact)")

    # ---------- [D] spike product bound for every J >= L/40 ----------
    good = True
    for L in range(2, 120):
        J = (L + 39) // 40
        # |prod M| = 59^(L-J) / 56^L ; log upper bound using ln59_hi, ln56_lo
        log_prod_hi = (L - J) * ln59_hi - L * ln56_lo
        if not log_prod_hi <= -Fraction(49, 1000) * L:
            good = False
    ok(good, "for L=2..119 and J=ceil(L/40): |prod M| <= exp(-0.049 L) (exact bracket)")

    # ---------- [E] per-read exact-match mass <= L(19/20)^L ----------
    def read_law(word, w):
        h = len(word)
        tot = Fraction(0)
        for st in range(h):
            p = Fraction(1)
            for j in range(len(w)):
                p *= (Fraction(19, 20) if word[(st + j) % h] == w[j]
                      else Fraction(1, 60))
            tot += p
        return tot / h
    mass_ok = True
    for L in range(5, 31):
        T = 'A' * (L - 1) + 'C'
        S1 = 'A' * L + 'C'
        W = set(circ_windows(T, L))
        for truth in (T, S1):
            p = sum(read_law(truth, w) for w in W)
            if not p <= L * Fraction(19, 20) ** L:
                mass_ok = False
    ok(mass_ok, "Pr[Y in W_T] <= L(19/20)^L under A^(L-1)C and A^L C, L=5..30 (exact)")

    # ---------- [F] exact-match TV tends to zero: exact anchor + monotone ratio ----------
    ratio_ok = all(Fraction(L + 1, L) ** 6 * Fraction(19, 20) < 1
                   for L in range(120, 400))
    ok(ratio_ok, "((L+1)/L)^6 (19/20) < 1 for L=120..399 (exact)")
    anchor = None
    for L in range(120, 4000):
        if L ** 6 * 19 ** L * 2 < 20 ** L:      # L^6 (19/20)^L < 1/2
            anchor = L
            break
    ok(anchor is not None and all(
        L ** 6 * 19 ** L * 2 < 20 ** L for L in (anchor, anchor + 1, 3999)),
       f"exact anchor L={anchor}: L^6(19/20)^L < 1/2, hence for all larger L")

    # ---------- [G] singleton own-length fibre by independent Euler enumeration ----------
    for L in range(5, 11):
        T = 'A' * (L - 1) + 'C'
        cl = euler_classes(T, L)
        ok(len(cl) == 1 and next(iter(cl)) == min_rotation(T),
           f"T=A^(L-1)C singleton L-fibre, L={L} (exact finite)")
        S1 = 'A' * L + 'C'
        cl = euler_classes(S1, L)
        ok(len(cl) == 1 and next(iter(cl)) == min_rotation(S1) and is_primitive(S1),
           f"S=A^L C primitive singleton L-fibre, L={L} (exact finite)")

    # ---------- [H] doubled family: membership and local marginal equality ----------
    for (L, b) in [(19, 8), (21, 8), (23, 9), (25, 8)]:
        a = 2 * L - 2 - b
        S = 'A' * a + 'C' + 'A' * b + 'C'
        T = 'A' * (L - 1) + 'C'
        assert b >= 8 and 2 * b < L - 2
        cl = euler_classes(S, L)
        ok(is_primitive(S) and len(S) == 2 * L and len(cl) == 1
           and next(iter(cl)) == min_rotation(S),
           f"doubled S=A^{a}CA^{b}C primitive singleton, L={L} b={b} (exact finite)")
        for k in range(1, b + 2):
            if window_law(S, k) != window_law(T, k):
                raise AssertionError(f"k-mer mismatch L={L} b={b} k={k}")
        ok(True, f"k-mer laws equal for k=1..{b+1}, L={L} b={b} (exact counts)")
        good = all(pair_law(S, d) == pair_law(T, d)
                   for d in range(1, L) if d != b + 1)
        cc = pair_law(S, b + 1).get(('C', 'C'), Fraction(0))
        ok(good and pair_law(S, b + 1) != pair_law(T, b + 1)
           and cc == Fraction(1, 2 * L),
           f"pair laws equal off lag b+1={b+1}, differ there, CC=1/(2L), L={L}")

    # ---------- [I] all span<=b patterns of size<=3 equal (exact counts) ----------
    L, b = 19, 8
    a = 2 * L - 2 - b
    S = 'A' * a + 'C' + 'A' * b + 'C'
    T = 'A' * (L - 1) + 'C'
    npat = 0
    for r in range(4):
        for offs in itertools.combinations(range(b + 1), r):
            for labels in itertools.product('ACGT', repeat=r):
                if pattern_freq(S, offs, labels) != pattern_freq(T, offs, labels):
                    raise AssertionError((offs, labels))
                npat += 1
    ok(True, f"all span<=8 patterns of size<=3 equal, L=19 b=8 ({npat} patterns, exact)")

    # ---------- [J] 9-mer spectrum doubling and Euler output under the doubled truth ----------
    L, b = 19, 8
    a = 2 * L - 2 - b
    S = 'A' * a + 'C' + 'A' * b + 'C'
    T = 'A' * (L - 1) + 'C'
    DS = Counter(circ_windows(S, 9))
    DT = Counter(circ_windows(T, 9))
    ok(all(DS[w] == 2 * DT[w] for w in set(DS) | set(DT)),
       "9-mer counts of S_{L,8} are exactly twice T's, L=19 (exact)")
    # T is R1 in the 9-mer de Bruijn graph
    edge = Counter(circ_windows(T, 9))
    out = {}
    for e in edge:
        v = e[:-1]
        out.setdefault(v, set()).add(e)
    r1 = all(len([e for e in es if e[0] != e[-1]]) <= 1 for es in out.values())
    ok(r1, "T=A^(L-1)C satisfies R1 at k=9, L=19 (exact)")
    cl = euler_classes(T, 9)
    ok(len(cl) == 1 and next(iter(cl)) == min_rotation(T),
       "9-spectrum of T has the single Euler class [T], L=19 (exact)")

    # ---------- [K] front-end mean: cyclic convention vs placement average ----------
    # Exact counterexample to the general-h unbiasedness of the cyclic-index
    # form, with S itself in C_506(20): primitive and singleton 20-fibre.
    L = 20
    S = 'ACCCCCAACACACCAACCCCCAACCAACCCCCACCAACAA'
    c = 'CAACCCAAC'
    h = len(S)
    clS = euler_classes(S, L)
    D = sum(1 for st in range(h) if all(S[(st + i) % h] == c[i] for i in range(9)))
    cyc = cyclic_front_mean(S, L, c)
    lin = linear_front_mean(S, L, c)
    ok(is_primitive(S) and len(clS) == 1 and next(iter(clS)) == min_rotation(S),
       "counterexample S is in C_506(20): primitive, singleton 20-fibre (exact finite)")
    ok(cyc != Fraction(D, h) and lin == Fraction(D, h),
       f"L=20>=2k: cyclic mean {cyc} != D/h {Fraction(D,h)}, placement mean = D/h (exact)")
    c2 = 'AACCCCCAA'
    D2 = sum(1 for st in range(h) if all(S[(st + i) % h] == c2[i] for i in range(9)))
    cyc2 = cyclic_front_mean(S, L, c2)
    lin2 = linear_front_mean(S, L, c2)
    ok(abs(cyc2 - Fraction(D2, h)) > Fraction(1, 4 * L) and lin2 == Fraction(D2, h),
       f"same S: |cyclic mean {cyc2} - D/h {Fraction(D2,h)}| = {abs(cyc2-Fraction(D2,h))} > 1/(4L) (exact)")

    # on the doubled family at k=9 the cyclic mean vector equals f(S) for all
    # A/C patterns (patterns with G/T have zero counts); exhaustive finite check
    L, b = 19, 8
    a = 2 * L - 2 - b
    S = 'A' * a + 'C' + 'A' * b + 'C'
    bad = 0
    for tup in itertools.product('AC', repeat=9):
        c = ''.join(tup)
        D = sum(1 for st in range(len(S)) if all(S[(st + i) % len(S)] == c[i]
                                                for i in range(9)))
        if cyclic_front_mean(S, L, c) != Fraction(D, len(S)):
            bad += 1
    ok(bad == 0, "doubled family L=19 b=8: cyclic front mean = D/(2L) on all 512 A/C 9-mers (exact)")

    # ---------- [L] the blocks slice constant ----------
    ok(Fraction(24000) / Fraction(1, 10 ** 8) == 24000 * 10 ** 8
       == 24 * 10 ** 11, "blocks c_q = 24000/10^-8 = 2.4e12 (exact)")

    print(f"OK: {CHECKS} full-read-length-guard audit checks passed")


if __name__ == '__main__':
    main()
