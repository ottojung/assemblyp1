#!/usr/bin/env python3
"""Finite verifier for full-read-length-guard-506.md (#506).

Standard library only.  Exact Fraction/integer arithmetic except blocks
labelled NUMERIC (floating point, evidence only).  Checks the finite and
exact claims listed in the note's Section 7; it does not check any
analytical proof.
"""
from collections import Counter
from fractions import Fraction
import math

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


def ln_bracket(x, terms=60):
    """Rigorous bracket [lo, hi] for ln(x), x a positive Fraction near 1
    or x=2, via ln x = 2*atanh((x-1)/(x+1)) with geometric tail bound."""
    x = Fraction(x)
    z = (x - 1) / (x + 1)
    s = Fraction(0)
    zp = z
    z2 = z * z
    for j in range(terms):
        s += zp / (2 * j + 1)
        zp *= z2
    # tail <= |z|^(2*terms+1) / ((2*terms+1)(1-z^2))
    tail = abs(zp) / ((2 * terms + 1) * (1 - z2))
    lo = 2 * (s - tail)
    hi = 2 * (s + tail)
    return lo, hi


def windows(word, k):
    h = len(word)
    w = word * 2
    return [w[i:i + k] for i in range(h)]


def canon(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def euler_classes(word, L, start_vertex):
    """Rotation classes of words with the same L-mer spectrum, by DFS
    over edge-label sequences (parallel identical edges collapsed)."""
    n = len(word)
    edges = Counter(windows(word, L))
    adj = {}
    for e, c in edges.items():
        adj.setdefault(e[:L - 1], []).extend([e] * c)
    results = set()

    def dfs(v, remaining, seq):
        if len(seq) == n:
            if v == start_vertex:
                results.add(canon(''.join(e[0] for e in seq)))
            return
        cand = {}
        for e in remaining.get(v, []):
            cand.setdefault(e, e[1:])
        for e in sorted(cand):
            to = cand[e]
            newrem = {kk: list(vv) for kk, vv in remaining.items()}
            newrem[v].remove(e)
            if not newrem[v]:
                del newrem[v]
            seq.append(e)
            dfs(to, newrem, seq)
            seq.pop()

    dfs(start_vertex, {k: list(v) for k, v in adj.items()}, [])
    return results


def is_primitive(word):
    n = len(word)
    return len({word[i:] + word[:i] for i in range(n)}) == n


def main():
    # [A] channel constants (exact)
    alpha = Fraction(59, 56)
    lam = Fraction(14, 15)
    V = Fraction(3307, 3136)
    ok(alpha == Fraction(59, 56) and lam * lam == Fraction(196, 225), "channel constants alpha=59/56, lambda^2=196/225 (exact)")
    ok(V == Fraction(19, 20) * alpha * alpha + Fraction(1, 20) * Fraction(1, 56) ** 2, "V=E[M^2|match]=3307/3136 (exact)")
    ok((Fraction(59, 56) ** 2 + 3 * Fraction(1, 56) ** 2) == Fraction(871, 784), "sum_a M(a,Y)^2 = 871/784 (exact)")
    ok(2 * (Fraction(1, 20) - Fraction(1, 40)) ** 2 == Fraction(1, 800), "Hoeffding spike exponent 2*(1/40)^2=1/800 (exact)")
    ok(alpha ** 9 < Fraction(17, 10) and alpha ** 18 < 3, "alpha^9<1.7, alpha^18<3 (exact)")

    # [B] ln 2 bracket and spike coefficient (exact brackets)
    ln2_lo, ln2_hi = ln_bracket(Fraction(2), terms=40)
    ok(ln2_lo > Fraction(693147, 1000000) and ln2_hi < Fraction(693148, 1000000),
       f"ln2 in [{float(ln2_lo):.9f},{float(ln2_hi):.9f}] inside (0.693147,0.693148) (exact bracket)")
    # ln(59/56): z=3/115; ln59 = 6 ln2 + ln(59/64); ln(59/56) bracket direct
    a_lo, a_hi = ln_bracket(Fraction(59, 56), terms=20)          # ln(59/56)
    b_lo, b_hi = ln_bracket(Fraction(59, 64), terms=20)          # ln(59/64) < 0
    ln59_lo = 6 * ln2_lo + b_lo
    ln59_hi = 6 * ln2_hi + b_hi
    coeff_lo = ln59_lo / 40 - a_hi
    ok(coeff_lo >= Fraction(49, 1000), f"spike coeff ln59/40-ln(59/56) >= {float(coeff_lo):.5f} >= 0.049 (exact brackets)")

    # [C] poly upper bound for N* at B=L+1 and B=2L (u=3), arithmetic part (exact)
    dcoef = Fraction(1, 8) * (4 * lam * lam)   # (1/8)(4 lambda^2) = 98/225
    ok(dcoef == Fraction(98, 225), "Dmin coefficient (1/8)(4 lambda^2)=98/225 (exact)")
    for L in (2, 3, 299):
        ok(dcoef * 10 * L * L >= (L + 1) * (L + 1), f"B=L+1 Dmin>=1/(10L^4) at L={L}")
    cnt = sum(1 for L in range(2, 500) if dcoef * 10 * L * L >= (L + 1) * (L + 1))
    ok(cnt == 498, "B=L+1: dcoef/(L^2(L+1)^2) >= 1/(10L^4) for all L=2..499 (exact)")
    cnt2 = sum(1 for L in range(2, 500) if Fraction(49, 1800) >= Fraction(1, 37))
    ok(cnt2 == 498 and Fraction(49, 1800) >= Fraction(1, 37), "B=2L: Dmin >= 49/(1800 L^4) >= 1/(37L^4) (exact)")
    # exponent checks with ln2 upper bracket: 36L^5 case and 160L^5 case
    def check_exp(ncoef, dden, lin):
        # need (ncoef/dden)*L >= lin(L)*ln2_hi; checked at spot L plus
        # exact slope comparison in the next assertion (affine in L).
        return all(Fraction(ncoef, dden) * L >= lin(L) * ln2_hi for L in (2, 3, 10, 100, 2000))
    ok(check_exp(36, 10, lambda L: 2 * L + 6), "B=L+1: (36/10)L >= (2L+6)ln2 for spot L (exact bracket)")
    ok(check_exp(160, 37, lambda L: 4 * L + 4), "B=2L: (160/37)L >= (4L+4)ln2 for spot L (exact bracket)")
    # slope comparisons (exact): 36/10 > 2*ln2_hi and 160/37 > 4*ln2_hi, endpoints above
    ok(Fraction(36, 10) > 2 * ln2_hi and Fraction(160, 37) > 4 * ln2_hi, "exponent slopes dominate (exact bracket)")

    # [D] one-C families: singleton L-fibre by exhaustive Euler enumeration (exact finite)
    for L in range(5, 17):
        T = 'A' * (L - 1) + 'C'
        cl = euler_classes(T, L, T[:L - 1])
        ok(len(cl) == 1 and list(cl)[0] == canon(T), f"T=A^(L-1)C singleton L-fibre, L={L} (exact finite)")
        S1 = 'A' * L + 'C'
        cl1 = euler_classes(S1, L, 'A' * (L - 1))
        ok(len(cl1) == 1 and list(cl1)[0] == canon(S1) and is_primitive(S1), f"S=A^L C primitive singleton L-fibre, L={L} (exact finite)")

    # [E] doubled family: primitive + singleton (exact finite), b in 8..10, b<(L-2)/2
    for (L, b) in [(19, 8), (21, 8), (23, 9), (25, 8), (27, 10), (29, 8)]:
        a = 2 * L - 2 - b
        S = 'A' * a + 'C' + 'A' * b + 'C'
        assert b >= 8 and 2 * b < L - 2 and a != b
        cl = euler_classes(S, L, 'A' * (L - 1))
        ok(is_primitive(S) and len(S) == 2 * L and len(cl) == 1 and list(cl)[0] == canon(S),
           f"doubled S=A^{a}CA^{b}C primitive singleton, L={L} b={b} (exact finite)")

    # [F] k-mer law equality and pair-lag equality (exact counts)
    for (L, b) in [(25, 8), (30, 9), (40, 12), (100, 8)]:
        a = 2 * L - 2 - b
        S = 'A' * a + 'C' + 'A' * b + 'C'
        T = 'A' * (L - 1) + 'C'
        for k in range(1, b + 2):
            cs = {w: Fraction(c, 2 * L) for w, c in Counter(windows(S, k)).items()}
            ct = {w: Fraction(c, L) for w, c in Counter(windows(T, k)).items()}
            if cs != ct:
                raise AssertionError(f"k-mer law mismatch L={L} b={b} k={k}")
        ok(True, f"k-mer laws equal for k=1..{b+1}, L={L} b={b} (exact counts)")
        # pair lags
        def pairfreq(W, d):
            h = len(W)
            cc = Counter()
            for x in range(h):
                cc[(W[x], W[(x + d) % h])] += 1
            return {kk: Fraction(v, h) for kk, v in cc.items()}
        good = all(pairfreq(S, d) == pairfreq(T, d) for d in range(1, L) if d != b + 1)
        diff = pairfreq(S, b + 1) != pairfreq(T, b + 1)
        ok(good and diff, f"pair lags equal off spacing b+1={b+1}, differ at b+1, L={L} (exact counts)")

    # [G] span<=b pattern laws, patterns of size r<=3 over DNA (exact counts, small case)
    L, b = 25, 8
    a = 2 * L - 2 - b
    S = 'A' * a + 'C' + 'A' * b + 'C'
    T = 'A' * (L - 1) + 'C'
    import itertools
    letters = 'ACGT'
    npat = 0
    for r in range(4):
        for offs in itertools.combinations(range(b + 1), r):
            for lab in itertools.product(letters, repeat=r):
                def freq(W):
                    h = len(W)
                    c = 0
                    for x in range(h):
                        if all(W[(x + o) % h] == ch for o, ch in zip(offs, lab)):
                            c += 1
                    return Fraction(c, h)
                if freq(S) != freq(T):
                    raise AssertionError(f"pattern mismatch offs={offs} lab={lab}")
                npat += 1
    ok(True, f"all span<={b} patterns of size<=3 have equal normalized laws ({npat} patterns, exact counts)")

    # [H] imported front-end constant for k=9 (exact)
    V9 = 81 * alpha ** 18
    B1 = alpha ** 9
    lhs = 8 * (8 * V9 + Fraction(8, 3) * B1)
    ok(lhs <= 14000 and lhs > 13000, f"front-end 8C_B={float(lhs):.2f} <= 14000 (exact)")

    # [I] exact-match TV decay ratio (exact) + NUMERIC grid
    ratios_ok = all(Fraction(L + 1, L) ** 6 * Fraction(19, 20) < 1 for L in range(120, 400))
    ok(ratios_ok, "((L+1)/L)^6*(19/20)<1 for L=120..399 (exact)")
    def log_tv(C0, L):
        return math.log(36 * C0 * L ** 5 + 1) + math.log(L) + L * math.log(19 / 20)
    for C0 in (1, 10 ** 6, 10 ** 12):
        vals = [(L, log_tv(C0, L) < math.log(0.5)) for L in (20000, 100000, 500000)]
        ok(all(v for _, v in vals), f"NUMERIC exact-match logTV<log(1/2) at L=20000,100000,500000 for C0={C0} (float, evidence only)")
    # spike union bound at soundness scale n=36L^5: log(nL)-L/800 < log(1/8)
    def log_spike(L):
        return math.log(36 * L ** 5 + 1) + math.log(L) - L / 800
    ok(all(log_spike(L) < math.log(1 / 8) for L in (200000, 1000000)), "NUMERIC spike union log-bound <log(1/8) at L=200000,1000000 (float, evidence only)")

    # [J] spike threshold NUMERIC grid (float, evidence only; monotonicity in text)
    def spike_ok(L):
        return math.exp(-0.049 * L) < 1 / (4 * L)
    ok(all(spike_ok(L) for L in (300, 1000, 5000, 50000)), "NUMERIC exp(-0.049L)<1/(4L) at L=300..50000 (float, evidence only)")
    ok(Fraction(49, 1000) > Fraction(1, 21), "spike coeff > 1/21, threshold function eventually increasing (exact)")

    print(f"OK: {CHECKS} full-read-length-guard checks passed")


if __name__ == '__main__':
    main()
