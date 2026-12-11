#!/usr/bin/env python3
"""Finite verifier for full-read-coupled-guard-506.md (standard library only).

Exact Fraction/integer arithmetic except lines labelled NUMERIC.
Checks: channel constants; d_g formula for g=A^(L-1)C by exhaustion;
exact per-window means e0 (0 C's), e1 (1 C), e2 (2 C's) by exhaustion
against closed forms; the two gap formulas (A^L C family and doubled
family); window-type counts; primitivity; the sign threshold L>=24;
exponential-vs-polynomial comparisons at spot values; WinSep failure
for A^(L-1)C; McDiarmid exponent constants; hypothetical-WinSep
sample-size arithmetic with X5(2); needed-m' exponential lower bound
formulas. All-parameter statements are proved in the note; this script
is finite evidence / exact constant checks.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

ALPH = "ACGT"
failures = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        failures.append(msg)
        print(f"[FAIL] {msg}")


def rots(w):
    L = len(w)
    return [w[i:] + w[:i] for i in range(L)]


def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


def dg_direct(Y, W):
    return min(ham(Y, v) for v in W)


def dg_formula(Y):
    n_nonA = sum(1 for a in Y if a != "A")
    hasC = 1 if "C" in Y else 0
    allA = 1 if all(a == "A" for a in Y) else 0
    return n_nonA - hasC + allA


def e_exact(w, W):
    L = len(w)
    tot = Fraction(0)
    for Y in product(ALPH, repeat=L):
        p = Fraction(1)
        for a, b in zip(Y, w):
            p *= Fraction(19, 20) if a == b else Fraction(1, 60)
        if p:
            tot += p * dg_direct(Y, W)
    return tot


def e0(L):
    return Fraction(L, 20) - 1 + Fraction(59, 60) ** L + Fraction(19, 20) ** L


def e1(L):
    return (
        Fraction(L - 1, 20)
        + Fraction(59, 60)
        - 1
        + Fraction(59, 60) ** (L - 1) / 20
        + Fraction(19, 20) ** (L - 1) / 60
    )


def e2(L):
    return (
        Fraction(L - 2, 20)
        + 2 * Fraction(59, 60)
        - 1
        + Fraction(59, 60) ** (L - 2) / 400
        + Fraction(19, 20) ** (L - 2) / 3600
    )


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def win_counts(S, L):
    h = len(S)
    cnt = Counter()
    for z in range(h):
        w = "".join(S[(z + j) % h] for j in range(L))
        cnt[w.count("C")] += 1
    return cnt


def gap1(L):
    return (e0(L) - e1(L)) / (L + 1)


def gap1_formula(L):
    return (
        Fraction(14, 15)
        / (L + 1)
        * (Fraction(59, 60) ** (L - 1) + Fraction(19, 20) ** (L - 1) - 1)
    )


def gap2_formula(L, b):
    n0 = L - b - 1
    return (
        Fraction(n0, 2 * L)
        * Fraction(196, 225)
        * (Fraction(59, 60) ** (L - 2) + Fraction(19, 20) ** (L - 2))
    )


def main():
    # [A] channel constants (exact)
    check(Fraction(19, 20) - Fraction(1, 60) == Fraction(14, 15), "lambda=14/15 (exact)")
    ex = sum(
        Fraction(59, 56) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(19, 20)
        for _ in [0]
    )
    # E[M(A,Y)^2 | clean A] = (19/20)*(59/56)^2 + 3*(1/60)*(1/56)^2 ; clean C symmetric
    vA = Fraction(19, 20) * Fraction(59, 56) ** 2 + 3 * Fraction(1, 60) * Fraction(1, 56) ** 2
    check(vA == Fraction(3307, 3136), f"V=E[M^2]={vA} (exact)")

    # [B] d_g formula by exhaustion, L=4..7
    for L in range(4, 8):
        g = "A" * (L - 1) + "C"
        W = rots(g)
        ok = all(dg_direct(Y, W) == dg_formula(Y) for Y in product(ALPH, repeat=L))
        check(ok, f"d_g formula for A^(L-1)C by exhaustion, L={L} (exact finite)")

    # [C] e0/e1/e2 closed forms by exhaustion, L=4..7
    for L in range(4, 8):
        g = "A" * (L - 1) + "C"
        W = rots(g)
        w0 = "A" * L
        w1 = g
        w2 = "C" + "A" * (L - 2) + "C"
        check(e_exact(w0, W) == e0(L), f"e0 closed form, L={L} (exact finite)")
        check(e_exact(w1, W) == e1(L), f"e1=E_g closed form, L={L} (exact finite)")
        check(e_exact(w2, W) == e2(L), f"e2 closed form, L={L} (exact finite)")

    # [D] e depends only on #C of clean window: spot check same-count windows, L=6
    L = 6
    g = "A" * (L - 1) + "C"
    W = rots(g)
    ws_two = ["CCAAAA", "CACAAA", "CAACAA", "CAAAAC"]
    check(
        all(e_exact(w, W) == e2(L) for w in ws_two),
        "e2 independent of C positions (L=6, 4 windows, exact finite)",
    )
    ws_one = ["ACAAAA", "AACAAA", "AAAACA"]
    check(
        all(e_exact(w, W) == e1(L) for w in ws_one),
        "e1 independent of C position (L=6, exact finite)",
    )

    # [E] Family 1 (S=A^L C): window counts and gap formula spot values
    for L in (10, 24, 40, 100):
        cnt = win_counts("A" * L + "C", L)
        check(cnt == Counter({0: 1, 1: L}), f"S=A^L C window C-counts, L={L}: {dict(cnt)} (exact)")
    for L in (4, 5, 6, 24, 100):
        check(gap1(L) == gap1_formula(L), f"gap1 formula =(14/15)/(L+1)*[sum-1], L={L} (exact)")

    # [F] sign threshold: first L with gap1<0, monotonic brackets
    first_neg = None
    for L in range(2, 200):
        if gap1_formula(L) < 0:
            first_neg = L
            break
    check(first_neg == 24, f"gap1 first negative at L={first_neg} (exact)")

    # [G] Family 2 (doubled): primitivity (spot), window counts, gap formula
    for (L, b) in [(19, 8), (25, 8), (30, 9), (40, 12), (100, 8)]:
        a = 2 * L - 2 - b
        S = "A" * a + "C" + "A" * b + "C"
        check(primitive(S), f"doubled S primitive, L={L} b={b} (exact finite)")
        cnt = win_counts(S, L)
        check(
            cnt == Counter({0: L - b - 1, 1: 2 * b + 2, 2: L - b - 1}),
            f"doubled window C-counts n0=n2=L-b-1, n1=2b+2, L={L} b={b}: {dict(cnt)} (exact)",
        )
        ES = ((2 * b + 2) * e1(L) + (L - b - 1) * (e0(L) + e2(L))) / (2 * L)
        check(ES - e1(L) == gap2_formula(L, b), f"gap2 formula, L={L} b={b} (exact)")
    check(primitive("A" * 23 + "C") and primitive("A" * 24 + "C"), "A^LC primitive spot (exact)")

    # [H] gap2 bound and comparison with L/(4h)=1/8 at spot values
    for L in (100, 200, 400):
        b = 8
        bound = Fraction(392, 225) * Fraction(59, 60) ** (L - 2)
        check(gap2_formula(L, b) <= bound, f"gap2 <= (392/225)(59/60)^(L-2), L={L} (exact)")
        check(gap2_formula(L, b) < Fraction(1, 8), f"gap2 < 1/8=L/(4h), L={L} (exact)")

    # [I] A^(L-1)C is not WinSep: min window distance = 2
    for L in (10, 24, 100, 400):
        g = "A" * (L - 1) + "C"
        W = rots(g)
        md = min(ham(W[i], W[j]) for i in range(L) for j in range(i + 1, L))
        check(md == 2 and 2 < Fraction(2 * L, 5) - 1, f"A^(L-1)C min window dist={md} < 2L/5-1, L={L} (exact)")

    # [J] McDiarmid exponent constants: exp(-50), exp(-25/2) via e>27/10
    # Pr[dev>=tau] probabilities bounded by (10/27)^50 and (10/27)^(25/2) resp.
    check(Fraction(27, 10) ** 50 > 16, "(27/10)^50>16 so 2exp(-50)<1/8 (exact)")
    check(Fraction(27, 10) ** 25 > 2 ** 12, "(27/10)^25>2^12 so 2exp(-25/2)<1/8 (exact)")

    # [K] hypothetical WinSep sample arithmetic with X5(2), c_B=1/52500.
    # Need C0*c_B*B^4*u/L >= 20000*u*h^2 for all B>=h>=L>=2, u>=3 (worst h=L=B, L=2)
    cB = Fraction(1, 52500)
    for C0 in (10**8, 10**9, 10**10):
        worst = C0 * cB * Fraction(2)  # h^2/L >= L >= 2 at h=L (times C0 cB)
        print(f"  [info] C0={C0}: C0*c_B*L at L=2 is {float(worst):.1f} (exact), need >=20000")
    check(10**8 * cB * 2 < 20000 <= 10**9 * cB * 2, "hypothetical C0=10^9 suffices, 10^8 does not (exact)")
    # tau <= gamma/4 condition: m' >= 6400 h^2/L (25*256=6400)
    check(25 * 256 == 6400, "tau<=gamma/4 iff m'>=6400 h^2/L (exact)")

    # [L] needed m' for doubled family: m'>=400 L/gap2^2 exponential form (spot, exact)
    # gap2 <= (392/225)(59/60)^(L-2)  =>  400L/gap2^2 >= 400L*(225/392)^2*(60/59)^(2L-4)
    for L in (24, 50, 100):
        lo = 400 * L * Fraction(225, 392) ** 2 * Fraction(60, 59) ** (2 * L - 4)
        hi = 160 * 10**8 * L**5
        print(f"  [info] L={L}: needed-m' lower formula ~{float(lo):.3e}, 160*C0*L^5 at C0=1e8 = {hi:.3e}")
    # exact spot where exponential lower formula exceeds the C0=10^8 polynomial scale
    L = 2000
    lo = 400 * L * Fraction(225, 392) ** 2 * Fraction(60, 59) ** (2 * L - 4)
    hi = 160 * 10**8 * L**5
    check(lo > hi, f"needed-m' lower formula > 160*10^8*L^5 at L={L} (exact)")

    # [M] ratio monotonicity: (59/60)*((L+1)/L)^6 < 1 for L>=600 (exact spot + used in note)
    check(
        all(Fraction(59, 60) * Fraction(L + 1, L) ** 6 < 1 for L in (600, 1000, 10000)),
        "exp-vs-poly ratio <1 at spots L=600,1000,10000 (exact)",
    )

    if failures:
        print(f"FAILED: {len(failures)} checks")
        return 1
    print("OK: all full-read-coupled-guard checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
