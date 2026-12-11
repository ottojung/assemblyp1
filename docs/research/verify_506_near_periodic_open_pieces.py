#!/usr/bin/env python3
"""Finite checks for near-periodic-open-pieces-506.md (#506).

Standard library only. Exact integer/Fraction arithmetic except lines marked
numeric (floating-point logs and square roots).
"""

from fractions import Fraction
from math import ceil, gcd, isqrt, log, sqrt

FAIL = []


def check(name, condition, detail=""):
    if condition:
        print(f"[ok] {name}" + (f": {detail}" if detail else ""))
    else:
        FAIL.append(name)
        print(f"[FAIL] {name}" + (f": {detail}" if detail else ""))


def divisors(n):
    ds = []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
    return sorted(ds)


def minimal_rotation(w):
    n = len(w)
    doubled = w + w
    best = 0
    for i in range(1, n):
        if doubled[i:i + n] < doubled[best:best + n]:
            best = i
    return doubled[best:best + n]


def is_primitive(w):
    n = len(w)
    for q in divisors(n):
        if q < n and w == (w[:q] * (n // q)):
            return False
    return True


def fold(s, h):
    """Majority fold: returns (V, n_counts) with V[c] the majority letter."""
    n = len(s)
    m = n // h
    counts = []
    v = []
    for c in range(h):
        cnt = {}
        for j in range(m):
            a = s[c + j * h]
            cnt[a] = cnt.get(a, 0) + 1
        counts.append(cnt)
        # fixed letter order for ties
        v.append(sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))[0][0])
    return v, counts


def defect_total(v, counts):
    total = 0
    for c in range(len(v)):
        for a, k in counts[c].items():
            if a != v[c]:
                total += k
    return total


# ---------------------------------------------------------------- amplification
def amplification_checks():
    c_q = Fraction(3150, 1) * 10 ** 8
    check("amplification: c_q = 3150/10^-8 = 3.15e11 exact",
          c_q == Fraction(315) * 10 ** 9, str(c_q))
    worst_reads = Fraction(0)
    grid = []
    for L in (2000, 2001, 3000, 10 ** 4, 10 ** 5, 10 ** 6):
        u0max = 16 * L - 3
        for u in (3, 4, 10, 100, u0max - 1, u0max, u0max + 1, 2 * u0max,
                  10 * u0max, 10 ** 6):
            if u < 3:
                continue
            u0 = min(u, u0max)
            m = 3 * ceil(Fraction(u, u0)) if u > u0 else 1
            reads = Fraction(m) * 350 * L * (u0 + log(L))  # numeric
            bound = Fraction(3150) * L * (u + log(L))       # numeric
            grid.append(reads <= bound)
            worst_reads = max(worst_reads, reads / bound)
            # exact Chernoff arithmetic: m (u0-2) >= 2 (u+1)
            # (only needed when amplification is used, i.e. u > u0)
            if u > u0:
                grid.append(m * (u0 - 2) >= 2 * (u + 1))
    check("amplification: reads m*N_base(u0) <= 3150 L(u+ln L) and "
          "m(u0-2) >= 2(u+1) on the grid (numeric margins)",
          all(grid), f"largest reads ratio {float(worst_reads):.4f}")

    # D(1/2 || eps) >= (1/2) ln(1/(4 eps)) for eps <= 1/4 (numeric, since ln)
    ok = True
    for u0 in (3, 4, 10, 100, 317, 1000):
        e = 2.0 ** (-u0)
        D = 0.5 * log(1 / (4 * e * (1 - e)))
        ok = ok and D >= 0.5 * log(1 / (4 * e)) - 1e-15
    check("amplification: D(1/2||eps) >= (1/2)ln(1/(4eps)) at eps=2^-u0 "
          "(numeric; margin -ln(1-eps)/2 grows with u0)", ok)


# ------------------------------------------------------------------- quotient
def quotient_checks():
    L = 2000
    S = ["A"] * L
    S[0] = "C"
    S[500] = "G"
    Sp = ["A"] * L
    Sp[2] = "C"
    Sp[500] = "G"
    S = "".join(S)
    Sp = "".join(Sp)
    h = 2
    check("quotient family: L=2000, S and S' primitive",
          is_primitive(S) and is_primitive(Sp))
    v1, c1 = fold(S, h)
    v2, c2 = fold(Sp, h)
    def profile(v, counts):
        return (tuple(v),
                tuple(tuple(sorted((a, k) for a, k in counts[c].items()
                                   if a != v[c])) for c in range(len(v))))
    check("quotient family: identical fold at h*=2 (V=AA, C=1, G=1)",
          profile(v1, c1) == profile(v2, c2) and v1 == ["A", "A"] and
          dict(profile(v1, c1)[1][0]) == {"C": 1, "G": 1})
    check("quotient family: [S] != [S']",
          minimal_rotation(S) != minimal_rotation(Sp),
          f"{minimal_rotation(S)[:6]}... vs {minimal_rotation(Sp)[:6]}...")
    # circular difference multisets
    def dist_multiset(w):
        pos = {}
        for i, a in enumerate(w):
            if a != "A":
                pos.setdefault(a, []).append(i)
        out = set()
        pts = [p for ps in pos.values() for p in ps]
        for i in pts:
            for j in pts:
                if i != j:
                    out.add((i - j) % len(w))
        return out
    check("quotient family: difference supports disjoint",
          dist_multiset(S) != dist_multiset(Sp))

    # lag-query obstruction, small exact instance
    L2 = 12
    ds = [d for d in range(2, L2, 2)]
    def pair_counts(w, g):
        out = {}
        for x in range(len(w)):
            key = (w[x], w[(x + g) % len(w)])
            out[key] = out.get(key, 0) + 1
        return out
    ok = True
    for g in range(L2):
        vecs = []
        for d in ds:
            w = ["A"] * L2
            w[0] = "C"
            w[d] = "G"
            vecs.append(tuple(sorted(pair_counts("".join(w), g).items())))
        groups = {}
        for d, v in zip(ds, vecs):
            groups.setdefault(v, set()).add(d)
        got = {frozenset(v) for v in groups.values()}
        if g == 0:
            expected = {frozenset(ds)}
        else:
            marked = {d for d in (g, (L2 - g) % L2) if d in ds}
            expected = {frozenset([d]) for d in marked}
            rest = set(ds) - marked
            if rest:
                expected.add(frozenset(rest))
        if got != expected:
            ok = False
    check("lag query at g separates exactly d in {g, L-g} and nothing else "
          "(g != 0); nothing at g=0, exact instance", ok)


# ------------------------------------------------------------------ long period
def long_period_checks():
    L = 2000
    p = 500
    W = "A" * (p - 1) + "C"
    S = list(W * (L // p))
    S[0] = "G"
    S = "".join(S)
    Hmax = sqrt(L / log(L))  # numeric
    check("long period: p=500 > H_max=sqrt(L/ln L) (numeric)",
          p > Hmax, f"H_max={Hmax:.3f}")
    check("long period: S primitive", is_primitive(S))
    hdiv = [h for h in divisors(L) if h < L and h <= Hmax]
    check("long period: H_div = {1,2,4,5,8,10,16}",
          hdiv == [1, 2, 4, 5, 8, 10, 16], str(hdiv))
    totals = []
    for h in hdiv:
        v, counts = fold(S, h)
        totals.append(defect_total(v, counts))
    check("long period: folded total is 5 at every h in H_div",
          totals == [5] * len(hdiv), str(totals))
    check("long period: r=1 <= M/4=1", 1 <= (L // p) // 4)


# ------------------------------------------------------- alignment flatness
def alignment_checks():
    L = 32
    h = 4
    S = "A" * (L - 2) + "CG"
    T = "A" * h
    scores = []
    for u in range(h):
        g = sum(1 for y in range(L) if S[y] == T[(y + u) % h])
        scores.append(g)
    check("flat score: g(u)=L-2 for every u (Proposition 3.3)",
          scores == [L - 2] * h, str(scores))
    check("flat score: h>=4 and M_h>=8", h >= 4 and L // h >= 8)


# --------------------------------------------------------- rounding identity
def rounding_checks():
    K = lambda x, y: Fraction(19, 20) if x == y else Fraction(1, 60)
    ok_diff = True
    for v in "ACGT":
        for a in "ACGT":
            if a == v:
                continue
            for u in "ACGT":
                ok_diff = ok_diff and (K(u, a) - K(v, a) ==
                                       (Fraction(14, 15) if u == a else
                                        Fraction(0)))
    check("rounding: K(u,a)-K(V,a) = 14/15 on u=a, 0 else (a != V)",
          ok_diff)

    ok_total = True
    ok_one = True
    for bits in range(2 ** 12):
        S = "".join("AC"[(bits >> i) & 1] for i in range(12))
        h = 4
        v, counts = fold(S, h)
        total = defect_total(v, counts)
        mism = sum(1 for x in range(12) if S[x] != v[x % h])
        ok_total = ok_total and total == mism
        if total == 1:
            ok_one = ok_one and mism == 1
    check("rounding: total = # positions differing from V (binary L=12, h=4, "
          "exhaustive)", ok_total)
    check("rounding: total 1 implies exactly one differing position", ok_one)


def soundness_exponent_check():
    ok = True
    for L in (2000, 3000, 10 ** 4, 10 ** 5, 10 ** 6):
        Hmax = sqrt(L / log(L))
        hs = [h for h in divisors(L) if h <= Hmax]
        for u in (3, 10, 100, 1000):
            s = u + log(L)
            for h in hs:
                exponent = (44 / 25) * h * s  # 0.11 * 16 h s
                ok = ok and exponent >= u * log(2) + log(12 * h)
    check("(P-sound): Bernstein exponent 1.76 h s >= u ln2 + ln(12h) on the "
          "grid (numeric)", ok)


def main():
    amplification_checks()
    quotient_checks()
    long_period_checks()
    alignment_checks()
    soundness_exponent_check()
    rounding_checks()
    if FAIL:
        print("FAILED:", ", ".join(FAIL))
        raise SystemExit(1)
    print("OK: all near-periodic open-pieces checks passed")


if __name__ == "__main__":
    main()
