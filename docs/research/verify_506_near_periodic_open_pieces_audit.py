#!/usr/bin/env python3
"""Independent finite checks for the audit of near-periodic-open-pieces-506.md.

Standard library only. Exact integer and Fraction arithmetic except lines
marked "numeric" (floating-point logarithms and square roots). This script
imports neither the audited verifier nor any other shipped verifier.
"""

from fractions import Fraction
from itertools import product
from math import ceil, floor, isqrt, log, sqrt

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


def minimal_cyclic_period(w):
    n = len(w)
    for q in divisors(n):
        if q < n and all(w[i] == w[(i + q) % n] for i in range(n)):
            return q
    return n


def is_primitive(w):
    return minimal_cyclic_period(w) == len(w)


def fold(s, h):
    """Majority fold: (V, counts per residue), ties by fixed letter order."""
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
        v.append(sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))[0][0])
    return v, counts


def defect_total(v, counts):
    total = 0
    for c in range(len(v)):
        for a, k in counts[c].items():
            if a != v[c]:
                total += k
    return total


def K(x, y):
    return Fraction(19, 20) if x == y else Fraction(1, 60)


# ------------------------------------------------------- [A] amplification
def amplification_checks():
    # The text's u0 is outside the imported base range for u > 16L - 3.
    L, u = 2000, 40000
    u0_text = min(u, 16 * L - 3)
    check("[A] text's u0 = min(u,16L-3) violates base range u0+lnL <= 16L-3",
          u0_text + log(L) > 16 * L - 3,
          f"u0={u0_text}, u0+lnL={u0_text + log(L):.3f}, limit={16 * L - 3}")

    # A safe exact repair: u0 = min(u, 15L-2), since ln L <= L-1.
    # Check the two load-bearing integer inequalities on a grid.
    ok_reads = True
    ok_chernoff = True
    worst = Fraction(0)
    for L in (2000, 2001, 3000, 10 ** 4, 10 ** 5, 10 ** 6):
        u0max = 15 * L - 2
        for u in (3, 4, 10, 100, u0max - 1, u0max, u0max + 1,
                  2 * u0max, 10 * u0max, 10 ** 9):
            u0 = min(u, u0max)
            if u <= u0:
                continue
            m = 3 * ceil(Fraction(u, u0))
            # m*N_base(u0) <= 3150 L (u+ln L), using N_base <= 350 L (16L-3)
            # and 3150 L(u+ln L) >= 3150 L u. The exact criterion is
            # (u+u0)(16L-3) <= 3 u u0, checked in integers.
            ok_reads = ok_reads and (u + u0) * (16 * L - 3) <= 3 * u * u0
            worst = max(worst, Fraction(3 * (u + u0) * (16 * L - 3),
                                        9 * u * u0))
            ok_chernoff = ok_chernoff and (
                m * (u0 - 2) >= 2 * (u + 1) and u0 >= 317)
    check("[A] repaired u0=min(u,15L-2): exact read criterion "
          "(u+u0)(16L-3) <= 3u u0 holds on grid", ok_reads,
          f"worst exact ratio {float(worst):.4f}")
    check("[A] repaired u0: m(u0-2) >= 2(u+1) and u0 >= 317 on grid",
          ok_chernoff)

    # The text's own m formula contradicts the m=1 branch of Lemma 2.1.
    check("[A] text's m=3ceil(u/u0) is 3 at u=u0, while Lemma 2.1 assumes m=1",
          3 * ceil(Fraction(3, 3)) == 3)
    # ... and Lemma 2.2's chain fails there (u0 is not >= 317).
    m = 3
    check("[A] Lemma 2.2 chain fails at u=u0=3 (u0 >= 317 is false)",
          not (m * (3 - 2) / 2 >= 3 + 1))

    # The printed chain uses L <= u0/16, false at L=2000.
    check("[A] chain step L <= u0/16 is false (L=2000, u0=16L-3)",
          Fraction(2000) > Fraction(16 * 2000 - 3, 16),
          f"u0/16 = {Fraction(16 * 2000 - 3, 16)}")
    # But ln L <= L-1 is elementary, so u0 = 15L-2 satisfies the base range.
    check("[A] ln L <= L-1 makes u0=15L-2 satisfy u0+lnL <= 16L-3",
          (15 * L - 2) + (L - 1) == 16 * L - 3)

    check("[A] c_q = 3150/10^-8 = 3.15e11 exact",
          Fraction(3150, 1) * 10 ** 8 == Fraction(315) * 10 ** 9,
          str(Fraction(3150, 1) * 10 ** 8))


# ------------------------------------------------- [B] Lemma 3.2 / rounding
def lemma32_checks():
    # (a) The identity is false at a = V_c.
    S_letter, V, a = "A", "A", "A"
    check("[B] Lemma 3.2 identity fails at a=V_c "
          "(K(S,a)=19/20 but K(V,a)+14/15 > 1)",
          K(S_letter, a) != K(V, a) + Fraction(14, 15))

    # (b) With V the empirical majority it can also fail for a != V_c.
    # Exact enumeration: L=2, S=AC, h=1, N=1 read, a=C.
    L, h, N, a = 2, 1, 1, "C"
    S = "AC"
    letters = "ACGT"
    EX = Fraction(0)
    target = Fraction(0)
    for Y in map("".join, product(letters, repeat=L)):
        w = Fraction(1)
        for y in range(L):
            w *= K(S[y], Y[y])
        cnt = {ch: Y.count(ch) for ch in set(Y)}
        V = max(cnt, key=lambda ch: (cnt[ch], -letters.index(ch)))
        C = sum(1 for ch in Y if ch == a)
        M = Fraction(L, h)
        EX += w * (Fraction(C) - N * M * K(V, a))
        target += w * Fraction(14, 15) * N * sum(
            1 for y in range(L) if S[y] == a)
    check("[B] Lemma 3.2 fails exactly for empirical V "
          "(L=2,h=1,N=1,a=C, a != V event possible)",
          EX != target, f"E X = {EX}, fixed-shift target = {target}")


# ------------------------------------------------------ [C] Bernstein constant
def bernstein_checks():
    coeff = Fraction(196, 225) / 8
    check("[C] exact Bernstein coefficient is 49/450, not 0.11",
          coeff == Fraction(49, 450) and coeff < Fraction(11, 100),
          f"{coeff}")
    check("[C] 16*49/450 = 392/225 = 1.7422... < 1.76",
          16 * coeff == Fraction(392, 225) and Fraction(392, 225) < Fraction(44, 25))
    # Clean proved bound: M_h >= sqrt(L ln L) >= 123, so the exponent is at
    # least (392/225)/(1+1/(3*123)) h s >= 1.73 h s.
    clean = Fraction(173, 100)
    ok = True
    for L in (2000, 3000, 10 ** 4, 10 ** 5, 10 ** 6):
        Hmax = sqrt(L / log(L))  # numeric
        for h in divisors(L):
            if h > Hmax:
                continue
            for u in (3, 4, 10, 100, 1000, 32000):
                s = u + log(L)  # numeric
                ok = ok and clean * h * s >= u * log(2) + log(12 * h)
    check("[C] 1.73 h s >= u ln2 + ln(12h) on grid (numeric)", ok)


# ---------------------------------------------------------- [D] flat score
def flat_score_checks():
    L, h = 2000, 4
    # C and G in two distinct residues mod h.
    S = "A" * (L - 2) + "CG"
    T = "A" * h
    check("[D] T=A^h has minimal cyclic period 1, not h",
          minimal_cyclic_period(T) == 1 and h >= 4,
          f"period(T)={minimal_cyclic_period(T)}, h={h}")
    g = [sum(K(S[y], T[(y + u) % h]) for y in range(L)) for u in range(h)]
    want = (L - 2) * Fraction(19, 20) + Fraction(2, 60)
    check("[D] g_K(u) is constant = (L-2)*19/20 + 2/60 exactly",
          all(x == want for x in g) and g[0] == want, str(g[0]))
    check("[D] S=A^(L-2)CG is primitive (hence in C_506 at h=L)",
          is_primitive(S))
    check("[D] C and G lie in distinct residues mod h",
          (L - 2) % h != (L - 1) % h)
    # The shipped verifier checks clean matches, not g_K.
    clean = [sum(1 for y in range(L) if S[y] == T[(y + u) % h])
             for u in range(h)]
    check("[D] clean-match score is L-2 for every u (a different statistic)",
          clean == [L - 2] * h)


# ------------------------------------------------------------- [E] quotient
def quotient_checks():
    L = 2000
    S = ["A"] * L
    S[0], S[500] = "C", "G"
    Sp = ["A"] * L
    Sp[2], Sp[500] = "C", "G"
    S, Sp = "".join(S), "".join(Sp)
    h = 2
    v1, c1 = fold(S, h)
    v2, c2 = fold(Sp, h)

    def profile(v, counts):
        return (tuple(v),
                tuple(tuple(sorted((a, k) for a, k in counts[c].items()
                                   if a != v[c])) for c in range(len(v))))

    check("[E] quotient family: L=2000, S and S' primitive",
          is_primitive(S) and is_primitive(Sp))
    check("[E] quotient family: identical fold at h*=2 (V=AA, C=1, G=1)",
          profile(v1, c1) == profile(v2, c2) and v1 == ["A", "A"] and
          dict(profile(v1, c1)[1][0]) == {"C": 1, "G": 1})
    check("[E] quotient family: [S] != [S']",
          minimal_rotation(S) != minimal_rotation(Sp))
    check("[E] quotient family: r=2 <= M/4=500 at p=1", 2 <= L // 4)

    def diff_multiset(w):
        pts = [(i, ch) for i, ch in enumerate(w) if ch != "A"]
        out = []
        for i, chi in pts:
            for j, chj in pts:
                if i != j:
                    out.append(((i - j) % len(w), chi, chj))
        return sorted(out)

    ds, dsp = diff_multiset(S), diff_multiset(Sp)
    check("[E] quotient family: circular difference multisets differ "
          "({500,1500} vs {498,1502})",
          ds != dsp and {d for d, _, _ in ds} == {500, 1500} and
          {d for d, _, _ in dsp} == {498, 1502})


# ------------------------------------------------------------ [F] lag query
def lag_query_checks():
    L = 12
    ds = [d for d in range(2, L, 2)]

    def pair_counts(w, g):
        out = {}
        for x in range(len(w)):
            key = (w[x], w[(x + g) % len(w)])
            out[key] = out.get(key, 0) + 1
        return out

    ok = True
    for g in range(L):
        vecs = []
        for d in ds:
            w = ["A"] * L
            w[0], w[d] = "C", "G"
            vecs.append(tuple(sorted(pair_counts("".join(w), g).items())))
        groups = {}
        for d, v in zip(ds, vecs):
            groups.setdefault(v, set()).add(d)
        got = {frozenset(v) for v in groups.values()}
        if g == 0:
            expected = {frozenset(ds)}
        else:
            marked = {d for d in (g, (L - g) % L) if d in ds}
            expected = {frozenset([d]) for d in marked}
            rest = set(ds) - marked
            if rest:
                expected.add(frozenset(rest))
        ok = ok and got == expected
    check("[F] lag query at g partitions d exactly as {g,L-g} vs the rest "
          "(L=12, g != 0), nothing at g=0", ok)


# ---------------------------------------------------------- [G] long period
def long_period_checks():
    L, p = 2000, 500
    W = "A" * (p - 1) + "C"
    S = list(W * (L // p))
    S[0] = "G"
    S = "".join(S)
    # p > sqrt(L/ln L)  <=>  ln L > L/p^2 = 0.008; e^0.008 < 2 < 2000.
    check("[G] p=500 > H_max=sqrt(L/ln L) (exact via ln L > L/p^2)",
          p * p > L and log(L) > Fraction(L, p * p),
          f"H_max={sqrt(L / log(L)):.3f} (numeric)")
    check("[G] long-period S is primitive", is_primitive(S))
    hdiv = [h for h in divisors(L) if h < L and h <= sqrt(L / log(L))]
    check("[G] H_div = {1,2,4,5,8,10,16}", hdiv == [1, 2, 4, 5, 8, 10, 16],
          str(hdiv))
    totals, all_A = [], True
    for h in hdiv:
        v, counts = fold(S, h)
        totals.append(defect_total(v, counts))
        all_A = all_A and v == ["A"] * h
    check("[G] fold at every h in H_div has V=A^h and total 5",
          totals == [5] * len(hdiv) and all_A, str(totals))
    check("[G] r=1 <= M_p/4=1", 1 <= (L // p) // 4)
    # The seed-template sentence: M_p=4 and per-bin overlap gcd(p,h) is
    # constant order, not exponential in M_p.
    gs = [1 - Fraction(1, __import__('math').gcd(p, h)) for h in hdiv]
    check("[G] M_p=4; per-bin seed error 1-1/gcd(p,h) is constant order "
          "whenever gcd(p,h) >= 2 (h=1 is trivially 0)",
          L // p == 4 and all(g == 0 for g, h in zip(gs, hdiv) if h == 1)
          and all(g >= Fraction(1, 2) for g, h in zip(gs, hdiv) if h > 1),
          str(gs))


def main():
    amplification_checks()
    lemma32_checks()
    bernstein_checks()
    flat_score_checks()
    quotient_checks()
    lag_query_checks()
    long_period_checks()
    if FAIL:
        print("FAILED:", ", ".join(FAIL))
        raise SystemExit(1)
    print("OK: all near-periodic open-pieces audit checks passed")


if __name__ == "__main__":
    main()
