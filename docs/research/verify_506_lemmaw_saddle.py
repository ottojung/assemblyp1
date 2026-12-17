#!/usr/bin/env python3
"""Exact finite checks for lemmaw-saddle-506.md (#506, milestone 2, leaf O7).

Standard library only; integers and ``Fraction`` only; no randomness; no
floating point in any decision (square roots are bracketed with integer
``isqrt`` at 40 decimal digits).  Independent code: nothing is imported from
any other 506 verifier.

Blocks
  [A] the exact coefficient ratios Q/P_0 and R/P_0 (Lemma 1), all k,
      L = 4..24, from the exact profile law P_d;
  [B] the exact saddle evaluation of S = sum_k R(k)^2/Q(k) (Theorem 2)
      against the direct rational sum, L = 4..30;
  [C] the exact second moment E[Q2(K)^2] = 722 L(L-1) (Lemma 3) for
      L = 2..200, and the two-sided S bounds (Theorem 2) for L = 4..40;
  [D] the uniform ratio bound P_g/Q <= 3/2 (Lemma 4) at L = 20000,
      30000, 40000, 100000;
  [E] rigorous Hellinger brackets for the mismatch count: H_k^2 <= chi^2,
      TV^2 <= H_k^2, H_k^2/chi^2 >= 1/5 (Theorem 3), L = 4..60, the
      finite range of L^4 H_k^2, and the pushforward bound
      h^2 >= H_k^2 - (a+b) of Lemma 4 for the actual law of F_w;
  [F] the sample-size arithmetic n_L >= 128 C0 L^5 and the final chains
      n_L H_k^2 >= 54 L and n_L h^2 >= 27 L (Corollary S4) at sampled L;
  [G] the per-coordinate two-run table over every w in T(g_L), L = 4..10:
      every coordinate has 0 < H^2 <= chi^2, 20 H^2 >= chi^2 and
      L^4 H^2 in [1,200].

Prints the number of checks and OK on success.
"""

from fractions import Fraction as Fr
from math import comb, isqrt

SCALE = 10 ** 40
CHECK = 0


def check(cond, what):
    global CHECK
    CHECK += 1
    if not cond:
        raise AssertionError(what)


# ---------------------------------------------------------------- exact laws
def P_coeffs(L, d):
    """P_d(k) = [z^k](19+z)^(L-d)(1+59z)^d / (20^(L-d) 60^d), exact list."""
    a = [comb(L - d, j) * 19 ** (L - d - j) for j in range(L - d + 1)]
    b = [comb(d, j) * 59 ** j for j in range(d + 1)]
    c = [0] * (L + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= L:
                c[i + j] += x * y
    den = 20 ** (L - d) * 60 ** d
    return [Fr(x, den) for x in c]


def sqrt_bracket(r):
    """Exact bracket lo <= sqrt(r) < hi with lo = s/SCALE, hi = (s+1)/SCALE."""
    s = isqrt(r.numerator * SCALE * SCALE // r.denominator)
    return Fr(s, SCALE), Fr(s + 1, SCALE)


def h2_bracket(P, Q):
    lo = Fr(0)
    hi = Fr(0)
    for p, q in zip(P, Q):
        if p == 0 and q == 0:
            continue
        a, b = sqrt_bracket(p)
        c, d = sqrt_bracket(q)
        # |sqrt(p) - sqrt(q)| is in [max(0,(a-d) or (c-b)), max(b-c, d-a)]
        lo += max(Fr(0), a - d, c - b) ** 2
        hi += max(b - c, d - a) ** 2
    return lo, hi


def two_run_genomes(L):
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    return S, g


def d_profile(x, w):
    """p_x(d) = sum over starts v of x with Hamming(v,w)=d of 1/|x|, d=0..L."""
    h = len(x)
    L = len(w)
    prof = [Fr(0)] * (L + 1)
    for i in range(h):
        v = "".join(x[(i + j) % h] for j in range(L))
        d = sum(1 for a, b in zip(v, w) if a != b)
        prof[d] += Fr(1, h)
    return prof


def law_from_profile(L, prof):
    out = [Fr(0)] * (L + 1)
    for d, pd in enumerate(prof):
        if pd == 0:
            continue
        Pd = P_coeffs(L, d)
        for k in range(L + 1):
            out[k] += pd * Pd[k]
    return out


def two_run_laws(L):
    S, g = two_run_genomes(L)
    w = "A" * L
    pS = d_profile(S, w)
    pg = d_profile(g, w)
    return law_from_profile(L, pS), law_from_profile(L, pg), pS, pg


def binom_moment(L, power):
    """E[K^power], K ~ Bin(L,1/20), exact."""
    p = Fr(1, 20)
    fm = {0: Fr(1)}
    ff = Fr(1)
    for r in range(1, power + 1):
        ff *= (L - r + 1) * p
        fm[r] = ff
    S = [[0] * (power + 1) for _ in range(power + 1)]
    S[0][0] = 1
    for i in range(1, power + 1):
        for j in range(1, i + 1):
            S[i][j] = S[i - 1][j - 1] + j * S[i - 1][j]
    return sum(Fr(S[power][r]) * fm[r] for r in range(power + 1))


def EQ2_sq(L, power):
    """E[Q2(K)^power] with Q2 = 400K^2-(40L+360)K+L(L-1), exact."""
    a, b, c = Fr(400), Fr(-(40 * L + 360)), Fr(L * (L - 1))
    mom = [binom_moment(L, j) for j in range(2 * power + 1)]
    tot = Fr(0)
    for i in range(power + 1):
        for j in range(power - i + 1):
            l = power - i - j
            coef = Fr(comb(power, i) * comb(power - i, j)) * a ** i * b ** j * c ** l
            tot += coef * mom[2 * i + j]
    return tot


def Q2(k, L):
    return 400 * k * k - (40 * L + 360) * k + L * (L - 1)


K1 = Fr(19668992, 513)  # 57 * 722 * (3136/3249)^2


def S_expectation(L):
    tot = Fr(0)
    for k in range(L + 1):
        pk = Fr(comb(L, k)) * Fr(1, 20) ** k * Fr(19, 20) ** (L - k)
        tot += pk * Fr(Q2(k, L) ** 2, L + 1120 * k + 342)
    return tot


def S_formula(L):
    C = 57 * (L + 6) * Fr(3136, 3249) ** 2 / Fr(L * L * (L - 1) ** 2)
    return C * S_expectation(L)


def R_note(L):
    """R = P_0 - 2 P_1 + P_2 (the note's R, without the u_L factor)."""
    P0, P1, P2 = P_coeffs(L, 0), P_coeffs(L, 1), P_coeffs(L, 2)
    return [P0[k] - 2 * P1[k] + P2[k] for k in range(L + 1)]


def S_direct(L):
    Q, _, _, _ = two_run_laws(L)
    R = R_note(L)
    return sum(R[k] * R[k] / Q[k] for k in range(L + 1))


def S_low(L):
    return K1 * Fr(L + 6) / Fr(L * (L - 1) * (1121 * L + 342))


def S_high(L):
    return K1 * Fr(L + 6) / Fr(L * (L - 1) * (L + 342))


def main():
    # [A] exact coefficient ratios
    for L in range(4, 25):
        Q, _, _, _ = two_run_laws(L)
        P0 = P_coeffs(L, 0)
        R = R_note(L)
        for k in range(L + 1):
            check(Q[k] == Fr(L + 1120 * k + 342, 57 * (L + 6)) * P0[k],
                  f"[A] Q/P0 L={L} k={k}")
            check(R[k] == Fr(3136, 3249) * Fr(Q2(k, L), L * (L - 1)) * P0[k],
                  f"[A] R/P0 L={L} k={k}")

    # [B] exact saddle evaluation
    for L in range(4, 31):
        check(S_formula(L) == S_direct(L), f"[B] S formula L={L}")

    # [C] exact second moment and two-sided bounds
    for L in range(2, 201):
        check(EQ2_sq(L, 2) == 722 * L * (L - 1), f"[C] E Q2^2 L={L}")
    for L in range(4, 41):
        s = S_direct(L)
        check(S_low(L) <= s <= S_high(L), f"[C] S bounds L={L}")

    # [D] P_g/Q <= 3/2: |Q2| <= 361 L(L-1) and the ratio bound <= 1/2
    for L in (20000, 30000, 40000, 100000):
        bound = Fr(3136, 3249) * 361 * 57 * (L + 6) / Fr((2 * L + 12) * (L + 342))
        check(bound <= Fr(1, 2), f"[D] ratio bound L={L}")
        check(max(Q2(k, L) for k in range(L + 1)) == 361 * L * (L - 1),
              f"[D] max Q2 L={L}")
        check(min(Q2(k, L) for k in range(L + 1)) >= -38 * L,
              f"[D] min Q2 L={L}")

    # [E] rigorous Hellinger brackets
    finite = {}
    for L in range(4, 61):
        Q, _, _, _ = two_run_laws(L)
        R = R_note(L)
        u = Fr(1, 2 * L + 12)
        Pg = [Q[k] + u * R[k] for k in range(L + 1)]
        chi = u * u * sum(R[k] * R[k] / Q[k] for k in range(L + 1))
        tv = sum(abs(Pg[k] - Q[k]) for k in range(L + 1)) / 2
        lo, hi = h2_bracket(Pg, Q)
        KL = L // 25
        a = sum(Pg[k] for k in range(KL + 1))
        b = sum(Q[k] for k in range(KL + 1))
        # push F: far k are distinct, near k collapse to one atom
        far = list(range(KL + 1, L + 1))
        PF = [Pg[k] for k in far] + [a]
        QF = [Q[k] for k in far] + [b]
        loF, hiF = h2_bracket(PF, QF)
        check(loF <= hiF, f"[E] F bracket order L={L}")
        check(loF > 0, f"[E] F H2 positive L={L}")
        check(loF <= hi, f"[E] h2 <= Hk2 L={L}")
        check(loF >= hi - (a + b), f"[E] pushforward bound L={L}")
        check(lo <= hi, f"[E] bracket order L={L}")
        check(hi <= chi, f"[E] H2 <= chi2 L={L}")
        check(tv * tv <= lo, f"[E] TV^2 <= H2 L={L}")
        check(5 * lo >= chi, f"[E] H2/chi2 >= 1/5 L={L}")
        finite[L] = (lo, hi)
    for L, (lo, hi) in finite.items():
        if L >= 10:
            check(Fr(1) <= L ** 4 * lo and L ** 4 * hi <= 100,
                  f"[E] L^4 H2 finite range L={L}")

    # [F] sample-size arithmetic at C0 = 1
    C0 = 1
    for L in (10, 20, 50, 100, 1000, 10000, 20000):
        BL = 2 * L + 12
        nL = 4 * C0 * BL ** 4 * (BL + 3)
        check(nL >= 128 * C0 * L ** 5, f"[F] n_L >= 128 L^5 L={L}")
        check(nL <= 5121 * max(C0, 1) * L ** 5, f"[F] n_L <= 5121 L^5 L={L}")
    for L in (20000, 50000, 100000):
        BL = 2 * L + 12
        nL = 4 * C0 * BL ** 4 * (BL + 3)
        # H_k^2 >= (1/5) u^2 S_low with u = 1/(2L+12)
        h2_low = Fr(1, 5) * Fr(1, (2 * L + 12) ** 2) * S_low(L)
        check(nL * h2_low >= 54 * L, f"[F] n_L H_k^2 >= 54 L L={L}")
        # h^2 >= H_k^2 - 2 e^(-L/1250), with the rational e >= 65/24;
        # the near correction is only below h2_low from L = 10^5 on
        near = 2 * Fr(24, 65) ** (L // 1250)
        if L >= 100000:
            check(nL * (h2_low - near) >= 27 * L, f"[F] n_L h^2 >= 27 L L={L}")

    # [G] every coordinate w in T(g_L)
    for L in range(4, 11):
        S, g = two_run_genomes(L)
        h = len(g)
        words = {}
        for i in range(h):
            v = "".join(g[(i + j) % h] for j in range(L))
            words[v] = words.get(v, 0) + 1
        u = Fr(1, 2 * L + 12)
        for w in words:
            pS = d_profile(S, w)
            pg = d_profile(g, w)
            Q = law_from_profile(L, pS)
            Pg = law_from_profile(L, pg)
            Rn = [Pg[k] - Q[k] for k in range(L + 1)]
            chi = sum(Rn[k] * Rn[k] / Q[k] for k in range(L + 1))
            lo, hi = h2_bracket(Pg, Q)
            check(lo > 0, f"[G] positive H2 L={L} w={w}")
            check(hi <= chi, f"[G] H2 <= chi2 L={L} w={w}")
            check(20 * lo >= chi, f"[G] H2 >= chi2/20 finite L={L} w={w}")
            check(L ** 4 * lo >= 1, f"[G] L^4 H2 >= 1 finite L={L} w={w}")
            check(L ** 4 * hi <= 200, f"[G] L^4 H2 <= 200 finite L={L} w={w}")
        check(len(words) == L + 2, f"[G] |T(g)| = L+2 L={L}")

    print(f"OK ({CHECK} exact checks)")


if __name__ == "__main__":
    main()
