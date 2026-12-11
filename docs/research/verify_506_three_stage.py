#!/usr/bin/env python3
"""Finite exact checks for the three-stage middle-band note
(docs/research/three-stage-middle-band-506.md).

Standard library only.  These are exact finite arithmetic and
small-instance checks, not proofs of the unbounded statements they
accompany.

Blocks
  1. band arithmetic: K >= 6L/5, the band empty exactly for L = 2..8,
     disjoint from the near-full band
  2. ceiling arithmetic: U^4 t <= nL, U >= B in the competitive regime,
     O(U^4) affordable, O(U^4 L) affordable only when L <= G t, and the
     representative scan m = n//U within budget
  3. m-sequence family: shift-and-add, window weights, WinSep(2/5),
     band and near-full membership, distinct (L-1)-mers, single directed
     cycle, unique Euler circuit
  4. proportional spectrum: S^c has the c-fold spectrum and is not
     primitive
  5. separation constants: kl, the Chernoff constant, Bernstein
     exponents against ln n
  6. the m-sequence autocorrelation identity
     Var = L V(u) + L rho_0 (h-L)/(h-1)
  7. selector arithmetic: the constant multiple of N* for M = 1 and for
     M = U
  8. the multiplicity likelihood-ratio test arithmetic
"""

from fractions import Fraction
from math import ceil, exp, isqrt, log, sqrt
from random import Random

V = Fraction(3307, 3136)
G = 64          # design constant used in the arithmetic
L0 = 200        # small-L branch threshold
DNA = "ACGT"


def ceil_sqrt_frac(x: Fraction) -> int:
    k = isqrt(x.numerator // x.denominator)
    while k * k * x.denominator < x.numerator:
        k += 1
    return k


def K_of(L: int) -> int:
    return ceil_sqrt_frac(L * L * V**L)


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def fourth_root_floor(x: int) -> int:
    u = isqrt(isqrt(x))
    while (u + 1) ** 4 <= x:
        u += 1
    while u**4 > x:
        u -= 1
    return u


# ---------------------------------------------------------------------------
# GF(2^q) arithmetic
# ---------------------------------------------------------------------------


def gf_mul(a: int, b: int, poly: int, q: int) -> int:
    out = 0
    for _ in range(q):
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> q:
            a ^= poly
    return out


def gf_pow(a: int, e: int, poly: int, q: int) -> int:
    out = 1
    while e:
        if e & 1:
            out = gf_mul(out, a, poly, q)
        a = gf_mul(a, a, poly, q)
        e >>= 1
    return out


def gf_trace(y: int, poly: int, q: int) -> int:
    out = 0
    z = y
    for _ in range(q):
        out ^= z
        z = gf_mul(z, z, poly, q)
    return out & 1


def prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def clmul(a: int, b: int) -> int:
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
    return out


def is_irreducible(poly: int, q: int) -> bool:
    # standard test: poly is irreducible iff x^(2^q) = x mod poly and
    # gcd(x^(2^(q/p)) - x, poly) = 1 for every prime p | q.
    def poly_mod(a: int, b: int) -> int:
        db = b.bit_length() - 1
        while a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a

    def poly_gcd(a: int, b: int) -> int:
        while b:
            a, b = b, poly_mod(a, b)
        return a

    x = 2
    z = x
    for _ in range(q):
        z = poly_mod(clmul(z, z), poly)
    if z != x:
        return False
    for p in prime_factors(q):
        z = x
        for _ in range(q // p):
            z = poly_mod(clmul(z, z), poly)
        if poly_gcd(z ^ x, poly) != 1:
            return False
    return True


def primitive_element(q: int) -> tuple[int, int]:
    """Return (poly, alpha) with GF(2^q) = GF(2)[x]/poly and alpha = x primitive."""
    order = (1 << q) - 1
    for poly in range((1 << q) | 1, 1 << (q + 1), 2):
        if poly.bit_length() - 1 != q:
            continue
        if not is_irreducible(poly, q):
            continue
        if all(gf_pow(2, order // p, poly, q) != 1 for p in prime_factors(order)):
            return poly, 2
    raise AssertionError("no primitive polynomial")


def m_sequence(q: int) -> tuple[list[int], int]:
    poly, alpha = primitive_element(q)
    h = (1 << q) - 1
    s = [gf_trace(gf_pow(alpha, x, poly, q), poly, q) for x in range(h)]
    assert len(set(s)) == 2
    return s, poly


def window_weights(s: list[int], L: int) -> list[int]:
    h = len(s)
    out = []
    w = sum(s[:L])
    for x in range(h):
        out.append(w)
        w += s[(x + L) % h] - s[x]
    return out


def is_power(w: str) -> int:
    """Smallest period p dividing len(w), or len(w) if primitive."""
    m = len(w)
    for p in range(1, m):
        if m % p == 0 and all(w[i] == w[i % p] for i in range(m)):
            return p
    return m


# ---------------------------------------------------------------------------
# Block 1: band arithmetic
# ---------------------------------------------------------------------------


def check_band() -> str:
    empty = []
    for L in range(2, 201):
        K = K_of(L)
        assert 5 * K >= 6 * L, L           # K >= 6L/5
        band = [h for h in range(L, K) if 5 * h >= 6 * L]
        near = [h for h in range(L, K) if 5 * h < 6 * L]
        assert not set(band) & set(near)
        if not band:
            empty.append(L)
    assert empty == list(range(2, 9)), empty
    return f"band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9"


# ---------------------------------------------------------------------------
# Block 2: ceiling arithmetic
# ---------------------------------------------------------------------------


def check_ceiling() -> str:
    cases = 0
    for L in [2, 3, 5, 9, 30, 100, 200]:
        for t in [3, 5, 10]:
            for B in [L, L + 1, 2 * L, 10 * L]:
                n = ceil_div(G * B**4 * t, L)
                U = fourth_root_floor((n * L) // (G * t))
                while (U + 1) ** 4 * (G * t) <= n * L:
                    U += 1
                assert U >= B, (L, t, B, U)
                assert U**4 * (G * t) <= n * L
                assert U**4 <= n * L                     # O(U^4) affordable
                m = n // U
                assert m >= 1 and m * U * L <= n * L     # representative scan
                cases += 1
    # O(U^4 L) is affordable when L <= G t ...
    L, t = 190, 3
    n = ceil_div(G * L**4 * t, L)
    U = fourth_root_floor((n * L) // (G * t))
    assert L <= G * t and U**4 * L <= n * L
    # ... and not when L > G t
    L, t = 200, 3
    n = ceil_div(G * L**4 * t, L)
    U = fourth_root_floor((n * L) // (G * t))
    assert L > G * t and U**4 * L > n * L
    return f"ceiling_cases={cases};U4_affordable=1;U4L_only_if_L_le_Gt=1"


# ---------------------------------------------------------------------------
# Block 3: the m-sequence family
# ---------------------------------------------------------------------------


def check_m_sequence() -> str:
    checked = 0
    for q in range(4, 11):
        s, poly = m_sequence(q)
        h = (1 << q) - 1
        L = 5 * h // 6
        assert h >= L >= 2 and 5 * h >= 6 * L
        K = K_of(L)
        assert h < K, (q, h, K)
        # shift-and-add and window weights
        wt = window_weights(s, L)
        assert min(wt) >= h / 3 - 1
        assert min(wt) >= 2 * L / 5 - 1
        # powers of alpha and the discrete-log table: alpha^e <-> e
        powers = []
        cur = 1
        for _ in range(h):
            powers.append(cur)
            cur = gf_mul(cur, 2, poly, q)
        assert len(set(powers)) == h
        log_alpha = {v: e for e, v in enumerate(powers)}
        for d in range(1, h):
            # shift-and-add: alpha^{e(d)} = 1 + alpha^d in GF(2^q)
            e = log_alpha[1 ^ powers[d]]
            assert all((s[x] ^ s[(x + d) % h]) == s[(x + e) % h] for x in range(h))
            if q <= 7:
                # direct Hamming distance for one x
                x = 0
                A = sum(1 for i in range(L) if s[(x + i) % h] != s[(x + i + d) % h])
                assert A == wt[(x + e) % h]
        # distinct (L-1)-mers and the single directed cycle
        mers = [tuple(s[(x + i) % h] for i in range(L - 1)) for x in range(h)]
        assert len(set(mers)) == h
        windows = [tuple(s[(x + i) % h] for i in range(L)) for x in range(h)]
        assert len(set(windows)) == h
        nxt = {w[:-1]: w for w in windows}
        start = windows[0]
        cur = start
        seen = []
        for _ in range(h):
            seen.append(cur)
            cur = nxt[cur[1:]]
        assert cur == start
        word = [w[0] for w in seen]
        assert word == s
        # near-full samples: same separation, still a singleton fibre
        for Lp in sorted({5 * h // 6 + 1, (5 * h // 6 + h) // 2, h}):
            if Lp < 2 or Lp > h:
                continue
            assert 5 * h < 6 * Lp
            rho = 1 - Fraction(h - 1, 2 * Lp)
            assert rho >= Fraction(2, 5)
            if q <= 6:
                mers = [tuple(s[(x + i) % h] for i in range(Lp - 1)) for x in range(h)]
                assert len(set(mers)) == h
        checked += 1
    return f"m_sequence_family={checked};shift_add=1;WinSep_2over5=1;single_cycle=1"


# ---------------------------------------------------------------------------
# Block 4: proportional spectra are non-primitive
# ---------------------------------------------------------------------------


def check_proportional() -> str:
    cases = 0
    for q in range(4, 7):
        s, _ = m_sequence(q)
        h = (1 << q) - 1
        L = 5 * h // 6
        base = sorted(tuple(s[(x + i) % h] for i in range(L)) for x in range(h))
        for c in (2, 3):
            big = s * c
            H = h * c
            assert len(big) == H
            spec = sorted(tuple(big[(x + i) % H] for i in range(L)) for x in range(H))
            assert spec == sorted(base * c)
            assert is_power("".join(map(str, big))) == h < H
            cases += 1
    return f"proportional_cases={cases};c_fold_spectrum=1;non_primitive=1"


# ---------------------------------------------------------------------------
# Block 5: separation constants
# ---------------------------------------------------------------------------

LN57 = log(57.0)
KL = (14 / 15) * LN57
VAR_KL = (58 / 60) * LN57**2 - KL**2
CHERNOFF = -log(2 * sqrt((19 / 20) * (1 / 60)) + 2 * (1 / 60))


def bernstein(mean: float, var: float) -> float:
    return mean * mean / (2 * (var + mean / 3))


def check_constants() -> str:
    assert abs(KL - 3.773) < 0.01
    assert abs(CHERNOFF - 1.255) < 0.01
    margins = []
    for L in [200, 500, 1000, 5000]:
        for h in [6 * L // 5, K_of(L)]:
            for t in [3, 10]:
                n = h**4 * t / L
                A = 2 * L / 5 - 1
                expo = bernstein(KL * A, VAR_KL * A)
                margins.append(expo - log(n))
                assert expo > log(n) + 1, (L, h, t, expo, log(n))
    # two noisy reads of one window against another window at A >= 0.3 L
    d = 2 * (1 / 20) * (19 / 20) + (1 / 20) ** 2 * (2 / 3)
    for L in [200, 1000]:
        for h in [6 * L // 5, K_of(L)]:
            mean = KL * d * L
            var = 2 * VAR_KL * d * L
            expo = bernstein(mean, var)
            assert expo > log(2 * h) + 1, (L, h, expo, log(2 * h))
    return f"kl={KL:.3f};chernoff={CHERNOFF:.3f};min_exponent_margin={min(margins):.1f}"


# ---------------------------------------------------------------------------
# Block 6: the m-sequence autocorrelation identity
# ---------------------------------------------------------------------------


def check_autocorrelation() -> str:
    rng = Random(506)
    cases = 0
    for q in range(4, 8):
        s, _ = m_sequence(q)
        h = (1 << q) - 1
        L = 5 * h // 6
        for _ in range(3):
            u = [Fraction(rng.randint(-5, 5)) for _ in range(4)]
            u[0] -= sum(u)
            g = {0: Fraction(14, 15) * u[0], 1: Fraction(14, 15) * u[1]}
            pi = {a: Fraction(sum(1 for v in s if v == a), h) for a in (0, 1)}
            gpi = sum(pi[a] * g[a] for a in (0, 1))
            rho = []
            for d in range(h):
                val = Fraction(sum(g[s[x]] * g[s[(x + d) % h]] for x in range(h)), h)
                rho.append(val - gpi * gpi)
            assert rho[0] == sum(pi[a] * g[a] ** 2 for a in (0, 1)) - gpi * gpi
            for d in range(1, h):
                assert rho[d] == -rho[0] / (h - 1), (q, d)
            # V(u) = sum_a pi_a Var_{F_a}(u), F(b|a) = 19/20 if b=a else 1/60
            V_u = Fraction(0)
            for a in (0, 1):
                ea = sum((Fraction(19, 20) if b == a else Fraction(1, 60)) * u[b] ** 2
                         for b in range(4))
                V_u += pi[a] * (ea - g[a] ** 2)
            # direct variance of f_u = sum_i u(Y_i): conditional part plus
            # window part sum_{i,j} rho_{j-i}
            var_window = sum(rho[(j - i) % h] for i in range(L) for j in range(L))
            var_direct = L * V_u + var_window
            expect_window = L * rho[0] * Fraction(h - L, h - 1)
            assert var_window == expect_window, (q, var_window, expect_window)
            assert var_direct == L * V_u + expect_window
            # C_mix bound: Var <= L||u||inf^2 + L rho0 (h-L)/(h-1), rho0 <= ||u||inf^2
            assert var_direct <= 2 * L * max(v * v for v in u)
            cases += 1
    return (f"autocorrelation_cases={cases};rho_d=-rho_0/(h-1);"
            f"Var=LV+L*rho0*(h-L)/(h-1);Cmix_le_2")


# ---------------------------------------------------------------------------
# Block 7: selector arithmetic
# ---------------------------------------------------------------------------


def check_selector() -> str:
    C_mix = Fraction(2, 1)   # Lemma 6.2 bound
    ratio = (Fraction(14, 15) ** 2) / (8 * C_mix)   # kappa = ratio * L/B^4
    # n = mult * B^4 t / L needs (t ln2 + ln M) <= mult * ratio * t
    def mult_needed(M: int, t: int) -> float:
        return (t * log(2) + log(M)) / (float(ratio) * t)

    L = 200
    h = K_of(L)
    assert mult_needed(1, 3) <= 13.0
    # ln M penalty: at fixed t the needed multiple grows with M (unbounded
    # in B), so a growing candidate list is not covered at a uniform
    # multiple by the naive union bound (open lemmas O1/O3).
    assert mult_needed(h, 3) > mult_needed(1, 3)
    assert mult_needed(h, 10) < mult_needed(h, 3)
    return (f"kappa_ratio={float(ratio):.4f};"
            f"mult_M1_t3={mult_needed(1, 3):.2f};"
            f"mult_MU_t3={mult_needed(h, 3):.1f}")


# ---------------------------------------------------------------------------
# Block 8: multiplicity likelihood-ratio arithmetic
# ---------------------------------------------------------------------------


def check_multiplicity() -> str:
    for L in [200, 1000]:
        for h in [6 * L // 5, K_of(L)]:
            for t in [3, 10]:
                # m/(2h) >= 0.3 G t h^2 / L  (lower bound used in Lemma 4.5)
                lower = 0.3 * G * t * h * h / L
                need = t * log(2) + log(h) + 3 + 1 / (2 * h)
                assert lower >= need, (L, h, t, lower, need)
    return "sanov_multiplicity_margin=1"


def main() -> None:
    print(f"band: {check_band()}")
    print(f"ceiling: {check_ceiling()}")
    print(f"m-sequence: {check_m_sequence()}")
    print(f"proportional: {check_proportional()}")
    print(f"constants: {check_constants()}")
    print(f"autocorrelation: {check_autocorrelation()}")
    print(f"selector: {check_selector()}")
    print(f"multiplicity: {check_multiplicity()}")
    print("OK: three-stage middle-band checks passed")


if __name__ == "__main__":
    main()
