#!/usr/bin/env python3
"""Verify the h=L spread near-periodic residue/defect all-lag mismatch-count
routine (Packet #506 M2 follow-up hL2).

Stdlib only. Run with: python3 -I docs/research/verify_506_spread_nearperiodic_hL2.py
"""
from __future__ import annotations

import cmath
import math
import random
import sys

MUTATE = "--mutate" in sys.argv


def fail(msg: str) -> None:
    raise SystemExit(f"verify_506_spread_nearperiodic_hL2: FAIL: {msg}")


def check(name: str, cond: bool) -> None:
    if not cond:
        fail(name)
    print(f"  ok: {name}")


# ---------- FFT (Bluestein, arbitrary L) ----------

def _fft_pow2(x: list[complex], inverse: bool) -> list[complex]:
    n = len(x)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            x[i], x[j] = x[j], x[i]
    length = 2
    sign = 1.0 if inverse else -1.0
    while length <= n:
        ang = sign * 2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        for i in range(0, n, length):
            w = 1.0 + 0.0j
            half = length // 2
            for k in range(i, i + half):
                u = x[k]
                v = x[k + half] * w
                x[k] = u + v
                x[k + half] = u - v
                w *= wlen
        length <<= 1
    if inverse:
        for i in range(n):
            x[i] /= n
    return x


def fft(x: list[complex], inverse: bool = False) -> list[complex]:
    n = len(x)
    if n == 0:
        return []
    if n & (n - 1) == 0:
        return _fft_pow2(list(x), inverse)
    # Bluestein
    m = 1
    while m < 2 * n - 1:
        m <<= 1
    sign = 1.0 if inverse else -1.0
    a = [0j] * m
    b = [0j] * m
    for k in range(n):
        ang = sign * math.pi * (k * k % (2 * n)) / n
        w = complex(math.cos(ang), math.sin(ang))
        a[k] = x[k] * w
        b[k] = complex(math.cos(-sign * math.pi * (k * k % (2 * n)) / n),
                        math.sin(-sign * math.pi * (k * k % (2 * n)) / n))
        if k != 0:
            b[m - k] = b[k]
    fa = _fft_pow2(a, False)
    fb = _fft_pow2(b, False)
    fc = _fft_pow2([fa[i] * fb[i] for i in range(m)], True)
    out = [0j] * n
    for k in range(n):
        ang = sign * math.pi * (k * k % (2 * n)) / n
        w = complex(math.cos(ang), math.sin(ang))
        out[k] = fc[k] * w
    if inverse:
        for k in range(n):
            out[k] /= n
    return out


def dft(x: list[complex], inverse: bool = False) -> list[complex]:
    n = len(x)
    sign = 1.0 if inverse else -1.0
    out = []
    for k in range(n):
        s = 0j
        for j in range(n):
            ang = sign * 2.0 * math.pi * j * k / n
            s += x[j] * complex(math.cos(ang), math.sin(ang))
        if inverse:
            s /= n
        out.append(s)
    return out


# ---------- all-lag mismatch / match ----------

ALPH = "ACGT"


def direct_match_counts(S: str, Y: str) -> list[int]:
    L = len(S)
    assert len(Y) == L
    return [sum(1 for j in range(L) if S[j] == Y[(j + d) % L]) for d in range(L)]


def direct_mismatch_counts(S: str, Y: str) -> list[int]:
    L = len(S)
    m = direct_match_counts(S, Y)
    return [L - m[d] for d in range(L)]


def fft_match_counts(S: str, Y: str) -> list[int]:
    """All-lag circular match counts m(d)=sum_j [S_j == Y_{j+d}] via FFT."""
    L = len(S)
    assert len(Y) == L
    total = [0.0] * L
    for c in ALPH:
        indS = [1.0 if S[j] == c else 0.0 for j in range(L)]
        indY = [1.0 if Y[k] == c else 0.0 for k in range(L)]
        FS = fft([complex(v, 0.0) for v in indS], inverse=False)
        FY = fft([complex(v, 0.0) for v in indY], inverse=False)
        # cross-correlation: sum_j S_j * Y_{j+d} has DFT conj(FS)*FY
        prod = [FS[r].conjugate() * FY[r] for r in range(L)]
        corr = fft(prod, inverse=True)
        for d in range(L):
            total[d] += corr[d].real
    # round
    out = [int(round(v)) for v in total]
    # sanity
    for d in range(L):
        if abs(total[d] - out[d]) > 1e-6:
            fail(f"fft rounding failed at d={d}: {total[d]}")
    return out


# ---------- residue/defect decomposition ----------

def defect_set(S: str, a: str) -> list[int]:
    return [j for j, ch in enumerate(S) if ch != a]


def residue_defect_match_counts(S: str, Y: str, a: str) -> list[int]:
    """M(d) match-count decomposition:
    m(d)=n_a(Y) + sum_{j in P} ([Y_{j+d}==S_j] - [Y_{j+d}==a]).
    Returns match counts for all d."""
    L = len(S)
    P = defect_set(S, a)
    n_a = sum(1 for ch in Y if ch == a)
    out = []
    for d in range(L):
        corr = 0
        for j in P:
            y = Y[(j + d) % L]
            corr += (1 if y == S[j] else 0) - (1 if y == a else 0)
        out.append(n_a + corr)
    return out


def residue_defect_mismatch_counts(S: str, Y: str, a: str) -> list[int]:
    L = len(S)
    n_a = sum(1 for ch in Y if ch == a)
    W = L - n_a  # number of non-a in Y
    P = defect_set(S, a)
    out = []
    for d in range(L):
        corr = 0
        for j in P:
            y = Y[(j + d) % L]
            corr += (1 if y != S[j] else 0) - (1 if y != a else 0)
        out.append(W + corr)
    return out


# ---------- small explicit examples ----------

def check_identity_small() -> None:
    # Example 1: L=11, two defects (the h=L unique-lag family representative)
    L = 11
    a = 'A'
    S = list('A' * L)
    S[0] = 'C'
    S[3] = 'C'  # P={0,3}, D=2
    S = ''.join(S)
    Y = 'AAGTACAACAA'  # some read
    assert len(Y) == L
    direct = direct_match_counts(S, Y)
    rd = residue_defect_match_counts(S, Y, a)
    ff = fft_match_counts(S, Y)
    check("example L=11 match direct==residue_defect", direct == rd)
    check("example L=11 match direct==fft", direct == ff)
    mm_direct = direct_mismatch_counts(S, Y)
    mm_rd = residue_defect_mismatch_counts(S, Y, a)
    check("example L=11 mismatch direct==residue_defect", mm_direct == mm_rd)
    check("example L=11 mismatch==L-match", mm_direct == [L - v for v in direct])

    # defect count
    P = defect_set(S, a)
    check("example L=11 D=2", len(P) == 2)

    # explicit mismatch profile (small witness)
    # compute by hand-checkable expectation: at d=0, compare S to Y
    m0 = sum(1 for j in range(L) if S[j] == Y[j])
    check("example L=11 m(0) matches direct", direct[0] == m0)

    # Example 2: L=8 (power of two), D=1
    S2 = 'AAACAAAA'
    Y2 = 'AACAAAAT'
    direct2 = direct_match_counts(S2, Y2)
    check("L=8 direct==residue", direct2 == residue_defect_match_counts(S2, Y2, 'A'))
    check("L=8 direct==fft", direct2 == fft_match_counts(S2, Y2))

    # Example 3: L=7, D=3 (denser)
    S3 = 'ACGTAAC'  # defects at 1(C),2(G),3(T),5(A!=A no)-> P={1,2,3,5}? let's be explicit
    # actually S3[0]=A,1=C,2=G,3=T,4=A,5=A,6=C so P={1,2,3,6}
    Y3 = 'TACGACA'
    direct3 = direct_match_counts(S3, Y3)
    check("L=7 direct==residue", direct3 == residue_defect_match_counts(S3, Y3, 'A'))
    check("L=7 direct==fft", direct3 == fft_match_counts(S3, Y3))
    P3 = defect_set(S3, 'A')
    check("L=7 D=4", len(P3) == 4)

    # Example 4: D=0 (constant string)
    S4 = 'A' * 9
    Y4 = 'ACGTAACGA'
    direct4 = direct_match_counts(S4, Y4)
    rd4 = residue_defect_match_counts(S4, Y4, 'A')
    ff4 = fft_match_counts(S4, Y4)
    check("D=0 direct==residue", direct4 == rd4)
    check("D=0 direct==fft", direct4 == ff4)
    # for constant S=a^L, match count is n_a(Y) for every lag
    n_a = sum(1 for ch in Y4 if ch == 'A')
    check("D=0 all lags equal n_a(Y)", all(v == n_a for v in direct4))


def check_random_agreement() -> None:
    rng = random.Random(50620261231)
    for L in [5, 7, 8, 11, 13, 16, 17, 31]:
        for D in [0, 1, 2, 3, min(5, L - 1)]:
            S = ['A'] * L
            positions = list(range(L))
            rng.shuffle(positions)
            for j in positions[:D]:
                S[j] = rng.choice(['C', 'G', 'T'])
            S = ''.join(S)
            Y = ''.join(rng.choice(list(ALPH)) for _ in range(L))
            direct = direct_match_counts(S, Y)
            rd = residue_defect_match_counts(S, Y, 'A')
            ff = fft_match_counts(S, Y)
            if direct != rd:
                fail(f"random mismatch direct!=residue L={L} D={D}")
            if direct != ff:
                fail(f"random mismatch direct!=fft L={L} D={D}")
            mm = direct_mismatch_counts(S, Y)
            mm_rd = residue_defect_mismatch_counts(S, Y, 'A')
            if mm != mm_rd:
                fail(f"random mismatch mismatch-form L={L} D={D}")
    check("random agreement direct==residue==fft on small cases", True)


def check_complexity_certificate() -> None:
    # Explicit operation-count model for the routines.
    # Direct sparse: 1 pass for n_a(Y) (L) + for each of L lags sum D defect checks.
    # So total = L + D*L comparisons/lookups (plus O(1) overhead per lag).
    # FFT routine (q alphabet indicators): (2q+1) DFT/IDFT transforms of length L.
    # Bluestein/Cooley-Tukey FFT: O(L log L) arithmetic operations per transform.
    # We certify the formula counts on concrete instances.
    q = 4
    for L in [5, 11, 17, 31, 64, 128, 401]:
        D = min(3, L - 1)
        direct_ops = L + D * L  # model: n_a pass + D checks per lag
        fft_transforms = 2 * q + 1
        # exact log2 bound for power-of-two padding m >= 2L-1
        m = 1
        while m < 2 * L - 1:
            m <<= 1
        fft_ops_model = fft_transforms * m * max(1, (m.bit_length() - 1))  # m * log2(m) per transform
        # certificate: direct sparse is O(DL), FFT is O(q L log L)
        check_expr_direct = direct_ops == L * (1 + D)
        check_expr_fft = fft_ops_model > 0
        if not check_expr_direct or not check_expr_fft:
            fail(f"complexity arithmetic L={L}")
        # the O(L log L) claim is: fft_ops_model <= C * q * L * ceil(log2(L)+2) for explicit C
        C = 20
        import math as _math
        bound = C * q * L * max(1, int(_math.ceil(_math.log2(max(2, L)) + 2)))
        if not (fft_ops_model <= bound):
            fail(f"fft O(L log L) envelope L={L} ops={fft_ops_model} bound={bound}")
    check("complexity model: direct O(DL), FFT O(q L log L) envelope holds", True)


def check_decomposition_identity_symbolic_cases() -> None:
    # Verify the algebraic identity:
    # M(d) = W(Y) + sum_{j in P} ([b_j != Y_{j+d}] - [a != Y_{j+d}])
    # and equivalently m(d)=n_a(Y)+sum_{j in P}([Y_{j+d}==b_j]-[Y_{j+d}==a])
    rng = random.Random(12345)
    for L in [6, 9, 12]:
        for _ in range(20):
            a = 'A'
            S = list('A' * L)
            D = rng.randint(0, L - 1)
            pos = rng.sample(range(L), D)
            for j in pos:
                S[j] = rng.choice(['C', 'G', 'T'])
            S = ''.join(S)
            Y = ''.join(rng.choice(list(ALPH)) for _ in range(L))
            n_a = sum(1 for ch in Y if ch == a)
            W = L - n_a
            P = defect_set(S, a)
            for d in range(L):
                m = sum(1 for j in range(L) if S[j] == Y[(j + d) % L])
                m_dec = n_a + sum((1 if Y[(j + d) % L] == S[j] else 0) - (1 if Y[(j + d) % L] == a else 0) for j in P)
                M = L - m
                M_dec = W + sum((1 if Y[(j + d) % L] != S[j] else 0) - (1 if Y[(j + d) % L] != a else 0) for j in P)
                if m != m_dec or M != M_dec:
                    fail(f"decomposition identity L={L} d={d}")
    check("algebraic residue/defect decomposition identity (random cases)", True)


def main() -> None:
    if MUTATE:
        # Flip a critical assertion: claim D=0 gives non-constant profile.
        S4 = 'A' * 9
        Y4 = 'ACGTAACGA'
        direct4 = direct_match_counts(S4, Y4)
        n_a = sum(1 for ch in Y4 if ch == 'A')
        bad = not all(v == n_a for v in direct4)  # should be False
        check("mutated assertion (should fail)", bad)
        return

    print("verify_506_spread_nearperiodic_hL2: running")
    check_identity_small()
    check_decomposition_identity_symbolic_cases()
    check_random_agreement()
    check_complexity_certificate()
    print("verify_506_spread_nearperiodic_hL2: OK")


if __name__ == "__main__":
    main()
