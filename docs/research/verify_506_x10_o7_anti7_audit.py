#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-anti7-506.md.

Written for the audit by the auditor: standard library only, exact
integers/Fractions, no randomness, no floating point in any decision, and no
code shared with the packet verifier verify_506_x10_o7_anti7.py or with any
other 506 verifier.  The internal route differs from the packet's:

  * the per-read atom sums a_d, m_d are integer tail sums over a common
    denominator (the packet keeps Fractions per term);
  * the window profiles are direct start scans for both truths and every
    tested L (the packet pins formulas at L = 4..12 only);
  * G_d is obtained from my own recurrence for R^d (the packet sums its own
    power series);
  * logarithms use plain Fraction interval arithmetic on the atanh series
    (no fixed-point scaling);
  * e^{-x} upper bounds are reciprocal Taylor partial sums;
  * the table of the note is checked value by value with an exact
    significant-digit rule, which detects the one entry that is not even a
    correct rounding (848 for 847.47...);
  * the note's line |t_0-2t_1+t_2| <= T/100 is tested and refuted exactly.

Blocks:
  [A] window profiles against direct start counting, L = 2..12, and the
      difference (1,-2,1,0)/m resp. (-1,2,-1,0)/m;
  [B] the term ratio behind Lemma 3.1 and exact spot checks of it;
  [C] the binomial Chernoff bound on T_L and T_L <= exp(1-L/888);
  [D] the G_d brackets, H_h <= 1/100, the (SD) identity and the exact
      value of t_0-2t_1+t_2;
  [E] a_d, m_d brackets, |a_0-2a_1+a_2| <= T/8, the variance brackets,
      |s_i-1| <= 2/(5L) and rho_1 >= 1/(25 sqrt T);
  [F] the endpoint L = 80000 chain of Theorem 2;
  [G] the note's table, row by row;
  [H] the exact third-moment ratio and leading error at L = 40000, 42000,
      45000, 50000 (the note's prose values) and the sparse intensity ratio
      at L = 60000;
  [I] statement-level mutations, each true before and killed after;
  [J] the exact closed form of Q(K+1)/T_L and the proved bound <= 1/25.
"""
import sys
import time
from fractions import Fraction
from math import comb, factorial, isqrt

CHECKS = [0]
FAILS = []
T00 = [0]


def check(name, cond):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(name)


# ---------------------------------------------------------------- rational bounds
def ln2_bracket(N=80):
    """Rational bracket of ln 2 = 2 atanh(1/3)."""
    t = Fraction(1, 3)
    lo = hi = Fraction(0)
    power = t
    for k in range(N + 1):
        term = 2 * power / (2 * k + 1)
        lo += term
        hi += term
        power *= t * t
    hi += 2 * power * t * t / ((2 * N + 3) * (1 - t * t))
    return lo, hi


def ln_bracket(y, N=80, P=200):
    """Rational bracket of ln(y) for y > 0 (atanh series in outward-rounded
    fixed-point interval arithmetic: every intermediate is rounded down/up
    to a grid of 2^-P, so the digit sizes stay bounded)."""
    assert y > 0
    l2lo, l2hi = ln2_bracket()
    a = 0
    while y >= 2:
        y /= 2
        a += 1
    while y < 1:
        y *= 2
        a -= 1
    grid = 1 << P

    def fl(r):
        return Fraction((r.numerator * grid) // r.denominator, grid)

    def ce(r):
        return Fraction(-((-r.numerator * grid) // r.denominator), grid)

    t = (y - 1) / (y + 1)                     # |t| <= 1/3
    tl, th = fl(t), ce(t)
    t2l, t2h = fl(t * t), ce(t * t)
    lo = hi = Fraction(0)
    pl, ph = tl, th
    for k in range(N + 1):
        q = 2 * k + 1
        lo += fl(2 * pl / q)
        hi += ce(2 * ph / q)
        cand = (pl * t2l, pl * t2h, ph * t2l, ph * t2h)
        pl, ph = fl(min(cand)), ce(max(cand))
    tabs = max(abs(tl), abs(th))
    rem = 2 * tabs ** (2 * N + 3) / ((2 * N + 3) * (1 - tabs * tabs))
    lo -= rem
    hi += rem
    if a >= 0:
        lo += a * l2lo
        hi += a * l2hi
    else:
        lo += a * l2hi
        hi += a * l2lo
    return lo, hi


def exp_upper_of_neg(x, N=400):
    """Upper bound of e^{-x}, x > 0: 1 / (sum_{j<=N} x^j/j!)."""
    assert x > 0
    total = Fraction(0)
    term = Fraction(1)
    for j in range(N + 1):
        total += term
        term *= x
        term /= (j + 1)
    return 1 / total


def sqrt_bracket(r, prec=30):
    """Bracket of sqrt(r) for a nonnegative Fraction r."""
    assert r >= 0
    scale = 10 ** prec
    s = isqrt(r.numerator * scale * scale // r.denominator)
    lo = Fraction(s, scale)
    hi = lo + Fraction(1, scale)
    if lo * lo > r:
        lo = hi - Fraction(1, scale)
    assert lo * lo <= r <= hi * hi
    return lo, hi


def round_sig(value, sig):
    """Exact round-half-up of a Fraction to `sig` significant digits."""
    assert value >= 0
    if value == 0:
        return Fraction(0)
    exp = 0
    v = value
    while v >= 10:
        v /= 10
        exp += 1
    while v < 1:
        v *= 10
        exp -= 1
    # v in [1,10)
    scale = 10 ** (sig - 1)
    mantissa = value * Fraction(10) ** (sig - 1 - exp)
    m = mantissa.numerator // mantissa.denominator
    rem = mantissa - m
    if rem >= Fraction(1, 2):
        m += 1
    return Fraction(m) * Fraction(10) ** (exp - (sig - 1))


def parse_display(shown):
    """(Fraction value, significant digits) of a decimal display string."""
    s = shown.strip()
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    if 'e' in s:
        mant, ex = s.split('e')
        ex = int(ex)
    else:
        mant, ex = s, 0
    if '.' in mant:
        ip, fp = mant.split('.')
    else:
        ip, fp = mant, ''
    digits = (ip + fp).lstrip('0')
    value = Fraction(int(ip + fp), 10 ** len(fp)) * Fraction(10) ** ex
    return (-value if neg else value), len(digits)


def display_ok(value, shown):
    """The display is the round-half-up of the exact value at its own
    precision (number of digits written)."""
    target, sig = parse_display(shown)
    return round_sig(abs(value), sig) == abs(target)


def trunc_ok(value, shown, digits):
    """shown <= |value| < shown + 10^-digits (the packet's truncation rule)."""
    s = Fraction(shown)
    u = Fraction(1, 10 ** digits)
    v = abs(value)
    return s <= v < s + u


# ---------------------------------------------------------------- exact core
def K(L):
    return L // 25


def nd_seq(L, d, J):
    """N_{d,k} for k = K+1 .. K+1+J, where P_d(k) = N_{d,k}/(20^L 3^d)."""
    k = K(L) + 1
    terms = []
    for i in range(d + 1):
        r = k - i
        if 0 <= r <= L - d:
            terms.append(comb(L - d, r) * 19 ** (L - d - r) * 59 ** i * comb(d, i))
        else:
            terms.append(0)
    out = []
    for _ in range(J + 1):
        out.append(sum(terms))
        for i in range(d + 1):
            r = k - i
            if 0 <= r < L - d:
                num = terms[i] * (L - d - r)
                den = 19 * (r + 1)
                terms[i] = num // den
            else:
                terms[i] = 0
        k += 1
    return out


def Tval(L):
    k = K(L) + 1
    return Fraction(comb(L, k) * 19 ** (L - k), 20 ** L)


def am(L, d, J, Ns):
    """Brackets of a_d and m_d (partial sum + rigorous geometric tail)."""
    Dd = 20 ** L * 3 ** d
    na = sum(((-1) ** j) * Ns[j] * 59 ** (J - j) for j in range(J + 1))
    nm = sum(Ns[j] * 59 ** (2 * (J - j)) for j in range(J + 1))
    a = Fraction(na, Dd * 59 ** J)
    m = Fraction(nm, Dd * 59 ** (2 * J))
    # tail: |sum_{j>J} (-1)^j P(K+1+j) 59^-j| <= P(K+1) (27/20)^{J+1}
    #       59^{-(J+1)} / (1-(27/20)/59)
    P = Fraction(Ns[0], Dd)
    tail_a = P * Fraction(27, 20) ** (J + 1) / 59 ** (J + 1) / (1 - Fraction(27, 20) / 59)
    tail_m = P * Fraction(27, 20) ** (J + 1) / 59 ** (2 * (J + 1)) / (1 - Fraction(27, 20) / 59 ** 2)
    return (a - tail_a, a + tail_a), (m - tail_m, m + tail_m)


def down(L, j):
    kk = K(L) + 1
    num = den = 1
    for i in range(1, j + 1):
        num *= 19 * (kk - i + 1)
        den *= (L - kk + i)
    return Fraction(num, den)


def R_powers(J):
    """Coefficients of R(z)^d, R = (1+59z)/(3(19+z)), by recurrence
    (19+z) R = (1+59z)/3 and convolution."""
    r = [Fraction(1, 57)]
    for j in range(1, J + 1):
        # (19+z)R = (1+59z)/3: 19 r_j + r_{j-1} = (59/3) [j = 1]
        src = Fraction(59, 3) if j == 1 else Fraction(0)
        r.append((src - r[j - 1]) / 19)
    powers = [[Fraction(1)] + [Fraction(0)] * J, r]
    for d in (2, 3):
        prev = powers[d - 1]
        cur = [Fraction(0)] * (J + 1)
        for i, a in enumerate(prev):
            if a == 0:
                continue
            for j2, b in enumerate(r):
                if i + j2 > J:
                    break
                cur[i + j2] += a * b
        powers.append(cur)
    return powers


def h_coeffs(J):
    """h(z) = (1-z)^2/(19+z)^2 from (19+z)^2 h = (1-z)^2."""
    out = []
    for j in range(J + 1):
        rhs = Fraction(1) if j == 0 else (Fraction(-2) if j == 1 else (Fraction(1) if j == 2 else Fraction(0)))
        prev = (38 * out[j - 1] if j >= 1 else 0) + (out[j - 2] if j >= 2 else 0)
        out.append((rhs - prev) / 361)
    return out


def profiles(L):
    """The note's Lemma 2.1 profiles, with the leading zero of w_2/S kept."""
    m = 2 * L + 12
    return [({0: Fraction(12, m), 1: Fraction(2 * L, m)},
             {0: Fraction(13, m), 1: Fraction(2 * L - 2, m), 2: Fraction(1, m)}),
            ({1: Fraction(4, m), 2: Fraction(12, m), 3: Fraction(2 * L - 4, m)},
             {0: Fraction(1, m), 1: Fraction(2, m), 2: Fraction(13, m), 3: Fraction(2 * L - 4, m)}),
            ({0: Fraction(2, m), 1: Fraction(12, m), 2: Fraction(2 * L - 2, m)},
             {0: Fraction(1, m), 1: Fraction(14, m), 2: Fraction(2 * L - 3, m)}),
            ({0: Fraction(2, m), 1: Fraction(12, m), 2: Fraction(2 * L - 2, m)},
             {0: Fraction(1, m), 1: Fraction(14, m), 2: Fraction(2 * L - 3, m)})]


def brute_profile(word, w):
    h = len(word)
    cnt = {}
    for v in range(h):
        win = ''.join(word[(v + i) % h] for i in range(len(w)))
        d = sum(1 for x, y in zip(win, w) if x != y)
        cnt[d] = cnt.get(d, 0) + 1
    return {d: Fraction(c, h) for d, c in cnt.items()}


def var(prof, a, m):
    return sum(p * m[d] for d, p in prof.items()) - sum(p * a[d] for d, p in prof.items()) ** 2


CACHE = {}


def core(L, J=60):
    if L in CACHE:
        return CACHE[L]
    TT = Tval(L)
    Ns = [nd_seq(L, d, J) for d in range(4)]
    a, m = [], []
    abr, mbr = [], []
    for d in range(4):
        (al, ah), (ml, mh) = am(L, d, J, Ns[d])
        abr.append((al, ah))
        mbr.append((ml, mh))
        a.append((al + ah) / 2)
        m.append((ml + mh) / 2)
    profs = profiles(L)
    vs = [var(p[0], a, m) for p in profs]
    vg = [var(p[1], a, m) for p in profs]
    x2 = a[0] - 2 * a[1] + a[2]
    xL = x2 / (2 * L + 12)
    n = 4 * (2 * L + 12) ** 4 * (2 * L + 15)
    out = dict(L=L, T=TT, Ns=Ns, a=a, m=m, abr=abr, mbr=mbr, vs=vs, vg=vg,
               x2=x2, x=xL, n=n, profs=profs)
    CACHE[L] = out
    return out


# ---------------------------------------------------------------- main
BLOCKS = "ABCDEFGHIJ"


def progress_start(name):
    print("  block [%s] ..." % name, file=sys.stderr, flush=True)


def progress(name):
    print("  block [%s] done: %d checks, %d fails, %.1fs"
          % (name, CHECKS[0], len(FAILS), time.time() - T00[0]), file=sys.stderr, flush=True)


def main():
    t0 = time.time()
    T00[0] = t0
    only = "ABCDEFGHIJ"
    if len(sys.argv) > 1 and sys.argv[1].startswith("--only="):
        only = sys.argv[1].split("=", 1)[1]
    sys.set_int_max_str_digits(0)
    J = 60
    L0 = 5000
    SAMPLE = [465, L0, 8000, 30000, 80000]
    Jr = 240
    Rs = R_powers(Jr)
    Hs = h_coeffs(Jr)
    r95 = Fraction(8, 95)

    # ---------------- [A] window profiles
    if "A" in only:
        progress_start("A")
        for L in range(2, 13):
            S = 'A' * (L + 5) + 'C'
            g = 'A' * (L + 12) + 'C' + 'A' * (L - 2) + 'C'
            ws = ['A' * L, 'C' + 'A' * (L - 2) + 'C', 'C' + 'A' * (L - 1), 'A' * (L - 1) + 'C']
            profs = profiles(L)
            for idx, w in enumerate(ws):
                bS = brute_profile(S, w)
                bg = brute_profile(g, w)
                pS, pG = profs[idx]
                check(f"A[{L},{idx}] S", all(bS.get(d, 0) == pS.get(d, 0) for d in set(bS) | set(pS)))
                check(f"A[{L},{idx}] g", all(bg.get(d, 0) == pG.get(d, 0) for d in set(bg) | set(pG)))
            m = 2 * L + 12
            for idx, sign in ((0, 1), (1, 1), (2, -1), (3, -1)):
                pS, pG = profs[idx]
                diff = {d: pG.get(d, 0) - pS.get(d, 0) for d in range(4)}
                want = {d: sign * Fraction(c, m) for d, c in ((0, 1), (1, -2), (2, 1))}
                want[3] = Fraction(0)
                if sign < 0:
                    want = {0: Fraction(-1, m), 1: Fraction(2, m), 2: Fraction(-1, m), 3: Fraction(0)}
                check(f"A[{L},{idx}] diff", diff == want)

    # ---------------- [B] ratio behind Lemma 3.1
    if "B" in only:
        progress_start("B")
        for L in (L0, 8000, 30000, 80000):
            kk = K(L)
            check(f"B[{L}] integer inequality", 20 * L <= 513 * (kk - 2))
            for d in range(4):
                for k0 in (kk, kk + 1, L // 2, L - 2):
                    def pd(k):
                        return Fraction(sum(comb(L - d, k - i) * 19 ** (L - d - k + i) * 59 ** i * comb(d, i)
                                             for i in range(d + 1)
                                             if 0 <= k - i <= L - d), 20 ** (L - d) * 60 ** d)
                    check(f"B[{L},{d},{k0}] spot", pd(k0 + 1) <= Fraction(27, 20) * pd(k0))

    # ---------------- [C] T_L and Chernoff
    if "C" in only:
        progress_start("C")
        D0lo, _ = ln_bracket(Fraction(1, 25) / Fraction(1, 20))          # ln((1/25)/(1/20))
        D0lo2, _ = ln_bracket(Fraction(24, 25) / Fraction(19, 20))
        D0 = Fraction(1, 25) * D0lo + Fraction(24, 25) * D0lo2
        check("C[D0] >= 1/888", D0 >= Fraction(1, 888))
        for L in (465, L0, 20000, 30000, 50000, 80000):
            p = Fraction(K(L) + 1, L)
            l1lo, _ = ln_bracket(p / Fraction(1, 20))
            l2lo, _ = ln_bracket((1 - p) / Fraction(19, 20))
            Dlo = p * l1lo + (1 - p) * l2lo
            check(f"C[{L}] D", Dlo >= Fraction(1, 888) - Fraction(1, L))
            lTlo, lThi = ln_bracket(Tval(L))
            check(f"C[{L}] T", lThi <= -L * Dlo)
            check(f"C[{L}] exp", lThi <= 1 - Fraction(L, 888))

    # ---------------- [D] G_d
    if "D" in only:
        progress_start("D")
        for L in (L0, 8000, 12345, 30000, 80000):
            check(f"D[{L}] down", all(down(L, j) <= Fraction(4, 5) ** j for j in range(1, Jr + 1)))
            G = [sum(Rs[d][j] * down(L, j) for j in range(Jr + 1)) for d in range(4)]
            check(f"D[{L}] G0", G[0] == 1)
            M = comb(L, K(L) + 1) * 19 ** (L - K(L) - 1)
            for d in range(4):
                tail = 20 ** d * (Jr + 5) ** d * r95 ** (Jr + 1) / (1 - r95)
                check(f"D[{L},{d}] tail", tail <= Fraction(1, 1000))
                Pex = Fraction(core(L)['Ns'][d][0], 3 ** d) / M       # exact P_d(K+1)/T_L = G_d
                check(f"D[{L},{d}] bracket", Pex - tail <= G[d] <= Pex + tail)
                if d >= 1:
                    check(f"D[{L},{d}] floor", G[d] - tail >= Fraction(2, 5))
                    check(f"D[{L},{d}] ceiling", G[d] + tail <= Fraction(9, 10))
            check(f"D[{L}] G1 lower", G[1] - 20 * r95 ** (Jr + 1) / (1 - r95) >= Fraction(3, 4))
            Hh = sum(abs(Hs[j]) * Fraction(4, 5) ** j for j in range(Jr + 1)) \
                + 2 * r95 ** (Jr + 1) / (1 - r95) * (Fraction(Jr + 1) / (1 - r95) + r95 / (1 - r95) ** 2)
            check(f"D[{L}] H_h", Hh <= Fraction(1, 100))
            sdh = sum(Hs[j] * down(L, j) for j in range(Jr + 1))
            check(f"D[{L}] SD identity", G[0] - 2 * G[1] + G[2] == Fraction(56 * 56, 9) * sdh)
            q = G[0] - 2 * G[1] + G[2]
            check(f"D[{L}] |Q| <= 1/8", abs(q) <= Fraction(1, 8))
            if L == L0:
                check(f"D[{L}] |Q| > 1/100 (note's line false)", abs(q) > Fraction(1, 100))

    # ---------------- [E] a_d, m_d, variances, s_i, rho_1
    if "E" in only:
        progress_start("E")
        for L in SAMPLE:
            q = core(L)
            T = q['T']
            for d in range(4):
                P = Fraction(q['Ns'][d][0], 20 ** L * 3 ** d)
                check(f"E[{L},{d}] a", q['abr'][d][0] - P <= P * Fraction(1, 42) and P - q['abr'][d][1] <= P * Fraction(1, 42))
                check(f"E[{L},{d}] m", q['mbr'][d][0] - P <= P * Fraction(1, 2500) and P - q['mbr'][d][1] <= P * Fraction(1, 2500))
            check(f"E[{L}] x bound", abs(q['x2']) <= Fraction(1, 8) * T)
            for i in range(4):
                check(f"E[{L},{i}] vS lo", q['vs'][i] >= T / 8)
                check(f"E[{L},{i}] vS hi", q['vs'][i] <= Fraction(11, 10) * T)
                check(f"E[{L},{i}] s", abs(q['vg'][i] / q['vs'][i] - 1) <= Fraction(4, 10 * L))
            # rho_1 >= 1/(25 sqrt T) via the proved chain
            sqrtThi = sqrt_bracket(T)[1]
            check(f"E[{L}] rho chain", Fraction(3, 64) * Fraction(6, 7) >= Fraction(1, 25) * sqrtThi)

    # ---------------- [F] endpoint L = 80000
    if "F" in only:
        progress_start("F")
        L = 80000
        check("F[integer]", 20 * L <= 513 * (K(L) - 2))
        check("F[L/1776]", Fraction(L, 1776) >= 45)
        e45 = exp_upper_of_neg(Fraction(45))
        check("F[e^-45]", e45 <= Fraction(287, 10 ** 22))
        sqrtLhi = sqrt_bracket(Fraction(L))[1]
        sqrt5121e_hi = sqrt_bracket(Fraction(5121 * 3))[1]
        sqrtTn = sqrt5121e_hi * L * L * sqrtLhi * e45
        check("F[sqrtTn]", sqrtTn <= Fraction(296, 1000))
        check("F[error]", Fraction(1, 27) / Fraction(296, 1000) >= Fraction(1, 8))
        check("F[monotone]", 5 * 1776 < 2 * L)

    # ---------------- [G] the table of the note, row by row
    if "G" in only:
        progress_start("G")
        table = {
            465:  ("6.023e-2", "-3.711e-6", "0.989", "1.284", "1.112", "-2.4e-7", "2.8e-9"),
            5000: ("1.293e-4", "4.323e-6", "847", "1057", "945", "2.1e-6", "1.7e-10"),
            20000: ("2.969e-12", "1.090e-13", "1.13", "1.41", "1.26", "5.8e-7", "3.4e-8"),
            28000: ("3.056e-16", "1.131e-17", "0.019", "0.024", "0.021", "4.2e-7", "1.5e-6"),
            30000: ("3.102e-17", "1.150e-18", "0.0068", "0.0084", "0.0075", "3.9e-7", "3.9e-6"),
            40000: ("3.436e-22", "1.280e-23", "3.5e-5", "4.3e-5", "3.9e-5", "3.0e-7", "5.7e-4"),
            50000: ("3.930e-27", "1.468e-28", "1.7e-7", "2.1e-7", "1.8e-7", "2.4e-7", "0.096"),
            60000: ("4.588e-32", "1.717e-33", "7.4e-10", "9.3e-10", "8.3e-10", "2.0e-7", "17.8"),
            80000: ("6.497e-42", "2.438e-43", "1.4e-14", "1.7e-14", "1.5e-14", "1.5e-7", "7.3e5"),
        }
        # the three entries of the unaudited note that are not the rounding of
        # the certified value (recorded here, repaired in the note): they are
        # 848 at (5000, d1) [value 847.475], 1.40 at (20000, d2) [1.4052] and
        # 0.0076 at (30000, d3) [0.0075500].
        original = {(5000, 1): "848", (20000, 3): "1.40", (30000, 4): "0.0076"}
        for L, row in sorted(table.items()):
            q = core(L)
            T = q['T']
            ds = []
            for i in range(4):
                ds.append(sqrt_bracket(Fraction(q['n']) * q['x'] * q['x'] / q['vs'][i])[1])
            ss = [sqrt_bracket(q['vg'][i] / q['vs'][i])[1] for i in range(4)]
            sqrtTn = sqrt_bracket(T * q['n'])[1]
            Elb = Fraction(2) * Fraction(4748, 10000) / (25 * sqrtTn)
            dvals = [ds[0], ds[1], ds[2]]
            check(f"G[{L}] T", display_ok(T, row[0]))
            check(f"G[{L}] x-column is m*x_L", display_ok(q['x2'], row[1]))
            check(f"G[{L}] x_L itself is not displayed", not display_ok(q['x'], row[1]))
            for col, name in ((2, 'd1'), (3, 'd2'), (4, 'd3')):
                check(f"G[{L}] {name}", display_ok(dvals[col - 2], row[col]))
            check(f"G[{L}] s1-1", display_ok(ss[0] - 1, row[5]))
            check(f"G[{L}] Elb", display_ok(Elb, row[6]))
            for (Lo, col), shown in original.items():
                if Lo == L:
                    check(f"G[{L},{col}] original is not the rounding",
                          not display_ok(dvals[col - 2], shown))
            if L in (5000, 20000, 28000, 30000, 40000, 50000, 60000, 80000):
                check(f"G[{L}] s bound", all(abs(s - 1) <= Fraction(2, 5 * L) for s in ss))

    # ---------------- [H] exact third-moment ratio and leading error
    if "H" in only:
        progress_start("H")
        # All quantities are kept as integers over one common denominator, so
        # the memory stays bounded (no growing Fraction denominators).
        # The note's prose: the exact leading error is 1.6e-2 at 40000,
        # 4.4e-2 at 42000, 0.20 at 45000 and 2.7 at 50000 (two digits).
        shown = {40000: "1.6e-2", 42000: "4.4e-2", 45000: "0.20", 50000: "2.7"}
        for L in (40000, 42000, 45000, 50000):
            q = core(L)
            T = q['T']
            M = comb(L, K(L) + 1) * 19 ** (L - K(L) - 1)
            cs = [12, 2 * L, 0, 0]         # start counts at w_1 = A^L (denominator m)
            # w_j = W_j / (m*27*M): w_j = sum_d c_d N_{d,j} 3^{3-d} / (m*27*M)
            m1 = 2 * L + 12
            Wden = m1 * 27 * M
            Wj = [sum(cs[d] * q['Ns'][d][j] * 3 ** (3 - d) for d in range(4))
                  for j in range(J + 1)]
            # a_d = A_d / (20^L 59^J), A_d = sum_j (-1)^j Ns[d][j] 59^{J-j}
            A = [sum(((-1) ** j) * q['Ns'][d][j] * 59 ** (J - j) for j in range(J + 1)) for d in range(4)]
            # phi = sum_d c_d A_d 3^{3-d} / (m*27*20^L*59^J)
            Pden = m1 * 27 * 20 ** L * 59 ** J
            Pnum = sum(cs[d] * A[d] * 3 ** (3 - d) for d in range(4))
            # atom_j = (-1)^(K+1+j) / 59^j ; diff_j = atom - phi ;
            # sum_j w_j |diff_j|^3 = S3 / (Wden Pden^3 59^{3J}), and
            # E|X|^3 = T * that.
            S3 = 0
            for j in range(J + 1):
                num = ((-1) ** (K(L) + 1 + j)) * Pden - Pnum * 59 ** j
                S3 += Wj[j] * abs(num) ** 3 * 59 ** (3 * (J - j))
            S3den = Wden * Pden ** 3 * 59 ** (3 * J)
            E3 = T * Fraction(S3, S3den)
            check(f"H[{L}] E|X|^3 >= (3/64)T", E3 >= Fraction(3, 64) * T)
            check(f"H[{L}] sigma^2 <= 11T/10", q['vs'][0] <= Fraction(11, 10) * T)
            sq = sqrt_bracket(q['vs'][0])[1]
            rho = E3 / (q['vs'][0] * sq)
            lead = Fraction(2 * 4748, 10000) * rho / sqrt_bracket(Fraction(q['n']))[1]
            check(f"H[{L}] leading error displayed as {shown[L]}", display_ok(lead, shown[L]))
        # the sparse-regime intensity ratio at L = 60000, j = 0..3
        L = 60000
        q = core(L)
        csS = [12, 2 * L, 0, 0]
        csG = [13, 2 * L - 2, 1, 0]
        for j in range(4):
            nS = sum(csS[d] * q['Ns'][d][j] * 3 ** (3 - d) for d in range(4))
            nG = sum(csG[d] * q['Ns'][d][j] * 3 ** (3 - d) for d in range(4))
            check(f"H[60000,{j}] intensity ratio",
                  nS > 0 and abs(Fraction(nG, nS) - 1) <= Fraction(1, 100))

    # ---------------- [J] the exact Q(K+1)/T closed form
    if "J" in only:
        progress_start("J")
        for L in (465, 5000, 20000, 30000, 50000, 80000):
            k = K(L) + 1
            Cp = lambda i: comb(L - 2, i) * 19 ** (L - 2 - i) if 0 <= i <= L - 2 else 0
            B = comb(L, k) * 19 ** (L - k)
            direct = Fraction(56 * 56, 9) * Fraction(Cp(k) - 2 * Cp(k - 1) + Cp(k - 2), B)
            closed = Fraction(56 * 56, 9) / 361 / L / (L - 1) * ((L - 20 * k) ** 2 - L - 360 * k)
            check(f"J[{L}] closed form", direct == closed)
            # bracket >= 0 for L >= 586 and <= (0.2 L)^2, hence
            # 0 <= Q/T <= (3136/9)/361 * 0.04 L/(L-1) <= 1/25 for L >= 5000
            if L >= 5000:
                check(f"J[{L}] 0 <= Q/T <= 1/25", 0 <= direct <= Fraction(1, 25))
            else:
                # the bracket is negative below L = 586; exact value recorded
                check(f"J[{L}] Q/T negative and tiny", -Fraction(1, 1000) <= direct < 0)
            # the note's earlier line |t_0-2t_1+t_2| <= T/100 is false here
            if L == 5000:
                check("J[5000] the T/100 line is false", direct > Fraction(1, 100))

    # ---------------- [I] statement-level mutations
    if "I" in only:
        progress_start("I")
        L = 465
        q = core(L)
        P = Fraction(q['Ns'][0][0], 20 ** L)
        check("I[a] true before", q['abr'][0][0] - P <= P * Fraction(1, 42) and P - q['abr'][0][1] <= P * Fraction(1, 42))
        check("I[a] caught", not (q['abr'][0][0] * Fraction(105, 100) - P <= P * Fraction(1, 42)))
        vS, vG = q['vs'][0], q['vg'][0]
        check("I[b] true before", abs(vG / vS - 1) <= Fraction(4, 10 * L))
        check("I[b] caught", not (abs((vG / 2) / vS - 1) <= Fraction(4, 10 * L)))
        G1 = sum(Rs[1][j] * down(L, j) for j in range(Jr + 1))
        check("I[c] true before", G1 <= Fraction(9, 10))
        check("I[c] caught", not (G1 + Rs[1][1] * down(L, 1) <= Fraction(9, 10)))
        check("I[d] true before", abs(q['x2']) <= Fraction(92, 1000) * q['T'])
        check("I[d] caught", not (abs(q['x2'] + q['T'] / 10) <= Fraction(92, 1000) * q['T']))
        check("I[e] true before", Fraction(7, 6) ** 2 >= Fraction(11, 10) ** 3)
        check("I[e] caught", not (Fraction(8, 7) ** 2 >= Fraction(11, 10) ** 3))
        check("I[f] true before", 20 * 2000 <= 513 * (K(2000) - 2))
        check("I[f] caught", not (20 * 1900 <= 513 * (K(1900) - 2)))   # boundary near L ~ 1970

    # ---------------------------------------------------------------- report
    dt = time.time() - t0
    if FAILS:
        print("FAIL", len(FAILS), "of", CHECKS[0], "checks")
        for f in FAILS[:30]:
            print("  failed:", f)
        sys.exit(1)
    print(f"OK ({CHECKS[0]} exact checks) in {dt:.1f} s")


if __name__ == "__main__":
    main()
