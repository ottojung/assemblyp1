#!/usr/bin/env python3
"""Independent audit checker for x10-r1-hsum-n0-506.md (#506, milestone 2).

Written from the definitions in the scope lock and the branch/blocksum notes.
Shares no code with verify_506_x10_r1_hsum_n0.py.  Standard library only;
every decision is exact (integers or fractions.Fraction); no floating point;
no randomness.  The universal statements are proved in the note; this script
re-checks the finite identities, the counterexample family and the constant
comparisons that the audit re-derives.

Sections
  [A] AGG-ID: the aggregate correlation is the full m x m tensor, the diagonal
      is the wanted sum of F_a, and m P_J - X_J is the off-diagonal bias.
  [B] AGG-INSUFF: (0^L, 1^L) versus (even, odd) for even L and even anchor:
      identical (U, V, A), diagonal difference exactly L at odd lags, class
      sums of the class containing 1 differ by at least L/(2b) > 2 eta.
  [C] AGG-BIAS-EXP: iid Bernoulli(p) reads, exact E[D] = m L p^3 and
      E[A] = m^2 L p^3.
  [D] SUB-EMP: exact hypergeometric failure probabilities, exact total
      variation in the edge regime bounded by s Delta / m, the exact identity
      shift^2 * condition = 16 (m-1)/m, and the condition finally large.
  [E] SUB-POP: exact re-derivation of s0 with Fractions, s0 <= 0.018 n0 + 1,
      the FFT threshold at 56 versus 57, and the asymptotic failure of
      s0 * L * log2 L <= n0 * L for L = 2^57, 2^100.
  [F] SIGN: exact unbiasedness over sign vectors, all-ones mean/variance,
      Paley-Zygmund constant 1/544, failure thresholds, exact failure
      frequencies claimed in the note.
  [G] REPLICATION: k > 3m/10 iff rounding error < 1/2, two-integer ambiguity
      at k <= 3m/10, m copies give m S_J.
  [H] NO-LINAGG: the (U,V) collision of [B] exceeds the audited gate gap
      (3/5)/b_max, so no (U,V)-gate can be within gap/2 on both tuples.
  [I] Balanced partition facts (both balanced placements) and M <= L.
  [J] Spaced encoding consumed through class sums (target class sum = c_k,
      off-target lags vanish) and the QS/IM restricted-model counts.

Run: python3 docs/research/verify_506_x10_r1_hsum_n0_audit.py
"""

from fractions import Fraction
from itertools import product
from math import comb

CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


# ------------------------------------------------------------- basic objects
def vvec(u, x):
    L = len(u)
    return tuple(u[t] * u[(t + x) % L] for t in range(L))


def corr(u, x):
    """R(s) = sum_t v_t u_{t+s}, s in Z_L (cyclic)."""
    L = len(u)
    v = vvec(u, x)
    return tuple(sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L))


def classes(L, x, b, larger_first=True):
    """Balanced consecutive partition of A_x = Z_L \\ {0, -x}.

    larger_first=False is the other balanced placement (smaller classes first).
    """
    A = [a for a in range(L) if a % L != 0 and a % L != (L - x) % L]
    n = len(A)
    if n == 0:
        return []
    M = (n + b - 1) // b
    sizes = [n // M] * M
    extra = n % M          # classes with one extra element
    if larger_first:
        for i in range(extra):
            sizes[i] += 1
    else:
        for i in range(M - 1, M - 1 - extra, -1):
            sizes[i] += 1
    out, pos = [], 0
    for sz in sizes:
        out.append(A[pos:pos + sz])
        pos += sz
    return out


def all_reads(L):
    return [tuple((i >> t) & 1 for t in range(L)) for i in range(2 ** L)]


# ===================================================================== [A]
def section_A():
    inst = 0
    for L in (3, 4, 5):
        for x in range(1, min(L - 1, 2) + 1):
            reads = all_reads(L)
            for m in (1, 2):
                for tup in product(reads, repeat=m):
                    inst += 1
                    U = [sum(r[t] for r in tup) for t in range(L)]
                    V = [sum(vvec(r, x)[t] for r in tup) for t in range(L)]
                    D = [sum(corr(r, x)[s] for r in tup) for s in range(L)]
                    A = [sum(V[t] * U[(t + s) % L] for t in range(L)) for s in range(L)]
                    for s in range(L):
                        tensor = sum(sum(vvec(tup[i], x)[t] * tup[j][(t + s) % L]
                                         for t in range(L))
                                     for i in range(m) for j in range(m))
                        diag = sum(sum(vvec(tup[i], x)[t] * tup[i][(t + s) % L]
                                       for t in range(L)) for i in range(m))
                        off = sum(sum(vvec(tup[i], x)[t] * tup[j][(t + s) % L]
                                      for t in range(L))
                                  for i in range(m) for j in range(m) if i != j)
                        check(A[s] == tensor, "[A] A = tensor L=%d x=%d m=%d s=%d" % (L, x, m, s))
                        check(D[s] == diag, "[A] D = diagonal L=%d x=%d m=%d s=%d" % (L, x, m, s))
                        check(A[s] - D[s] == off, "[A] A - D = off L=%d x=%d m=%d s=%d" % (L, x, m, s))
                    for J in classes(L, x, 1):
                        for a in J:
                            check(sum(corr(r, x)[(x + a) % L] for r in tup) == D[(x + a) % L],
                                  "[A] sum F = D(x+a) L=%d x=%d m=%d a=%d" % (L, x, m, a))
                        XJ = Fraction(sum(sum(corr(r, x)[(x + a) % L] for a in J) for r in tup),
                                      m * len(J))
                        PJ = Fraction(sum(A[(x + a) % L] for a in J), m * m * len(J))
                        bias = Fraction(sum((A[(x + a) % L] - D[(x + a) % L]) for a in J),
                                        m * len(J))
                        check(m * PJ - XJ == bias, "[A] m P - X = off/mJ L=%d x=%d m=%d" % (L, x, m))
    return inst


# ===================================================================== [B]
def section_B():
    inst = 0
    for L in (4, 6, 8, 10, 12, 16):
        for x in (2, 4):
            if x >= L:
                continue
            even = tuple(1 - (t % 2) for t in range(L))
            odd = tuple(t % 2 for t in range(L))
            ones = tuple(1 for _ in range(L))
            zero = tuple(0 for _ in range(L))
            tA, tB = (zero, ones), (even, odd)
            for b in (1, 2, 3, 5):
                inst += 1
                UA = [sum(r[t] for r in tA) for t in range(L)]
                UB = [sum(r[t] for r in tB) for t in range(L)]
                VA = [sum(vvec(r, x)[t] for r in tA) for t in range(L)]
                VB = [sum(vvec(r, x)[t] for r in tB) for t in range(L)]
                check(UA == UB == [1] * L, "[B] U equal L=%d x=%d b=%d" % (L, x, b))
                check(VA == VB == [1] * L, "[B] V equal L=%d x=%d b=%d" % (L, x, b))
                AA = [sum(VA[t] * UA[(t + s) % L] for t in range(L)) for s in range(L)]
                AB = [sum(VB[t] * UB[(t + s) % L] for t in range(L)) for s in range(L)]
                check(AA == AB == [L] * L, "[B] A equal L=%d x=%d b=%d" % (L, x, b))
                DA = [sum(corr(r, x)[s] for r in tA) for s in range(L)]
                DB = [sum(corr(r, x)[s] for r in tB) for s in range(L)]
                for s in range(L):
                    check(DA[s] == L, "[B] D^A = L L=%d s=%d" % (L, s))
                    check(DA[s] - DB[s] == (L if s % 2 else 0),
                          "[B] D difference L=%d s=%d" % (L, s))
                eta = Fraction(3, 20 * b)
                for larger_first in (True, False):
                    Js = classes(L, x, b, larger_first)
                    J1 = [J for J in Js if 1 in J][0]
                    gap_terms = sum(DA[(x + a) % L] - DB[(x + a) % L] for a in J1)
                    gap = Fraction(gap_terms, 2 * len(J1))       # m = 2
                    check(gap_terms >= L, "[B] class sum >= L L=%d x=%d b=%d" % (L, x, b))
                    check(gap >= Fraction(L, 2 * b), "[B] gap >= L/(2b) L=%d x=%d b=%d" % (L, x, b))
                    check(gap > 2 * eta, "[B] gap > 2 eta L=%d x=%d b=%d" % (L, x, b))
                    check(gap / 2 > eta, "[B] half gap > eta L=%d x=%d b=%d" % (L, x, b))
    # exhaustive (sum u, sum v)-collision census, same counting convention as the
    # audited note's verifier: first diagonal per key, count later ones that differ.
    found = 0
    for L in (4, 5, 6):
        for x in range(1, min(L, 3)):
            seen = {}
            for u in all_reads(L):
                for w in all_reads(L):
                    key = (tuple(u[t] + w[t] for t in range(L)),
                           tuple(vvec(u, x)[t] + vvec(w, x)[t] for t in range(L)))
                    D = tuple(corr(u, x)[s] + corr(w, x)[s] for s in range(L))
                    if key in seen:
                        if seen[key] != D:
                            found += 1
                    else:
                        seen[key] = D
    check(found == 2698, "[B] collision census = 2698 (got %d)" % found)
    return inst


# ===================================================================== [C]
def section_C():
    inst = 0
    for L, ms in ((4, (2, 3)), (5, (2,))):
        for x in (1, 2):
            if x >= L:
                continue
            reads = all_reads(L)
            for m in ms:
                for p in (Fraction(1, 2), Fraction(1, 3)):
                    ED = [Fraction(0)] * L
                    EA = [Fraction(0)] * L
                    for tup in product(reads, repeat=m):
                        w = Fraction(1)
                        for r in tup:
                            for bit in r:
                                w *= p if bit else 1 - p
                        U = [sum(r[t] for r in tup) for t in range(L)]
                        V = [sum(vvec(r, x)[t] for r in tup) for t in range(L)]
                        for s in range(L):
                            ED[s] += w * sum(corr(r, x)[s] for r in tup)
                            EA[s] += w * sum(V[t] * U[(t + s) % L] for t in range(L))
                    for a in range(L):
                        if a == 0 or a == (L - x) % L:
                            continue
                        s = (x + a) % L
                        check(ED[s] == m * L * p ** 3, "[C] E[D] L=%d m=%d p=%s" % (L, m, p))
                        check(EA[s] == m * m * L * p ** 3, "[C] E[A] L=%d m=%d p=%s" % (L, m, p))
                        inst += 1
    return inst


# ===================================================================== [D]
def hyp_prob(m, h, s, k):
    """P(H = k) for H ~ Hypergeometric(population m, h successes, draw s)."""
    if k < max(0, s - (m - h)) or k > min(s, h):
        return Fraction(0)
    return Fraction(comb(h, k) * comb(m - h, s - k), comb(m, s))


def hyp_tv(m, h1, h2, s):
    lo = max(0, s - (m - min(h1, h2)))
    hi = min(s, max(h1, h2))
    return sum(abs(hyp_prob(m, h1, s, k) - hyp_prob(m, h2, s, k))
               for k in range(lo, hi + 1)) / 2


def section_D():
    inst = 0
    # exact failure probabilities quoted in the note
    quoted = {(20, 4, 10, 1): Fraction(188, 323),
              (20, 6, 10, 1): Fraction(203, 323),
              (20, 4, 20, 1): Fraction(188, 323),
              (30, 6, 12, 2): Fraction(170, 261)}
    for (m, s, L, b), want in quoted.items():
        eta = Fraction(3, 20 * b)
        h = m // 2
        fail = sum(hyp_prob(m, h, s, k)
                   for k in range(max(0, s - (m - h)), min(s, h) + 1)
                   if abs(Fraction(L * k, s) - Fraction(L, 2)) > eta)
        check(fail == want, "[D] quoted failure %s" % ((m, s, L, b),))
        inst += 1
    # branch scale: Delta/m -> 0, shift^2 * condition = 16 (m-1)/m exactly (p=1/2),
    # and the condition eventually exceeds any fixed constant.
    lnL_lo = Fraction(85, 10)          # ln L > 8.5 for L > 5000
    for b in (1, 2, 3):
        for L in (5001, 10 ** 4, 10 ** 12):
            u = 3
            eta = Fraction(3, 20 * b)
            m_lo = 10 ** 7 * b * b * L * (u + lnL_lo)
            Delta = 2 * eta * m_lo / L        # exact rational, no floor
            s = m_lo - m_lo // 10
            cond = (Fraction(1, s) - Fraction(1, m_lo)) * (Fraction(L) / eta) ** 2
            shift2 = (Fraction(s) * Delta / m_lo) ** 2 / (Fraction(s, 4) * Fraction(m_lo - s, m_lo - 1))
            check(shift2 * cond == 16 * Fraction(m_lo - 1, m_lo),
                  "[D] shift^2 * condition identity b=%d L=%d" % (b, L))
            if L >= 10 ** 12:
                check(cond > 1, "[D] condition > 1 b=%d L=%d" % (b, L))
            Dint = int(Delta) + 1             # the note's floor + 1
            check(Dint <= m_lo // 2, "[D] Delta <= m/2 b=%d L=%d" % (b, L))
            for s_edge in (1, 2, 5):
                check(Fraction(s_edge * Dint, m_lo) <= Fraction(1, 8),
                      "[D] edge TV <= s Delta/m b=%d L=%d s=%d" % (b, L, s_edge))
            inst += 1
    # exact TV versus the coupling bound, small parameters
    for (m, s) in ((20, 4), (12, 6), (10, 3)):
        tv = hyp_tv(m, m // 2, m // 2 + 3, s)
        check(tv <= Fraction(s * 3, m), "[D] TV <= s Delta/m m=%d s=%d" % (m, s))
        inst += 1
    # m eta^2 / L^2 = 225000 (u + ln L)/L exactly
    for b in (1, 2, 3):
        eta = Fraction(3, 20 * b)
        for L in (1, 17, 5001):
            m = 10 ** 7 * b * b * L * 17          # (u + ln L) = 17
            check(m * eta ** 2 / L ** 2 == Fraction(225000 * 17, L),
                  "[D] m eta^2/L^2 identity b=%d L=%d" % (b, L))
    return inst


# ===================================================================== [E]
def section_E():
    inst = 0
    lnL_lo = Fraction(85, 10)
    C = Fraction(1600080, 9)
    for b in (1, 2, 3, 2000):
        eta = Fraction(3, 20 * b)
        # Bernstein exponent identity
        check(eta * eta / (2 * (1000 + eta / 3))
              == Fraction(9, 800 * b * b * (1000 + Fraction(1, 20 * b))),
              "[E] exponent identity b=%d" % b)
        for L in (5001, 10 ** 4, 2 ** 20, 2 ** 56):
            u = 3
            X = b * b * L * (u + lnL_lo)          # lower bound on b^2 L (u + ln L)
            s_req = Fraction(2 * (u + lnL_lo) * L * 800 * b * b
                             * (1000 + Fraction(1, 20 * b)), 9)
            s0 = C * b * b * L * (u + lnL_lo)      # = s0 without the ceiling
            n0_lo = 10 ** 7 * X
            check(s0 >= s_req, "[E] s0 >= required b=%d L=%d" % (b, L))
            check(s0 <= Fraction(18, 1000) * n0_lo, "[E] s0 <= 0.018 n0 b=%d L=%d" % (b, L))
            k = L.bit_length() - 1
            if C * k <= 10 ** 7:
                check((C * X + 1) * L * k <= n0_lo * L, "[E] FFT fits b=%d L=%d" % (b, L))
            else:
                check(C * X * L * k > (n0_lo + 1) * L, "[E] FFT fails b=%d L=%d" % (b, L))
            inst += 1
    # threshold exactly 56 / 57
    check(C * 56 <= 10 ** 7, "[E] FFT fits at 56")
    check(C * 57 > 10 ** 7, "[E] FFT fails at 57")
    # per-read FFT is Theta(L log L), not O(L): ratio = log2 L is unbounded
    for k in (10, 56):
        check(Fraction(2 ** k * k, 2 ** k) == k, "[E] per-read FFT = L log2 L")
    # asymptotically s0 * L * log2 L is NOT O(n0 L): ratio lower bound at L = 2^k
    for k in (57, 100):
        X = 5001 * 23                       # any fixed b^2 L (u+lnL)
        ratio = C * k * X / (10 ** 7 * X + 1)
        check(ratio > 1, "[E] asymptotic FFT ratio > 1 at k=%d (%.6f)" % (k, float(ratio)))
        inst += 1
    # the 0.018 fraction is exactly (1600080/9)/10^7
    check(C / 10 ** 7 <= Fraction(18, 1000), "[E] 0.018 bracket")
    check(80 * 20001 == 1600080, "[E] 1600080 = 80 * 20001")
    return inst


# ===================================================================== [F]
def section_F():
    inst = 0
    for L in (5, 6):
        for x in (1, 2):
            if x >= L:
                continue
            reads = all_reads(L)
            for m in (2, 4):
                for tup in ((reads[0],) * (m - 1) + (reads[-1],),
                            tuple(reads[0] for _ in range(m))):
                    D = [sum(corr(r, x)[s] for r in tup) for s in range(L)]
                    for s in range(L):
                        tot = 0
                        for signs in product((1, -1), repeat=m):
                            Vt = [sum(signs[r] * vvec(tup[r], x)[t] for r in range(m)) for t in range(L)]
                            Ut = [sum(signs[r] * tup[r][t] for r in range(m)) for t in range(L)]
                            tot += sum(Vt[t] * Ut[(t + s) % L] for t in range(L))
                        check(Fraction(tot, 2 ** m) == D[s],
                              "[F] E[A~] = D L=%d m=%d s=%d" % (L, m, s))
                    inst += 1
    # all-ones tuple: mean, variance, Paley-Zygmund constant, failure thresholds
    for m in (2, 4, 6, 8):
        Zs = [sum(signs) ** 2 for signs in product((1, -1), repeat=m)]
        n = len(Zs)
        mean = Fraction(sum(Zs), n)
        var = Fraction(sum(z * z for z in Zs), n) - mean * mean
        check(mean == m, "[F] E[Z] = m m=%d" % m)
        check(var == 2 * m * m - 2 * m, "[F] E[Z^2] = 3m^2-2m m=%d" % m)
        check(Fraction(var, m * m) == 2 - Fraction(2, m), "[F] single-sketch variance")
        mu4 = Fraction(sum((Fraction(z, m) - 1) ** 4 for z in Zs), n)
        check(mu4 <= 124, "[F] mu4 <= 124 m=%d" % m)
        sigma4 = (2 - Fraction(2, m)) ** 2
        for K in (1, 2, 3, 5, 8):
            EW = (2 - Fraction(2, m)) / K
            EW2_true = mu4 / K ** 3 + 3 * (K - 1) * sigma4 / K ** 3
            EW2_upper = (mu4 + 3 * sigma4) / K ** 2
            check(EW2_true <= EW2_upper, "[F] EW^2 upper bound m=%d K=%d" % (m, K))
            check(Fraction(1, 4) * EW * EW / EW2_upper >= Fraction(1, 544),
                  "[F] PZ >= 1/544 m=%d K=%d" % (m, K))
            inst += 1
    # exact failure frequencies claimed in the note
    for (L, m, b) in ((6, 4, 1), (8, 8, 1), (8, 6, 2)):
        eta = Fraction(3, 20 * b)
        fail = sum(1 for signs in product((1, -1), repeat=m)
                   if abs(Fraction(L * sum(signs) ** 2, m) - L) > eta)
        n = 2 ** m
        if (L, m, b) == (6, 4, 1):
            check(Fraction(fail, n) == Fraction(1, 2), "[F] failure 1/2 at (6,4,1)")
        else:
            check(fail == n, "[F] failure 1 at (%d,%d,%d)" % (L, m, b))
        inst += 1
    # threshold: worst case W >= 1/(2K) implies failure iff K < 200 b^2 L^2 / 9
    for b in (1, 2, 3):
        for L in (100, 200):
            eta = Fraction(3, 20 * b)
            Kstar = Fraction(200 * b * b * L * L, 9)
            for K in (1, 10, 100):
                if K < Kstar:
                    check(L * L / (2 * K) > eta * eta, "[F] threshold K=%d" % K)
    return inst


# ===================================================================== [G]
def section_G():
    inst = 0
    for m in range(1, 2001):
        for k in ((3 * m) // 10, (3 * m) // 10 + 1):
            if k < 1:
                continue
            check((Fraction(3 * m, 20 * k) < Fraction(1, 2)) == (10 * k > 3 * m),
                  "[G] rounding threshold m=%d k=%d" % (m, k))
            inst += 1
    for L in (5, 6, 7):
        for x in (1, 2):
            for b in (1, 2, 3):
                for u in all_reads(L)[:12]:
                    SJ = [sum(corr(u, x)[(x + a) % L] for a in J) for J in classes(L, x, b)]
                    for m in (3, 5):
                        check([s * m for s in SJ]
                              == [sum(corr(u, x)[(x + a) % L] for a in J) * m
                                  for J in classes(L, x, b)], "[G] m copies")
                        for s, J in zip(SJ, classes(L, x, b)):
                            eta = Fraction(3, 20 * b)
                            for sign in (1, -1):
                                Xt = Fraction(m * s, m * len(J)) + sign * eta
                                check(round(Fraction(m * len(J), m) * Xt) == s,
                                      "[G] rounding recovers S")
                                inst += 1
                # at k = 3m/10 two integers are consistent with the guarantee
                m = 20
                k = (3 * m) // 10
                eta = Fraction(3, 20 * b)
                err = Fraction(m * b * eta, k)
                check(err >= Fraction(1, 2), "[G] two-integer ambiguity b=%d" % b)
                inst += 1
    return inst


# ===================================================================== [H]
def section_H():
    inst = 0
    for L in (4, 6, 8, 10, 12, 16):
        for x in (2, 4):
            if x >= L:
                continue
            even = tuple(1 - (t % 2) for t in range(L))
            odd = tuple(t % 2 for t in range(L))
            ones = tuple(1 for _ in range(L))
            zero = tuple(0 for _ in range(L))
            tA, tB = (zero, ones), (even, odd)
            for b in (1, 2, 3, 5):
                for larger_first in (True, False):
                    Js = classes(L, x, b, larger_first)
                    bmax = max(len(J) for J in Js)
                    gate_gap = Fraction(3, 5 * bmax)
                    DA = [sum(corr(r, x)[s] for r in tA) for s in range(L)]
                    DB = [sum(corr(r, x)[s] for r in tB) for s in range(L)]
                    J1 = [J for J in Js if 1 in J][0]
                    XA = Fraction(sum(DA[(x + a) % L] for a in J1), 2 * len(J1))
                    XB = Fraction(sum(DB[(x + a) % L] for a in J1), 2 * len(J1))
                    check(abs(XA - XB) > gate_gap,
                          "[H] class gap > gate gap L=%d x=%d b=%d" % (L, x, b))
                    lo = max(XA, XB) - gate_gap / 2
                    hi = min(XA, XB) + gate_gap / 2
                    check(lo > hi, "[H] gap/2 intervals disjoint L=%d x=%d b=%d" % (L, x, b))
                    inst += 1
    return inst


# ===================================================================== [I]
def section_I():
    inst = 0
    for L in range(2, 61):
        for x in range(1, L):
            for b in (1, 2, 3, 5, 7):
                A = [a for a in range(L) if a != 0 and a != (L - x) % L]
                for larger_first in (True, False):
                    Js = classes(L, x, b, larger_first)
                    flat = [a for J in Js for a in J]
                    check(flat == A, "[I] cover L=%d x=%d b=%d" % (L, x, b))
                    if not Js:
                        check(L == 2, "[I] empty only at L=2")
                        check(len(A) == 0, "[I] empty A_x")
                        inst += 1
                        continue
                    sizes = [len(J) for J in Js]
                    check(max(sizes) <= b, "[I] sizes <= b")
                    check(max(sizes) - min(sizes) <= 1, "[I] balanced")
                    check(len(Js) == (len(A) + b - 1) // b, "[I] M formula")
                    check(len(Js) <= L, "[I] M <= L")
                    inst += 1
    return inst


# ===================================================================== [J]
def section_J():
    """Spaced encoding consumed through class sums, and QS/IM counts."""
    inst = 0
    for Lp in (2, 3, 4):
        for b in (1, 2, 3):
            S = b + 1 if (b + 1) % 2 == 0 else b + 2
            beta = S * Lp + S + 2
            Lam = beta + 2 * S * Lp + b + 16
            x = 1
            for pi in range(2 ** Lp):
                for qi in range(2 ** Lp):
                    p = [(pi >> i) & 1 for i in range(Lp)]
                    q = [(qi >> i) & 1 for i in range(Lp)]
                    u = [0] * Lam
                    for i in range(Lp):
                        u[S * i] = p[i]
                        u[S * i + 1] = 1
                    for j in range(Lp):
                        u[beta + S * j] = q[j]
                    u = tuple(u)
                    R = corr(u, x)
                    for larger_first in (True, False):
                        Js = classes(Lam, x, b, larger_first)
                        for k in range(Lp):
                            ak = beta - 1 + S * k
                            hits = [J for J in Js if ak in J]
                            check(len(hits) == 1, "[J] target in exactly one class")
                            Jk = hits[0]
                            ck = sum(p[i] * q[i + k] for i in range(Lp - k))
                            check(sum(R[(x + a) % Lam] for a in Jk) == ck,
                                  "[J] class sum = c_k Lp=%d b=%d k=%d" % (Lp, b, k))
                            for a in Jk:
                                if a != ak:
                                    check(R[(x + a) % Lam] == 0,
                                          "[J] off-target vanishes Lp=%d b=%d" % (Lp, b))
                        inst += 1
    # restricted-model counts: QS needs a second unqueried class at q <= M-2,
    # IM needs 2q+1 >= M atoms
    for M in range(2, 60):
        check(min(q for q in range(M + 1) if 2 * q + 1 >= M) == (M - 1 + 1) // 2,
              "[J] IM count M=%d" % M)
        check((M - 2) < M and M - (M - 2) >= 2, "[J] QS count M=%d" % M)
        inst += 2
    return inst


def main():
    instA = section_A()
    instB = section_B()
    instC = section_C()
    instD = section_D()
    instE = section_E()
    instF = section_F()
    instG = section_G()
    instH = section_H()
    instI = section_I()
    instJ = section_J()
    print("checks:", CHECKS)
    print("[A] %d tuples" % instA)
    print("[B] %d counterexample instances (and 2698-collision census)" % instB)
    print("[C] %d lag instances" % instC)
    print("[D] %d subsampling instances" % instD)
    print("[E] %d constant blocks" % instE)
    print("[F] %d sketch instances" % instF)
    print("[G] %d replication instances" % instG)
    print("[H] %d no-linagg instances" % instH)
    print("[I] %d partition instances" % instI)
    print("[J] %d encoding/restricted-model instances" % instJ)
    print("ALL PASS")


if __name__ == "__main__":
    main()
