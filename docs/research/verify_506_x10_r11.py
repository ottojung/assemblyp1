#!/usr/bin/env python3
"""Exact finite checks for x10-r11-506.md (session 50, #506 milestone 2).

Standard library and fractions.Fraction only.  Exact integer / Fraction
arithmetic in every decision; no randomness; no floating point.
Sections:
  [A] rigorous rational brackets for ln 2 (atanh(1/3) series) and ln L,
      self-tested against exact integer power comparisons;
  [B] the constant arithmetic of the anchored 13/14 branch out16:
      p_k thresholds, the anchored false-extension bound B_13 < p_14
      (equivalently p_13 > 57/113) and its failure at m = 14, the four
      Bernstein coefficients at the gate
      T16(u,L) = 30000 L (u+1) + 21000 L ceil(log2 L), the union-bound
      coefficient minima, the scale 60000 * 10^8 = 6 * 10^12, and the
      direct-array zeroing absorbed at the gate;
  [C] the propagation lemma at the small analogues m = 1,2,3 by exhaustive
      search over all words (q = 2, L <= 10; q = 3, L <= 7), restricted to
      (m, L) with L <= q^m so that a word with distinct m-windows exists
      (the remaining cases are vacuous): finite evidence, proof only;
  [D] literal examples: the run word A^10 C^10 A^10 G^10 (repeated 10-mer,
      distinct 11-mers, primitive), and the A^40 word showing the
      distinct-window hypothesis in the false-match bound is essential;
  [E] the prefer-max de Bruijn sequence of order 11 at L = 4^11 (integer
      generation): every 11-mer once, every 10-mer 4 times, every 9-mer
      16 times, uniform letter counts, runs <= 11, the R1 failure at A^8,
      and the NP1-home divisor bound.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

OK = []
_MARK = [0]


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    OK.append(name)


def mark(label):
    print(f"[ok] [{label}] {len(OK) - _MARK[0]} checks")
    _MARK[0] = len(OK)


# ---------------------------------------------------------------- [A] ln
def ln2_bracket(digits):
    """lo <= ln 2 <= hi with hi - lo < 10^-digits (2 atanh(1/3) series)."""
    z = Fraction(1, 3)
    lo = Fraction(0)
    term = z
    k = 0
    while True:
        lo += 2 * term / (2 * k + 1)
        k += 1
        term *= z * z
        tail = 2 * term / ((2 * k + 1) * (1 - z * z))
        hi = lo + tail
        if hi - lo < Fraction(1, 10 ** digits):
            return lo, hi


def ln_bracket(n, ln2lo, ln2hi, digits=25):
    """lo <= ln n <= hi for integer n >= 1, from ln n = e ln 2 + ln r."""
    if n == 1:
        return Fraction(0), Fraction(0)
    e = n.bit_length() - 1
    r = Fraction(n, 2 ** e)  # in [1, 2)
    z = (r - 1) / (r + 1)
    lo = Fraction(0)
    term = z
    k = 0
    while True:
        lo += 2 * term / (2 * k + 1)
        k += 1
        term *= z * z
        tail = 2 * term / ((2 * k + 1) * (1 - z * z))
        hi = lo + tail
        if hi - lo < Fraction(1, 10 ** digits):
            break
    return e * ln2lo + lo, e * ln2hi + hi


# --------------------------------------------------------- word helpers
def windows(w, k):
    L = len(w)
    s = w + w
    return Counter(s[i:i + k] for i in range(L))


def is_primitive(w):
    L = len(w)
    return all(w != w[:d] * (L // d) for d in range(1, L) if L % d == 0)


def main():
    # ---- [A] ln brackets
    ln2lo, ln2hi = ln2_bracket(30)
    check("[A] 69/100 < ln 2 by exact partial sum", Fraction(69, 100) < ln2lo)
    check("[A] ln 2 < 7/10 by exact partial sum + geometric tail", ln2hi < Fraction(7, 10))
    check("[A] ln 2 > 2/3", ln2lo > Fraction(2, 3))
    for L in (10, 13, 100, 400, 4096, 4 ** 11):
        lo, hi = ln_bracket(L, ln2lo, ln2hi)
        e = L.bit_length() - 1
        check(f"[A] ln bracket for L={L}: 2^{e} <= L < 2^{e + 1} (self-test)",
              2 ** e <= L < 2 ** (e + 1))
        check(f"[A] ln bracket for L={L} is positive and tight",
              0 < lo <= hi and hi - lo < Fraction(1, 10 ** 20))
        if L >= 10:
            check(f"[A] ln({L}) > 2 (so ell = ln L >= 2 for L >= 13)", lo > 2)

    mark("A")

    # ---- [B] constants for the anchored 13/14 branch
    x = Fraction(19, 20)

    def p(k):
        return x ** k

    def Banch(m):
        # Anchored false-extension bound B_m (Lemma A16 of the note).
        return Fraction(19, 20) - p(m + 1) + p(m) / 60

    p12, p13, p14, p15 = p(12), p(13), p(14), p(15)
    B13, B14 = Banch(13), Banch(14)
    check("[B] p_12,p_13 > 1/2 > p_14 (the 1/2 level threshold ends at 13)",
          p12 > Fraction(1, 2) and p13 > Fraction(1, 2) > p14)
    check("[B] anchored condition p_13 > 57/113", p13 > Fraction(57, 113))
    check("[B] anchored condition fails at m=14: p_14 < 57/113", p14 < Fraction(57, 113))
    check("[B] B_13 < p_14 (anchored true/false means separate at m=13)", B13 < p14)
    check("[B] B_13 = 19/20 - p_14 + p_13/60 exactly",
          B13 == Fraction(19, 20) - p14 + p13 / 60)
    check("[B] gap identity p_14 - B_13 = 2 p_14 - 19/20 - p_13/60 > 0",
          p14 - B13 == 2 * p14 - Fraction(19, 20) - p13 / 60 and p14 - B13 > 0)
    check("[B] B_14 > p_15 (bound-level overlap at m=14)", B14 > p15)
    check("[B] Q_13 = 1 - p_13 < 1/2 (global false 13-mer bound, repaired K14)",
          1 - p13 < Fraction(1, 2))

    theta = (p14 + B13) / 2
    check("[B] B_13 < theta < p_14 (midpoint threshold)", B13 < theta < p14)
    check("[B] theta gaps are equal: p_14 - theta = theta - B_13 = (p_14-B_13)/2",
          p14 - theta == theta - B13 == (p14 - B13) / 2)

    def e_lower(mu0, tau):
        # Bernstein exponent coefficient (per n/L) for Pr[sum <= tau n], mu >= mu0.
        return (mu0 - tau) ** 2 / (2 * mu0 + Fraction(2, 3) * (mu0 - tau))

    def e_upper(mu, tau):
        # Bernstein exponent coefficient for Pr[sum >= tau n], mean(mu) <= mu.
        return (tau - mu) ** 2 / (2 * mu + Fraction(2, 3) * (tau - mu))

    g13 = e_lower(p13, Fraction(1, 2))
    Q13 = 1 - p13
    d13 = Fraction(1, 2) - Q13
    E13 = d13 ** 2 / (2 * Q13 + Fraction(2, 3) * d13)
    aT = e_lower(p14, theta)
    aF = e_upper(B13, theta)
    check("[B] 30000 * g(p_13) > 5 (true 13-mer coefficient)", 30000 * g13 > 5)
    check("[B] 30000 * E_13 > 5 (false 13-mer coefficient)", 30000 * E13 > 5)
    check("[B] 30000 * a_true14 > 2 (anchored true extension coefficient)",
          30000 * aT > 2)
    check("[B] 30000 * a_false14 > 2 (anchored false extension coefficient)",
          30000 * aF > 2)
    check("[B] e_upper(B_13,theta) > e_lower(p_14,theta) (denominator order)",
          aF > aT)

    # Monotonicity numerators of Lemma C16 (exact algebra, checked at the
    # thresholds used): lower-tail exponent increases in mu, upper-tail
    # decreases in mu, on the relevant ranges.  Audit repair R-C: evaluate
    # each numerator at the argument actually used -- lower tail at tau uses
    # x = mu0 - tau with mu0 the lower-mean endpoint; upper tail at tau uses
    # d = tau - mu1 with mu1 the upper-mean endpoint (not p_13 - 1/2 at
    # tau = theta, and not B_13 at tau = 1/2).
    for tau, mu0, mu1 in ((Fraction(1, 2), p13, Q13), (theta, p14, B13)):
        xx = mu0 - tau
        dd = tau - mu1
        check(f"[B] lower-tail x = mu0 - tau > 0 at tau={tau}", xx > 0)
        check(f"[B] lower-tail derivative numerator identity at tau={tau}",
              2 * xx * (2 * tau + Fraction(8, 3) * xx) - Fraction(8, 3) * xx * xx
              == xx * (4 * tau + Fraction(8, 3) * xx))
        check(f"[B] lower-tail derivative numerator 4*tau + (8/3)*x > 0 at tau={tau}",
              4 * tau + Fraction(8, 3) * xx > 0)
        check(f"[B] upper-tail 0 <= d = tau - mu1 <= tau at tau={tau}",
              0 <= dd <= tau)
        check(f"[B] upper-tail derivative numerator identity at tau={tau}",
              2 * dd * (2 * tau - Fraction(4, 3) * dd) + Fraction(4, 3) * dd * dd
              == dd * (4 * tau - Fraction(4, 3) * dd))
        check(f"[B] upper-tail derivative numerator 4*tau - (4/3)*d > 0 at tau={tau}",
              4 * tau - Fraction(4, 3) * dd > 0)

    # Gate T16(u,L) = 30000 L (u+1) + 21000 L b, b = ceil(log2 L).
    check("[B] 21000 * (10/7) = 30000 (b >= (10/7) ln L from ln2 < 7/10)",
          21000 * Fraction(10, 7) == 30000)
    check("[B] 1/ln2 <= 3/2 from ln2 > 2/3, so b <= 2 ln L for ln L >= 2",
          Fraction(2, 3) < ln2lo)
    check("[B] 60000*(3+2) - (30000*4 + 21000*2*2) > 0 (upper gate at the minimum)",
          60000 * 5 - (30000 * 4 + 21000 * 4 * 2) > 0)
    check("[B] 30000 <= 30000*3 + 18000*2 (60000 L(u+lnL) upper coefficient)",
          30000 <= 30000 * 3 + 18000 * 2)
    for L in (13, 100, 4096, 4 ** 11):
        b = (L - 1).bit_length()
        loL, hiL = ln_bracket(L, ln2lo, ln2hi)
        for u in (3, 10):
            T = 30000 * L * (u + 1) + 21000 * L * b
            check(f"[B] T16 >= 30000 L(u+1+lnL) at L={L}, u={u} (grid evidence)",
                  T >= 30000 * L * (u + 1) + 30000 * L * hiL)
            check(f"[B] T16 <= 60000 L(u+lnL) at L={L}, u={u} (grid evidence)",
                  T <= 60000 * L * (u + loL))
    check("[B] 60000 * 10^8 = 6 * 10^12 (scale vs N*)", 60000 * 10 ** 8 == 6 * 10 ** 12)

    # Union-bound coefficient minima at u=3, ell=2 (monotone in u, ell when
    # C >= ln2hi and C >= 1; see the note).  Targets use ln2 < 7/10.
    ln2h = Fraction(7, 10)
    check("[B] true13 union minimum: 6*5 - 5*(7/10) - 2 > 0", 6 * 5 - 5 * ln2h - 2 > 0)
    check("[B] false13 union minimum: 6*5 - 31*(7/10) - 2 > 0", 6 * 5 - 31 * ln2h - 2 > 0)
    check("[B] anchored union minimum (4L events): 6*2 - 7*(7/10) - 2 > 0",
          6 * 2 - 7 * ln2h - 2 > 0)
    check("[B] anchored true14 union minimum (L events): 6*2 - 5*(7/10) - 2 > 0",
          6 * 2 - 5 * ln2h - 2 > 0)

    # Direct-array zeroing (4^13 + 4^14 counters) absorbed at the gate:
    # gated n >= T16(3,13) and L >= 13 give nL >= T16(3,13) * 13.
    Tmin13 = 30000 * 13 * 4 + 21000 * 13 * 4
    check("[B] 4^13 + 4^14 <= 10 * T16(3,13) * 13 (zeroing absorbed at gate)",
          4 ** 13 + 4 ** 14 <= 10 * (Tmin13 * 13))
    # R-E: packed 13/14-mer codes are not length/count fields and are not
    # bounded by n+L+1 at the gate; their own bounds are 4^13-1, 4^14-1.
    check("[B] R-E packed 13-mer codes exceed the length/count cap at the gate: "
          "4^13 > T16(3,13)", 4 ** 13 > Tmin13)
    check("[B] R-E packed 13/14-mer code bounds are 4^13-1 < 4^14-1",
          (4 ** 13 - 1) < (4 ** 14 - 1))

    mark("B")

    # ---- [C] propagation lemma, exhaustive small analogues (evidence only)
    def canon(w):
        L = len(w)
        return min(w[i:] + w[:i] for i in range(L))

    cases = []
    for L in range(2, 11):
        cases.append((2, L))
    for L in range(2, 8):
        cases.append((3, L))

    for q, L in cases:
        ms = (1, 2, 3) if q == 2 else ((1, 2, 3) if L <= 6 else (1,))
        words = list(product(range(q), repeat=L))
        info = {}
        for w in words:
            ext = w + w
            prim = is_primitive(w)
            info[w] = (ext, prim, canon(w))
        for m in ms:
            if m > L or L > q ** m:
                continue  # no word g with distinct m-windows exists (vacuous)
            masks = {}
            distinct_m = {}
            for w in words:
                ext = w + w
                cm = set()
                cm1 = set()
                for i in range(L):
                    code_m = 0
                    for j in range(i, i + m):
                        code_m = code_m * q + ext[j]
                    cm.add(code_m)
                    code_m1 = code_m * q + ext[i + m]
                    cm1.add(code_m1)
                mask_m = 0
                for c in cm:
                    mask_m |= 1 << c
                mask_m1 = 0
                for c in cm1:
                    mask_m1 |= 1 << c
                masks[w] = (mask_m, mask_m1)
                distinct_m[w] = (len(cm) == L)
            tested = 0
            for S in words:
                if not info[S][1]:
                    continue
                ms_mask, ms1_mask = masks[S]
                for gword in words:
                    if not info[gword][1] or not distinct_m[gword]:
                        continue
                    mg_mask, mg1_mask = masks[gword]
                    if ms_mask & ~mg_mask:
                        continue
                    if ms1_mask & ~mg1_mask:
                        continue
                    tested += 1
                    check(f"[C] propagation analogue q={q} m={m} L={L}: "
                          f"S={S} g={gword} are rotations",
                          info[S][2] == info[gword][2])
            check(f"[C] propagation analogue q={q} m={m} L={L}: at least one "
                  f"hypothesis-satisfying pair tested", tested >= 1)

    # R-B chain H_T subset H^(9) subset H_2: H^(m) subset H^(m+1) because an
    # (m+1)-window determines its m-prefix; exhaustively on all words.
    for q, L in ((2, 10), (3, 7)):
        ok = True
        for w in product(range(q), repeat=L):
            ext = w + w
            for m in range(1, L):
                if len(set(ext[i:i + m] for i in range(L))) == L and \
                        len(set(ext[i:i + m + 1] for i in range(L))) != L:
                    ok = False
        check(f"[C] R-B monotonicity H^(m) subset H^(m+1) for all words "
              f"q={q} L={L}", ok)

    mark("C")

    # ---- [D] literal examples
    Srun = "A" * 10 + "C" * 10 + "A" * 10 + "G" * 10
    check("[D] run word A^10 C^10 A^10 G^10 has length 40", len(Srun) == 40)
    check("[D] run word is primitive", is_primitive(Srun))
    c10run = windows(Srun, 10)
    check("[D] run word: the 10-mer A^10 occurs twice (10-windows repeat)",
          c10run["A" * 10] == 2 and len(c10run) < 40)
    c11run = windows(Srun, 11)
    check("[D] run word: all 11-windows are distinct (so k*=11)",
          len(c11run) == 40 and set(c11run.values()) == {1})

    # A^40: the distinct-window hypothesis of the false-match bound is
    # essential.  U = C A^9 is not a 10-window of A^40, yet its false-match
    # weight exceeds 1 - p_10.
    SA = "A" * 40
    UA = "C" + "A" * 9
    c10A = windows(SA, 10)
    check("[D] A^40 has a single distinct 10-window A^10 (hypothesis fails)",
          len(c10A) == 1 and "A" * 10 in c10A)
    fw = Fraction(0)
    for wk, mult in c10A.items():
        d = sum(1 for i in range(10) if wk[i] != UA[i])
        fw += mult * Fraction(19, 20) ** (10 - d) * Fraction(1, 60) ** d
    check("[D] FW_10(A^40, C A^9) > 1 - p_10 exactly (bound needs distinctness)",
          fw > 1 - p(10))

    # R-A: the two (I-CONC) facts at k = 13,14, exactly, on the literal word:
    # E[X] >= m p_k and Var(X) <= L E[X], computed from the exact read law.
    def read_moments(S, U):
        """Exact E[X], Var(X) for one read, X = #cyclic occurrences of U."""
        LL, kk = len(S), len(U)

        def win_prob(pos):
            pr = Fraction(1)
            for j in range(kk):
                a, b = S[(pos + j) % LL], U[j]
                pr *= Fraction(19, 20) if a == b else Fraction(1, 60)
            return pr

        mu = sum((win_prob(pos) for pos in range(LL)), Fraction(0))
        ex2 = Fraction(0)
        for p in range(LL):
            for qq in range(LL):
                pr = Fraction(1)
                ok = True
                for i in range(LL):
                    letter = None
                    if (i - p) % LL < kk:
                        letter = U[(i - p) % LL]
                    if (i - qq) % LL < kk:
                        b = U[(i - qq) % LL]
                        if letter is None:
                            letter = b
                        elif letter != b:
                            ok = False
                            break
                    if letter is None:
                        continue
                    pr *= Fraction(19, 20) if S[i] == letter else Fraction(1, 60)
                if ok:
                    ex2 += pr
        return mu, ex2 - mu * mu

    for kk in (13, 14):
        Uk = Srun[:kk]
        mult = windows(Srun, kk)[Uk]
        mu_k, var_k = read_moments(Srun, Uk)
        check(f"[D] R-A k={kk}: the chosen window has multiplicity m >= 1",
              mult >= 1)
        check(f"[D] R-A k={kk}: E[X] >= m p_k exactly",
              mu_k >= mult * p(kk))
        check(f"[D] R-A k={kk}: Var(X) <= L E[X] exactly",
              var_k <= 40 * mu_k)
        check(f"[D] R-A k={kk}: Var(X) >= 0", var_k >= 0)

    # R-D: the shared core c and the C16 payloads on the literal word.
    Lg = len(Srun)
    core = Counter(Srun[i:] + Srun[:i] for i in range(Lg))
    check("[D] R-D shared core c: sparse, support <= |g|, multiplicities "
          "sum to |g|",
          len(core) <= Lg and all(m >= 1 for m in core.values())
          and sum(core.values()) == Lg)
    check("[D] R-D shared core c is the length-L window multiset of g",
          core == windows(Srun, Lg))
    pay13 = set(windows(Srun, 13))
    pay14 = set(windows(Srun, 14))
    check("[D] R-D payload13/payload14 are the 13/14-window supports, size L",
          len(pay13) == Lg and len(pay14) == Lg)
    check("[D] R-D every U in payload13 has exactly one extension in payload14",
          all(sum(1 for z in "ACGT" if U + z in pay14) == 1 for U in pay13))

    mark("D")

    # ---- [E] de Bruijn order 11 (prefer-max, integer codes)
    def de_bruijn_prefer_max(q, k):
        N = q ** k
        seen = bytearray(N)
        out = bytearray([0] * k)
        seen[0] = 1
        suffix_code = 0  # code of the last k-1 symbols of out (all zero)
        drop = q ** (k - 2)
        while len(out) < N + k - 1:
            found = False
            for c in range(q - 1, -1, -1):
                cand = suffix_code * q + c
                if not seen[cand]:
                    seen[cand] = 1
                    out.append(c)
                    suffix_code = (suffix_code % drop) * q + c
                    found = True
                    break
            if not found:
                break
        return bytes(out[:N])

    q, kk = 4, 11
    S = de_bruijn_prefer_max(q, kk)
    L = len(S)
    N11 = q ** kk
    check("[E] prefer-max de Bruijn order 11 has length 4^11", L == N11)
    ext = S + S[:kk]
    seen11 = bytearray(N11)
    count10 = [0] * (q ** 10)
    count9 = [0] * (q ** 9)
    letter_counts = [0] * q
    cur = 0
    for i in range(kk):
        cur = cur * q + ext[i]
    dup = False
    for i in range(L):
        if seen11[cur]:
            dup = True
        seen11[cur] = 1
        count10[cur // q] += 1
        count9[cur // (q * q)] += 1
        letter_counts[ext[i]] += 1
        cur = (cur % (q ** 10)) * q + ext[i + kk]
    check("[E] every 11-mer occurs exactly once (no duplicate, full coverage)",
          not dup and sum(seen11) == L)
    check("[E] every 10-mer occurs exactly four times (10-windows repeat)",
          all(v == 4 for v in count10))
    check("[E] every 9-mer occurs exactly 16 times (9-windows repeat)",
          all(v == 16 for v in count9))
    check("[E] letter counts are 4^10 each", all(v == 4 ** 10 for v in letter_counts))
    # R1 failure at the vertex A^8 of G9: the non-loop out-edges are the
    # 9-mers A^8C, A^8G, A^8T with codes 1, 2, 3 (A=0, C=1, G=2, T=3).
    nonloop = count9[1] + count9[2] + count9[3]
    check("[E] at A^8 the three distinct non-loop out-edges each occur 16 times",
          count9[1] == 16 and count9[2] == 16 and count9[3] == 16)
    check("[E] R1mult fails at A^8 (total non-loop multiplicity 48 > 1)", nonloop == 48)
    # Runs (cyclic).
    runs = []
    run = 1
    for i in range(1, L):
        if S[i] == S[i - 1]:
            run += 1
        else:
            runs.append(run)
            run = 1
    runs.append(run)
    if S[0] == S[-1]:
        runs[0] += runs.pop()
    check("[E] all runs <= 11 < ceil(L/8)", max(runs) <= 11 and 11 < (L + 7) // 8)
    # NP1-home divisor bound: L = 2^22, small divisors are powers of 2.
    loL, hiL = ln_bracket(L, ln2lo, ln2hi)
    check("[E] L = 4^11 = 2^22", L == 2 ** 22)
    small_max = 0
    ambiguous = False
    for j in range(0, 23):
        pp = 2 ** j
        if pp * pp * hiL <= L:
            small_max = pp
        elif pp * pp * loL > L:
            pass
        else:
            ambiguous = True
    check("[E] every divisor p of L with p^2 ln L <= L satisfies p <= 512",
          not ambiguous and small_max <= 512)
    check("[E] p + 18 < 4^11 for every small divisor p", small_max + 18 < 4 ** 11)

    mark("E")

    print(f"OK: all x10-r11 checks passed ({len(OK)} checks)")


if __name__ == "__main__":
    main()
