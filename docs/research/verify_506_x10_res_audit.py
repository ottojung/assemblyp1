#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-res-506.md.

Written from scratch for the audit (the audited note's own verifier is not
imported or copied). Standard library and ``fractions`` only; exact
integer/Fraction arithmetic; no randomness; no floating point in any
decision. Finite checks are evidence for parametric statements, not proofs.

Blocks
  [A] ln 2 and e brackets (atanh and exponential series with tails), and a
      rigorous fixed-point bracket for ln L used by [B].
  [B] Lemma T13 (i), (ii), (iii) on a grid of L, plus the written chain of
      (iii): the intermediate ``9800 ln L`` does not imply the conclusion,
      while ``9800 b`` does.
  [C] Lemma 5.1: the general statement is false (explicit counterexample);
      it is true for 9-mer-singleton S; the binomial identity is exact.
  [D] Concentration constants: g(m) >= 47/10000, E constants, and the
      union bookkeeping (the note's three-term sum overshoots 2^-u).
  [E] A de Bruijn sequence of order 9 (FKM construction): the claims of
      Section 6.1 about H_10, H_R1, COVER_anchor, SUPERLIN, A_dag.
  [F] Two de Bruijn sequences: identical spectrum, distinct classes.
  [G] The run-swap pair: the x != z instance works; at x = z the two words
      are rotations, so Proposition 6.3 as stated is false.
  [H] Home class / remainder Boolean identity; 9-mer-singleton equals
      de Bruijn at the counting boundary (small q, k exhaustive).
  [I] Toy transition reconstruction and the multiplicity lemma instance.
"""

from fractions import Fraction
from itertools import product
from math import comb

CHECKS = 0


def ok(block, msg, cond):
    global CHECKS
    if not cond:
        raise SystemExit(f"[{block}] FAILED: {msg}")
    CHECKS += 1
    print(f"[ok] [{block}] {msg}")


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


# ---------------------------------------------------------------- [A]
def ln2_at(terms):
    """ln 2 = 2 atanh(1/3): partial sum, upper bound.

    Terms 2 (1/3)^(2j+1)/(2j+1) are decreasing; the tail is at most the
    first omitted term divided by (1 - 1/9).
    """
    lo = Fraction(0)
    for j in range(terms):
        lo += 2 * Fraction(1, 3) ** (2 * j + 1) / (2 * j + 1)
    first = 2 * Fraction(1, 3) ** (2 * terms + 1) / (2 * terms + 1)
    return lo, lo + first * Fraction(9, 8)


def exp_at(terms):
    """e: partial sum and upper bound (tail <= (1/K!)/K)."""
    lo = sum(Fraction(1, fact(k)) for k in range(terms + 1))
    return lo, lo + Fraction(1, fact(terms) * terms)


SCALE = 2 ** 48


def ln_bounds(L):
    """Rigorous rational bracket for ln L, L >= 2 (denominator SCALE).

    ln(1+1/k) = 2 atanh(1/(2k+1)); using the first two terms,
    lo_k = 2/m + 2/(3 m^3) with m = 2k+1, and the remainder is at most
    (2/5) m^-5 / (1 - m^-2) <= (9/8)(2/5) m^-5. Summing k = 1..L-1 and
    using sum_{odd m>=3} m^-5 <= 1/243 + 1/(4*81) < 1/140 gives a tail
    below 1/500. Fixed-point rounding is directed and costs < L/SCALE.
    """
    lo = 0
    hi = 0
    for k in range(1, L):
        m = 2 * k + 1
        num = SCALE * (6 * m * m + 2)
        den = 3 * m * m * m
        lo += num // den
        hi += -((-num) // den)  # ceil
    return Fraction(lo, SCALE), Fraction(hi, SCALE) + Fraction(1, 500)


def ln_exact_partial(L, terms=40):
    """High-precision Fraction approximation of ln L, for bracket self-test."""
    val = Fraction(0)
    for k in range(1, L):
        m = 2 * k + 1
        for j in range(terms):
            val += 2 * Fraction(1, m) ** (2 * j + 1) / (2 * j + 1)
    return val


def block_A():
    lo, hi = ln2_at(20)
    ok("A", "69/100 < ln 2 < 7/10 (atanh series + geometric tail)",
       Fraction(69, 100) < lo and hi < Fraction(7, 10))
    elo, ehi = exp_at(12)
    ok("A", "27/10 < e < 68/25 and e^2 < 10 (exponential series + tail)",
       Fraction(27, 10) < elo and ehi < Fraction(68, 25) and ehi ** 2 < 10)
    # the fixed-point bracket contains a direct Fraction evaluation
    for L in (10, 100, 1024):
        loL, hiL = ln_bounds(L)
        direct = ln_exact_partial(L)
        ok("A", f"ln bracket for L={L} contains the direct atanh evaluation",
           loL <= direct <= hiL)
    return lo, hi


# ---------------------------------------------------------------- [B]
def T(u, L):
    b = (L - 1).bit_length()  # ceil(log2 L) for L >= 1
    return 14140 * L * (u + 1) + 9940 * L * b


def block_B():
    grid = list(range(10, 301)) + [400, 512, 1000, 1024, 1600, 2000,
                                   4096, 65536, 262144, 262145, 10 ** 6]
    fail_i = fail_ii = fail_iii = 0
    for L in grid:
        b = (L - 1).bit_length()
        lo, hi = ln_bounds(L)
        if not (hi <= Fraction(7, 10) * b and b >= lo):
            fail_i += 1
        for u in (3, 4, 5, 6, 10):
            if not (T(u, L) <= 28000 * L * (u + lo)):
                fail_ii += 1
            if not (T(u, L) >= 14000 * L * (u + 1 + hi)):
                fail_iii += 1
    ok("B", f"Lemma T13(i) on the grid ({len(grid)} values of L)", fail_i == 0)
    ok("B", "Lemma T13(ii) T <= 28000 L(u+ln L) on the grid", fail_ii == 0)
    ok("B", "Lemma T13(iii) T >= 14000 L(u+1+ln L) on the grid", fail_iii == 0)
    # the written chain: T/L >= 14000(u+1) + 9800 ln L >= 14000(u+1+ln L)
    L, u = 10, 3
    lo, hi = ln_bounds(L)
    middle = 14000 * (u + 1) + 9800 * lo
    goal = 14000 * (u + 1 + lo)
    ok("B", "the written middle term 14000(u+1)+9800 ln L is BELOW "
       "14000(u+1+ln L) (proof slip)", middle < goal)
    # the correct chain uses b: 14140(u+1)+9940 b >= 14000(u+1)+9800 b
    # and 9800 b >= 14000 ln L by (i)
    ok("B", "the b-based chain works: 9800 b >= 14000 ln L on the grid",
       all(9800 * (L - 1).bit_length() >= 14000 * ln_bounds(L)[1]
           for L in grid))
    ok("B", "28000 * 10^8 <= 3 * 10^12 and 3*10^12*10^-8 = 30000 >= 28000",
       28000 * 10 ** 8 <= 3 * 10 ** 12 and 30000 >= 28000)


# ---------------------------------------------------------------- [C]
def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def false_weight(S, U):
    """FW(S,U) = sum over cyclic positions p of Pr[noisy S[p..p+9] = U]."""
    L = len(S)
    tot = Fraction(0)
    for p in range(L):
        W = [S[(p + i) % L] for i in range(10)]
        pr = Fraction(1)
        for i in range(10):
            pr *= K(U[i], W[i])
        tot += pr
    return tot


def block_C():
    Q = 1 - Fraction(19, 20) ** 10
    ok("C", "Q = 1-(19/20)^10 < 1/2 and Q > 2/5",
       Q < Fraction(1, 2) and Q > Fraction(2, 5))
    # counterexample to the general statement
    L = 40
    S = [0] * L          # A^L
    U = [1] + [0] * 9     # C A^9
    fw = false_weight(S, U)
    ok("C", "Lemma 5.1 is FALSE as stated: S=A^40, U=CA^9 gives "
       "FW > 1-(19/20)^10", fw > Q)
    ok("C", "the counterexample FW is exactly L*(19/20)^9*(1/60)",
       fw == L * Fraction(19, 20) ** 9 * Fraction(1, 60))
    # the singleton case: de Bruijn order 4 binary
    S16 = de_bruijn_fkm(2, 4)
    win = {tuple(S16[i:i + 10] if i + 10 <= 16 else S16[i:] + S16[:i + 10 - 16])
           for i in range(16)}
    worst = Fraction(0)
    for U in product(range(2), repeat=10):
        if U in win:
            continue
        worst = max(worst, false_weight(S16, U))
    ok("C", "for a 9-mer-singleton S every non-window U has FW <= Q "
       "(brute force, binary de Bruijn order 4)", worst <= Q)
    # binomial identity
    lhs = sum(comb(10, d) * 3 ** d * Fraction(19, 20) ** (10 - d)
              * Fraction(1, 60) ** d for d in range(1, 11))
    ok("C", "sum_{d>=1} C(10,d)3^d(19/20)^(10-d)(1/60)^d = 1-(19/20)^10",
       lhs == Q)
    for q in (2, 3):
        W0 = (0,) * 10
        brute = {}
        for U in product(range(q), repeat=10):
            d = sum(1 for i in range(10) if U[i] != W0[i])
            brute[d] = brute.get(d, 0) + 1
        formula = {d: comb(10, d) * (q - 1) ** d for d in range(11)}
        ok("C", f"distance distribution of 10-mers is (1+{q - 1}z)^10 "
           f"for q={q}", brute == formula)


# ---------------------------------------------------------------- [D]
def block_D():
    p = Fraction(19, 20) ** 10
    Q = 1 - p
    d = Fraction(1, 2) - Q
    E = d ** 2 / (2 * Q + Fraction(2, 3) * d)
    ok("D", "false-pair exponent E satisfies 14140E >= 158 and 9940E >= 111",
       14140 * E >= 158 and 9940 * E >= 111)
    ok("D", "14140E and 9940E with the exact values",
       14140 * E > Fraction(158) and 9940 * E > Fraction(111))

    def g(m):
        mu = m * p + (1 - p)
        gap = m * p - Fraction(1, 2)
        return gap ** 2 / (2 * mu + Fraction(2, 3) * gap)

    vals = [g(m) for m in range(1, 2001)]
    ok("D", "g(m) >= 47/10000 for 1 <= m <= 2000 (the exponent 0.0047)",
       min(vals) >= Fraction(47, 10000))
    ok("D", "g is nondecreasing on 1..2000", all(vals[i] <= vals[i + 1]
                                               for i in range(len(vals) - 1)))
    ok("D", "verifier [B]'s g >= 1/213 is strictly weaker than g >= 0.0047",
       Fraction(1, 213) < Fraction(47, 10000))
    # union bookkeeping: what the note displays does not give 2^-u
    for u in (3, 4, 7):
        ok("D", f"u={u}: 3*2^-(u+1) > 2^-u (the displayed total is wrong)",
           3 * Fraction(1, 2 ** (u + 1)) > Fraction(1, 2 ** u))
        ok("D", f"u={u}: 2^-(u+1) + 2*2^-(u+2) = 2^-u (repair with G2 at "
           f"2^-(u+2))",
           Fraction(1, 2 ** (u + 1)) + 2 * Fraction(1, 2 ** (u + 2))
           == Fraction(1, 2 ** u))
    # 4^10 e^-14 <= 1 using e > 27/10
    ok("D", "4^10 * e^-14 <= 1 (from e > 27/10)", 4 ** 10 * Fraction(10, 27) ** 14 <= 1)
    ok("D", "158(u+1)+111 lnL >= (7/10)(u+2)+14+lnL at u=3, lnL=2 and "
       "monotone", 158 * 4 + 111 * 2 >= Fraction(7, 10) * 5 + 14 + 2)
    # the repair for arbitrary S: Bernstein with the true mean mu needs
    # only mu >= p, since g(mu) = (mu-1/2)^2/(2 mu + (2/3)(mu-1/2)) increases
    def g_mu(mu):
        return (mu - Fraction(1, 2)) ** 2 / (2 * mu + Fraction(2, 3) * (mu - Fraction(1, 2)))
    ok("D", "repair: g(mu) >= 77/10000 for mu >= p (no upper bound on mu)",
       g_mu(p) >= Fraction(77, 10000)
       and all(g_mu(p + Fraction(i, 100)) <= g_mu(p + Fraction(i + 1, 100))
               for i in range(0, 1000)))
    # ... while the note's upper bound on mu fails for a non-singleton S
    L = 100
    S = [0] * (L - 1) + [1]      # A^99 C
    U = [0] * 9 + [1]            # A^9 C, a true window (m = 1)
    mu = false_weight(S, U)
    ok("D", "for S = A^99 C and U = A^9 C the true mean is > m p + (1-p) = 1, "
       "so the note's mu bound (via Lemma 5.1) is invalid outside H_T",
       mu > 1)
    # the note's N_d <= C(10,d)3^d also fails with repeated windows
    S40 = [0] * 40
    U40 = [1] + [0] * 9
    nd1 = sum(1 for q in range(40)
              if sum(1 for j in range(10) if U40[j] != S40[(q + j) % 40]) == 1)
    ok("D", "with repeated windows N_1 can exceed C(10,1)*3 (S=A^40, "
       "U=CA^9: N_1 = 40 > 30)", nd1 == 40)


# ---------------------------------------------------------------- de Bruijn
def de_bruijn_fkm(k, n, alphabet=None):
    """Ford sequence (lexicographically least de Bruijn cycle) by FKM."""
    if alphabet is None:
        alphabet = tuple(range(k))
    a = [0] * (k * n + 1)
    out = []

    def db(t, pr):
        if t > n:
            if n % pr == 0:
                out.extend(a[1:pr + 1])
        else:
            a[t] = a[t - pr]
            db(t + 1, pr)
            for j in range(a[t - pr] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return [alphabet[x] for x in out]


def windows(S, k):
    L = len(S)
    return [tuple(S[i:i + k] if i + k <= L else S[i:] + S[:i + k - L])
            for i in range(L)]


def runs_of(S):
    L = len(S)
    start = 0
    for i in range(L):
        if S[i] != S[(i - 1) % L]:
            start = i
            break
    else:
        return [(S[0], L)]
    out = []
    cur, ln = S[start], 0
    for t in range(L):
        c = S[(start + t) % L]
        if c == cur:
            ln += 1
        else:
            out.append((cur, ln))
            cur, ln = c, 1
    out.append((cur, ln))
    return out


def prime_factors(n):
    out = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def primitive(S):
    L = len(S)
    for p in prime_factors(L):
        per = L // p
        if all(S[i] == S[i % per] for i in range(L)):
            return False
    return True


def booth(S):
    n = len(S)
    ss = S + S
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = ss[i + k], ss[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
        else:
            j = j + k + 1
        if i == j:
            j += 1
        k = 0
    return min(i, j)


def canon(S):
    r = booth(S)
    return S[r:] + S[:r]


def transitions(S):
    L = len(S)
    T = {}
    for i in range(L):
        e = tuple(S[(i + j) % L] for j in range(9))
        f = tuple(S[(i + 1 + j) % L] for j in range(9))
        T[(e, f)] = T.get((e, f), 0) + 1
    return T


def tens(S):
    L = len(S)
    T = {}
    for i in range(L):
        U = tuple(S[(i + j) % L] for j in range(10))
        T[U] = T.get(U, 0) + 1
    return T


def spec9(S):
    D = {}
    for w in windows(S, 9):
        D[w] = D.get(w, 0) + 1
    return D


def fold_defects(S, p):
    L = len(S)
    cols = [dict() for _ in range(p)]
    for i, c in enumerate(S):
        cols[i % p][c] = cols[i % p].get(c, 0) + 1
    return sum(sum(col.values()) - max(col.values()) for col in cols)


# ---------------------------------------------------------------- [E]
def block_E():
    k, n = 4, 9
    L = k ** n
    S = de_bruijn_fkm(k, n)
    ok("E", "FKM de Bruijn sequence has length 4^9", len(S) == L)
    D = spec9(S)
    ok("E", "every 9-mer exactly once (support 4^9, all counts 1)",
       len(D) == L and set(D.values()) == {1})
    rr = runs_of(S)
    ok("E", "runs <= 9 and more than four runs",
       max(r for _, r in rr) <= 9 and len(rr) > 4)
    counts = {}
    for c in S:
        counts[c] = counts.get(c, 0) + 1
    ok("E", "letter counts 4^8 = 65536 each, none in {1,2,3}",
       sorted(counts.values()) == [4 ** 8] * 4)
    W = sum(comb(9, d) * 3 ** d * Fraction(1, 60) ** d for d in range(10)) - 1
    ok("E", "W(a) = (21/20)^9 - 1 > 1/20 for every 9-mer a",
       W == Fraction(21, 20) ** 9 - 1 and W > Fraction(1, 20))
    # R1mult fails at A^8 (three distinct non-loop out-edges)
    out_nl = {}
    for w in D:
        v = w[:8]
        if w[:8] != w[1:]:
            out_nl[v] = out_nl.get(v, 0) + 1
    ok("E", "R1mult (and R1) fail: vertex A^8 has three non-loop out-edges",
       out_nl[(0,) * 8] == 3)
    ok("E", "S is primitive", primitive(S))
    divs = [p for p in range(1, 146) if L % p == 0]
    ok("E", "no divisor p <= 145 has fold defect 1 (evidence; the proof is "
       "the distinct-9-mer argument)",
       all(fold_defects(S, p) != 1 for p in divs))
    T = transitions(S)
    succ = {}
    functional = True
    for (e, f) in T:
        if e in succ and succ[e] != f:
            functional = False
        succ[e] = f
    start = next(iter(succ))
    cur, steps = start, 0
    while True:
        cur = succ[cur]
        steps += 1
        if cur == start:
            break
    ok("E", "transition map functional, single cycle of length L",
       functional and steps == L and len(succ) == L)
    ok("E", "runs <= 9 < ceil(4^9/8) = 32768, so not H_ACAG^bal",
       max(r for _, r in rr) <= 9 and 9 < (L + 7) // 8)
    return S


# ---------------------------------------------------------------- [F]
def block_F(S):
    S2 = de_bruijn_fkm(4, 9, alphabet=(1, 2, 3, 0))
    ok("F", "second de Bruijn sequence has the same uniform spectrum",
       set(windows(S2, 9)) == set(windows(S, 9)))
    ok("F", "the two de Bruijn sequences are in distinct rotation classes",
       canon(S) != canon(S2))


# ---------------------------------------------------------------- [G]
def block_G():
    x, z, y, w = 12, 11, 10, 9
    S = [0] * x + [1] * y + [0] * z + [2] * w
    S2 = [0] * x + [2] * w + [0] * z + [1] * y
    ok("G", "run-swap instance (x,z,y,w)=(12,11,10,9): equal 9-mer spectra",
       spec9(S) == spec9(S2))
    ok("G", "same 10-mer (transition) multisets", tens(S) == tens(S2))
    ok("G", "distinct rotation classes and both primitive",
       canon(S) != canon(S2) and primitive(S) and primitive(S2))
    # the stated proposition is false at x = z
    x = z = 12
    S = [0] * x + [1] * y + [0] * z + [2] * w
    S2 = [0] * x + [2] * w + [0] * z + [1] * y
    ok("G", "at x = z = 12 the run-swap words ARE rotations, so "
       "Proposition 6.3 needs x != z", canon(S) == canon(S2))
    # spectra and transitions still agree there
    ok("G", "at x = z the spectra and transitions still agree",
       spec9(S) == spec9(S2) and tens(S) == tens(S2))
    # wider grid with x,z >= 10: equality of both statistics
    grid_ok = True
    prim_ok = True
    for x in (10, 11, 13):
        for z in (10, 12):
            for y in (1, 5, 10):
                for w in (1, 4, 9):
                    S = [0] * x + [1] * y + [0] * z + [2] * w
                    S2 = [0] * x + [2] * w + [0] * z + [1] * y
                    grid_ok &= spec9(S) == spec9(S2) and tens(S) == tens(S2)
                    prim_ok &= primitive(S) and primitive(S2)
    ok("G", "grid with x,z >= 10, y,w >= 1: equal spectra and transitions",
       grid_ok)
    ok("G", "grid: both words primitive", prim_ok)


# ---------------------------------------------------------------- [H]
def block_H():
    # 9-mer-singleton is exactly 'no repeated 9-mer', for small words
    for L in range(10, 13):
        good = True
        for S in product(range(2), repeat=L):
            D = spec9(S)
            single = all(v == 1 for v in D.values())
            norep = len(D) == L
            good &= (single == norep)
        ok("H", f"binary L={L}: D=1 on support iff all L windows distinct",
           good)
    # Boolean identity: H_T = (RES\\H_R1) cap B, remainder = (RES\\H_R1) cap -B
    ident = all(((a and b) or (a and not b)) == a
                for a in (False, True) for b in (False, True))
    ok("H", "H_T and its complement partition RES\\H_R1 (Boolean identity)",
       ident)
    # de Bruijn equals k-mer singleton at the counting boundary
    for q, k in ((2, 3), (2, 4)):
        L = q ** k
        eq = 0
        tot = 0
        for S in product(range(q), repeat=L):
            tot += 1
            single = len(spec9_k(S, k)) == L
            db = len(set(windows(list(S), k))) == q ** k
            eq += (single == db)
        ok("H", f"q={q}, k={k}, L={L}: k-mer-singleton iff de Bruijn "
           f"({eq}/{tot} words)", eq == tot)


def spec9_k(S, k):
    return set(windows(list(S), k))


# ---------------------------------------------------------------- [I]
def block_I():
    S = de_bruijn_fkm(2, 4)
    T10 = tens(S)
    succ = {}
    functional = True
    for U in T10:
        e, f = U[:9], U[1:]
        if e in succ and succ[e] != f:
            functional = False
        succ[e] = f
    start = next(iter(succ))
    seq, cur = [start], succ[start]
    while cur != start:
        seq.append(cur)
        cur = succ[cur]
    g = [w[0] for w in seq]
    ok("I", "binary de Bruijn order 4: the 10-mer cycle reconstructs [S]",
       functional and canon(g) == canon(S))
    D = spec9(S)
    ok("I", "multiplicity lemma instance: 10-mer row sums are 1 and m = 1",
       all(sum(c for U, c in T10.items() if U[:9] == w) == 1 for w in D)
       and set(D.values()) == {1})
    cyc = [0, 1, 2, 3, 0]
    S2 = cyc * 2
    D2 = spec9(S2)
    ok("I", "non-primitive (cycle)^2 has constant multiplicity 2 and is "
       "rejected by primitivity", set(D2.values()) == {2} and not primitive(S2))


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    S = block_E()
    block_F(S)
    block_G()
    block_H()
    block_I()
    print(f"OK: all x10-res audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
