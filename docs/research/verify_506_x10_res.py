#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-res-506.md (with repairs F1-F15).

Standard library and fractions only. Exact integer/Fraction arithmetic,
no randomness, no floating point in any decision. Finite checks are
evidence for the parametric statements of the note; they are not proofs.

Blocks:
  [A] ln 2 and e brackets, ln L >= 2 for L >= 10, a rigorous rational
      bracket for ln L (used by [B])
  [B] constants of Lemma T13 and Theorems R13-C / R13-S, on a grid of L:
      T13(i), (ii), (iii); the F4 proof chain; the union bookkeeping of
      F2 and the mean-free concentration of F3; the F7 gap bracket
  [C] Lemma 5.1: the general statement is false (F1 counterexample); it
      holds for 9-mer-singleton S; the N_1 line; the distance polynomial
  [D] the prefer-max de Bruijn sequence of order 9 on 4 letters
  [E] a second de Bruijn sequence with the same spectrum, other rotation
  [F] toy transition reconstruction, primitivity, out13 logic
  [G] the run-swap example: equal 9-mer spectra and transitions; x != z
      is needed (F5: at x = z the words are rotations)
  [H] the multiplicity lemma on a small de Bruijn word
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
def ln2_bracket(K):
    """ln 2 = sum_{k>=1} 1/(k 2^k): partial sum and upper bound."""
    lo = sum(Fraction(1, k * 2 ** k) for k in range(1, K + 1))
    # tail <= sum_{k>K} 2^-k / (K+1) = 2^-K /(K+1)
    tail = Fraction(1, (K + 1) * 2 ** K)
    return lo, lo + tail


def e_bracket(K):
    lo = sum(Fraction(1, fact(k)) for k in range(K + 1))
    # tail = sum_{j>=1} 1/(K+j)! <= (1/K!) sum_j (1/(K+1))^j = (1/K!)/K
    tail = Fraction(1, fact(K) * K)
    return lo, lo + tail


SCALE = 2 ** 48


def ln_bounds(L):
    """Rigorous rational bracket for ln L, L >= 2 (denominator SCALE).

    ln(1+1/k) = 2 atanh(1/(2k+1)); with m = 2k+1 the two-term lower bound is
    2/m + 2/(3 m^3) and the remainder is at most (2/7) m^-7 / (1 - m^-2)
    <= (9/28) m^-7. Summing k = 1..L-1, sum_{odd m>=3} m^-7 < 1/2000, so the
    tail is below 1/500; fixed-point rounding is directed and costs < L/SCALE.
    """
    lo = 0
    hi = 0
    for k in range(1, L):
        m = 2 * k + 1
        num = SCALE * (6 * m * m + 2)
        den = 3 * m * m * m
        lo += num // den
        hi += -((-num) // den)  # ceil
    return Fraction(lo, SCALE), Fraction(hi, SCALE) + Fraction(L, SCALE) + Fraction(1, 500)


def ln_partial(L, terms=40):
    """High-precision Fraction partial sum of ln L = sum_k 2 atanh(1/(2k+1))."""
    val = Fraction(0)
    for k in range(1, L):
        m = 2 * k + 1
        for j in range(terms):
            val += 2 * Fraction(1, m) ** (2 * j + 1) / (2 * j + 1)
    return val


def block_A():
    lo, hi = ln2_bracket(24)
    ok("A", "69/100 < ln 2 by exact partial sum",
       Fraction(69, 100) < lo)
    ok("A", "ln 2 < 7/10 by exact partial sum + geometric tail", hi < Fraction(7, 10))
    elo, ehi = e_bracket(12)
    ok("A", "27/10 < e < 68/25 by exact partial sum + tail",
       Fraction(27, 10) < elo and ehi < Fraction(68, 25))
    ok("A", "e^2 < (68/25)^2 < 10, so 10 > e^2 and ln L >= 2 for L >= 10",
       Fraction(68, 25) ** 2 < 10 and 10 > Fraction(68, 25) ** 2)
    for L in (10, 100, 1024):
        loL, hiL = ln_bounds(L)
        direct = ln_partial(L)
        ok("A", f"ln bracket for L={L} contains the direct atanh evaluation",
           loL <= direct <= hiL)
    return lo, hi


# ---------------------------------------------------------------- [B]
def T(u, L):
    b = (L - 1).bit_length()  # ceil(log2 L) for L >= 1
    return 14140 * L * (u + 1) + 9940 * L * b


def block_B(ln2_lo, ln2_hi):
    # T <= 28000 L (u + ln L): 14140 <= 13860 u + 8120 ln L at u>=3, lnL>=2
    ok("B", "14140 <= 13860*3 + 8120*2, so T <= 28000 L(u+lnL) linearly",
       14140 <= 13860 * 3 + 8120 * 2)
    ok("B", "28000 * 10^8 <= 3 * 10^12", 28000 * 10 ** 8 <= 3 * 10 ** 12)
    ok("B", "3 * 10^12 * 10^-8 = 30000 >= 28000",
       3 * 10 ** 12 // 10 ** 8 * 1 >= 28000)

    # Lemma T13 on a grid, with the rigorous ln bracket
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
    ok("B", f"Lemma T13(i) ln L <= (7/10) b and b >= ln L on the grid "
       f"({len(grid)} values of L)", fail_i == 0)
    ok("B", "Lemma T13(ii) T <= 28000 L(u+ln L) on the grid", fail_ii == 0)
    ok("B", "Lemma T13(iii) T >= 14000 L(u+1+ln L) on the grid", fail_iii == 0)
    # F4: the written intermediate 9800 ln L is below the goal ...
    L, u = 10, 3
    lo, hi = ln_bounds(L)
    ok("B", "the written middle term 14000(u+1)+9800 ln L is BELOW "
       "14000(u+1+ln L) (proof slip F4)",
       14000 * (u + 1) + 9800 * lo < 14000 * (u + 1 + lo))
    # ... while the b-based chain works
    ok("B", "the b-based chain works: 9800 b >= 14000 ln L on the grid",
       all(9800 * (L - 1).bit_length() >= 14000 * ln_bounds(L)[1]
           for L in grid))

    # true-pair lower tail
    p = Fraction(19, 20) ** 10
    gap = p - Fraction(1, 2)
    ok("B", "p - 1/2 > 0 (the gap is positive)", gap > 0)
    ok("B", "F7: the old bound gap >= 0.099 is FALSE; the gap is > 0.0987",
       gap < Fraction(99, 1000) and gap > Fraction(987, 10000))
    # old (H_T-only) mean upper bound: coefficient g_old = gap^2/(2+(2/3)gap)
    g_old = gap ** 2 / (2 + Fraction(2, 3) * gap)
    ok("B", "the true-pair exponent coefficient g_old >= 47/10000 (F6a: "
       "not merely >= 1/213)", g_old >= Fraction(47, 10000))
    ok("B", "1/213 is strictly weaker than 47/10000",
       Fraction(1, 213) < Fraction(47, 10000))
    # repaired mean-free coefficient g(mu) at mu = p (F3)
    def g_mu(mu):
        return ((mu - Fraction(1, 2)) ** 2
                / (2 * mu + Fraction(2, 3) * (mu - Fraction(1, 2))))
    ok("B", "F3: g(mu) >= 77/10000 for mu >= p, no upper bound on the mean",
       g_mu(p) >= Fraction(77, 10000)
       and all(g_mu(p + Fraction(i, 100)) <= g_mu(p + Fraction(i + 1, 100))
               for i in range(0, 1000)))
    # F3 counterexample: the old mean upper bound fails outside H_T
    S100 = [0] * 99 + [1]      # A^99 C
    U100 = [0] * 9 + [1]       # A^9 C, a true window (m = 1)
    mu100 = false_weight(S100, U100)
    ok("B", "F3: for S = A^99 C and U = A^9 C (m = 1) the true mean is > 1 = "
       "m p + (1-p), so the old mu bound is invalid outside H_T", mu100 > 1)
    ok("B", "F3: that mean is exactly 3957170188553/2560000000000",
       mu100 == Fraction(3957170188553, 2560000000000))

    # false-pair exponent
    Q = 1 - Fraction(19, 20) ** 10
    d = Fraction(1, 2) - Q
    E = d ** 2 / (2 * Q + Fraction(2, 3) * d)
    ok("B", "Q < 1/2 and d = 1/2 - Q > 0", Q < Fraction(1, 2) and d > 0)
    ok("B", "14140 E >= 158 and 9940 E >= 111", 14140 * E >= 158 and 9940 * E >= 111)
    ok("B", "158(u+1) + 111 lnL >= ln2 (u+2) + 14 + lnL for u>=3, lnL>=2",
       158 * 4 + 111 * 2 >= Fraction(7, 10) * 5 + 14 + 2)
    ok("B", "4^10 e^-14 <= 1 from e > 27/10",
       4 ** 10 * Fraction(10, 27) ** 14 <= 1)

    # F2 union bookkeeping: the displayed three equal terms do not give 2^-u
    for u in (3, 4, 7):
        ok("B", f"u={u}: 3*2^-(u+1) > 2^-u (the old displayed total is wrong)",
           3 * Fraction(1, 2 ** (u + 1)) > Fraction(1, 2 ** u))
        ok("B", f"u={u}: 2^-(u+1) + 2*2^-(u+2) = 2^-u (repaired total)",
           Fraction(1, 2 ** (u + 1)) + 2 * Fraction(1, 2 ** (u + 2))
           == Fraction(1, 2 ** u))
    # G2 union after F2: exponent >= (47/10000)(n/L), n/L >= 14140(u+1)+9940 ln L
    c1 = Fraction(47, 10000) * 14140
    c2 = Fraction(47, 10000) * 9940
    ok("B", "F2: the G2 exponent coefficients are 66.458(u+1) + 46.718 ln L",
       c1 == Fraction(66458, 1000) and c2 == Fraction(46718, 1000))
    ok("B", "F2: 66.458*4 >= (7/10)*5, so the G2 union is <= 2^-(u+2) for "
       "u >= 3, L >= 2", c1 * 4 >= Fraction(7, 10) * 5)
    # R13-S union after F3: exponent >= (77/10000)(n/L), n/L >= 9940 ln L
    c3 = Fraction(77, 10000) * 9940
    ok("B", "F3: the R13-S exponent coefficient is 76.538 ln L",
       c3 == Fraction(76538, 1000))
    ok("B", "F3: 76.538*ln L >= (u+1) ln 2 at L >= 2, u >= 3 (ln L >= 69/100)",
       c3 * Fraction(69, 100) >= 4 * Fraction(7, 10))
    return Q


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


def block_C(Q):
    ok("C", "Lemma 5.1 exact false-match bound Q = 1-(19/20)^10 < 1/2",
       Q < Fraction(1, 2))
    ok("C", "Q > 0.4 (recorded numeric bracket)", Q > Fraction(4, 10))
    # F1: the general statement (no distinctness) is FALSE
    L = 40
    S = [0] * L          # A^40
    U = [1] + [0] * 9     # C A^9
    fw = false_weight(S, U)
    ok("C", "F1: Lemma 5.1 without distinctness is FALSE: S=A^40, U=CA^9 "
       "gives FW > 1-(19/20)^10", fw > Q)
    ok("C", "F1: the counterexample FW is exactly L*(19/20)^9*(1/60)",
       fw == L * Fraction(19, 20) ** 9 * Fraction(1, 60))
    nd1 = sum(1 for q in range(L)
              if sum(1 for j in range(10) if U[j] != S[(q + j) % L]) == 1)
    ok("C", "F1: with repeated windows N_1 exceeds C(10,1)*3 "
       "(S=A^40, U=CA^9: N_1 = 40 > 30)", nd1 == 40)
    # the repaired hypothesis: 9-mer-singleton S (binary de Bruijn order 4)
    S16 = de_bruijn_greedy(2, 4, prefer_max=True)
    win = {tuple(S16[i:i + 10] if i + 10 <= 16 else S16[i:] + S16[:i + 10 - 16])
           for i in range(16)}
    worst = Fraction(0)
    for U in product(range(2), repeat=10):
        if U in win:
            continue
        worst = max(worst, false_weight(S16, U))
    ok("C", "F1: for a 9-mer-singleton S every non-window U has FW <= Q "
       "(brute force, binary de Bruijn order 4)", worst <= Q)
    # distance distribution of 10-mers
    for q in (2, 3):
        formula = {d: comb(10, d) * (q - 1) ** d for d in range(11)}
        W0 = tuple([0] * 10)
        brute = {}
        for U in product(range(q), repeat=10):
            dd = sum(1 for i in range(10) if U[i] != W0[i])
            brute[dd] = brute.get(dd, 0) + 1
        ok("C", f"distance distribution of 10-mers matches (1+{q - 1}z)^10 for q={q}",
           brute == formula)


# ---------------------------------------------------------------- [D]
def de_bruijn_greedy(k, n, prefer_max=True):
    seen = set()
    start = (0,) * n
    seen.add(start)
    seq = list(start)
    total = k ** n
    while len(seen) < total:
        for c in (range(k - 1, -1, -1) if prefer_max else range(k)):
            w = tuple(seq[-(n - 1):]) + (c,) if n > 1 else (c,)
            if w not in seen:
                seen.add(w)
                seq.append(c)
                break
    return seq[:total]


def windows(S, k):
    L = len(S)
    return [tuple(S[i:i + k] if i + k <= L else S[i:] + S[:i + k - L])
            for i in range(L)]


def runs_of(S):
    L = len(S)
    # find a boundary
    start = 0
    for i in range(L):
        if S[i] != S[(i - 1) % L]:
            start = i
            break
    else:
        return [(S[0], L)]
    out = []
    cur = S[start]
    ln = 0
    for t in range(L):
        c = S[(start + t) % L]
        if c == cur:
            ln += 1
        else:
            out.append((cur, ln))
            cur = c
            ln = 1
    out.append((cur, ln))
    return out


def primitive(S):
    L = len(S)
    # enough to check periods L/p for prime p | L
    n = L
    primes = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            primes.add(d)
            n //= d
        d += 1
    if n > 1:
        primes.add(n)
    for p in primes:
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
        e = tuple(S[i:i + 9] if i + 9 <= L else S[i:] + S[:i + 9 - L])
        j = (i + 1) % L
        f = tuple(S[j:j + 9] if j + 9 <= L else S[j:] + S[:j + 9 - L])
        T[(e, f)] = T.get((e, f), 0) + 1
    return T


def tens(S):
    """Cyclic 10-mer multiset of S (equivalently the consecutive 9-mer pairs)."""
    L = len(S)
    T = {}
    for i in range(L):
        U = tuple(S[i:i + 10] if i + 10 <= L else S[i:] + S[:i + 10 - L])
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
    defect = 0
    for col in cols:
        tot = sum(col.values())
        defect += tot - max(col.values())
    return defect


def divisors(L):
    return [d for d in range(1, L + 1) if L % d == 0]


def block_D():
    k, n = 4, 9
    L = k ** n
    S = de_bruijn_greedy(k, n, prefer_max=True)
    ok("D", "prefer-max de Bruijn length is 4^9", len(S) == L)
    W = windows(S, 9)
    ok("D", "every 9-mer occurs exactly once (support size 4^9, no repeats)",
       len(set(W)) == L and len(W) == L)
    rr = runs_of(S)
    ok("D", "all run lengths <= 9 and more than four runs",
       max(l for _, l in rr) <= 9 and len(rr) > 4)
    counts = {}
    for c in S:
        counts[c] = counts.get(c, 0) + 1
    ok("D", "letter counts are 4^8 = 65536 each",
       sorted(counts.values()) == [4 ** 8] * 4)
    # W(a) = sum over the full support: (1+3/60)^9 - 1
    Wa = Fraction(0)
    for dd in range(10):
        Wa += comb(9, dd) * 3 ** dd * Fraction(1, 60) ** dd
    Wa -= 1
    ok("D", "W(a) = (21/20)^9 - 1 > 1/20 for every 9-mer a (support is full)",
       Wa == Fraction(21, 20) ** 9 - 1 and Wa > Fraction(1, 20))
    # R1mult fails
    out_nl = {}
    for w in W:
        v = w[:8]
        if w[:8] != w[1:]:
            out_nl[v] = out_nl.get(v, 0) + 1
    ok("D", "R1mult fails: vertex A^8 has three non-loop out-edges",
       out_nl[(0,) * 8] == 3 and max(out_nl.values()) > 1)
    ok("D", "S is primitive", primitive(S))
    # NP1-home fold evidence (the proof is the distinct-9-mer argument)
    bad = [p for p in divisors(L) if p <= 145 and fold_defects(S, p) == 1]
    ok("D", "no divisor p <= 145 has fold defect 1 (evidence; proof by 9-mer distinctness)",
       bad == [])
    # transitions
    T = transitions(S)
    succ = {}
    functional = True
    for (e, f), cnt in T.items():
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
    ok("D", "transition map is functional and a single cycle of length L",
       functional and steps == L and len(succ) == L)
    ok("D", "all runs <= 9 < ceil(L/8), so S is not H_ACAG^bal",
       max(l for _, l in rr) <= 9 and 9 < (L + 7) // 8)
    return S


def block_E(S):
    k, n = 4, 9
    # a second de Bruijn sequence: relabel the prefer-max one (still every
    # 9-mer exactly once)
    S2 = [(c + 1) % k for c in S]
    ok("E", "relabelled de Bruijn sequence has the same 9-mer spectrum",
       set(windows(S2, 9)) == set(windows(S, 9)))
    ok("E", "the two de Bruijn sequences are not rotations (Booth)",
       canon(S) != canon(S2) and S != S2)


# ---------------------------------------------------------------- [F]
def reconstruct_from_T(T):
    succ = {e: f for (e, f) in T}
    start = next(iter(succ))
    seq = [start]
    cur = succ[start]
    while cur != start:
        seq.append(cur)
        cur = succ[cur]
    return seq


def block_F():
    S = de_bruijn_greedy(2, 4, prefer_max=True)  # length 16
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
    ok("F", "binary de Bruijn order 4: 10-mer cycle reconstructs [S]",
       functional and canon(tuple(g)) == canon(tuple(S)))
    # non-primitive functional word (cycle)^2
    cyc = "ACGTA"
    S2 = cyc * 2
    D2 = spec9(S2)
    ok("F", "non-primitive (cycle)^2 has constant 9-mer multiplicity 2",
       set(D2.values()) == {2})
    succ2 = {}
    for U in tens(S2):
        succ2[U[:9]] = U[1:]
    start = next(iter(succ2))
    steps, cur = 0, start
    while True:
        cur = succ2[cur]
        steps += 1
        if cur == start:
            break
    ok("F", "its transition cycle is the 5-cycle, and primitivity rejects the 10-letter word",
       steps == 5 and not primitive(S2) and primitive(cyc))
    # out13 logic on the exact 10-mer support of the de Bruijn order 4
    F = set(T10.keys())
    supp = set(spec9(S).keys())
    succ3 = {}
    good = True
    for e in supp:
        fs = {U[1:] for U in F if U[:9] == e}
        if len(fs) != 1:
            good = False
            break
        succ3[e] = fs.pop()
    ok("F", "out13 logic on exact counts: every 9-mer has one successor", good)


# ---------------------------------------------------------------- [G]
def block_G():
    x, z, y, w = 12, 11, 10, 9
    S = "A" * x + "C" * y + "A" * z + "G" * w
    S2 = "A" * x + "G" * w + "A" * z + "C" * y
    ok("G", "run-swap instance (x != z): equal 9-mer spectra", spec9(S) == spec9(S2))
    ok("G", "run-swap instance (x != z): equal 10-mer multisets (transition multisets)",
       tens(S) == tens(S2))
    ok("G", "run-swap instance (x != z): not rotations, both primitive",
       canon(S) != canon(S2) and primitive(S) and primitive(S2))
    # F5: at x = z the words ARE rotations
    x = z = 12
    S = "A" * x + "C" * y + "A" * z + "G" * w
    S2 = "A" * x + "G" * w + "A" * z + "C" * y
    ok("G", "F5: at x = z = 12 the run-swap words ARE rotations, so "
       "Proposition 6.3 needs x != z", canon(S) == canon(S2))
    ok("G", "F5: at x = z the spectra and transitions still agree",
       spec9(S) == spec9(S2) and tens(S) == tens(S2))
    # parametric grid with x != z
    grid_ok = True
    prim_ok = True
    for x in (10, 11, 13):
        for z in (10, 12):
            if x == z:
                continue
            for y in (1, 5, 10):
                for w in (1, 4, 9):
                    S = "A" * x + "C" * y + "A" * z + "G" * w
                    S2 = "A" * x + "G" * w + "A" * z + "C" * y
                    grid_ok &= spec9(S) == spec9(S2) and tens(S) == tens(S2)
                    prim_ok &= primitive(S) and primitive(S2)
    ok("G", "grid with x != z, x,z >= 10, y,w >= 1: equal spectra and transitions",
       grid_ok)
    ok("G", "grid with x != z: both words primitive", prim_ok)


# ---------------------------------------------------------------- [H]
def block_H():
    S = de_bruijn_greedy(2, 4, prefer_max=True)
    T10 = tens(S)
    D = spec9(S)
    ok("H", "de Bruijn order 4 is 9-mer-singleton: 10-mer row sums are 1",
       all(sum(c for U, c in T10.items() if U[:9] == w) == 1 for w in D))
    ok("H", "so m = 1 around the transition cycle", set(D.values()) == {1})
    # H_T and its complement partition RES \ H_R1
    ident = all(((a and b) or (a and not b)) == a
                for a in (False, True) for b in (False, True))
    ok("H", "H_T and its complement partition RES\\H_R1 (Boolean identity)", ident)
    # 9-mer-singleton is exactly 'no repeated 9-mer' for small words
    for L in (10, 11):
        good = True
        for S in product(range(2), repeat=L):
            D = spec9(S)
            good &= (all(v == 1 for v in D.values()) == (len(D) == L))
        ok("H", f"binary L={L}: D=1 on support iff all L windows distinct", good)


def main():
    ln2_lo, ln2_hi = block_A()
    Q = block_B(ln2_lo, ln2_hi)
    block_C(Q)
    S = block_D()
    block_E(S)
    block_F()
    block_G()
    block_H()
    print(f"OK: all x10-res checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
