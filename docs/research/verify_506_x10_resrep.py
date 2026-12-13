#!/usr/bin/env python3
"""Exact finite checks for x10-resrep-506.md (session 50, #506 milestone 2).

Standard library and fractions.Fraction only.  Exact integer / Fraction
arithmetic in every decision; no randomness; no floating point.

Sections
  [A] rigorous rational brackets for ln 2 and ln L, self-tested against
      exact integer power comparisons;
  [B] the constant arithmetic of the two theorems: p_k, Q_k, the Bernstein
      coefficients, the analytic (for-all-u,L) coefficient comparison of the
      four union-bound inequalities at the gate
      T(u,L) = 14140 L (u+1) + 9940 L ceil(log2 L), and the K14 clause
      (1-(19/20)^k < 1/2 exactly for k <= 13);
  [C] the exact combinatorial core of the (P-sound) proof (the propagation
      lemma) by brute force at a small analogue k = 1,2,3, with the two
      sharpness counterexamples that show the 11-mer support check and the
      distinctness check on g are both necessary;
  [D] the relations between H_T, H^(10) and "repeated 9-mers with distinct
      successor letters", plus the literal small example A^9 C A^9 G;
  [E] the de Bruijn sequence of order 10 at L = 4^10: every 10-mer once,
      every 9-mer 4 times (so a repeated 9-mer), primitive, uniform letter
      counts, W(a) > 1/20 computed exactly for a = A^9 (the spectrum is
      uniform, so the value is the same for every anchor), R1mult failure,
      runs <= 10;
  [F] the run-swap pair: equal 9- and 10-mer spectra, not rotations, and
      repeated 10-mers (so it is outside H^(10));
  [G] the R14 restriction witness: a deterministic length-400 word in
      A_dag (primitive, 9-mer-singleton, 10-window-distinct, unique anchor
      with W <= 1/20) that is on the right of the unrepaired identity and
      not on the left.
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


def support(w, k):
    return set(windows(w, k))


def is_primitive(w):
    L = len(w)
    return all(w != w[:d] * (L // d) for d in range(1, L) if L % d == 0)


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def main():
    # ---- [A] ln brackets
    ln2lo, ln2hi = ln2_bracket(30)
    check("[A] 69/100 < ln 2 by exact partial sum", Fraction(69, 100) < ln2lo)
    check("[A] ln 2 < 7/10 by exact partial sum + geometric tail", ln2hi < Fraction(7, 10))
    # e bracket: e = sum 1/j! with tail bound
    e_lo = Fraction(0)
    fact = 1
    for j in range(0, 30):
        if j:
            fact *= j
        e_lo += Fraction(1, fact)
    fact *= 30
    e_hi = e_lo + Fraction(2, fact)  # tail <= (1/30!) sum 1/31^i < 2/30!
    check("[A] 27/10 < e < 68/25 by exact partial sum + tail",
          Fraction(27, 10) < e_lo and e_hi < Fraction(68, 25))
    check("[A] e^2 < (68/25)^2 < 10, so ln L >= 2 for L >= 10",
          Fraction(68, 25) ** 2 < 10)
    for L in (10, 16, 100, 400, 402, 1000, 4096, 262144, 4 ** 10, 10 ** 6, 10 ** 12):
        lo, hi = ln_bracket(L, ln2lo, ln2hi)
        e = L.bit_length() - 1
        # exact integer self-test: 2^e <= L < 2^(e+1)
        check(f"[A] ln bracket for L={L}: 2^{e} <= L < 2^{e + 1}",
              2 ** e <= L < 2 ** (e + 1))
        check(f"[A] ln bracket for L={L} is positive and tight", 0 < lo <= hi and hi - lo < Fraction(1, 10 ** 20))

    mark("A")

    # ---- [B] constants
    x0 = Fraction(19, 20)
    y0 = Fraction(1, 60)
    p10 = x0 ** 10
    p11 = x0 ** 11
    Q10 = 1 - p10
    Q11 = 1 - p11
    d10 = Fraction(1, 2) - Q10
    d11 = Fraction(1, 2) - Q11
    E10 = d10 ** 2 / (2 * Q10 + Fraction(2, 3) * d10)
    E11 = d11 ** 2 / (2 * Q11 + Fraction(2, 3) * d11)

    def g(mu):
        return (mu - Fraction(1, 2)) ** 2 / (2 * mu + Fraction(2, 3) * (mu - Fraction(1, 2)))

    check("[B] p10 > 1/2 and p11 > 1/2 (true k-mers are more likely than not)",
          p10 > Fraction(1, 2) and p11 > Fraction(1, 2))
    check("[B] Q10 = 1-(19/20)^10 < 1/2", Q10 < Fraction(1, 2))
    check("[B] Q11 = 1-(19/20)^11 < 1/2", Q11 < Fraction(1, 2))
    check("[B] Q10 > 0.4 (recorded numeric bracket)", Q10 > Fraction(2, 5))
    # g increasing on the grid mu >= p10: g(mu') >= g(mu) for consecutive grid points
    grid = [p10 + Fraction(i, 100) for i in range(0, 50)] + [Fraction(i, 2) for i in range(1, 10)] + [Fraction(10)]
    grid = sorted(set(grid))
    check("[B] g is increasing on the checked grid mu >= p10",
          all(g(mu) >= g(p10) for mu in grid if mu >= p10)
          and all(g(grid[i]) <= g(grid[i + 1]) for i in range(len(grid) - 1) if grid[i] >= p10))
    check("[B] g(p10) >= 47/10000", g(p10) >= Fraction(47, 10000))
    check("[B] g(p11) >= 39/10000", g(p11) >= Fraction(39, 10000))
    check("[B] the F7 gap bracket 0.0987 < p10-1/2 < 0.099",
          Fraction(987, 10000) < p10 - Fraction(1, 2) < Fraction(99, 1000))

    for L in (10, 16, 100, 400, 402, 1000, 4096, 262144, 4 ** 9, 4 ** 10, 10 ** 6, 10 ** 12):
        b = (L - 1).bit_length()  # ceil(log2 L) for L >= 1
        loL, hiL = ln_bracket(L, ln2lo, ln2hi)
        for u in (3, 4, 5, 10):
            T = 14140 * L * (u + 1) + 9940 * L * b
            TL = Fraction(T, L)
            # T >= 14000 L (u+1+ln L)  (Lemma T13(iii))
            check(f"[B] T >= 14000 L (u+1+ln L) at L={L}, u={u}",
                  14000 * (u + 1 + hiL) <= TL)
            # T <= 28000 L (u+ln L)  (Lemma T13(ii) style)
            check(f"[B] T <= 28000 L (u+ln L) at L={L}, u={u}",
                  TL <= 28000 * (u + loL))
            rhs_common = ln2hi * (u + 3)
            # true 10-mer: union over L windows
            check(f"[B] true 10-mer exponent at L={L}, u={u}",
                  TL * g(p10) >= rhs_common + hiL)
            # true 11-mer
            check(f"[B] true 11-mer exponent at L={L}, u={u}",
                  TL * g(p11) >= rhs_common + hiL)
            # false 10-mer: union over 4^10 L
            check(f"[B] false 10-mer exponent at L={L}, u={u}",
                  TL * E10 >= rhs_common + 10 * 2 * ln2hi + hiL)
            # false 11-mer: union over 4^11 L
            check(f"[B] false 11-mer exponent at L={L}, u={u}",
                  TL * E11 >= rhs_common + 11 * 2 * ln2hi + hiL)
    # the level-k limitation: at level k the branch counts k- and (k+1)-mers
    p12 = x0 ** 12
    p13 = x0 ** 13
    p14 = x0 ** 14
    Q13 = 1 - p13
    d13 = Fraction(1, 2) - Q13
    E13 = d13 ** 2 / (2 * Q13 + Fraction(2, 3) * d13)
    check("[B] p13 > 1/2 but p14 < 1/2: level k=13 would need the 14-mer, below threshold",
          p13 > Fraction(1, 2) > p14)
    # R1: the K14 "< 1/2" clause holds exactly for k <= 13
    check("[B] K14 clause: 1-p13 < 1/2 < 1-p14 (k <= 13), and 1-p10, 1-p11 < 1/2",
          1 - p13 < Fraction(1, 2) < 1 - p14
          and 1 - p10 < Fraction(1, 2) and 1 - p11 < Fraction(1, 2))
    # R2: analytic for-all-u,L coefficient comparison, exact rationals
    for name, A in (("g(p10)", 14000 * g(p10)), ("g(p11)", 14000 * g(p11))):
        check(f"[B] true-{name}: A = 14000 g >= 1", A >= 1)
        check(f"[B] true-{name}: A >= ln2 (upper bracket)", A >= ln2hi)
        check(f"[B] true-{name}: A >= 3 ln2 (upper bracket)", A >= 3 * ln2hi)
    check("[B] false-10: 14000 E10 >= 23 ln2 (upper bracket)", 14000 * E10 >= 23 * ln2hi)
    check("[B] false-10: 14000 E10 >= 1", 14000 * E10 >= 1)
    check("[B] false-11: 14000 E11 >= 25 ln2 (upper bracket)", 14000 * E11 >= 25 * ln2hi)
    check("[B] false-11: 14000 E11 >= 1", 14000 * E11 >= 1)
    L, u = 10, 3
    hiL = ln_bracket(L, ln2lo, ln2hi)[1]
    TL = Fraction(14140 * L * (u + 1) + 9940 * L * ((L - 1).bit_length()), L)
    check("[B] level k=12 does not pay at T(u,L): the false 13-mer union bound fails",
          TL * E13 < ln2hi * (u + 3) + 13 * 2 * ln2hi + hiL)
    check("[B] 28000 * 10^8 <= 3 * 10^12", 28000 * 10 ** 8 <= 3 * 10 ** 12)
    check("[B] 3 * 10^12 / 10^8 = 30000 >= 28000 (exact integers, no float)",
          Fraction(3 * 10 ** 12, 10 ** 8) == 30000 and 30000 >= 28000)
    check("[B] 30000(u+ell) >= 14000(u+1+ell) for u>=3: 16000*3 >= 14000",
          16000 * 3 >= 14000)
    check("[B] the u+1 front end and four u+3 events sum to 2^-u: 1/2 + 4/8 = 1",
          Fraction(1, 2) + 4 * Fraction(1, 8) == 1)
    check("[B] the soundness bookkeeping 1/2 + 2/4 = 1",
          Fraction(1, 2) + 2 * Fraction(1, 4) == 1)

    mark("B")

    # ---- [C] propagation lemma, small analogue
    def lemma_test(k, q, maxL):
        alphabet = "AC"[:q]
        for L in range(k + 2, maxL + 1):
            info = {}
            for tup in product(alphabet, repeat=L):
                w = "".join(tup)
                info[w] = (windows(w, k), support(w, k + 1), support(w, k + 2),
                           is_primitive(w), rotations(w))
            groups = {}
            for w, (Dk, _, _, _, _) in info.items():
                groups.setdefault(frozenset(Dk.items()), []).append(w)
            for key, words in groups.items():
                for S in words:
                    if not info[S][3]:
                        continue
                    sS1, sS2 = info[S][1], info[S][2]
                    for g in words:
                        if g in info[S][4]:
                            continue
                        if len(info[g][1]) != L:  # g must have distinct (k+1)-windows
                            continue
                        if not sS1 <= info[g][1]:
                            continue
                        if not sS2 <= info[g][2]:
                            continue
                        return S, g, L
        return None

    for k in (1, 2, 3):
        for q, maxL in ((2, 10), (3, 8)):
            check(f"[C] propagation lemma holds: k={k}, q={q}, L<={maxL}",
                  lemma_test(k, q, maxL) is None)

    # sharpness: drop the (k+2)-mer support hypothesis
    def find_without(use2=True, distinct_g=True, k=2, q=2, maxL=10):
        alphabet = "AC"[:q]
        for L in range(k + 2, maxL + 1):
            info = {}
            for tup in product(alphabet, repeat=L):
                w = "".join(tup)
                info[w] = (windows(w, k), support(w, k + 1), support(w, k + 2),
                           is_primitive(w), rotations(w))
            groups = {}
            for w, (Dk, _, _, _, _) in info.items():
                groups.setdefault(frozenset(Dk.items()), []).append(w)
            for key, words in groups.items():
                for S in words:
                    if not info[S][3]:
                        continue
                    sS1, sS2 = info[S][1], info[S][2]
                    for g in words:
                        if g in info[S][4]:
                            continue
                        if distinct_g and len(info[g][1]) != L:
                            continue
                        if not distinct_g and len(info[g][1]) == L:
                            continue
                        if not sS1 <= info[g][1]:
                            continue
                        if use2 and not sS2 <= info[g][2]:
                            continue
                        return S, g, L
        return None

    witness = find_without(use2=False)
    check("[C] the (k+2)-mer support check is necessary: counterexample found", witness is not None)
    check("[C] the (k+2) counterexample is (S,g,L) = ('AACACC','AACCAC',6)",
          witness == ("AACACC", "AACCAC", 6))
    witness2 = find_without(use2=True, distinct_g=False)
    check("[C] the distinctness check on g is necessary: counterexample found", witness2 is not None)
    check("[C] the distinctness counterexample is (S,g,L) = ('AAACAACC','AAACCAAC',8)",
          witness2 == ("AAACAACC", "AAACCAAC", 8))

    mark("C")

    # ---- [D] H_T subset H^(10), and the "unique 10-mer context" reading
    def all9_distinct(w):
        return len(support(w, 9)) == len(w)

    def all10_distinct(w):
        return len(support(w, 10)) == len(w)

    def repeated9_unique_successor(w):
        c = windows(w, 9)
        pos = {}
        L = len(w)
        s = w + w
        for i in range(L):
            e = s[i:i + 9]
            pos.setdefault(e, []).append(s[i + 9])
        return all(len(set(v)) == len(v) for v in pos.values()) and any(c[e] > 1 for e in c)

    for L in range(10, 13):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if all9_distinct(w):
                check(f"[D] 9-mers distinct => 10-mers distinct: {w}", all10_distinct(w))
    # repeated 9-mer <=> some 9-mer has two equal successors; H^(10) \ H_T instance
    ex = "A" * 9 + "C" + "A" * 9 + "G"
    check("[D] literal example A^9 C A^9 G is primitive", is_primitive(ex))
    check("[D] literal example has a repeated 9-mer", not all9_distinct(ex))
    check("[D] literal example has all 10-windows distinct", all10_distinct(ex))
    check("[D] literal example: the repeated 9-mer has distinct successor letters",
          repeated9_unique_successor(ex))
    for q, maxL in ((2, 11), (3, 10)):
        for L in range(10, maxL + 1):
            for tup in product("AC"[:q], repeat=L):
                w = "".join(tup)
                if len(support(w, 9)) == L:
                    continue  # H_T: excluded from the remainder
                check(f"[D] all10 distinct <=> repeated 9-mers have distinct successors: {w}",
                      all10_distinct(w) == repeated9_unique_successor(w))

    # R3b: the next-map next(U) = s(U)[1..10] on a word with distinct 10-windows
    # is a permutation of the 10-window support, and one L-cycle iff primitive.
    def next_map(w):
        L = len(w)
        s = w + w
        return {s[i:i + 10]: s[i + 1:i + 11] for i in range(L)}

    for L in range(10, 13):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if not all10_distinct(w):
                continue
            nxt = next_map(w)
            check(f"[D] next-map is a permutation of the 10-support: {w}",
                  set(nxt) == support(w, 10) and set(nxt.values()) == support(w, 10))
            seen = set()
            cycles = 0
            for U in nxt:
                if U in seen:
                    continue
                cycles += 1
                X = U
                while X not in seen:
                    seen.add(X)
                    X = nxt[X]
            check(f"[D] next-map is one L-cycle iff primitive: {w}",
                  (cycles == 1) == is_primitive(w))

    mark("D")

    # ---- [E] de Bruijn order 10
    def prefer_max(k, alphabet="ACGT"):
        seq = [alphabet[0]] * k
        seen = {"".join(seq)}
        out = list(seq)
        while True:
            for c in reversed(alphabet):
                cand = "".join(out[-(k - 1):]) + c if k > 1 else c
                if cand not in seen:
                    seen.add(cand)
                    out.append(c)
                    break
            else:
                break
        return "".join(out[:len(out) - (k - 1)])

    S = prefer_max(10)
    L = len(S)
    check("[E] prefer-max de Bruijn order 10 has length 4^10", L == 4 ** 10)
    check("[E] L = 4^10 > 4^9, so A_dag is empty by pigeonhole", L > 4 ** 9)
    c10 = windows(S, 10)
    check("[E] every 10-mer occurs exactly once", len(c10) == L and set(c10.values()) == {1})
    c9 = windows(S, 9)
    check("[E] every 9-mer occurs exactly four times (so a 9-mer is repeated)",
          len(c9) == 4 ** 9 and set(c9.values()) == {4})
    check("[E] S is primitive", is_primitive(S))
    lc = Counter(S)
    check("[E] letter counts are 4^9 each", set(lc.values()) == {4 ** 9} and len(lc) == 4)
    # W(a) for one anchor, exactly
    a = "A" * 9
    wsum = 0
    scale = 60 ** 9
    for wk, mult in c9.items():
        if wk == a:
            continue
        dist = sum(1 for i in range(9) if wk[i] != a[i])
        wsum += mult * 60 ** (9 - dist)
    W = Fraction(wsum, scale)
    check("[E] W(a) = 4((21/20)^9 - 1) exactly", W == 4 * ((Fraction(21, 20)) ** 9 - 1))
    check("[E] W(a) > 1/20 for the anchor A^9", W > Fraction(1, 20))
    # R1mult at vertex A^8: non-loop out-edges A^8C, A^8G, A^8T each present
    nonloop = sum(c9[pre] for pre in ("A" * 8 + "C", "A" * 8 + "G", "A" * 8 + "T"))
    check("[E] R1mult fails at A^8 (non-loop out-edge multiplicity 12 > 1)", nonloop == 12)
    check("[E] the distinct-edge reading of R1 also fails at A^8 (3 distinct non-loop out-edges)",
          sum(1 for pre in ("A" * 8 + "C", "A" * 8 + "G", "A" * 8 + "T") if c9[pre] > 0) == 3)
    runs = []
    cur = 1
    for i in range(1, L):
        if S[i] == S[i - 1]:
            cur += 1
        else:
            runs.append(cur)
            cur = 1
    runs.append(cur)
    if S[0] == S[-1]:
        runs[0] += runs.pop()
    check("[E] all runs <= 10 < ceil(L/8)", max(runs) <= 10 and 10 < (L + 7) // 8)
    # NP1-home: divisors p of L with p <= sqrt(L/ln L) are powers of 2 <= 256,
    # and p+18 < 4^9 distinct 9-mer types.
    _, hiL = ln_bracket(L, ln2lo, ln2hi)
    divs = [p for p in range(1, L + 1) if L % p == 0]
    check("[E] every divisor of 4^10 is a power of 2", all(p & (p - 1) == 0 for p in divs))
    small = [p for p in divs if Fraction(p * p) * hiL <= L]
    check("[E] the small divisors are <= 256", max(small) <= 256)
    check("[E] p + 18 < 4^9 for every small divisor", max(small) + 18 < 4 ** 9)

    mark("E")

    # ---- [F] run-swap pair
    def runswap(x, y, z, w):
        return "A" * x + "C" * y + "A" * z + "G" * w

    def runswap2(x, y, z, w):
        return "A" * x + "G" * w + "A" * z + "C" * y

    for (x, y, z, w) in ((12, 10, 11, 11), (11, 12, 13, 10), (10, 10, 11, 10), (20, 15, 14, 16)):
        S1 = runswap(x, y, z, w)
        S2 = runswap2(x, y, z, w)
        for k in (9, 10):
            check(f"[F] run-swap {x},{y},{z},{w}: equal {k}-mer spectra",
                  windows(S1, k) == windows(S2, k))
        check(f"[F] run-swap {x},{y},{z},{w}: not rotations", S2 not in rotations(S1))
        check(f"[F] run-swap {x},{y},{z},{w}: both primitive",
              is_primitive(S1) and is_primitive(S2))
        check(f"[F] run-swap {x},{y},{z},{w}: repeated 10-mers, so outside H^(10)",
              not all10_distinct(S1) and not all10_distinct(S2))
    S1 = runswap(12, 10, 12, 12)
    S2 = runswap2(12, 10, 12, 12)
    check("[F] at x = z the run-swap words ARE rotations", S2 in rotations(S1))
    check("[F] at x = z they still have equal 9-mer spectra", windows(S1, 9) == windows(S2, 9))

    mark("F")

    # ---- [G] R14: explicit witness that the middle term needs RES \ H_R1
    def build_adag(seed):
        state = seed

        def rnd():
            nonlocal state
            state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            return state >> 33

        word = list("A" * 9)
        lin = {"".join(word[i:i + 9]) for i in range(len(word) - 8)}
        while len(word) < 400:
            r = rnd() % 3
            cands = ["C", "G", "T"][r:] + ["C", "G", "T"][:r]
            placed = False
            for c in cands:
                cand9 = "".join(word[-8:]) + c
                if cand9 not in lin:
                    word.append(c)
                    lin.add(cand9)
                    placed = True
                    break
            if not placed:
                return None
        return "".join(word)

    wit = None
    for seed in range(1, 50):
        cand = build_adag(seed)
        if cand is None:
            continue
        c9w = windows(cand, 9)
        if len(c9w) == 400 and c9w["A" * 9] == 1 and is_primitive(cand):
            a = "A" * 9
            wsum = Fraction(0)
            for wk, mult in c9w.items():
                if wk == a:
                    continue
                d = sum(1 for i in range(9) if wk[i] != a[i])
                wsum += mult * Fraction(1, 60) ** d
            if wsum <= Fraction(1, 20):
                wit = (cand, wsum)
                break
    check("[G] R14 witness constructed (deterministic greedy, seed search <= 49)",
          wit is not None)
    w, W = wit
    check("[G] witness has length 400 in the A_dag range [400, 4^9]", len(w) == 400)
    check("[G] witness primitive", is_primitive(w))
    check("[G] witness 9-mer-singleton (in H^(9))", len(support(w, 9)) == 400)
    check("[G] witness 10-window-distinct (in H_2, not in R_11)", all10_distinct(w))
    check("[G] witness anchor A^9 unique with W(A^9) <= 1/20 exactly",
          windows(w, 9)["A" * 9] == 1 and W <= Fraction(1, 20))
    check("[G] witness tail after A^9 is A-free", "A" not in w[9:])

    mark("G")
    print(f"OK: all x10-resrep checks passed ({len(OK)} checks)")


if __name__ == "__main__":
    main()
