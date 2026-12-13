#!/usr/bin/env python3
"""Independent exact audit checks for x10-resrep-506.md (session 50, #506 m2).

Written from scratch for the audit; standard library and fractions.Fraction
only for every decision.  No floating point anywhere (all divisions are
Fraction or integer).  The pseudo-random searches use random.Random with a
fixed seed, hence are deterministic and reproducible; they are labelled
evidence, not proofs.

Sections
  [A] rigorous rational brackets for ln 2, ln 10, e by exact series;
  [B] the constants of Theorems A14/S14: p_k, Q_k, E_k, g, T(u,L) bounds,
      and *analytic* (for-all-u, for-all-L) coefficient proofs of the four
      union-bound inequalities, replacing the note's grid-only citation;
      includes the k=14 witness that Lemma K14's "< 1/2" clause as stated
      (all k >= 1) is false, and the level-12 failure at T(3,10);
  [C] Lemma M14 statement: exhaustive small analogues (k=1,2,3), the two
      sharpness witnesses, and a seeded random-Euler-circuit search at the
      actual parameters k=9 plus analogues k=1,2,3 (evidence only);
  [D] K14 scope facts: the A^40 counterexample to the unrestricted bound,
      10-distinct => 11-distinct by brute force;
  [E] an explicit A_dag witness at L=400 (9-singleton, 10-distinct,
      W(A^9) <= 1/20 exactly) proving the literal R14 identity false under
      both readings of H_T, and the run-swap A^10 count formula;
  [F] the de Bruijn order-10 instance of Proposition N14 by direct
      property checks (independent construction).
"""

import random
from collections import Counter, defaultdict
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


# ------------------------------------------------------------------ [A] logs
def ln2_bracket(digits):
    """lo <= ln 2 <= hi, hi-lo < 10^-digits, via 2*atanh(1/3) series."""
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


def ln_bracket(n, ln2lo, ln2hi, digits=30):
    """lo <= ln n <= hi for integer n >= 1 (ln n = e*ln2 + ln r, r in [1,2))."""
    if n == 1:
        return Fraction(0), Fraction(0)
    e = n.bit_length() - 1
    check(f"[A] self-test 2^{e} <= {n} < 2^{e + 1}", 2 ** e <= n < 2 ** (e + 1))
    r = Fraction(n, 2 ** e)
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


# ------------------------------------------------------------------ words
def windows(w, k):
    L = len(w)
    s = w + w
    return Counter(s[i:i + k] for i in range(L))


def support(w, k):
    return set(windows(w, k))


def is_primitive_kmp(w):
    """True iff w is not a nontrivial repetition, via prefix function."""
    L = len(w)
    pi = [0] * L
    for i in range(1, L):
        j = pi[i - 1]
        while j and w[i] != w[j]:
            j = pi[j - 1]
        if w[i] == w[j]:
            j += 1
        pi[i] = j
    p = L - pi[-1]
    return not (p < L and L % p == 0)


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def main():
    # ---- [A] ln brackets
    ln2lo, ln2hi = ln2_bracket(40)
    check("[A] 69/100 < ln 2 (exact partial sum)", Fraction(69, 100) < ln2lo)
    check("[A] ln 2 < 7/10 (exact partial sum + geometric tail)",
          ln2hi < Fraction(7, 10))
    check("[A] ln 2 > 2/3 (used in Lemma 4.2 upper bound audit)",
          Fraction(2, 3) < ln2lo)
    e_lo = Fraction(0)
    fact = 1
    for j in range(0, 30):
        if j:
            fact *= j
        e_lo += Fraction(1, fact)
    fact *= 30
    e_hi = e_lo + Fraction(2, fact)
    check("[A] 27/10 < e < 68/25", Fraction(27, 10) < e_lo and e_hi < Fraction(68, 25))
    check("[A] e^2 < 10 (so ln L >= 2 for L >= 10; used via ln10 below)",
          Fraction(68, 25) ** 2 < 10)
    lo10, hi10 = ln_bracket(10, ln2lo, ln2hi)
    check("[A] ln 10 > 2 by bracket lower end", lo10 > 2)
    for L in (2, 3, 7, 10, 16, 100, 400, 999983, 4 ** 9, 4 ** 10, 2 ** 20 - 1, 10 ** 12):
        lo, hi = ln_bracket(L, ln2lo, ln2hi)
        check(f"[A] ln bracket L={L} positive/tight",
              0 < lo <= hi and hi - lo < Fraction(1, 10 ** 25))
    mark("A")

    # ---- [B] constants and analytic union bounds
    x0 = Fraction(19, 20)
    p10, p11, p13, p14 = x0 ** 10, x0 ** 11, x0 ** 13, x0 ** 14
    Q10, Q11, Q13 = 1 - p10, 1 - p11, 1 - p13

    def g(mu):
        return (mu - Fraction(1, 2)) ** 2 / (2 * mu + Fraction(2, 3) * (mu - Fraction(1, 2)))

    def E_of(Q):
        d = Fraction(1, 2) - Q
        return d * d / (2 * Q + Fraction(2, 3) * d)

    E10, E11, E13 = E_of(Q10), E_of(Q11), E_of(Q13)
    check("[B] p10 > 1/2 and p11 > 1/2", p10 > Fraction(1, 2) and p11 > Fraction(1, 2))
    check("[B] Q10 < 1/2 and Q11 < 1/2", Q10 < Fraction(1, 2) and Q11 < Fraction(1, 2))
    check("[B] g(p10) >= 47/10000 (note's constant)", g(p10) >= Fraction(47, 10000))
    check("[B] g(p11) >= 39/10000 (note's constant)", g(p11) >= Fraction(39, 10000))
    check("[B] p13 > 1/2 > p14", p13 > Fraction(1, 2) > p14)
    check("[B] K14 flaw witness: 1-(19/20)^14 > 1/2, so '<1/2 for all k>=1' is false",
          1 - p14 > Fraction(1, 2))
    check("[B] 1-(19/20)^k < 1/2 holds at k=10,11 (the only uses)",
          1 - p10 < Fraction(1, 2) and 1 - p11 < Fraction(1, 2))

    # g'(mu) numerator identity: with x=mu-1/2, D=2mu+(2/3)x,
    # g' = x(2D - x*D')/D^2 and 2D-(8/3)x = (8mu+2)/3.  Polynomial identity
    # in mu of degree <=2; verified at 4 rational points -> identity, and
    # x(8mu+2)/3 > 0 for mu > 1/2, so g strictly increasing on (1/2, oo).
    def lhs(mu):
        return (mu - Fraction(1, 2)) * (8 * mu + 2)

    def rhs(mu):
        x = mu - Fraction(1, 2)
        D = 2 * mu + Fraction(2, 3) * x
        return 3 * (2 * x * D - x * x * Fraction(8, 3))

    for mu in (Fraction(3, 5), Fraction(7, 10), p10, Fraction(1), Fraction(5, 2)):
        check(f"[B] derivative numerator identity at mu={mu}", lhs(mu) == rhs(mu))
        check(f"[B] derivative numerator positive at mu={mu}", lhs(mu) > 0)

    # Analytic union bounds, for ALL u >= 3 and ell = ln L >= ln 10 > 2.
    # T/L >= 14000(u+1+ell) (Lemma 4.2 lower).  Each needed inequality is
    # A(u+1+ell) >= c1*u + c2*ell + c0 with all coefficients on the left
    # minus right nonnegative:
    #   true k:  A(u+1+ell) - ln2(u+3) - ell
    #            = (A-ln2)u + (A-1)ell + (A-3ln2)   >= 0
    #   false k: A(u+1+ell) - ln2(u+3) - 2k ln2 - ell
    #            = (A-ln2)u + (A-1)ell + (A-(2k+3)ln2) >= 0
    for name, A in (("g(p10)", 14000 * g(p10)), ("g(p11)", 14000 * g(p11))):
        check(f"[B] true-{name}: A >= 1", A >= 1)
        check(f"[B] true-{name}: A >= 3 ln2 (upper bracket)", A >= 3 * ln2hi)
        check(f"[B] true-{name}: A >= ln2 (upper bracket)", A >= ln2hi)
    check("[B] false-10: 14000*E10 >= 23 ln2 (upper bracket)",
          14000 * E10 >= 23 * ln2hi)
    check("[B] false-10: 14000*E10 >= 1", 14000 * E10 >= 1)
    check("[B] false-11: 14000*E11 >= 25 ln2 (upper bracket)",
          14000 * E11 >= 25 * ln2hi)
    check("[B] false-11: 14000*E11 >= 1", 14000 * E11 >= 1)
    # hence for every u >= 0, ell >= 0 the four exponents at n >= T hold;
    # in particular at u >= 3, L >= 10.  Grid spot-checks as evidence:
    for L in (10, 100, 4 ** 10, 10 ** 12):
        loL, hiL = ln_bracket(L, ln2lo, ln2hi)
        b = (L - 1).bit_length()
        for u in (3, 10, 100):
            TL = Fraction(14140 * (u + 1) + 9940 * b)
            check(f"[B] grid true10 L={L} u={u}", TL * g(p10) >= ln2hi * (u + 3) + hiL)
            check(f"[B] grid true11 L={L} u={u}", TL * g(p11) >= ln2hi * (u + 3) + hiL)
            check(f"[B] grid false10 L={L} u={u}",
                  TL * E10 >= ln2hi * (u + 3) + 20 * ln2hi + hiL)
            check(f"[B] grid false11 L={L} u={u}",
                  TL * E11 >= ln2hi * (u + 3) + 22 * ln2hi + hiL)

    # Lemma 4.2 coefficient audit (exact).
    check("[B] 14000*ln2 <= 9800 via upper bracket (lower bound for T)",
          14000 * ln2hi <= 9800)
    check("[B] ln2lo >= 2/3 gives 1/ln2 <= 3/2 (upper bound for T)",
          Fraction(1, 1) / ln2lo <= Fraction(3, 2))
    check("[B] 14140 <= 13860*3 + 8120*2 (u>=3, lnL>=2)",
          14140 <= 13860 * 3 + 8120 * 2)
    check("[B] 28000 * 10^8 <= 3 * 10^12 (integer arithmetic)",
          28000 * 10 ** 8 <= 3 * 10 ** 12)
    check("[B] 3*10^12 / 10^8 = 30000 >= 28000 (exact Fraction, no float)",
          Fraction(3 * 10 ** 12, 10 ** 8) == 30000)
    check("[B] 30000(u+ell) >= 14000(u+1+ell) for u>=3: 16000*3 >= 14000",
          16000 * 3 >= 14000)
    # Level-12 failure at T(3,10) (note Sec.7), recomputed exactly.
    L, u = 10, 3
    _, hiL = ln_bracket(L, ln2lo, ln2hi)
    TL = Fraction(14140 * (u + 1) + 9940 * ((L - 1).bit_length()))
    check("[B] level k=12 false-13 union bound fails at T(3,10)",
          TL * E13 < ln2hi * (u + 3) + 26 * ln2hi + hiL)
    check("[B] bookkeeping 1/2 + 4*(1/8) = 1",
          Fraction(1, 2) + 4 * Fraction(1, 8) == 1)
    check("[B] bookkeeping 1/2 + 2*(1/4) = 1",
          Fraction(1, 2) + 2 * Fraction(1, 4) == 1)
    mark("B")

    # ---- [C] Lemma M14 statement: exhaustive analogues + sharpness + search
    def lemma_counterexample(k, q, maxL):
        alphabet = "ACGT"[:q]
        for L in range(k + 2, maxL + 1):
            info = {}
            for tup in product(alphabet, repeat=L):
                w = "".join(tup)
                info[w] = (windows(w, k), support(w, k + 1), support(w, k + 2),
                           is_primitive_kmp(w), rotations(w),
                           len(support(w, k + 1)) == L)
            groups = {}
            for w, (Dk, _, _, _, _, _) in info.items():
                groups.setdefault(frozenset(Dk.items()), []).append(w)
            for words in groups.values():
                candS = [w for w in words if info[w][3]]
                candG = [w for w in words if info[w][5]]
                for S in candS:
                    s1, s2, rots = info[S][1], info[S][2], info[S][4]
                    for gw in candG:
                        if gw in rots:
                            continue
                        if not s1 <= info[gw][1]:
                            continue
                        if not s2 <= info[gw][2]:
                            continue
                        return S, gw, L
        return None

    for k, q, maxL in ((1, 2, 12), (1, 3, 9), (1, 4, 8),
                       (2, 2, 11), (2, 3, 8), (3, 2, 10)):
        check(f"[C] M14 analogue holds k={k} q={q} L<={maxL} (exhaustive)",
              lemma_counterexample(k, q, maxL) is None)

    # Sharpness witnesses (k=2 analogue), hypotheses checked one by one.
    def witness_props(S, gw, k):
        return {
            "Dk_equal": windows(S, k) == windows(gw, k),
            "both_prim": is_primitive_kmp(S) and is_primitive_kmp(gw),
            "supp1_incl": support(S, k + 1) <= support(gw, k + 1),
            "supp2_incl": support(S, k + 2) <= support(gw, k + 2),
            "g_distinct": len(support(gw, k + 1)) == len(gw),
            "not_rotation": gw not in rotations(S),
        }

    pA = witness_props("AACACC", "AACCAC", 2)
    check("[C] sharpness A: same D2, primitive, supp3 incl, g 3-distinct, "
          "not rotations", pA["Dk_equal"] and pA["both_prim"] and pA["supp1_incl"]
          and pA["g_distinct"] and pA["not_rotation"])
    check("[C] sharpness A: supp4 inclusion FAILS (hypothesis essential)",
          not pA["supp2_incl"])
    pB = witness_props("AAACAACC", "AAACCAAC", 2)
    check("[C] sharpness B: same D2, primitive, supp3+supp4 incl, not rotations",
          pB["Dk_equal"] and pB["both_prim"] and pB["supp1_incl"]
          and pB["supp2_incl"] and pB["not_rotation"])
    check("[C] sharpness B: g NOT 3-distinct (hypothesis essential)",
          not pB["g_distinct"])

    # Seeded random Euler-circuit search at the actual parameters (evidence).
    def random_euler(Dk, k, rng):
        adj = defaultdict(list)
        for e, m in Dk.items():
            for j in range(m):
                adj[e[:-1]].append((e, j))
        for v in adj:
            rng.shuffle(adj[v])
        used = set()
        stack = [next(iter(adj))]
        path = []
        while stack:
            v = stack[-1]
            lst = adj.get(v, [])
            moved = False
            while lst:
                e, j = lst.pop()
                if (e, j) in used:
                    continue
                used.add((e, j))
                stack.append(e[1:])
                path.append(e)
                moved = True
                break
            if not moved:
                stack.pop()
        edges = path[::-1]
        if len(edges) != sum(Dk.values()):
            return None
        return (edges[0] + "".join(e[-1] for e in edges[1:]))[:len(edges)]

    def search_random(k, trials, circuits, seed):
        rng = random.Random(seed)
        for _ in range(trials):
            L = rng.choice([40, 60, 80, 120] if k == 9 else [16, 24, 32, 48])
            S = "".join(rng.choice("ACGT") for _ in range(L))
            if not is_primitive_kmp(S):
                continue
            Dk = windows(S, k)
            for _ in range(circuits):
                gw = random_euler(Dk, k, rng)
                if gw is None or len(gw) != L:
                    continue
                if len(support(gw, k + 1)) != L:
                    continue
                if not support(S, k + 1) <= support(gw, k + 1):
                    continue
                if not support(S, k + 2) <= support(gw, k + 2):
                    continue
                if gw not in rotations(S):
                    return S, gw
        return None

    check("[C] no M14 counterexample: seeded search k=9 (120 words x 40 circuits)",
          search_random(9, 120, 40, 20261213) is None)
    for k in (1, 2, 3):
        check(f"[C] no M14 counterexample: seeded search k={k} (150 x 40)",
              search_random(k, 150, 40, 777000 + k) is None)
    mark("C")

    # ---- [D] K14 scope
    fw = 40 * x0 ** 9 * Fraction(1, 60)
    check("[D] A^40 witness: FW_10(A^40, CA^9) > 1-(19/20)^10 (unrestricted bound false)",
          fw > 1 - p10)
    for L in range(10, 13):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if len(support(w, 10)) == L:
                check(f"[D] 10-distinct => 11-distinct: {w}",
                      len(support(w, 11)) == L)
    mark("D")

    # ---- [E] R14 literal-identity witness + run-swap counts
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
        c9 = windows(cand, 9)
        if len(c9) == 400 and c9["A" * 9] == 1 and is_primitive_kmp(cand):
            a = "A" * 9
            wsum = Fraction(0)
            for wk, mult in c9.items():
                if wk == a:
                    continue
                d = sum(1 for i in range(9) if wk[i] != a[i])
                wsum += mult * Fraction(1, 60) ** d
            if wsum <= Fraction(1, 20):
                wit = (cand, wsum)
                break
    check("[E] witness constructed (deterministic greedy, seed search <=49)", wit is not None)
    w, W = wit
    check("[E] witness length 400 in A_dag range [400, 4^9]",
          len(w) == 400 and 400 <= 400 <= 4 ** 9)
    check("[E] witness is 9-mer-singleton (in H^(9))", len(support(w, 9)) == 400)
    check("[E] witness has all cyclic 10-windows distinct (in H_2)",
          len(support(w, 10)) == 400)
    check("[E] witness primitive", is_primitive_kmp(w))
    check("[E] witness anchor A^9 unique with W(A^9) <= 1/20 exactly",
          windows(w, 9)["A" * 9] == 1 and W <= Fraction(1, 20))
    check("[E] witness tail (after A^9) is A-free", "A" not in w[9:])
    # By definition of A_dag (unique anchor, W<=1/20, primitive, range) the
    # witness lies in A_dag, hence outside RES; it lies in H^(9) and H_2 but
    # in neither R_11 (10-distinct) nor H_T of x10-res (which is inside RES).
    # So the identity RES\H_R1 = H_T u (H_2\H_T) u R_11 with H_2, H_T taken
    # literally as in resrep Sec.0 is false: the witness is on the right
    # (first/middle term) and not on the left.
    for (x, y, z, wlen) in ((12, 10, 11, 11), (10, 10, 10, 10), (15, 12, 10, 13)):
        S1 = "A" * x + "C" * y + "A" * z + "G" * wlen
        cnt = windows(S1, 10)["A" * 10]
        check(f"[E] run-swap A^10 count = (x-9)+(z-9) at x={x},z={z}",
              cnt == (x - 9) + (z - 9) >= 2)
    mark("E")

    # ---- [F] de Bruijn order 10 (Proposition N14 instance)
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
    check("[F] de Bruijn order-10 length 4^10", L == 4 ** 10)
    c10 = windows(S, 10)
    check("[F] every 10-mer exactly once", len(c10) == L and set(c10.values()) == {1})
    c9 = windows(S, 9)
    check("[F] every 9-mer exactly 4 times", len(c9) == 4 ** 9 and set(c9.values()) == {4})
    check("[F] primitive (prefix-function)", is_primitive_kmp(S))
    lc = Counter(S)
    check("[F] letter counts 4^9 each", set(lc.values()) == {4 ** 9} and len(lc) == 4)
    a = "A" * 9
    wsum = Fraction(0)
    for wk, mult in c9.items():
        if wk == a:
            continue
        d = sum(1 for i in range(9) if wk[i] != a[i])
        wsum += mult * Fraction(1, 60) ** d
    check("[F] W(A^9) = 4((21/20)^9-1) > 1/20 exactly",
          wsum == 4 * ((Fraction(21, 20)) ** 9 - 1) and wsum > Fraction(1, 20))
    nonloop_mult = sum(c9[p] for p in ("A" * 8 + "C", "A" * 8 + "G", "A" * 8 + "T"))
    check("[F] R1mult fails at A^8: non-loop multiplicity 12 > 1", nonloop_mult == 12)
    check("[F] R1 (distinct-edge reading) also fails at A^8: 3 distinct non-loop edges",
          sum(1 for p in ("A" * 8 + "C", "A" * 8 + "G", "A" * 8 + "T") if c9[p] > 0) == 3)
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
    check("[F] all cyclic runs <= 10 < ceil(L/8)", max(runs) <= 10 and 10 < (L + 7) // 8)
    _, hiL = ln_bracket(L, ln2lo, ln2hi)
    divs = [d for d in range(1, L + 1) if L % d == 0]
    check("[F] every divisor of 4^10 is a power of 2",
          all(d & (d - 1) == 0 for d in divs))
    small = [d for d in divs if Fraction(d * d) * hiL <= L]
    check("[F] divisors d with d^2 lnL <= L satisfy d <= 256",
          max(small) == 256)
    check("[F] p+18 < 4^9 for every small divisor", max(small) + 18 < 4 ** 9)
    mark("F")

    print(f"OK: all x10-resrep audit checks passed ({len(OK)} checks)")


if __name__ == "__main__":
    main()
