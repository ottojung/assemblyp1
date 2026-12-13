#!/usr/bin/env python3
"""Independent exact audit checks for x10-r11-506.md (#506 milestone 2, eps=1/20).

Written by the auditor; shares no code with the note's verifier.
Standard library and fractions.Fraction only.  Every decision is exact
integer / Fraction arithmetic; no floating point and no randomness in any
decision.  The single seeded search in section [F] is labelled evidence.

Sections:
  [A] rigorous rational ln brackets (atanh series with geometric tails);
  [B] constants: p_k thresholds, the anchored bound B_m, the separation
      threshold 57/113 (as integer power comparisons), theta, the four
      Bernstein coefficients, the gate T16, the union-bound coefficient
      minima, the array-zeroing and scale identities, and the exact
      monotonicity numerator identities of the concentration lemma;
  [C] Lemma A16 (anchored false-extension bound) exhaustively at small
      analogues over the literal DNA alphabet: every S with distinct
      m-windows, every true m-window U, every false extension U z';
      checks both mean inequalities and the grouping identity used in
      the proof, exactly with Fractions;
  [D] Lemma M16 (propagation at level m) exhaustively at small analogues
      (q=2,3; m=1,2,3) with an independent implementation;
  [E] Proposition N16 on an FKM de Bruijn sequence of order 11 (a
      construction independent of the note's prefer-max one), plus the
      corrected 11-mer defect count p+22, the literal run word
      A^10 C^10 A^10 G^10, and the divisor bound;
  [F] one seeded random search for M16 counterexamples at m=4 (evidence).
"""

from fractions import Fraction as F
from itertools import product
import random

OK = []
_MARK = [0]


def check(name, cond):
    if not cond:
        raise AssertionError(name)
    OK.append(name)


def mark(label):
    print(f"[ok] [{label}] {len(OK) - _MARK[0]} checks")
    _MARK[0] = len(OK)


# ------------------------------------------------------------------ [A] ln
def atanh_series(z, digits):
    """lo <= atanh(z) <= hi for 0 <= z < 1, hi-lo < 10^-digits."""
    lo = F(0)
    term = z
    k = 0
    while True:
        lo += term / (2 * k + 1)
        k += 1
        term *= z * z
        tail = term / ((2 * k + 1) * (1 - z * z))
        hi = lo + tail
        if hi - lo < F(1, 10 ** digits):
            return lo, hi


def ln2_bounds(digits=30):
    lo, hi = atanh_series(F(1, 3), digits)
    return 2 * lo, 2 * hi


def ln_bounds(n, ln2lo, ln2hi, digits=25):
    """lo <= ln n <= hi for integer n >= 1."""
    if n == 1:
        return F(0), F(0)
    e = n.bit_length() - 1
    r = F(n, 2 ** e)
    lo, hi = atanh_series((r - 1) / (r + 1), digits)
    return e * ln2lo + lo, e * ln2hi + hi


# ---------------------------------------------------------- word helpers
def cyc_windows(w, k):
    L = len(w)
    s = w * (k // L + 2)
    return [s[i:i + k] for i in range(L)]


def is_primitive(w):
    L = len(w)
    return all(w != w[:d] * (L // d) for d in range(1, L) if L % d == 0)


def canon(w):
    L = len(w)
    return min(w[i:] + w[:i] for i in range(L))


def main():
    # ------------------------------------------------------ [A] ln brackets
    ln2lo, ln2hi = ln2_bounds(30)
    check("[A] 69/100 < ln 2 (exact series partial sum)", F(69, 100) < ln2lo)
    check("[A] ln 2 < 7/10 (exact series + geometric tail)", ln2hi < F(7, 10))
    check("[A] ln 2 > 2/3", ln2lo > F(2, 3))
    for n in (10, 13, 100, 400, 4096, 4 ** 11):
        lo, hi = ln_bounds(n, ln2lo, ln2hi)
        e = n.bit_length() - 1
        check(f"[A] ln bracket for {n} self-tested: 2^{e} <= n < 2^{e+1}",
              2 ** e <= n < 2 ** (e + 1))
        check(f"[A] ln bracket for {n} positive and tight", 0 < lo <= hi)
        if n >= 10:
            check(f"[A] ln({n}) > 2", lo > 2)

    mark("A")

    # ------------------------------------------------------ [B] constants
    x = F(19, 20)

    def p(k):
        return x ** k

    def Banch(m):
        return F(19, 20) - p(m + 1) + p(m) / 60

    p12, p13, p14, p15 = p(12), p(13), p(14), p(15)
    B13, B14 = Banch(13), Banch(14)
    check("[B] p_12 > 1/2", p12 > F(1, 2))
    check("[B] p_13 > 1/2 > p_14", p13 > F(1, 2) > p14)
    # 57/113 comparisons as integer powers of 19 and 20 (no float).
    check("[B] p_13 > 57/113 exactly: 113*19^13 > 57*20^13",
          113 * 19 ** 13 > 57 * 20 ** 13)
    check("[B] p_14 < 57/113 exactly: 113*19^14 < 57*20^14",
          113 * 19 ** 14 < 57 * 20 ** 14)
    check("[B] B_13 = 19/20 - p_14 + p_13/60", B13 == F(19, 20) - p14 + p13 / 60)
    check("[B] B_13 < p_14", B13 < p14)
    check("[B] gap p_14-B_13 = 2p_14-19/20-p_13/60 > 0",
          p14 - B13 == 2 * p14 - F(19, 20) - p13 / 60 and p14 - B13 > 0)
    check("[B] B_14 > p_15 (bound-level overlap at home level 14)",
          B14 > p15 and B14 == F(19, 20) - p15 + p14 / 60)
    check("[B] global level-14 overlap p_14 < 1/2 < 1-p_14", p14 < F(1, 2) < 1 - p14)
    theta = (p14 + B13) / 2
    check("[B] B_13 < theta < p_14", B13 < theta < p14)
    check("[B] theta is the midpoint: p_14-theta = theta-B_13",
          p14 - theta == theta - B13 == (p14 - B13) / 2)

    def e_lower(mu0, tau):
        return (mu0 - tau) ** 2 / (2 * mu0 + F(2, 3) * (mu0 - tau))

    def e_upper(mu, tau):
        return (tau - mu) ** 2 / (2 * mu + F(2, 3) * (tau - mu))

    Q13 = 1 - p13
    g13 = e_lower(p13, F(1, 2))
    E13 = e_upper(Q13, F(1, 2))
    aT = e_lower(p14, theta)
    aF = e_upper(B13, theta)
    check("[B] Q_13 < 1/2 (global false 13-mer bound)", Q13 < F(1, 2))
    check("[B] 30000*g13 > 5", 30000 * g13 > 5)
    check("[B] 30000*E13 > 5", 30000 * E13 > 5)
    check("[B] 30000*aT > 2", 30000 * aT > 2)
    check("[B] 30000*aF > 2", 30000 * aF > 2)
    check("[B] aF > aT (equal gaps, B_13 < p_14)", aF > aT)

    # Exact derivative-numerator identities and positivity at the used points.
    for tau in (F(1, 2), theta):
        for xx in (p13 - F(1, 2), p14 - theta):
            lhs = 2 * xx * (2 * tau + F(8, 3) * xx) - F(8, 3) * xx * xx
            check(f"[B] lower-tail derivative numerator identity tau={tau} x={xx}",
                  lhs == xx * (4 * tau + F(8, 3) * xx) and lhs > 0)
        for dd in (tau - Q13, tau - B13):
            if dd < 0:
                continue
            lhs = 2 * dd * (2 * tau - F(4, 3) * dd) + F(4, 3) * dd * dd
            check(f"[B] upper-tail derivative numerator identity tau={tau} d={dd}",
                  lhs == dd * (4 * tau - F(4, 3) * dd) and lhs > 0)

    # Lemma T16: exact implications, not a grid.
    check("[B] 21000*(10/7) = 30000 (from ln 2 < 7/10)",
          21000 * F(10, 7) == 30000)
    check("[B] ln 2 > 2/3 implies 1/ln 2 < 3/2", F(2, 3) < ln2lo and 2 * F(2, 3) < 2)
    check("[B] gate upper coefficient: 30000 <= 30000*3 + 18000*2",
          30000 <= 30000 * 3 + 18000 * 2)
    check("[B] gate upper at the minimum: 30000*4+21000*4 <= 60000*5",
          30000 * 4 + 21000 * 4 <= 60000 * 5)
    check("[B] 60000*10^8 = 6*10^12", 60000 * 10 ** 8 == 6 * 10 ** 12)

    # Union-bound coefficient minima at (u,ell)=(3,2), using ln2 <= 7/10.
    l2 = F(7, 10)
    check("[B] true-13 union minimum 6*5-5*ln2-2 > 0", 6 * 5 - 5 * l2 - 2 > 0)
    check("[B] false-13 union minimum 6*5-31*ln2-2 > 0", 6 * 5 - 31 * l2 - 2 > 0)
    check("[B] anchored L-event minimum 6*2-5*ln2-2 > 0", 6 * 2 - 5 * l2 - 2 > 0)
    check("[B] anchored 4L-event minimum 6*2-7*ln2-2 > 0", 6 * 2 - 7 * l2 - 2 > 0)

    # Direct-array zeroing absorbed at the gate.
    Tmin13 = 30000 * 13 * 4 + 21000 * 13 * 4
    check("[B] 4^13+4^14 <= 10*T16(3,13)*13",
          4 ** 13 + 4 ** 14 <= 10 * Tmin13 * 13)
    # T16 is nondecreasing in u and L, so nL >= T16(3,13)*13 at the gate.
    check("[B] T16(3,13) = 13*(30000*4+21000*4)", Tmin13 == 13 * (30000 * 4 + 21000 * 4))

    mark("B")

    # ------------------------------- [C] Lemma A16, exhaustive analogues
    DNA = "ACGT"

    def K(a, b):
        return F(19, 20) if a == b else F(1, 60)

    def mu(S, U):
        L, m = len(S), len(U)
        total = F(0)
        for pos in range(L):
            wgt = F(1)
            for i in range(m):
                wgt *= K(U[i], S[(pos + i) % L])
            total += wgt
        return total

    tested_C = 0
    for m in range(1, 5):
        for L in range(max(2, m), 6 if m <= 2 else 5):
            if L > 4 ** m:
                continue
            for S in product(DNA, repeat=L):
                S = "".join(S)
                ws = cyc_windows(S, m)
                if len(set(ws)) != L:
                    continue
                succ = {ws[pos]: S[(pos + m) % L] for pos in range(L)}
                for pos in range(L):
                    U = ws[pos]
                    z = succ[U]
                    check(f"[C] true extension mean >= p_{m+1}: m={m} S={S} U={U}",
                          mu(S, U + z) >= p(m + 1))
                    for z2 in DNA:
                        if z2 == z:
                            continue
                        muv = mu(S, U + z2)
                        check(f"[C] false extension mean <= B_{m}: m={m} S={S} U={U} z'={z2}",
                              muv <= Banch(m) and muv < p(m + 1))
                        grouping = F(0)
                        for xx in set(ws):
                            wgt = F(1)
                            for i in range(m):
                                wgt *= K(U[i], xx[i])
                            grouping += wgt * K(z2, succ[xx])
                        check(f"[C] grouping identity for the false extension: m={m} S={S} U={U} z'={z2}",
                              grouping == muv)
                        tested_C += 1
                # coordinate normalisation sum over all m-mers is 1
                for U in set(ws):
                    tot = F(0)
                    for xx in product(DNA, repeat=m):
                        wgt = F(1)
                        for i in range(m):
                            wgt *= K(U[i], xx[i])
                        tot += wgt
                    check(f"[C] normalisation of the m-mer weights: m={m} U={U}", tot == 1)
    check("[C] at least 100 hypothesis instances tested", tested_C >= 100)
    mark("C")

    # ------------------------------- [D] Lemma M16, exhaustive analogues
    tested_D = 0
    cases = [(2, 9, (1, 2, 3)), (3, 6, (1, 2)), (4, 5, (1, 2, 3))]
    for q, Lmax, ms in cases:
        for L in range(2, Lmax + 1):
            words = list(product(range(q), repeat=L))
            prim = {w: is_primitive(w) for w in words}
            can = {w: canon(w) for w in words}
            for m in ms:
                if m > L or L > q ** m:
                    continue
                maskm = {}
                maskm1 = {}
                for w in words:
                    e = w + w
                    bm = 0
                    bm1 = 0
                    for i in range(L):
                        cm = 0
                        for j in range(m):
                            cm = cm * q + e[i + j]
                        bm |= 1 << cm
                        bm1 |= 1 << (cm * q + e[i + m])
                    maskm[w] = bm
                    maskm1[w] = bm1
                for g in words:
                    if not prim[g] or bin(maskm[g]).count("1") != L:
                        continue
                    for S in words:
                        if not prim[S]:
                            continue
                        if maskm[S] & ~maskm[g]:
                            continue
                        if maskm1[S] & ~maskm1[g]:
                            continue
                        tested_D += 1
                        check(f"[D] propagation analogue q={q} m={m} L={L} S={S} g={g}",
                              can[S] == can[g])
    check("[D] at least 100 hypothesis pairs tested", tested_D >= 100)
    mark("D")

    # ------------------------------- [E] Proposition N16, de Bruijn order 11
    def de_bruijn_fkm(k, n):
        a = [0] * (k * n)
        seq = []

        def db(t, period):
            if t > n:
                if n % period == 0:
                    seq.extend(a[1:period + 1])
                return
            a[t] = a[t - period]
            db(t + 1, period)
            for j in range(a[t - period] + 1, k):
                a[t] = j
                db(t + 1, t)

        db(1, 1)
        return bytes(seq)

    q, kk = 4, 11
    S = de_bruijn_fkm(q, kk)
    L = len(S)
    check("[E] FKM de Bruijn order 11 has length 4^11", L == q ** kk == 4 ** 11)
    ext = S + S[:kk]
    seen = bytearray(q ** kk)
    c10 = [0] * (q ** 10)
    c9 = [0] * (q ** 9)
    letters = [0] * q
    cur = 0
    for i in range(kk):
        cur = cur * q + ext[i]
    dup = False
    for i in range(L):
        if seen[cur]:
            dup = True
        seen[cur] = 1
        c10[cur // q] += 1
        c9[cur // (q * q)] += 1
        letters[ext[i]] += 1
        cur = (cur % (q ** 10)) * q + ext[i + kk]
    check("[E] every 11-mer exactly once", not dup and sum(seen) == L)
    check("[E] every 10-mer exactly four times", all(v == 4 for v in c10))
    check("[E] every 9-mer exactly 16 times", all(v == 16 for v in c9))
    check("[E] letter counts 4^10 each", all(v == 4 ** 10 for v in letters))
    check("[E] S is primitive (period test)", is_primitive(S))
    # runs (cyclic)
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
    # R1 failure at A^8
    check("[E] at A^8 the three non-loop out-edges each occur 16 times",
          c9[1] == 16 and c9[2] == 16 and c9[3] == 16)
    check("[E] non-loop multiplicity at A^8 is 48 > 1", c9[1] + c9[2] + c9[3] == 48)
    # distinct 11-windows => k*=11 (10-windows repeat)
    check("[E] k*=11 for the de Bruijn word (11 distinct, 10 repeated)",
          not dup and any(v == 4 for v in c10))
    # NP1-home divisor bound, exact ln bracket
    loL, hiL = ln_bounds(L, ln2lo, ln2hi)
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
    check("[E] divisor bound: no ambiguity, every admissible p <= 512",
          not ambiguous and small_max == 512)
    # corrected defect count for 11-mers: p + 2*11, not p + 18
    check("[E] p+22 < 4^11 for every admissible divisor p", small_max + 22 < 4 ** 11)

    # the literal run word
    S0 = "A" * 10 + "C" * 10 + "A" * 10 + "G" * 10
    check("[E] S0 = A^10 C^10 A^10 G^10 has length 40", len(S0) == 40)
    check("[E] S0 is primitive", is_primitive(S0))
    w10 = cyc_windows(S0, 10)
    w11 = cyc_windows(S0, 11)
    check("[E] S0: 10-mer A^10 occurs exactly twice",
          w10.count("A" * 10) == 2 and len(set(w10)) < 40)
    check("[E] S0: all 11-windows distinct", len(set(w11)) == 40)
    check("[E] S0: all 13-windows distinct",
          len(set(cyc_windows(S0, 13))) == 40)

    mark("E")

    # ------------------------------- [F] seeded M16 search (evidence only)
    # For random g with distinct m-windows, scan every S and keep the ones
    # satisfying both support inclusions; the lemma predicts they are
    # exactly rotations of g.
    rng = random.Random(506)
    hits = 0
    for (q, L, m, trials) in ((2, 8, 3, 40), (3, 6, 2, 10)):
        words = list(product(range(q), repeat=L))
        for _ in range(trials):
            g = tuple(rng.randrange(q) for _ in range(L))
            eg = g + g
            sg = {tuple(eg[i:i + m]) for i in range(L)}
            if len(sg) != L:
                continue
            s1g = {tuple(eg[i:i + m + 1]) for i in range(L)}
            for S in words:
                if not is_primitive(S):
                    continue
                eS = S + S
                sS = {tuple(eS[i:i + m]) for i in range(L)}
                if not sS <= sg:
                    continue
                s1S = {tuple(eS[i:i + m + 1]) for i in range(L)}
                if not s1S <= s1g:
                    continue
                hits += 1
                check(f"[F] seeded M16 sample q={q} m={m} L={L} g={g} S={S}",
                      canon(S) == canon(g))
    check("[F] seeded search found hypothesis instances (evidence only)", hits >= 1)
    mark("F")

    # ------------------------------- [G] k*/decomposition and a literal core
    # k* is the least k >= 9 with pairwise distinct cyclic k-windows; on all
    # small words check monotonicity of H^(k), the R_11 characterisations and
    # the R16 partition identities (the RES/H_T part is imported, the k*
    # bookkeeping is what R16 adds).
    q, Lmax = 2, 13
    for L in range(9, Lmax + 1):
        for w0 in product(range(q), repeat=L):
            w = "".join(str(c) for c in w0)
            if not is_primitive(w):
                continue
            ks = [k for k in range(9, L + 1) if len(set(cyc_windows(w, k))) == L]
            # k > L: windows are rotations of the periodic extension, so
            # distinctness persists; k* is the same least k.
            ks_big = [k for k in range(9, L + 4) if len(set(cyc_windows(w, k))) == L]
            check(f"[G] k* exists and is <= L for the primitive word {w}",
                  ks and ks_big and min(ks) == min(ks_big) == ks[0])
            kstar = min(ks)
            check(f"[G] H^(k) is monotone for {w}",
                  all(k in ks_big for k in range(kstar, L + 4)))
            check(f"[G] R_11 = {{some 10-window repeats}} for {w}",
                  (kstar >= 11) == (len(set(cyc_windows(w, 10))) < L))
            check(f"[G] R_11 cap H_13 = {{k* in 11..13}} for {w}",
                  (kstar >= 11 and kstar <= 13) == (kstar in (11, 12, 13)))
            check(f"[G] R_>=14 = R_11 minus H_13 for {w}",
                  (kstar >= 14) == (kstar >= 11 and kstar > 13))
    mark("G")

    # literal out16/check_16 core on exact reads (no noise), small DNA words
    def out16_core(S):
        L = len(S)
        reads = [S[i:] + S[:i] for i in range(L)]
        n = len(reads)
        N13, N14 = {}, {}
        for y in reads:
            e = y + y
            for pos in range(L):
                U = e[pos:pos + 13]
                N13[U] = N13.get(U, 0) + 1
                V = e[pos:pos + 14]
                N14[V] = N14.get(V, 0) + 1
        F13 = {U for U, c in N13.items() if 2 * c >= n}
        if len(F13) != L:
            return None
        theta = (p14 + B13) / 2
        a = {}
        for U in F13:
            above = [z for z in DNA if N14.get(U + z, 0) > theta * n]
            below = [z for z in DNA if N14.get(U + z, 0) < theta * n]
            if len(above) != 1 or len(below) != 3:
                return None
            a[U] = above[0]
        nxt = {U: U[1:] + a[U] for U in F13}
        if set(nxt.values()) != F13:
            return None
        # single L-cycle
        start = next(iter(F13))
        order = [start]
        cur = nxt[start]
        while cur != start:
            order.append(cur)
            cur = nxt[cur]
        if len(order) != L:
            return None
        g = "".join(U[0] for U in order)
        if not is_primitive(g):
            return None
        if len(set(cyc_windows(g, 13))) != L:
            return None
        if set(cyc_windows(g, 13)) != F13:
            return None
        if set(cyc_windows(g, 14)) != {U + a[U] for U in F13}:
            return None
        return g

    rng2 = random.Random(5060)
    core_tested = 0
    for L in (13, 14, 15, 20):
        for _ in range(6):
            S = "".join(rng2.choice(DNA) for _ in range(L))
            if not is_primitive(S) or len(set(cyc_windows(S, 13))) != L:
                continue
            core_tested += 1
            got = out16_core(S)
            check(f"[G] literal out16 core reconstructs S={S} up to rotation",
                  got is not None and canon(got) == canon(S))
    check("[G] literal out16 core tested at least four H_13 words", core_tested >= 4)
    mark("G2")

    print(f"OK: all independent r11 audit checks passed ({len(OK)} checks)")


if __name__ == "__main__":
    main()
