#!/usr/bin/env python3
"""Independent exact checks for the audit of the whole-read length-guard
closure reconciliation (#506 milestone 2, exactly epsilon = 1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

This is the auditor's own verifier.  It shares no code with the shipped
verifier of the note under audit (docs/research/full-read-bl-guard-close-506.md
on origin/research/506-s50-guardrec-20261212 at 34a2d8ef) and re-derives:

  [A] the exact constant arithmetic of the chain,
  [B] the exact R_W range transition at L = 11856/11857,
  [C] exhaustive finite instances of the complement classes (A)-(C), of the
      exact tiny/non-tiny partition, and of the collapse consequences on
      tiny R_W pairs,
  [D] the e9word orbit identity sum_O W_r = (d L1/2) sum_O n_r on a parameter
      grid (including beta = 0, empty low group, fixed points, g0 = 1, 2),
  [E] the e9word (KEY) identity K_a = d L1 Emat(a,a), grouped sums and
      orbit symmetry on real word pairs at the PER threshold,
  [F] the two-factor completeness union bound of the all-h conjunction,
  [G] the exact integer threshold in m-space,
  [H] the 2L union bookkeeping against the composition constant,
  [I] the B50 boundary ratio and the gate/conversion arithmetic.

Every finite check is evidence for the listed instances only.  The
all-parameter statements are the proofs in the audited source notes.
"""

from fractions import Fraction as F
from math import gcd

OK = True


def check(cond, msg):
    global OK
    OK = OK and bool(cond)
    print(("[ok] " if cond else "[FAIL] ") + msg)


def num(msg):
    print("    NUMERIC-INT " + msg)


# ---------------------------------------------------------------- words
def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def period(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            return p
    return n


def counts(w, sigma=2):
    c = [0] * sigma
    for x in w:
        c[x] += 1
    return c


def lag_counts(w, t, sigma=2):
    n = len(w)
    C = [[0] * sigma for _ in range(sigma)]
    for i in range(n):
        C[w[i]][w[(i + t) % n]] += 1
    return C


def lag_tables(w, sigma=2):
    return [lag_counts(w, t, sigma) for t in range(len(w))]


def window_var(w, L, sigma=2):
    """W_block: sum over letters of the variance of length-L window counts."""
    h = len(w)
    dev = [0] * sigma
    # mean count of each letter over uniform starts
    mean = [F(counts(w, sigma)[a] * L, h) for a in range(sigma)]
    tot = F(0)
    for R in range(h):
        c = [0] * sigma
        for j in range(L):
            c[w[(R + j) % h]] += 1
        for a in range(sigma):
            tot += (F(c[a]) - mean[a]) ** 2
    return tot / h


def window_counts_var(w, L, a, sigma=2):
    """Var over uniform starts of the count of letter a in a length-L window."""
    h = len(w)
    vals = []
    for R in range(h):
        c = 0
        for j in range(L):
            if w[(R + j) % h] == a:
                c += 1
        vals.append(c)
    mean = F(sum(vals), h)
    return sum((F(v) - mean) ** 2 for v in vals) / h


# ---------------------------------------------------------------- [A]
def block_A():
    check(3 * 10**7 >= 10**6,
          "[A] C_G=3*10^7 (Theorem GC) dominates the small-L import C_G=10^6")
    check(2**60 >= 2**44,
          "[A] C_0=2^60 (Theorem R) dominates the small-L import C_0=2^44")
    check(25 * 2**60 <= 2**65,
          "[A] general-delta shift 25*2^60 <= 2^65 (guard3 Cor 3.4c)")
    check(F(2**65, 25 * 2**60) == F(32, 25),
          "[A] the shift has 32/25 of slack: 2^65 = (32/25)*25*2^60")
    check(max(3 * 10**7, 2**28) == 2**28,
          "[A] all-h conjunction: max(3*10^7,2^28) = 2^28")
    check(max(2**65, 2**28) == 2**65,
          "[A] all-h conjunction soundness: max(2^65,2^28) = 2^65")
    check(125 * 2**65 < 2**4148,
          "[A] 125*C_0 = 125*2^65 < 2^4148 (composition budget)")
    check(125 * 3 * 10**15 < 2**4148,
          "[A] 125*c_10 = 125*3*10^15 < 2^4148 (composition budget)")
    check(125 * max(2**65, 3 * 10**15) == 125 * 2**65,
          "[A] max(C_0,c_10) = 2^65")
    check(2**4148 + 1 <= 2**4149,
          "[A] ceil(2^4148 N*) <= 2^4149 N* since N* >= 1")
    check(10**8 * 3 * 10**7 == 3 * 10**15,
          "[A] c_10 = C_G/10^-8 = 3*10^15 (N* >= 10^-8 L(u+ln L))")
    check(F(2**65, 10**8) >= 2 * 3 * 10**7,
          "[A] 2^65 N*(delta) also pays completeness: 2^65*10^-8 >= 2*3*10^7")
    check(F(1, 50) < F(1, 2),
          "[A] R_W^{tiny} (1/(50h)) is inside the PER threshold (1/(2h)) for h>=1")
    check(F(98, 225) > F(1, 250),
          "[A] e9word case-1 bound 98/225 exceeds 1/250")
    check(F(98, 225) ** 2 > F(1, 62500),
          "[A] squared: (98/225)^2 > 1/62500 = (1/250)^2")
    # 1/(250 sqrt L) <= 1/250: squared form 1/(62500 L) <= 1/62500.
    check(all(F(1, 62500 * L) <= F(1, 62500) for L in range(1, 201)),
          "[A] 1/(250 sqrt L) <= 1/250 on L<=200 (squared exact); the all-L form is 1/L <= 1")
    check(35 * 6125 == 214375,
          "[A] B50 denominator: 35*6125 = 214375")
    check(F(1, 2500) / 214375 > F(1, 10**9),
          "[A] B50 at the threshold: 1/535937500 > 10^-9 = kappa")
    check(8750 * 7 // 10 == 6125 and F(8750) * F(7, 10) == 6125,
          "[A] cap 8750*(7/10) = 6125 from ln2 < 7/10")
    # gate conversion: ceil(log2 L) <= 2 ln L + 1 given ln2 > 1/2, then
    # u + ceil + 3 <= u + 2 ln L + 4 <= 3(u + ln L) iff 4 <= 2u + ln L.
    check(all(4 <= 2 * u for u in range(3, 50)),
          "[A] gate conversion arithmetic: 4 <= 2u (u>=3) leaves 2u+lnL-4 > 0")


# ---------------------------------------------------------------- [B]
def block_B():
    check(225 * 225 * 11856 <= 24500 * 24500 < 225 * 225 * 11857,
          "[B] exact transition: 225^2*11856 <= 24500^2 < 225^2*11857")
    check(11856 >= 18,
          "[B] L > 11856 lies in the Theorem R / B50 range L >= 18")
    check(all(F(196, 225) / h > F(98, 225 * L)
              for L in range(2, 300) for h in range(L + 1, 2 * L)),
          "[B] h<2L: (196/225)(1/h) > 98/(225L) on the grid L<300")
    # exact all-h step: h <= 2L-1 gives 196L > 98h.
    check(all(196 * L > 98 * h for L in range(2, 300)
              for h in range(L + 1, 2 * L)),
          "[B] exact all-h step 196L > 98h on L<300 (h<=2L-1)")


# ---------------------------------------------------------------- [C]
def pair_data(S, g, tabS, tabg, L, h):
    g0 = h - L
    worst = F(0)
    for s in range(1, L):
        A = tabS[g0 + s]
        B = tabg[s]
        for a in range(2):
            for b in range(2):
                x = F(A[b][a], h) - F(B[b][a], L)
                if abs(x) > worst:
                    worst = abs(x)
    pS = [F(c, h) for c in counts(S)]
    pg = [F(c, L) for c in counts(g)]
    order1 = pS == pg
    gamma = F(196, 225) * (window_var(S, L)
                          + L * L * sum((pS[a] - pg[a]) ** 2 for a in range(2)))
    return worst, order1, gamma


def block_C():
    checked = rw = tiny = prim_tiny = 0
    complement_ok = partition_ok = collapse_ok = non_tiny_ok = True
    for L in range(2, 6):
        for h in range(L + 1, 2 * L):
            g0 = h - L
            d = gcd(L, h)
            tabsS = [lag_tables(tuple((i >> j) & 1 for j in range(h)))
                     for i in range(2**h)]
            tabsg = [lag_tables(tuple((i >> j) & 1 for j in range(L)))
                     for i in range(2**L)]
            for Si in range(2**h):
                S = tuple((Si >> i) & 1 for i in range(h))
                for gi in range(2**L):
                    g = tuple((gi >> i) & 1 for i in range(L))
                    worst, order1, gamma = pair_data(
                        S, g, tabsS[Si], tabsg[gi], L, h)
                    checked += 1
                    A = not order1
                    B = worst >= F(1, h)
                    C = gamma ** 2 >= F(1, 62500 * L)
                    in_rw = order1 and worst < F(1, h) and gamma ** 2 < F(1, 62500 * L)
                    if in_rw != (not (A or B or C)):
                        complement_ok = False
                    is_tiny = worst < F(1, 50 * h)
                    if is_tiny == (worst >= F(1, 50 * h)):
                        partition_ok = False
                    if in_rw:
                        rw += 1
                        if is_tiny:
                            tiny += 1
                            per = all(S[i] == S[(i + d) % h] for i in range(h))
                            sh = all(S[i] == S[(i + L) % h] for i in range(h))
                            if not (per and sh and not is_primitive(S)):
                                collapse_ok = False
                            if is_primitive(S):
                                prim_tiny += 1
                        else:
                            if worst < F(1, 50 * h):
                                non_tiny_ok = False
    check(complement_ok,
          "[C] finite binary pairs: in R_W iff not (order-1 differs or gap>=1/h or letter-large)")
    check(partition_ok,
          "[C] finite binary pairs: exactly one of tiny (<1/(50h)) and some gap >= 1/(50h)")
    check(non_tiny_ok,
          "[C] finite binary pairs: non-tiny R_W has some |Delta| >= 1/(50h)")
    check(collapse_ok,
          "[C] finite binary pairs: every tiny R_W pair has S_{i+L}=S_i, period d, non-primitive S")
    check(prim_tiny == 0,
          "[C] finite binary pairs: no primitive-S tiny R_W pair (finite instance of EMPTY-TINY)")
    num(f"pairs checked={checked} R_W={rw} tiny={tiny} primitive-tiny={prim_tiny}")


# ---------------------------------------------------------------- [D]
def orbits(g0, L):
    star = {}
    for r in range(1, g0 + 1):
        star[r] = ((L - r - 1) % g0) + 1
    seen = set()
    out = []
    for r in range(1, g0 + 1):
        if r in seen:
            continue
        o = []
        x = r
        while x not in seen:
            seen.add(x)
            o.append(x)
            x = star[x]
        out.append(o)
    return star, out


def block_D():
    inv_ok = shape_ok = wsum_ok = orbit_ok = cons_ok = True
    cases = 0
    beta0 = low_empty = fixed = 0
    for d in range(1, 7):
        for e in range(1, 7):
            for L1 in range(2, 31):
                if e >= L1:
                    continue
                h1 = L1 + e
                if gcd(L1, h1) != 1:
                    continue
                g0 = d * e
                L = d * L1
                h = d * h1
                cases += 1
                star, orb = orbits(g0, L)
                if any(star[star[r]] != r for r in range(1, g0 + 1)):
                    inv_ok = False
                n = {r: 0 for r in range(1, g0 + 1)}
                Ssum = {r: 0 for r in range(1, g0 + 1)}
                W = {r: 0 for r in range(1, g0 + 1)}
                for t in range(1, L):
                    r = ((t - 1) % g0) + 1
                    n[r] += 1
                    Ssum[r] += t
                    W[r] += L - t
                alpha, beta = divmod(L1, e)
                if beta == 0:
                    beta0 += 1
                else:
                    if d * beta == 1:
                        low_empty += 1
                for r in range(1, g0 + 1):
                    if W[r] != Ssum[star[r]]:
                        wsum_ok = False
                    if star[r] == r:
                        fixed += 1
                for o in orb:
                    if sum(W[r] for r in o) != F(d * L1, 2) * sum(n[r] for r in o):
                        orbit_ok = False
                # orbit-constant test sequences
                for u in (lambda r: 1, lambda r: r * r + 3):
                    uu = {}
                    for o in orb:
                        val = u(o[0])
                        for r in o:
                            uu[r] = val
                    lhs = sum(uu[r] * W[r] for r in range(1, g0 + 1))
                    rhs = F(d * L1, 2) * sum(n[r] * uu[r] for r in range(1, g0 + 1))
                    if lhs != rhs:
                        cons_ok = False
    check(inv_ok, "[D] r <-> r* is an involution on 1..g0")
    check(wsum_ok, "[D] W_r = S_{r*} on the grid")
    check(orbit_ok, "[D] orbit identity sum_O W_r = (dL1/2) sum_O n_r on the grid")
    check(cons_ok, "[D] orbit-constant u: sum u_r W_r = (dL1/2) sum n_r u_r on the grid")
    num(f"grid cases={cases} beta0={beta0} empty-low={low_empty} fixed-point r={fixed}")


# ---------------------------------------------------------------- [E]
def key_check(L, h):
    g0 = h - L
    d = gcd(L, h)
    L1 = L // d
    h1 = h // d
    n = {r: 0 for r in range(1, g0 + 1)}
    for t in range(1, L):
        n[((t - 1) % g0) + 1] += 1
    star, _ = orbits(g0, L)
    pairs = order1 = per_pairs = 0
    sym_ok = key_ok = grouped_ok = int_ok = True
    for Si in range(2**h):
        S = tuple((Si >> i) & 1 for i in range(h))
        cS = counts(S)
        tabS = lag_tables(S)
        for gi in range(2**L):
            g = tuple((gi >> i) & 1 for i in range(L))
            cg = counts(g)
            pairs += 1
            if [F(x, h) for x in cS] != [F(x, L) for x in cg]:
                continue
            order1 += 1
            # PER threshold
            worst = F(0)
            for s in range(1, L):
                A = tabS[g0 + s]
                B = tabg_s = lag_counts(g, s)
                for a in range(2):
                    for b in range(2):
                        x = F(A[b][a], h) - F(B[b][a], L)
                        if abs(x) > worst:
                            worst = abs(x)
            if not worst < F(1, 2 * h):
                continue
            per_pairs += 1
            M = {}
            for r in range(1, g0 + 1):
                CS = lag_counts(S, r)
                Cg = lag_counts(g, r)
                M[r] = [[L1 * CS[a][b] - h1 * Cg[a][b] for b in range(2)]
                        for a in range(2)]
            for r in range(1, g0 + 1):
                if M[star[r]] != [list(row) for row in zip(*M[r])]:
                    sym_ok = False
            k = [cg[a] // L1 for a in range(2)]
            if any(cg[a] % L1 for a in range(2)) or sum(k) != d:
                int_ok = False
            Emat = [sum(n[r] * M[r][a][a] for r in range(1, g0 + 1)) for a in range(2)]
            if any(x % L1 for x in Emat):
                int_ok = False
            Ediag = [x // L1 for x in Emat]
            for a in range(2):
                Ka = h * window_counts_var(S, L, a)
                if Ka != d * L1 * Ediag[a]:
                    key_ok = False
            # grouped sum (G')
            for a in range(2):
                for b in range(2):
                    lhs = (k[a] if a == b else 0) + sum(
                        F(n[r] * lag_counts(g, r)[a][b], L1)
                        for r in range(1, g0 + 1))
                    if lhs != F(L1 * k[a] * k[b]):
                        grouped_ok = False
    return pairs, order1, per_pairs, sym_ok, key_ok, grouped_ok, int_ok


def block_E():
    all_ok = True
    for (L, h) in [(4, 5), (4, 6), (4, 7), (6, 8), (6, 9), (6, 10), (8, 10)]:
        pairs, o1, per, sym, key, grp, integ = key_check(L, h)
        all_ok = all_ok and sym and key and grp and integ
        num(f"(L,h)=({L},{h}) pairs={pairs} order1={o1} PER={per} "
            f"sym={sym} KEY={key} grouped={grp} integrality={integ}")
    check(all_ok,
          "[E] word pairs at the PER threshold: SYM, K_a=dL1 Emat(a,a), grouped (G'), Emat integrality")


# ---------------------------------------------------------------- [F]
def block_F():
    # wholeread completeness failure <= (3/4) 2^-u; guard2 <= 16 e^{-14u].
    # With e >= 27/10: 16 e^{-14u} <= 16 (10/27)^{14u} <= (1/4) 2^-u for u >= 3.
    base = F(10, 27) ** 14 * 2
    check(base < 1,
          "[F] e>=27/10: ratio 2*(10/27)^14 < 1, so the slack improves with u")
    at3 = 16 * F(10, 27) ** 42 <= F(1, 4) * F(1, 8)
    check(at3,
          "[F] u=3: 16*(10/27)^42 <= (1/4)*2^-3")
    check(F(3, 4) + F(1, 4) == 1,
          "[F] (3/4)2^-u + (1/4)2^-u = 2^-u, so the conjunction completeness holds")


# ---------------------------------------------------------------- [G]
def block_G():
    ok = True
    for L1 in range(1, 501):
        lo = (L1 - 1) // 50
        hi = (L1 + 49) // 50
        if lo + 1 != hi:
            ok = False
        for m in range(-60, 61):
            if (50 * abs(m) < L1) != (abs(m) <= lo):
                ok = False
    check(ok, "[G] 50|m|<L1 iff |m|<L1/50, and floor((L1-1)/50)+1 = ceil(L1/50)")


# ---------------------------------------------------------------- [H]
def block_H():
    check(all(4**L == 2**(2 * L) for L in range(0, 100)),
          "[H] 4^L = 2^(2L): the candidate union costs 2L in the base-2 exponent")
    check(2 * 2074 <= 4148 and 2 * 2075 == 4150 > 4149,
          "[H] 4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075")
    # per-candidate exponent constant A = C_W*kappa*ln2/6 is L-independent;
    # with ln2 > 69/100, A > 2^60*10^-9*(69/100)/6.
    A_low = F(2**60, 10**9) * F(69, 100) / 6
    check(A_low > 1,
          "[H] per-candidate exponent coefficient C_W*kappa*ln2/6 > 10^8 (L-independent)")
    check(A_low > 10**8,
          "[H] the coefficient exceeds 10^8, so the union bound is 2L <= (A-1)u")


# ---------------------------------------------------------------- [I]
def block_I():
    check(F(1, 2500) / 35 / 6125 == F(1, 535937500),
          "[I] B50 boundary: (1/50)^2/(35*6125) = 1/535937500")
    check(F(1, 535937500) > F(1, 10**9),
          "[I] B50 boundary exceeds kappa = 10^-9")
    check(F(1, 535937500) == F(1, 2500) / 214375,
          "[I] same value through the 214375 denominator")
    # sqrt(11856) < 24500/225 < sqrt(11857), exact squared form
    check(24500 * 24500 > 225 * 225 * 11856,
          "[I] 24500/225 > sqrt(11856) (strict, squared)")
    check(24500 * 24500 < 225 * 225 * 11857,
          "[I] 24500/225 < sqrt(11857) (strict, squared)")


def main():
    for name, fn in [("A", block_A), ("B", block_B), ("C", block_C),
                    ("D", block_D), ("E", block_E), ("F", block_F),
                    ("G", block_G), ("H", block_H), ("I", block_I)]:
        print(f"== [{name}] ==")
        fn()
    print()
    if OK:
        print("OK: all guard-close audit checks passed")
        return 0
    print("FAIL: some guard-close audit checks failed")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
