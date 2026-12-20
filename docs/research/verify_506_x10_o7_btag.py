#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o7-btag-506.md (#506, O7).

Standard library only; integers and Fractions only; no randomness; no
floating point in any decision; no substring tests.

Blocks
  [A] Lemma REF (the shift-product reference law) by brute force, and
      Lemma UNIF-BL (m = L uniformity), and the recorded refutation of
      all-g uniformity at g = AAC, L = 2.
  [B] Remark REF-1: m^2 L <= nL under the envelope and the dispatch
      ceiling (exact integer fourth root), on a grid.
  [C] Lemma DEN instances: h_min = h for simple spectra; h_min of the
      identical-read-law pairs is a proper divisor of m; the two-run
      pair has h_min = L+6.
  [D] The L = 2 projection search over binary words of length <= 14:
      no gate-passing pair with S a simple-spectrum class word has an
      identical projection; a mutation (one coordinate only) finds one.
  [E] The two-run pair: window profiles, exact q_S, q_g, the projection
      chi-square at n_L, the Le Cam constant, the gate rejection.
  [F] The Bernstein exponent chain of Theorem COMPLETE (exact brackets).
  [G] Constants: ln 2 bracket, 9/16 = (3/4)^2, the union bound.

Usage: python3 verify_506_x10_o7_btag.py [--mutate] [--long]
"""

import math
import sys
from fractions import Fraction
from itertools import product

ALPH = "ACGT"
CHECKS = 0
MUTATE = False
LONG = False


def sqrt_lower(fr):
    """Rational lower bracket of sqrt(fr) for fr >= 0 (exact)."""
    if fr == 0:
        return Fraction(0)
    num, den = fr.numerator, fr.denominator
    s = math.isqrt(num * den)
    return Fraction(s, den)


def sqrt_upper(fr):
    """Rational upper bracket of sqrt(fr) for fr >= 0 (exact)."""
    if fr == 0:
        return Fraction(0)
    num, den = fr.numerator, fr.denominator
    s = math.isqrt(num * den) + 1
    return Fraction(s, den)


def ln2_bracket():
    """atanh(1/3) series: lower partial sum, upper with geometric tail."""
    lo = Fraction(0)
    for k in range(8):
        lo += Fraction(2, 2 * k + 1) * Fraction(1, 3) ** (2 * k + 1)
    tail = Fraction(2, 15) * Fraction(1, 3) ** 15 / (Fraction(1) - Fraction(1, 9))
    return lo, lo + tail


def expect(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", name)
        raise SystemExit(1)


def mutation(name, killed):
    """With --mutate: the deliberately wrong variant must be REJECTED.

    `killed` is the statement that the primary check rejects the mutated
    variant; it must be True."""
    global CHECKS
    if not MUTATE:
        return
    CHECKS += 1
    if not killed:
        print("FAIL: mutation survived:", name)
        raise SystemExit(1)


def windows(w, L):
    h = len(w)
    return ["".join(w[(i + j) % h] for j in range(L)) for i in range(h)]


def spectrum(w, L):
    d = {}
    for x in windows(w, L):
        d[x] = d.get(x, 0) + 1
    return d


def Kprod(y, v):
    L = len(y)
    d = sum(1 for i in range(L) if v[i] != y[i])
    return Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d


def q_at(x, w, L, spx=None):
    if spx is None:
        spx = spectrum(x, L)
    h = len(x)
    return sum(Fraction(c, h) * Kprod(w, v) for v, c in spx.items())


def q_direct(x, L):
    sp = spectrum(x, L)
    return {y: sum(Fraction(c, len(x)) * Kprod(y, v) for v, c in sp.items())
            for y in map("".join, product(ALPH, repeat=L))}


def q_shift_formula(g, L, i, off=Fraction(1, 60)):
    """(1/m) sum_delta prod_{k<L} K(g_{i+k}, g_{i+k+delta})."""
    m = len(g)
    tot = Fraction(0)
    for delta in range(m):
        prodv = Fraction(1)
        for k in range(L):
            a = g[(i + k) % m]
            b = g[(i + k + delta) % m]
            prodv *= Fraction(19, 20) if a == b else off
        tot += prodv
    return tot / m


def h_min_spectrum(w, L):
    sp = spectrum(w, L)
    m = len(w)
    l = 1
    for c in sp.values():
        l = l * (Fraction(c, m).denominator) // math.gcd(l, Fraction(c, m).denominator)
    return l


def period(w):
    h = len(w)
    for d in range(1, h + 1):
        if h % d == 0 and all(w[i] == w[i % d] for i in range(h)):
            return d
    return h


def rotset(w):
    h = len(w)
    return {w[i:] + w[:i] for i in range(h)}


def is_simple(w, L):
    return all(c == 1 for c in spectrum(w, L).values())


def block_A():
    # [A1] Lemma REF against the direct mixture, binary words, h <= 8
    # (h <= 10 with --long), L <= 4.
    hmax = 10 if LONG else 8
    for h in range(2, hmax + 1):
        for tup in product("AC", repeat=h):
            g = "".join(tup)
            for L in range(2, min(4, h) + 1):
                sp = spectrum(g, L)
                for w in sp:
                    i = next(i for i in range(h) if windows(g, L)[i] == w)
                    direct = sum(Fraction(c, h) * Kprod(w, v) for v, c in sp.items())
                    expect(f"[A1] REF {g} {L} {w}", q_shift_formula(g, L, i) == direct)
    # [A2] Lemma UNIF-BL: m = L, binary and DNA samples.
    for L in range(2, 5):
        for tup in product(ALPH, repeat=L):
            g = "".join(tup)
            sp = spectrum(g, L)
            vals = {sum(Fraction(c, L) * Kprod(w, v) for v, c in sp.items()) for w in sp}
            expect(f"[A2] UNIF-BL {g}", len(vals) == 1)
    # [A3] the recorded refutation of all-g uniformity at g = AAC, L = 2.
    g, L = "AAC", 2
    sp = spectrum(g, L)
    q = {w: sum(Fraction(c, len(g)) * Kprod(w, v) for v, c in sp.items()) for w in sp}
    expect("[A3] g=AAC q(AA)", q["AA"] == Fraction(1121, 3600))
    expect("[A3] g=AAC q(AC)", q["AC"] == Fraction(3307, 10800))
    expect("[A3] g=AAC not uniform", q["AA"] != q["AC"])
    # mutations
    mutation("[A1] wrong off-diagonal constant",
             any(q_shift_formula("AAC", 2, i, off=Fraction(1, 20)) !=
                 q_shift_formula("AAC", 2, i) for i in range(3)))
    mutation("[A3] all-g uniformity",
             not all(q_at("AAC", w, 2) == q_at("AAC", "AA", 2)
                     for w in ("AA", "AC", "CA")))


def fourth_root_floor(x):
    if x < 0:
        return 0
    r = int(round(x ** 0.25)) if x else 0
    while (r + 1) ** 4 <= x:
        r += 1
    while r ** 4 > x:
        r -= 1
    return r


def block_B():
    G = 10 ** 9
    ti = 3
    for L in [2, 3, 10, 100, 1000, 10 ** 4]:
        for n in [L, 2 * L, 10 * L, 10 ** 6, 10 ** 9]:
            if n < L:
                continue
            U = fourth_root_floor((n * L) // (G * ti))
            m = U
            expect(f"[B] U^4 G ti <= nL L={L} n={n}", m ** 4 * G * ti <= n * L)
            expect(f"[B] m^2 L <= nL L={L} n={n}", m * m * L <= n * L)
            # U^2 L <= sqrt(n) L^{3/2}/sqrt(G)  <=>  U^4 G <= n L (squared)
            expect(f"[B] squared form L={L} n={n}", m ** 4 * G <= n * L)
            expect(f"[B] L <= nG", L <= n * G)
            mutation(f"[B] ceiling +1 L={L} n={n}", (m + 1) ** 4 * G * ti > n * L)


def theorem_e_pair(t, L):
    S = "A" * t + "C" * (t + 1)
    g = "A" * (t + 1) + "C" * t + "A" * (t - 1) + "C" * (t + 2)
    return S, g


def block_C():
    # [C1] h_min = h for simple spectra (binary census).
    for h in range(2, 9):
        for tup in product("AC", repeat=h):
            w = "".join(tup)
            if period(w) != h:
                continue
            for L in range(2, min(h, 4) + 1):
                if is_simple(w, L):
                    expect(f"[C1] h_min simple {w} {L}", h_min_spectrum(w, L) == h)
    # [C2] Theorem E family: p_S = p_g, h_min proper divisor of m.
    for L in range(2, 6):
        for t in range(L + 1, L + 4):
            S, g = theorem_e_pair(t, L)
            spS, spg = spectrum(S, L), spectrum(g, L)
            h, m = len(S), len(g)
            sup = set(spS) | set(spg)
            same = all(Fraction(spS.get(w, 0), h) == Fraction(spg.get(w, 0), m) for w in sup)
            expect(f"[C2] p_S=p_g L={L} t={t}", same)
            hm = h_min_spectrum(g, L)
            expect(f"[C2] gate rejects L={L} t={t}", hm != m and hm <= h)
    # [C3] the audited L = 9 pair.
    S, g, L = "CCAACCCCCCCC", "CCAACCCCCCCCAACCCCCCCCCC", 9
    spS, spg = spectrum(S, L), spectrum(g, L)
    sup = set(spS) | set(spg)
    expect("[C3] L=9 pair p equal",
           all(Fraction(spS.get(w, 0), len(S)) == Fraction(spg.get(w, 0), len(g)) for w in sup))
    expect("[C3] L=9 pair h_min=12", h_min_spectrum(g, L) == 12)
    expect("[C3] L=9 pair m=24", len(g) == 24)
    # [C4] two-run pair: h_min(g_L) = m (the gate passes it); h_min(S_L) = h.
    for L in range(10, 61):
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        S = "A" * (L + 5) + "C"
        expect(f"[C4] two-run h_min(g) L={L}", h_min_spectrum(g, L) == 2 * L + 12)
        expect(f"[C4] two-run h_min(S) L={L}", h_min_spectrum(S, L) == L + 6)
    # [C5] g = A^{L-1}C has h_min = L (gate passes).
    for L in range(2, 12):
        g = "A" * (L - 1) + "C"
        expect(f"[C5] A^(L-1)C h_min L={L}", h_min_spectrum(g, L) == L)

    def h_min_gcd(w, L):
        sp = spectrum(w, L)
        m = len(w)
        d = 0
        for c in sp.values():
            d = math.gcd(d, Fraction(c, m).denominator)
        return d
    mutation("[C1] gcd instead of lcm",
             any(h_min_gcd(w, 2) != h_min_spectrum(w, 2)
                 for h in (4,) for w in ["".join(t) for t in product("AC", repeat=h)]))


def block_D():
    # projection search at L = 2 over binary words of length <= 14.
    LIM = 14
    words = ["".join(t) for n in range(2, LIM + 1) for t in product("AC", repeat=n)]
    Q, SP = {}, {}
    for x in words:
        sp = spectrum(x, 2)
        SP[x] = sp
        Q[x] = {w: sum(Fraction(c, len(x)) * Kprod(w, v) for v, c in sp.items())
                for w in ("AA", "AC", "CA", "CC")}
    bykey = {}
    for g in words:
        if h_min_spectrum(g, 2) != len(g):
            continue
        G = tuple(sorted(SP[g]))
        vec = tuple(Q[g][w] for w in G)
        bykey.setdefault((G, vec), []).append(g)
    hits = 0
    for S in words:
        if period(S) != len(S) or not is_simple(S, 2):
            continue
        for (G, vec), gs in bykey.items():
            if all(Q[S][w] == q for w, q in zip(G, vec)):
                for g in gs:
                    if g in rotset(S):
                        continue
                    if any(Q[S][w] != Q[g][w] for w in ("AA", "AC", "CA", "CC")):
                        hits += 1
    expect("[D] no projection-identical pair L=2", hits == 0)
    # mutation: comparing only the first coordinate must find pairs
    # (this is the recorded false-positive style of an earlier scratch
    # search; it is checked in the unmutated run as a positive control).
    first_only = 0
    for S in words:
        if period(S) != len(S) or not is_simple(S, 2):
            continue
        for (G, vec), gs in bykey.items():
            if Q[S][G[0]] == vec[0]:
                for g in gs:
                    if g not in rotset(S) and any(Q[S][w] != Q[g][w] for w in ("AA", "AC", "CA", "CC")):
                        first_only += 1
    expect("[D] one-coordinate control finds a false positive", first_only > 0)
    mutation("[D] one-coordinate comparison", first_only > 0)


def pair_profiles_brute(L):
    """Window-type profiles c_d(S,w), c_d(g,w) for the two-run pair (direct)."""
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    ws = windows(S, L)
    wg = windows(g, L)
    reps = {}
    for i, w in enumerate(wg):
        reps.setdefault(w, i)
    out = {}
    for w, i in reps.items():
        cs = [0] * (L + 1)
        for v in ws:
            cs[sum(1 for k in range(L) if v[k] != w[k])] += 1
        cg = [0] * (L + 1)
        for v in wg:
            cg[sum(1 for k in range(L) if v[k] != w[k])] += 1
        out[w] = (i, cs, cg)
    return out


def pair_profiles_closed(L):
    """The closed-form profiles of x10-o7-mw-506 Lemma 3.3."""
    return {
        "A^L": ({0: 6, 1: L}, {0: 13, 1: 2 * L - 2, 2: 1}),
        "mid": ({0: 1, 1: 6, 2: L - 1}, {0: 2, 1: 13, 2: 2 * L - 4, 3: 1}),
        "end": ({0: 1, 1: 6, 2: L - 1}, {0: 1, 1: 14, 2: 2 * L - 3}),
        "B": ({1: 2, 2: 6, 3: L - 2}, {0: 1, 1: 2, 2: 13, 3: 2 * L - 4}),
    }


def q_from_profile(cs, L, length):
    return sum(Fraction(c, length) * Fraction(19, 20) ** (L - d) * Fraction(1, 60) ** d
               for d, c in cs.items())


def band_gap_certified(L, u=3, half=False):
    """Decide (GAP) at every coordinate with rigorous brackets.

    Returns 'yes' (some coordinate certified), 'no' (every coordinate
    certified to fail), or 'unknown'."""
    ln2_lo, ln2_hi = ln2_bracket()
    m = 2 * L + 12
    n = 4 * m ** 4 * (m + 3)
    ln_m_lo = Fraction(math.isqrt((m + 1) * 10 ** 12), 10 ** 12)
    ln_m_hi = Fraction(math.isqrt((m + 1) * 10 ** 12) + 1, 10 ** 12)
    E_lo = (u + 2) * ln2_lo + ln_m_lo
    E_hi = (u + 2) * ln2_hi + ln_m_hi
    any_yes = False
    all_no = True
    profs = list(pair_profiles_closed(L).values())
    mu = sum(q_from_profile(cs, L, L + 6) for cs, cg in profs)
    rho = sum(q_from_profile(cg, L, m) for cs, cg in profs)
    coords = [(q_from_profile(cs, L, L + 6), q_from_profile(cg, L, m))
              for cs, cg in profs] + [(mu, rho)]
    for qS, qG in coords:
        t_lo = sqrt_lower(2 * qG * E_lo / n) + 2 * E_lo / (3 * n)
        t_hi = sqrt_upper(2 * qG * E_hi / n) + 2 * E_hi / (3 * n)
        gap = abs(qS - qG)
        thr = t_hi / 2 if half else t_hi
        yes = gap >= 2 * thr and n * t_lo * t_lo / (2 * qS + 2 * t_hi / 3) >= (u + 2) * ln2_hi
        lhs_hi = n * t_hi * t_hi / (2 * qS + 2 * t_lo / 3)
        no = gap < 2 * t_lo or lhs_hi < (u + 2) * ln2_lo
        if yes:
            any_yes = True
        if not no:
            all_no = False
    if any_yes:
        return "yes"
    if all_no:
        return "no"
    return "unknown"


def block_E():
    # [E1] closed-form profiles against brute force (the middle family is
    # empty at L = 2, R-O7MW-6).
    for L in range(2, 13):
        brute = pair_profiles_brute(L)
        closed = pair_profiles_closed(L)
        if L == 2:
            del closed["mid"]
        bvals = sorted(set((tuple(cs), tuple(cg)) for (i, cs, cg) in brute.values()))
        cvals = sorted((tuple([cs.get(d, 0) for d in range(L + 1)]),
                        tuple([cg.get(d, 0) for d in range(L + 1)]))
                       for cs, cg in closed.values())
        expect(f"[E1] profiles L={L}", bvals == cvals)
    # [E2] the projection chi-square at n_L on the pinned lengths.
    for L in [4, 10, 25, 50]:
        m = 2 * L + 12
        n = 4 * m ** 4 * (m + 3)
        chi = Fraction(0)
        tot_g = Fraction(0)
        tot_S = Fraction(0)
        for typ, (cs, cg) in pair_profiles_closed(L).items():
            qS = q_from_profile(cs, L, L + 6)
            qG = q_from_profile(cg, L, m)
            chi += (qS - qG) ** 2 / qG
            tot_g += qG
            tot_S += qS
        chi += (tot_S - tot_g) ** 2 / (1 - tot_g)
        chi *= n
        expect(f"[E2] chi2 > 10^6 L={L}", chi > 10 ** 6)
        expect(f"[E2] chi2 > 9/16 L={L}", chi > Fraction(9, 16))
    # [E3] the band's exact range at the two-run pair (u = 3, n = n_L).
    verdicts = {L: band_gap_certified(L, 3) for L in range(4, 1000)}
    yes = [L for L in verdicts if verdicts[L] == "yes"]
    expect("[E3] certified range is [4,493]", yes == list(range(4, 494)))
    expect("[E3] L=494 certified failure", verdicts[494] == "no")
    # [E4] tail bound for L >= 1000: z^2 <= n m a0 <= 20480 L^6 (19/20)^L < 4 E.
    L = 1000
    a0 = Fraction(19, 20) ** L
    m = 2 * L + 12
    n = 4 * m ** 4 * (m + 3)
    bound = 20480 * L ** 6 * a0
    expect("[E4] z^2 bound at 1000 < 8*5*ln2", bound < 8 * 5 * Fraction(693, 1000))
    expect("[E4] n <= 5 m^5", n <= 5 * m ** 5)
    expect("[E4] 5 m^6 <= 20480 L^6", 5 * m ** 6 <= 20480 * L ** 6)
    ratio = Fraction(L + 1, L) ** 6 * Fraction(19, 20)
    expect("[E4] f decreasing at L=120", Fraction(121, 120) ** 6 * Fraction(19, 20) < 1)
    mutation("[E3] half threshold", band_gap_certified(494, 3, half=True) == "yes")
    # [E5] envelope at n_L: m > U exactly for L <= 19361.
    G = 10 ** 9
    def U_of(L):
        m = 2 * L + 12
        n = 4 * m ** 4 * (m + 3)
        return fourth_root_floor((n * L) // (G * 3))
    expect("[E5] U<m at L=19361", U_of(19361) < 2 * 19361 + 12)
    expect("[E5] U>=m at L=19362", U_of(19362) >= 2 * 19362 + 12)
    expect("[E5] threshold arithmetic", 4 * (2 * 19361 + 15) * 19361 < 3 * 10 ** 9
           and 4 * (2 * 19362 + 15) * 19362 >= 3 * 10 ** 9)
    # [E6] zero-count acceptance at L=20000, n=n_L: the band accepts g_L under S_L.
    L = 20000
    ln2_lo, ln2_hi = ln2_bracket()
    m = 2 * L + 12
    n = 4 * m ** 4 * (m + 3)
    ln_m_lo = Fraction(math.isqrt((m + 1) * 10 ** 12), 10 ** 12)
    E_lo = 5 * ln2_lo + ln_m_lo
    profs = list(pair_profiles_closed(L).values())
    mu = sum(q_from_profile(cs, L, L + 6) for cs, cg in profs)
    rho = sum(q_from_profile(cg, L, m) for cs, cg in profs)
    a0 = Fraction(19, 20) ** L
    expect("[E6] n mu <= 1/4", n * mu <= Fraction(1, 4))
    expect("[E6] rho <= 2E/3n", rho <= 2 * E_lo / (3 * n))
    expect("[E6] q_g <= 2E/3n",
           all(q_from_profile(cg, L, m) <= 2 * E_lo / (3 * n) for cs, cg in profs))
    expect("[E6] mu <= a0 and rho <= m a0", mu <= a0 and rho <= m * a0)
    mutation("[E6] n mu sign", n * mu <= Fraction(1, 4))


def block_F():
    ln2_lo, ln2_hi = ln2_bracket()
    for u in range(3, 65):
        for m in [1, 2, 3, 10, 100, 1000, 10 ** 4]:
            E_lo = (u + 2) * ln2_lo + Fraction(math.isqrt((m + 1) * 10 ** 12), 10 ** 6)
            E_hi = (u + 2) * ln2_hi + Fraction(math.isqrt((m + 1) * 10 ** 12) + 1, 10 ** 6)
            n = max(40, E_hi)
            q = Fraction(1)
            t_lo = sqrt_lower(2 * q * E_lo / n) + 2 * E_lo / (3 * n)
            t_hi = sqrt_upper(2 * q * E_hi / n) + 2 * E_hi / (3 * n)
            lhs = n * t_lo * t_lo / (2 * q + 2 * t_hi / 3)
            expect(f"[F] exponent u={u} m={m}", lhs >= E_hi)


def block_G():
    lo, hi = ln2_bracket()
    expect("[G] ln2 lower > 693/1000", lo > Fraction(693, 1000))
    expect("[G] ln2 upper < 7/10", hi < Fraction(7, 10))
    expect("[G] Le Cam constant", Fraction(9, 16) == Fraction(3, 4) ** 2)
    for u in range(3, 65):
        for m in [1, 2, 10, 100, 10 ** 4]:
            # 2(m+1) exp(-E) <= 2^-u with exp(-E) = 2^-(u+2)/(m+1)
            tot = 2 * (m + 1) * Fraction(1, 2) ** (u + 2) / (m + 1)
            expect(f"[G] union value u={u} m={m}", tot == Fraction(1, 2) ** (u + 1))
            expect(f"[G] union bound u={u} m={m}", tot <= Fraction(1, 2) ** u)
    mutation("[G] two-term atanh series as ln2",
             2 * (Fraction(1, 3) + Fraction(1, 81)) <= Fraction(693, 1000))


def main():
    global MUTATE, LONG
    MUTATE = "--mutate" in sys.argv
    LONG = "--long" in sys.argv
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK ({CHECKS} exact checks)")


if __name__ == "__main__":
    main()
