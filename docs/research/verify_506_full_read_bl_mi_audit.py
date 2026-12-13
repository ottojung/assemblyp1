#!/usr/bin/env python3
"""Independent exact audit verifier for the MI note (#506 milestone 2, eps=1/20).

Audits docs/research/full-read-bl-mi-506.md on
origin/research/506-s49-mi-20261212 (head 3a508d92).  This script is written
from the definitions in guard3 Section 3.2 / guard4 Sections 4-6 and from the
template string reproduced below; it does not import the shipped verifier.

Standard library and fractions.Fraction only.  No randomness and no floating
point in any decision (printed float-free integer/Fraction values only).
Finite checks are labelled evidence; all-parameter assertions are checked
where the note gives a parametric formula (Sections 4-5 constants, the
run family at m=2^3200, and the a>=A1 template bound in Section 6.3).
"""
import itertools
from collections import Counter
from fractions import Fraction as Fr
from math import gcd

LAM9 = 10000
C0 = 1 << 40
LETTERS = "ACGT"


def ok(msg):
    print(f"[ok] {msg}")


def ceil_log2_int(x):
    """ceil(log2(x)) for integer x>=1, exact."""
    assert x >= 1
    return (x - 1).bit_length()


def bw_of(cg, L):
    """B_w = ceil(log2(2/F_w)), F_w=cg/L: least B>=0 with 2^B*cg >= 2L."""
    B = 0
    while (1 << B) * cg < 2 * L:
        B += 1
    return B


def cyclic_kcounts(w, k):
    n = len(w)
    ww = w + w[:k - 1]
    return Counter(ww[i:i + k] for i in range(n))


def lag_counts(w, t):
    n = len(w)
    return Counter((w[i], w[(i + t) % n]) for i in range(n))


def is_periodic_str(w):
    n = len(w)
    return any(w == w[:p] * (n // p) for p in range(1, n) if n % p == 0)


def mi_ratios_at_n0(S, g, u=3):
    """Exact MI-9 threshold ratios and Bernstein exponents at the certified
    scale n0=C0*h^4*u/(52500*L) (B=h), for differing w in supp_9(g).
    Definitions are guard3 Section 3.2 restated in the audit note."""
    L, h = len(g), len(S)
    c9g = cyclic_kcounts(g, 9)
    c9S = cyclic_kcounts(S, 9)
    n0 = Fr(C0) * Fr(h) ** 4 * u / (52500 * L)
    out = []
    for w, cg in c9g.items():
        cs = c9S.get(w, 0)
        F = Fr(cg, L)
        f = Fr(cs, h)
        if f == F:
            continue
        gap = abs(f - F)
        Bw = bw_of(cg, L)
        tau2 = Fr(LAM9) * (F + Fr(1, L)) * (u + Bw) / n0
        ratio = tau2 / (gap * gap / 4)
        denom = 400 * (f + Fr(1, L)) + Fr(17, 15) * (gap / 2)
        expo = n0 * (gap / 2) ** 2 / denom
        out.append((w, cg, cs, Bw, ratio, expo))
    return out


def main():
    # ------------------------------------------------------------------
    # [A] Sections 4-5 constants: ln2<1, ratio identity, (LARGE), Theorem S.
    # e > 1+1+1/2+1/6 = 8/3 > 2, hence ln 2 < 1.
    assert Fr(1) + 1 + Fr(1, 2) + Fr(1, 6) == Fr(8, 3) > 2
    ok("ln 2 < 1 via e > 8/3 > 2 (exact partial sum)")

    # Ratio identity (Section 4, eq. (1)) on deterministic tuples, plus the
    # threshold-failure equivalence with the (h/L)^2 factor made explicit
    # (Section 6.1): ratio>1 iff
    #   4*LAM9*52500*(cg+1)*(u+Bw)*L^2 > C0*u*d^2*h^2*Nred^2.
    tuples = [(400, 402, 1, 1, 3), (400, 402, 392, 393, 3), (36, 40, 1, 1, 3),
              (36, 40, 9, 11, 5), (100, 150, 50, 74, 3),
              (11857, 11863, 1, 1, 3), (11857, 20000, 100, 167, 4),
              (980, 1470, 4, 7, 3), (1470, 1960, 7, 9, 7)]
    for (L, h, cg, cs, u) in tuples:
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        Nred = L1 * cs - h1 * cg
        assert Nred != 0
        Bw = bw_of(cg, L)
        gap = abs(Fr(cs, h) - Fr(cg, L))
        assert gap == Fr(abs(Nred), d * L1 * h1)
        n0 = Fr(C0) * Fr(h) ** 4 * u / (52500 * L)
        tau2 = Fr(LAM9) * (Fr(cg, L) + Fr(1, L)) * (u + Bw) / n0
        actual = tau2 / (gap * gap / 4)
        exact = Fr(4 * LAM9 * 52500 * (cg + 1) * (u + Bw) * L * L,
                   C0 * u * d * d * h * h * Nred * Nred)
        dropped = Fr(4 * LAM9 * 52500 * (cg + 1) * (1 + Fr(Bw, u)),
                     C0 * d * d * Nred * Nred)
        assert actual == exact <= dropped
        lhs = 4 * LAM9 * 52500 * (cg + 1) * (u + Bw) * L * L
        rhs = C0 * u * d * d * h * h * Nred * Nred
        assert (actual > 1) == (lhs > rhs)
        if actual > 1:
            # Section 6.1 inclusion step, with the (h/L)^2 factor present:
            # ratio>1 => Thm-S quantity > C0*u*d^2*Nred^2*(h/L)^2 >= C0*u*d^2.
            assert 4 * LAM9 * 52500 * (cg + 1) * (u + Bw) > C0 * u * d * d
    ok("MI-9 ratio identity at n0, dropped-factor bound, and the exact "
       "(h/L)^2 threshold equivalence (9 tuples)")

    # Section 4 exponent denominator: 4*(400*(1+1/L)+17/30)
    #   <= 4*(400*19/18+17/30) = 76102/45 < 1700 for L>=18.
    assert 4 * (400 * Fr(19, 18) + Fr(17, 30)) == Fr(76102, 45) < 1700
    # All-L step used for (LARGE) => exponent: for L>=18, Bmax(L)>=6, so
    # (L+1)*(3+Bmax(L))/L >= 9 and LAM9*(L+1)*(3+Bmax(L)) >= 1700*L.
    # The analytic step is proved in the audit note; here it is checked on
    # 18..2000 and at power-of-two boundaries (finite evidence for the form).
    probe_L = list(range(18, 2001))
    for k in range(5, 21):
        for delta in (-1, 0, 1):
            v = (1 << k) + delta
            if v >= 18:
                probe_L.append(v)
    for L in probe_L:
        Bmax = ceil_log2_int(2 * L)
        assert Bmax >= 6
        assert (L + 1) * (3 + Bmax) >= 9 * L
        assert LAM9 * (L + 1) * (3 + Bmax) >= 1700 * L
    ok("exponent denominator <1700; (L+1)(3+Bmax)>=9L and "
       "LAM9*(L+1)(3+Bmax)>=1700L on probe range (all-L step in note)")

    # (LARGE) numerical example at L=11857: d=12 suffices, d=11 does not.
    L = 11857
    Bmax = ceil_log2_int(2 * L)
    rhs_large = Fr(4 * LAM9 * 52500 * (L + 1) * (3 + Bmax), 3 * C0)
    assert Bmax == 15 and 12 * 12 > rhs_large and not (11 * 11 > rhs_large)
    print(f"    NUMERIC-INT LARGE at L=11857: Bmax={Bmax}, "
          f"rhs numerator/denominator digits="
          f"{len(str(rhs_large.numerator))}/{len(str(rhs_large.denominator))}")
    ok("(LARGE) at L=11857 holds for d=12 and fails for d=11 (exact)")

    # Section 5: (400+17/30)/2 = 12017/60 < 201 (the rounding in the
    # denominator 400(c+1)+201), the exponent constant, and closed-form
    # Bmax thresholds from 4*LAM9*52500*(c+1)*(u+B) < C0*u*d^2.
    assert (400 + Fr(17, 30)) / 2 == Fr(12017, 60) < 201
    assert Fr(C0 * 3, 4) >= 210000 * (400 * 1001 + 201)
    def bmax_closed(c, d, u):
        return (C0 * u * d * d - 1) // (4 * LAM9 * 52500 * (c + 1)) - u
    for (c, d, u) in [(1, 2, 3), (1, 4, 3), (1, 4, 5)]:
        B = bmax_closed(c, d, u)
        assert 4 * LAM9 * 52500 * (c + 1) * (u + B) < C0 * u * d * d
        assert not (4 * LAM9 * 52500 * (c + 1) * (u + B + 1) < C0 * u * d * d)
        print(f"    NUMERIC-INT Bmax(c={c},d={d},u={u}) = {B}")
    # c=1,d=4,u=3: Bw<=12562 iff L<=2^12561 (Bw=ceil(log2(2L))).
    assert ceil_log2_int(2 * (1 << 12561)) == 12562
    assert ceil_log2_int(2 * ((1 << 12561) + 1)) == 12563
    ok("small-count exponent constant, 12017/60<201 rounding, and closed-form "
       "Bmax thresholds incl. the finite L<=2^12561 boundary (exact)")

    # Composition bookkeeping quoted in the MI note Section 6.4.
    assert 125 * C0 < (1 << 4148) < (1 << 4149)
    ok("125*2^40 < 2^4148 < 2^4149 (composition constants unchanged)")

    # ------------------------------------------------------------------
    # [B] Section 3 finite patterns (evidence only; proof is analytic).
    # d=2, balanced binary: lag-1 pair counts all divisible by L1 => alternating.
    for L1 in range(2, 7):
        L = 2 * L1
        cnt = 0
        for ones in itertools.combinations(range(L), L1):
            w = ['A'] * L
            for i in ones:
                w[i] = 'C'
            w = ''.join(w)
            lc = lag_counts(w, 1)
            if any(v % L1 for v in lc.values()):
                continue
            cnt += 1
            assert all(w[i] != w[(i + 1) % L] for i in range(L))
        assert cnt >= 2
    ok("finite d=2 evidence (L1=2..6): lag1-divisible balanced => alternating")
    # d=3 binary (k_A=1,k_C=2 in units of L1): lag1 all + lag2 AA divisible
    # by L1 => period 3.
    for L1 in range(2, 5):
        L = 3 * L1
        cnt = 0
        for ones in itertools.combinations(range(L), L1):
            w = ['C'] * L
            for i in ones:
                w[i] = 'A'
            w = ''.join(w)
            good = True
            for t in (1, 2):
                lc = lag_counts(w, t)
                if any(v % L1 for v in lc.values()):
                    good = False
                    break
            if not good:
                continue
            cnt += 1
            assert all(w[i] == w[(i + 3) % L] for i in range(L))
        assert cnt >= 3
    ok("finite d=3 binary evidence (L1=2..4): lag1+lag2 divisible => period 3")
    # d=3 ternary (1,1,1): lag1 all divisible by L1 => period 3.
    for L1 in (2, 3):
        L = 3 * L1
        cnt = 0
        for apos in itertools.combinations(range(L), L1):
            rest = [i for i in range(L) if i not in apos]
            for cpos in itertools.combinations(rest, L1):
                w = ['G'] * L
                for i in apos:
                    w[i] = 'A'
                for i in cpos:
                    w[i] = 'C'
                w = ''.join(w)
                lc = lag_counts(w, 1)
                if any(v % L1 for v in lc.values()):
                    continue
                cnt += 1
                assert all(w[i] == w[(i + 3) % L] for i in range(L))
        assert cnt >= 6
    ok("finite d=3 ternary evidence (L1=2,3): lag1-divisible => period 3")
    # Section 3 count slip, corrected form: for (k_A,k_C)=(1,2), x=0 gives
    # K=[[0,1],[1,1]] (units of L1), so C->C transitions number L1 (not 2L1)
    # and the total is 3*L1=L.
    Kmat = [[0, 1], [1, 1]]
    assert [sum(r) for r in Kmat] == [1, 2]
    assert [Kmat[0][j] + Kmat[1][j] for j in range(2)] == [1, 2]
    for L1 in (1, 2, 7, 100):
        assert Kmat[1][1] * L1 == L1 and sum(sum(r) for r in Kmat) * L1 == 3 * L1
    ok("Section 3 (2,1)-case count: K=[[0,1],[1,1]], C->C count is L1, "
       "total 3*L1 (the corrected count)")

    # ------------------------------------------------------------------
    # [C] Finite instances quoted in Sections 6.2 and 7.
    # Period-6 pair (18,24): Delta=0, order-1 equal, MI holds at u=3.
    g6 = 'CCACAACCACAACCACAA'
    S6 = 'CCAACACCAACACCAACACCAACA'
    L6, h6 = len(g6), len(S6)
    assert (L6, h6, gcd(L6, h6)) == (18, 24, 6)
    assert is_periodic_str(g6) and is_periodic_str(S6)
    for a in LETTERS:
        assert Fr(g6.count(a), L6) == Fr(S6.count(a), h6)
    for s in range(1, 9):
        lg = lag_counts(g6, s)
        lS = lag_counts(S6, (h6 - L6) + s)
        for a in LETTERS:
            for b in LETTERS:
                assert Fr(lS.get((b, a), 0), h6) == Fr(lg.get((b, a), 0), L6)
    res6 = mi_ratios_at_n0(S6, g6, u=3)
    assert res6 and all(r[4] < 1 and r[5] > 4 for r in res6)
    print(f"    NUMERIC-INT period-6 pair: differing 9-mers={len(res6)}")
    ok("period-6 pair (18,24): Delta=0, order-1 equal, MI-9 holds at n0,u=3")

    # Finite primitive pair (40,44) in R \ R_res: Delta=0, S in C506 via
    # distinct 39-mers, MI-9 holds at n0 for every differing pattern, and
    # (LARGE) holds directly (d=4), which is what places it outside R_res.
    g40 = 'AACAACCACCCCCCCAAACCACAAACACACCACAAACCAA'
    S44 = 'CCACACAACACCACCAAACCCACAACACACACCCACACCAAAAA'
    L40, h40 = len(g40), len(S44)
    assert (L40, h40, gcd(L40, h40)) == (40, 44, 4)
    assert not is_periodic_str(g40) and not is_periodic_str(S44)
    m39 = cyclic_kcounts(S44, 39)
    assert len(m39) == h40 and all(v == 1 for v in m39.values())
    for a in LETTERS:
        assert Fr(g40.count(a), L40) == Fr(S44.count(a), h40)
    for s in range(1, 9):
        lg = lag_counts(g40, s)
        lS = lag_counts(S44, (h40 - L40) + s)
        for a in LETTERS:
            for b in LETTERS:
                assert Fr(lS.get((b, a), 0), h40) == Fr(lg.get((b, a), 0), L40)
    res40 = mi_ratios_at_n0(S44, g40, u=3)
    assert res40 and all(r[4] < 1 and r[5] > 4 for r in res40)
    assert max(r[4] for r in res40) < Fr(1, 100000)
    B40 = ceil_log2_int(2 * L40)
    assert 16 * 3 * C0 > 4 * LAM9 * 52500 * (L40 + 1) * (3 + B40)  # (LARGE)
    print(f"    NUMERIC-INT (40,44) pair: differing 9-mers={len(res40)}, "
          f"(LARGE) holds at d=4 (Bmax={B40})")
    ok("finite (40,44) pair: Delta=0, distinct 39-mers, MI-9 holds at n0, "
       "(LARGE) holds (hence in R \\ R_res)")

    # Run family (Section 7): direct counts at m=20,50; parametric
    # formulas at m=2^3200; direct lag-gap size |Delta_1(A,A)|>=1/(2L).
    for m in (20, 50):
        gg = 'A' * m + 'C' * m
        SS = 'A' * (m + 1) + 'C' * (m + 1)
        LL, hh = len(gg), len(SS)
        assert Fr(gg.count('A'), LL) == Fr(SS.count('A'), hh)
        c9g = cyclic_kcounts(gg, 9)
        c9S = cyclic_kcounts(SS, 9)
        assert c9g['A' * 8 + 'C'] == 1 and c9S['A' * 8 + 'C'] == 1
        assert c9g['A' * 9] == m - 8 and c9S['A' * 9] == m - 7
        lg = lag_counts(gg, 1)
        lS = lag_counts(SS, (hh - LL) + 1)
        assert lg.get(('A', 'A'), 0) == m - 1
        assert lS.get(('A', 'A'), 0) == m - 2
        assert Fr(lS.get(('A', 'A'), 0), hh) != Fr(lg.get(('A', 'A'), 0), LL)
    m = 1 << 3200
    LL, hh, u = 2 * m, 2 * m + 2, 3
    Bw = bw_of(1, LL)
    assert Bw == ceil_log2_int(2 * LL) == 3202
    gap = abs(Fr(1, hh) - Fr(1, LL))
    assert gap == Fr(1, 2 * m * (m + 1))  # Nred=-1, d=2, L1=m, h1=m+1
    n0 = Fr(C0) * Fr(hh) ** 4 * u / (52500 * LL)
    tau2 = Fr(LAM9) * (Fr(1, LL) + Fr(1, LL)) * (u + Bw) / n0
    ratio = tau2 / (gap * gap / 4)
    assert ratio > 1
    delta1 = Fr(m - 2, hh) - Fr(m - 1, LL)
    assert delta1 != 0 and (m - 2) * (2 * m) - (m - 1) * (2 * m + 2) == -4 * m + 2
    assert abs(delta1) >= Fr(1, 2 * LL)  # direct Theta(1/L) gap, m>=9 form
    print(f"    NUMERIC-INT run family m=2^3200: Bw={Bw}, ratio digits="
          f"{len(str(ratio.numerator))}/{len(str(ratio.denominator))}")
    ok("run family: Delta_1(A,A)!=0, |Delta_1|>=1/(2L) direct formula, "
       "boundary MI-9 threshold ratio>1 at n0 for m=2^3200 (exact)")

    # Exhaustive binary-balanced (16,20), done properly on both sides:
    # for binary balanced words the lag pair matrix is determined by the
    # AA count (AC=CA=n/2-AA, CC=AA), so Delta=0 iff AA profiles match
    # at lags 1..8 (g) resp. g0+s=5..12 (S).  Count *all* matching words
    # on both sides and their primitivity (no representative-only shortcut).
    def rot_mask(x, t, n):
        mask = (1 << n) - 1
        return ((x >> t) | ((x << (n - t)) & mask)) & mask

    def aa_profile(x, n, lags):
        mask = (1 << n) - 1
        ax = (~x) & mask
        out = []
        for t in lags:
            rot = rot_mask(x, t, n)
            out.append((ax & ((~rot) & mask)).bit_count())
        return tuple(out)

    def prim_count_profile(n, lags):
        # profile -> [total words, primitive words]; primitivity by
        # proper-divisor repetition of the bitmask pattern.
        mask = (1 << n) - 1
        divs = [p for p in range(1, n) if n % p == 0]
        table = {}
        for comb in itertools.combinations(range(n), n // 2):
            x = 0
            for i in comb:
                x |= 1 << i
            prim = True
            for p in divs:
                pat = x & ((1 << p) - 1)
                rep = 0
                shift = 0
                while shift < n:
                    rep |= pat << shift
                    shift += p
                if rep & mask == x:
                    prim = False
                    break
            key = aa_profile(x, n, lags)
            ent = table.setdefault(key, [0, 0])
            ent[0] += 1
            ent[1] += 1 if prim else 0
        return table

    # Validate the bitmask AA profile against the string definition.
    for x in (0b1010101010101010, 0b1111000011110000, 0b1000000000000001):
        w = ''.join('C' if (x >> i) & 1 else 'A' for i in range(16))
        assert aa_profile(x, 16, range(1, 9)) == tuple(
            sum(1 for i in range(16) if w[i] == 'A' and w[(i + t) % 16] == 'A')
            for t in range(1, 9))
    tg = prim_count_profile(16, list(range(1, 9)))
    ts = prim_count_profile(20, list(range(5, 13)))
    match_g = match_s = prim_g = prim_s = 0
    for ks, (ns, ps) in ts.items():
        for kg, (ng, pg) in tg.items():
            if all(a * 16 == b * 20 for a, b in zip(ks, kg)):
                match_s += ns
                prim_s += ps
                match_g += ng
                prim_g += pg
    assert match_s == 6 and match_g == 6 and prim_s == 0 and prim_g == 0
    print(f"    NUMERIC-INT (16,20): matching words g={match_g} S={match_s}, "
          f"primitive g={prim_g} S={prim_s}")
    ok("exhaustive binary-balanced (16,20): 6+6 matching words, all "
       "non-primitive on both sides (proper two-sided enumeration)")

    # ------------------------------------------------------------------
    # [D] Template [J], recomputed from the string.
    QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAA'
            'CAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACAC'
            'AAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCA'
            'CACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCC'
            'ACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCC'
            'AAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAA'
            'AACACCCCCCAAAAACCCCCCACCCACCACCACA')
    Mblk = len(QSTR)
    q1, q2 = 20, 37
    assert Mblk == 490 and QSTR[q1] == 'A' and QSTR[q2] == 'C'
    Plist = list(QSTR)
    Plist[q1] = 'C'
    Plist[q2] = 'A'
    PSTR = ''.join(Plist)
    assert QSTR.count('A') == PSTR.count('A') and QSTR.count('C') == PSTR.count('C')
    # Spacing: radius-8 neighbourhoods inside the block; site distances.
    assert q1 - 8 >= 0 and q2 + 8 < Mblk and q2 - q1 == 17
    site_pos = []
    for b in range(3):
        site_pos += [b * Mblk + q1, b * Mblk + q2]
    assert min(site_pos[i + 1] - site_pos[i] for i in range(len(site_pos) - 1)) == 17
    assert Mblk - (q2 - q1) == 473 >= 17
    ok("template: M=490, sites 20/37 (A->C, C->A in P), radius-8 inside "
       "block, consecutive site distance >=17")
    # Mixed/swapped neighbours and per-site lag variations delta_j(s):
    # site1 (t=A,v=C, mixed (L,R)) gives e_CC-e_AA in both orientations;
    # site2 (t=C,v=A, swapped mixed) gives e_AA-e_CC.  Sum is zero.
    def unit(aa, bb):
        return {('A', 'A'): 0, ('A', 'C'): 0, ('C', 'A'): 0, ('C', 'C'): 0}
    for s in range(1, 9):
        L1c, R1c = QSTR[q1 - s], QSTR[q1 + s]
        L2c, R2c = QSTR[q2 - s], QSTR[q2 + s]
        assert L1c != R1c
        assert L2c == R1c and R2c == L1c
        def variation(Lc, Rc, t, v):
            d = unit(0, 0)
            for key, sign in [((Lc, v), 1), ((v, Rc), 1), ((Lc, t), -1), ((t, Rc), -1)]:
                d[key] = d.get(key, 0) + sign
            return d
        d1 = variation(L1c, R1c, 'A', 'C')
        d2 = variation(L2c, R2c, 'C', 'A')
        assert d1 == {('A', 'A'): -1, ('A', 'C'): 0, ('C', 'A'): 0, ('C', 'C'): 1}
        assert d2 == {('A', 'A'): 1, ('A', 'C'): 0, ('C', 'A'): 0, ('C', 'C'): -1}
        for k in d1:
            assert d1[k] + d2[k] == 0
    ok("template lag variations: site1=e_CC-e_AA, site2=e_AA-e_CC, sum 0 "
       "for s=1..8 (mixed/swapped neighbours)")
    # Per-block lag function F_s(v) is the cyclic lag-s count of the block
    # word itself; F_s(P)=F_s(Q) is the same cancellation stated globally.
    for s in range(1, 9):
        assert lag_counts(PSTR, s) == lag_counts(QSTR, s)
    ok("template: cyclic lag-s counts of P and Q agree for s=1..8")
    # Marker K in every consecutive block pair, and in three blocks.
    Kmark = QSTR[54:78]
    assert len(Kmark) == 24 and PSTR[54:78] == Kmark
    def occ(word, pat):
        return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]
    assert occ(QSTR + QSTR, Kmark) == [54, 544]
    assert occ(QSTR + PSTR, Kmark) == [54, 544]
    assert occ(PSTR + QSTR, Kmark) == [54, 544]
    assert occ(QSTR + PSTR + QSTR, Kmark) == [54, 544, 1034]
    ok("marker K=Q[54:78] occurs in QQ, QP, PQ exactly at starts "
       "54 mod 490 (and in QPQ at 54,544,1034)")
    # Per-block 9-mer contributions by starting block, using only the
    # first 8 letters of the next block (the common prefix), as the note's
    # attribution requires; cross-checked against the full next block.
    def block9_next8(block):
        W = block + QSTR[:8]
        return Counter(W[i:i + 9] for i in range(Mblk))
    def block9_full(block, nxt):
        W = block + nxt
        return Counter(W[i:i + 9] for i in range(Mblk))
    fq9 = block9_next8(QSTR)
    fp9 = block9_next8(PSTR)
    assert fq9 == block9_full(QSTR, QSTR) and fp9 == block9_full(PSTR, QSTR)
    delta9 = {}
    for w in set(fq9) | set(fp9):
        v = fp9.get(w, 0) - fq9.get(w, 0)
        if v:
            delta9[w] = v
    Dmax = max(abs(v) for v in delta9.values())
    minfq = min(fq9[w] for w in delta9)
    assert len(delta9) == 36 and Dmax == 1 and minfq >= 2
    print(f"    NUMERIC-INT template: differing patterns={len(delta9)}, "
          f"Dmax={Dmax}, min q_w={minfq}")
    ok("template 9-mers: 36 differing patterns, |delta_w|=1, q_w>=2 on all")

    # ------------------------------------------------------------------
    # [E] Family instances a=2,3,4 by brute force; recovery decode a=2,3.
    for a in (2, 3, 4):
        gg = QSTR * (a - 1) + PSTR
        SS = QSTR * a + PSTR
        L, h = len(gg), len(SS)
        assert L == a * Mblk and h == (a + 1) * Mblk and gcd(L, h) == Mblk
        assert L < h < 2 * L
        for ch in LETTERS:
            assert Fr(gg.count(ch), L) == Fr(SS.count(ch), h)
        # Delta=0 directly (all letter pairs, all s=1..8).
        for s in range(1, 9):
            lg = lag_counts(gg, s)
            lS = lag_counts(SS, Mblk + s)
            for aa in LETTERS:
                for bb in LETTERS:
                    assert lS.get((bb, aa), 0) * L == lg.get((bb, aa), 0) * h
        # Per-block lag totals: C_g(s)=(a-1)F_s(Q)+F_s(P),
        # C_S(M0+s)=a*F_s(Q)+F_s(P) (cyclic reindexing in S).
        for s in range(1, 9):
            FQ = lag_counts(QSTR, s)
            FP = lag_counts(PSTR, s)
            exp_g = Counter()
            for k, v in FQ.items():
                exp_g[k] += (a - 1) * v
            for k, v in FP.items():
                exp_g[k] += v
            exp_S = Counter()
            for k, v in FQ.items():
                exp_S[k] += a * v
            for k, v in FP.items():
                exp_S[k] += v
            assert lag_counts(gg, s) == +exp_g
            assert lag_counts(SS, Mblk + s) == +exp_S
        # 9-mer formulas and exactly the delta patterns differ.
        cg9 = cyclic_kcounts(gg, 9)
        cs9 = cyclic_kcounts(SS, 9)
        for w in set(cg9) | set(cs9):
            assert cg9.get(w, 0) == a * fq9.get(w, 0) + delta9.get(w, 0)
            assert cs9.get(w, 0) == (a + 1) * fq9.get(w, 0) + delta9.get(w, 0)
            if delta9.get(w, 0):
                assert cg9.get(w, 0) >= 1
        assert {w for w in cg9 if delta9.get(w, 0)} == set(delta9)
        # Distinct (L-1)-mers of S (hence primitive + singleton fibre by
        # the imported guard3 criterion), marker and P uniqueness.
        SS2 = SS + SS
        mers = {(SS2)[i:i + L - 1] for i in range(h)}
        assert len(mers) == h and not is_periodic_str(SS)
        assert [i for i in range(h) if SS2[i:i + 24] == Kmark] == \
            [54 + i * Mblk for i in range(a + 1)]
        assert [i for i in range(h) if SS2[i:i + Mblk] == PSTR] == [a * Mblk]
        # W_block via length-M0 windows (missing-block form, guard4 4.1):
        # count of A in each window by prefix sums on SS2.
        pref = [0] * (len(SS2) + 1)
        for i, ch in enumerate(SS2):
            pref[i + 1] = pref[i] + (1 if ch == 'A' else 0)
        acnts = [pref[i + Mblk] - pref[i] for i in range(h)]
        meanA = Fr(sum(acnts), h)
        meanC = Fr(Mblk) - meanA
        Wblock = sum((Fr(v) - meanA) ** 2 + (Fr(Mblk - v) - meanC) ** 2
                     for v in acnts) / h
        assert Wblock == Fr(68, h), (a, Wblock)
    ok("family a=2,3,4 brute force: Delta=0, per-block lag and 9-mer "
       "formulas, distinct (L-1)-mers, marker/P uniqueness, W_block=68/h")
    # Recovery decode (note Section 6.3) implemented literally at a=2,3:
    # phase from first K, then site-1 deviant, else site-2 deviant, else
    # the complementary-arc interval [p2-M0, p1] with c == phase-1 (mod M).
    for a in (2, 3):
        SS = QSTR * a + PSTR
        L, h = a * Mblk, (a + 1) * Mblk
        SS2 = SS + SS
        p1, p2 = a * Mblk + q1, a * Mblk + q2
        for r in range(h):
            W = SS2[r:r + L - 1]
            d = W.find(Kmark)
            assert 0 <= d < Mblk and d + 24 <= L - 1
            phase = (54 - d) % Mblk
            assert phase == r % Mblk
            # Site-1 deviant positions are exactly the C's at phase-20
            # offsets (the range starts at the first phase-20 offset);
            # off-phase C's are ordinary template letters and are ignored.
            dev1 = [o for o in range((q1 - r) % Mblk, L - 1, Mblk) if W[o] == 'C']
            dev2 = [o for o in range((q2 - r) % Mblk, L - 1, Mblk) if W[o] == 'A']
            if dev1:
                assert len(dev1) == 1 and (r + dev1[0]) % h == p1
                rec = (p1 - dev1[0]) % h
            elif dev2:
                assert len(dev2) == 1 and (r + dev2[0]) % h == p2
                rec = (p2 - dev2[0]) % h
            else:
                cands = [c for c in range(p2 - Mblk, p1 + 1) if (c + 1) % Mblk == phase]
                assert len(cands) == 1
                rec = (cands[0] - (L - 1)) % h
            assert rec == r
    ok("recovery decode at a=2,3: phase + deviant/else-interval cases "
       "recover every start r (finite evidence for the all-a argument)")

    # ------------------------------------------------------------------
    # [F] Parametric bound at A1 and monotonicity in a (all a>=A1, all u).
    A1 = (C0 * Mblk * Mblk * Dmax * Dmax) // (LAM9 * 52500) + Dmax + 2
    assert A1 == 502843320 and A1 - 1 > 1000
    Lp, hp = A1 * Mblk, (A1 + 1) * Mblk
    assert gcd(Lp, hp) == Mblk
    # (LARGE) fails at A1 in exact integer form.
    Bp = ceil_log2_int(2 * Lp)
    assert Mblk * Mblk * 3 * C0 <= 4 * LAM9 * 52500 * (Lp + 1) * (3 + Bp)
    # ratio_step in a: (a/(a+1)) increases since (a+1)^2-a(a+2)=1;
    # letter-gap squared ratio a/(a+1)^2 decreases for a>=1 since
    # a(a+2)^2-(a+1)^3 = a^2+a-1 > 0.  Both identities checked at A1.
    assert (A1 + 1) ** 2 - A1 * (A1 + 2) == 1
    assert A1 * (A1 + 2) ** 2 - (A1 + 1) ** 3 == A1 * A1 + A1 - 1 > 0
    assert Fr(A1 + 1, A1 + 2) > Fr(A1, A1 + 1)
    assert Fr(A1 + 1, (A1 + 2) ** 2) < Fr(A1, (A1 + 1) ** 2)
    minrl = None
    for w, dw_ in delta9.items():
        qw = fq9[w]
        assert qw >= 1 and abs(dw_) == 1
        cgp = A1 * qw + dw_
        assert cgp > 1000
        rl = Fr(4 * LAM9 * 52500 * (cgp + 1) * Lp * Lp,
                C0 * Mblk * Mblk * hp * hp * dw_ * dw_)
        assert rl > 1
        # one-step monotonicity at A1 (cg+1 grows by qw>=1, (L/h)^2 grows)
        cg1 = (A1 + 1) * qw + dw_
        L1p, h1p = (A1 + 1) * Mblk, (A1 + 2) * Mblk
        rl1 = Fr(4 * LAM9 * 52500 * (cg1 + 1) * L1p * L1p,
                 C0 * Mblk * Mblk * h1p * h1p * dw_ * dw_)
        assert rl1 > rl
        if minrl is None or rl < minrl:
            minrl = rl
        # uniform in u: ratio(u) = rl*(u+Bw)/u >= rl > 1 at B=h.
        Bw = bw_of(cgp, Lp)
        for u in (3, 4, 5, 10, 100):
            assert rl * Fr(u + Bw, u) > 1
    # (LARGE)-failure monotonicity step A1 -> A1+1 (RHS nondecreasing):
    B1p = ceil_log2_int(2 * L1p)
    assert B1p >= Bp and (L1p + 1) * (3 + B1p) > (Lp + 1) * (3 + Bp)
    # Letter gap at A1, squared integer form:
    # lambda^2*68/h = 13328/(225h) < 1/(250 sqrt(L)).
    assert (13328 * 250) ** 2 * Lp < (225 * hp) ** 2
    print(f"    NUMERIC-INT parametric: A1={A1}, L(A1) digits={len(str(Lp))}, "
          f"min ratio_lower digits="
          f"{len(str(minrl.numerator))}/{len(str(minrl.denominator))}")
    ok("parametric a>=A1: cg>1000, ratio_lower>1 at A1 and increasing in a, "
       "uniform in u>=3 at B=h; (LARGE) fails; letter gap below threshold")

    print("OK: all MI audit checks passed")


if __name__ == '__main__':
    main()
