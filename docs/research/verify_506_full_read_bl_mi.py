#!/usr/bin/env python3
"""Exact verifier for docs/research/full-read-bl-mi-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only. No randomness, no floating
point in any decision. Every check is exact integer/Fraction arithmetic.
"""
import itertools
from collections import Counter
from fractions import Fraction as Fr
from math import gcd

LAM9 = 10000
C0 = 1 << 40

def ok(msg):
    print(f"[ok] {msg}")

def ceil_log2(x):
    """ceil(log2(x)) for integer x>=1, exact."""
    assert x >= 1
    return (x - 1).bit_length()

def kcounts(w, k):
    n = len(w)
    return Counter(w[i:i+k] if i+k <= n else w[i:] + w[:i+k-n] for i in range(n))

def is_periodic(w):
    n = len(w)
    return any(n % p == 0 and w == w[:p] * (n // p) for p in range(1, n))

def lag_counts(w, t, letters):
    """Counter (a,b) -> #{i: w[i]=a, w[(i+t)%n]=b}."""
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i+t) % n])] += 1
    return c

def mi_ratios(S, g, u=3):
    """Exact MI-9 threshold ratios tau_w^2/(gap_w/2)^2 and exponent lower
    bounds at the X5(2)-certified scale n0 = C0*h^4*u/(52500*L) (B=h),
    for every differing w in supp_9(g). Returns list of tuples."""
    L, h = len(g), len(S)
    c9g = kcounts(g, 9); c9S = kcounts(S, 9)
    n0 = Fr(C0) * Fr(h)**4 * u / (52500 * L)
    out = []
    for w, cg in c9g.items():
        cs = c9S.get(w, 0)
        if cs * L == cg * h:
            continue
        F = Fr(cg, L); f = Fr(cs, h); gap = abs(f - F)
        Bw = ceil_log2(2 * L // cg) if (2 * L) % cg == 0 else None
        # exact Bw = ceil(log2(2/F)) = ceil(log2(2L/cg))
        # compute via integer comparisons:
        Bw = 0
        while (1 << Bw) * cg < 2 * L:
            Bw += 1
        tau2 = Fr(LAM9) * (F + Fr(1, L)) * (u + Bw) / n0
        ratio = tau2 / (gap * gap / 4)
        denom = 400 * (f + Fr(1, L)) + Fr(17, 15) * (gap / 2)
        expo = n0 * (gap / 2)**2 / denom
        out.append((w, cg, cs, Bw, ratio, expo))
    return out

def main():
    # [A] elementary constants and the ratio algebra of MI-9
    assert Fr(8, 3) > 2  # e > 8/3 > 2, hence ln 2 < 1
    ok("ln2 < 1 (e > 8/3 > 2, exact partial sum)")
    # Spot-check the exact ratio identity/bound:
    # tau_w^2/(gap/2)^2 at n0=C0*h^4*u/(52500*L) equals
    # 4*LAM9*52500*(cg+1)*(u+Bw)*L^2 / (C0*u*d^2*h^2*Nred^2)  (tau uses n0)
    # and is <= 4*LAM9*52500*(cg+1)*(1+Bw/u)/(C0*d^2*Nred^2).
    for (L, h, cg, cs, u) in [(400,402,1,1,3),(400,402,392,393,3),
                              (36,40,1,1,3),(36,40,9,11,5),(100,150,50,74,3),
                              (11857,11863,1,1,3),(11857,20000,100,167,4)]:
        d = gcd(L, h); L1, h1 = L // d, h // d
        Nred = L1 * cs - h1 * cg
        assert Nred != 0
        Bw = 0
        while (1 << Bw) * cg < 2 * L: Bw += 1
        gap = abs(Fr(cs, h) - Fr(cg, L))
        n0 = Fr(C0) * Fr(h)**4 * u / (52500 * L)
        tau2 = Fr(LAM9) * (Fr(cg, L) + Fr(1, L)) * (u + Bw) / n0
        actual = tau2 / (gap * gap / 4)
        bound = Fr(4*LAM9*52500*(cg+1)) * (1 + Fr(Bw, u)) * Fr(L*L) / Fr(C0*d*d*h*h*Nred*Nred)
        bound2 = Fr(4*LAM9*52500*(cg+1)) * (1 + Fr(Bw, u)) / Fr(C0*d*d*Nred*Nred)
        assert actual == bound and bound <= bound2, (L,h,cg,cs)
    ok("MI-9 ratio identity at n0 and (L/h)^2<1 bound (exact, 7 tuples)")

    # [B] LARGE-d implication constants (note Section 4)
    # Exponent denominator: 4*(400*(1+1/L) + (17/30)) <= 4*(7600/18+17/30) < 1700 for L>=18.
    assert 4 * (Fr(7600, 18) + Fr(17, 30)) < 1700
    ok("exponent denominator factor 4*(400(1+1/18)+17/30) < 1700 (exact)")
    # LARGE hypothesis: d^2 > 4*LAM9*52500*(L+1)*(3+Bmax(L))/(3*C0), Bmax=ceil(log2(2L)).
    # It implies the exponent condition d^2 >= (4/3)*52500*1700*L/C0 * (1/ln2 bound via ln2<1,
    # u/(u+1)>=3/4): sufficient that
    #   4*LAM9*52500*(L+1)*(3+Bmax)/(3*C0) >= (4/3)*52500*1700*L/C0
    # i.e. LAM9*(L+1)*(3+Bmax) >= 1700*L.  Check the stronger clean form used in the note:
    # (L+1)*(3+Bmax(L)) >= 9*L for all L>=18 follows from Bmax>=6 and (L+1)/L>1;
    # here check LAM9*(L+1)*(3+Bmax) >= 1700*L for L=18..2000 (finite evidence;
    # the all-L step is the analytic bound (1+1/L)(3+Bmax) >= 9 > 1700/10000 in the note).
    for L in range(18, 2001):
        Bmax = ceil_log2(2 * L)
        assert Bmax >= 6
        assert LAM9 * (L + 1) * (3 + Bmax) >= 1700 * L
    ok("LARGE => exponent side: LAM9*(L+1)*(3+ceil(log2(2L))) >= 1700*L for L=18..2000 (exact loop; all-L step in note)")

    # [C] small-count exponent and Bmax thresholds (note Section 5)
    # Exponent for cg<=1000, any d>=1: C0*(3/4) >= 210000*(400*1001+201)  [ln2<1, u/(u+1)>=3/4]
    assert Fr(C0 * 3, 4) >= 210000 * (400 * 1001 + 201)
    ok("small-count exponent: C0*3/4 >= 210000*400601 (exact; covers cg<=1000, d>=1)")
    def bmax(c, d, u):
        # largest B>=0 with 4*LAM9*52500*(c+1)*(u+B) < C0*u*d^2
        B = 0
        while 4*LAM9*52500*(c+1)*(u+B) < C0*u*d*d:
            B += 1
        return B - 1
    for (c, d, u) in [(1, 2, 3), (1, 4, 3), (1, 4, 5)]:
        B = bmax(c, d, u)
        assert 4*LAM9*52500*(c+1)*(u+B) < C0*u*d*d
        assert not (4*LAM9*52500*(c+1)*(u+B+1) < C0*u*d*d)
        print(f"    NUMERIC-INT Bmax(c={c},d={d},u={u}) = {B}")
    ok("small-count threshold Bmax exact at (c,d,u)=(1,2,3),(1,4,3),(1,4,5)")

    # [D] finite pattern checks for the d=2 and d=3 forcing proofs (evidence only;
    # the proofs for all L1 are in the note, Sections 3-4)
    # d=2 binary balanced: lag-1 AA count divisible by L1 => alternating.
    for L1 in range(2, 7):
        L = 2 * L1; cnt = 0
        for ones in itertools.combinations(range(L), L1):
            w = ['A'] * L
            for i in ones: w[i] = 'C'
            w = ''.join(w)
            aa = sum(1 for i in range(L) if w[i] == 'A' and w[(i+1) % L] == 'A')
            if aa % L1: continue
            cnt += 1
            assert w[0] != w[1] and all(w[i] != w[(i+1) % L] for i in range(L)), w
        assert cnt >= 2
    ok("finite d=2 pattern (L1=2..6): balanced + lag1-divisible => alternating (evidence)")
    # d=3 binary (k_A=1,k_C=2 in units of L1): lag1 all divisible by L1 and lag2 AA divisible => period 3.
    for L1 in range(2, 5):
        L = 3 * L1; cnt = 0
        for ones in itertools.combinations(range(L), L1):
            w = ['C'] * L
            for i in ones: w[i] = 'A'
            w = ''.join(w)
            good = True
            for t in (1, 2):
                lc = lag_counts(w, t, 'AC')
                alpha = sum(1 for i in range(L) if w[i] == 'A' and w[(i+t) % L] == 'A')
                if alpha % L1: good = False; break
                # all lag-t counts divisible:
                if any(v % L1 for v in lc.values()): good = False; break
            if not good: continue
            cnt += 1
            assert all(w[i] == w[(i+3) % L] for i in range(L)), w
        assert cnt >= 3, (L1, cnt)
    ok("finite d=3 binary pattern (L1=2..4): lag1+lag2 divisible => period 3 (evidence)")
    # d=3 ternary (1,1,1): lag1 divisible => period 3.
    for L1 in (2, 3):
        L = 3 * L1
        # generate words with each letter L1 times via permutations of multiset indices:
        base = (['A'] * L1 + ['C'] * L1 + ['G'] * L1)
        seen = set(); cnt = 0
        for perm in itertools.permutations(base):
            if perm in seen: continue
            seen.add(perm)
            w = ''.join(perm)
            lc = lag_counts(w, 1, 'ACG')
            if any(v % L1 for v in lc.values()): continue
            cnt += 1
            assert all(w[i] == w[(i+3) % L] for i in range(L)), w
        assert cnt >= 6, (L1, cnt)
    ok("finite d=3 ternary pattern (L1=2,3): lag1-divisible => period 3 (evidence)")

    # [E] the period-6 pair (L=18,h=24,d=6): Delta=0, order-1 equal, order-9 differs,
    # both non-primitive; MI holds at certified scale (finite instance).
    g = 'CCACAACCACAACCACAA'
    S = 'CCAACACCAACACCAACACCAACA'
    L, h = len(g), len(S); g0 = h - L; d = gcd(L, h)
    assert (L, h, d, g0) == (18, 24, 6, 6)
    assert is_periodic(g) and is_periodic(S)
    assert all(g[i] == g[(i+6) % L] for i in range(L))
    assert all(S[i] == S[(i+6) % h] for i in range(h))
    for a in 'ACGT':
        assert Fr(g.count(a), L) == Fr(S.count(a), h)
    for s in range(1, 9):
        lg = lag_counts(g, s, 'ACGT'); lS = lag_counts(S, g0 + s, 'ACGT')
        for a in 'ACGT':
            for b in 'ACGT':
                assert Fr(lS.get((b, a), 0), h) == Fr(lg.get((b, a), 0), L), (s, a, b)
    ok("period-6 pair (18,24): Delta_{s,a,b}=0 for all s=1..8,a,b; order-1 equal (exact)")
    res = mi_ratios(S, g, u=3)
    assert res, "expected differing 9-mers"
    for (w, cg, cs, Bw, ratio, expo) in res:
        assert ratio < 1 and expo > 4  # expo > u+1=4 > (u+1)ln2
    print(f"    NUMERIC-INT differing 9-mers in period-6 pair: {len(res)}; first cg,cs = {res[0][1]},{res[0][2]}")
    ok("period-6 pair: every differing w satisfies MI-9 at certified scale, u=3 (exact)")

    # [F] guard3 run family: formulas at finite m, Delta != 0, and parametric
    # certified-scale threshold failure at m = 2^3200 (d=2; outside R since Delta!=0).
    for m in (20, 50):
        gg = 'A' * m + 'C' * m; SS = 'A' * (m+1) + 'C' * (m+1)
        LL, hh = len(gg), len(SS)
        assert Fr(gg.count('A'), LL) == Fr(SS.count('A'), hh)
        c9g = kcounts(gg, 9); c9S = kcounts(SS, 9)
        assert c9g['A'*8 + 'C'] == 1 and c9S['A'*8 + 'C'] == 1
        N = LL * c9S['A'*9] - hh * c9g['A'*9]
        assert N == 16, (m, N)
        # Delta_1(A,A) = R_S(g0+1;A,A) - R_g(1;A,A) != 0
        lg = lag_counts(gg, 1, 'AC'); lS = lag_counts(SS, (hh-LL) + 1, 'AC')
        delta = Fr(lS.get(('A','A'), 0), hh) - Fr(lg.get(('A','A'), 0), LL)
        assert delta != 0, (m, delta)
    ok("run family m=20,50: order-1 equal, boundary cg=cs=1, numerator(A^9)=16, Delta_1(A,A)!=0 (exact)")
    # Parametric exact ratio at m=2^3200 for boundary w (cg=cs=1), u=3, certified n0.
    m = 1 << 3200; LL = 2 * m; hh = 2 * m + 2; u = 3
    Bw = ceil_log2(2 * LL)  # cg=1: 2/F = 2L
    gap = abs(Fr(1, hh) - Fr(1, LL))
    n0 = Fr(C0) * Fr(hh)**4 * u / (52500 * LL)
    tau2 = Fr(LAM9) * (Fr(1, LL) + Fr(1, LL)) * (u + Bw) / n0
    ratio = tau2 / (gap * gap / 4)
    assert ratio > 1
    print(f"    NUMERIC-INT Bw at m=2^3200: {Bw}; ratio>1 certified exact (ratio numerator/denominator digits: {len(str(ratio.numerator))}/{len(str(ratio.denominator))})")
    ok("run family parametric m=2^3200: boundary-w MI threshold ratio > 1 at certified scale (exact big-int)")
    # Parametric Delta_1(A,A) for the same family, from the run counts:
    # lag-1 AA count in g (=A^mC^m) is m-1; lag-(g0+1)=lag-3 AA count in
    # S (=A^{m+1}C^{m+1}) is (m+1)-3=m-2 (starts in the A-run whose +3
    # position is still in the A-run).  Cross-multiplying, the difference
    # is nonzero iff (m-2)*(2m) != (m-1)*(2m+2), checked at m=2^3200.
    assert (m - 2) * (2 * m) != (m - 1) * (2 * m + 2)
    delta1p = Fr(m - 2, hh) - Fr(m - 1, LL)
    assert abs(delta1p) >= Fr(1, 2 * LL)  # direct >=1/(2L) gap (audit R3a)
    ok("run family parametric m=2^3200: Delta_1(A,A)!=0 from run counts (exact big-int)")

    # [G] exhaustive binary-balanced (L,h)=(16,20), d=4: every Delta-matching
    # pair (via AA profiles; binary marginals make AA determine R(s)) is non-primitive.
    # Proper two-sided enumeration (audit repair): store *all* g-words per
    # AA profile (not one representative), count matching words on both
    # sides separately, and assert primitivity failure for each of them.
    def aa_profile_bits(x, n, lags):
        mask = (1 << n) - 1; ax = (~x) & mask; prof = []
        for t in lags:
            rot = ((x >> t) | ((x << (n - t)) & mask)) & mask
            prof.append((ax & ((~rot) & mask)).bit_count())
        return prof
    LL, hh = 16, 20; dd = gcd(LL, hh); l1, h1 = LL // dd, hh // dd; gg0 = hh - LL
    gmap = {}
    for comb in itertools.combinations(range(LL), LL // 2):
        x = 0
        for i in comb: x |= 1 << i
        p = aa_profile_bits(x, LL, range(1, 9))
        if any(v % l1 for v in p): continue
        gmap.setdefault(tuple(v // l1 for v in p), []).append(x)
    nmatch = 0; gmatch_keys = set(); prim_s = 0; prim_g = 0
    for comb in itertools.combinations(range(hh), hh // 2):
        x = 0
        for i in comb: x |= 1 << i
        p = aa_profile_bits(x, hh, range(gg0 + 1, gg0 + 9))
        if any(v % h1 for v in p): continue
        key = tuple(v // h1 for v in p)
        if key in gmap:
            nmatch += 1; gmatch_keys.add(key)
            sw = ''.join('C' if (x >> i) & 1 else 'A' for i in range(hh))
            assert is_periodic(sw), sw
            prim_s += 0 if is_periodic(sw) else 1
    gcount = 0
    for key in gmatch_keys:
        for gx in gmap[key]:
            gcount += 1
            gw = ''.join('C' if (gx >> i) & 1 else 'A' for i in range(LL))
            assert is_periodic(gw), gw
            prim_g += 0 if is_periodic(gw) else 1
    assert nmatch >= 1 and gcount >= 1
    assert nmatch == 6 and gcount == 6 and prim_s == 0 and prim_g == 0, (nmatch, gcount, prim_s, prim_g)
    print(f"    NUMERIC-INT (16,20): matching words g={gcount} S={nmatch}, primitive g={prim_g} S={prim_s}")
    ok(f"exhaustive binary-balanced (16,20): {gcount}+{nmatch} matching words, every match non-primitive on both sides (proper two-sided enumeration; exact)")

    # [I] finite primitive member of R at (L,h)=(40,44), d=4 (found by local
    # search during exploration; every property below is checked exactly here).
    # Both words are binary balanced; lag profiles are constant 1/4.
    g40 = 'AACAACCACCCCCCCAAACCACAAACACACCACAAACCAA'
    S44 = 'CCACACAACACCACCAAACCCACAACACACACCCACACCAAAAA'
    L, h = len(g40), len(S44); g0 = h - L; d = gcd(L, h)
    assert (L, h, d, g0) == (40, 44, 4, 4)
    assert not is_periodic(g40) and not is_periodic(S44)
    # S in C506(40): all 44 cyclic 39-mers distinct => singleton own-length fibre
    mers39 = {S44[i:i+39] if i+39 <= h else S44[i:] + S44[:i+39-h] for i in range(h)}
    assert len(mers39) == h
    for a in 'ACGT':
        assert Fr(g40.count(a), L) == Fr(S44.count(a), h)
    for s in range(1, 9):
        lg = lag_counts(g40, s, 'ACGT'); lS = lag_counts(S44, g0 + s, 'ACGT')
        for a in 'ACGT':
            for b in 'ACGT':
                assert Fr(lS.get((b, a), 0), h) == Fr(lg.get((b, a), 0), L), (s, a, b)
    res = mi_ratios(S44, g40, u=3)
    assert res
    for (w, cg, cs, Bw, ratio, expo) in res:
        assert ratio < 1 and expo > 4
    assert max(r[4] for r in res) < Fr(1, 100000)
    print(f"    NUMERIC-INT finite R pair (40,44): differing 9-mers {len(res)}, all MI-9 hold at certified scale, u=3; max threshold ratio < 1/100000 (exact)")
    ok("finite primitive R pair (40,44): Delta=0 all s,a,b; S distinct 39-mers; MI-9 holds for every differing w (exact)")

    # [H] composition bookkeeping (unchanged imports)
    assert 125 * C0 < (1 << 4148) < (1 << 4149)
    ok("125*2^40 < 2^4148 < 2^4149 (U_aud''' and C=2^4149 unchanged)")

    # [J] Template for the certified-scale counterexample family in R
    # (note Section 6.3).  Q is an explicit binary block of length M=490;
    # P is Q with the symbols at the two sites q1=20, q2=37 swapped
    # (Q: A,C; P: C,A).  The segment starting at 87 is a dictionary segment
    # containing every pattern w with delta_w != 0 below (checked directly
    # as fq[w]>=1).  The marker K is Q[54:78].
    QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAA'
            'CAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACAC'
            'AAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCA'
            'CACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCC'
            'ACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCC'
            'AAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAA'
            'AACACCCCCCAAAAACCCCCCACCCACCACCACA')
    Mblk = len(QSTR); q1, q2 = 20, 37
    assert Mblk == 490 and QSTR[q1] == 'A' and QSTR[q2] == 'C'
    Plist = list(QSTR); Plist[q1] = 'C'; Plist[q2] = 'A'; PSTR = ''.join(Plist)
    # site spacing: >=9 from block ends (so sites +-8 lie inside the block),
    # the two sites >=17 apart, and the gap from q2 to the next block's q1 >=17.
    assert q1 >= 9 and q2 - q1 >= 17 and Mblk - q2 >= 9 and Mblk - (q2 - q1) >= 17
    ok("template [J]: M=490, sites q1=20 (A->C), q2=37 (C->A), spacing >=17 and >=9 from ends (exact)")
    # Lag-variation cancellation: for each site and lag s=1..8 compute
    # dV = e_{(L_s,v)}+e_{(v,R_s)}-e_{(L_s,t)}-e_{(t,R_s)}; the two sites sum to 0.
    def site_dv(q, t, v):
        out = {}
        for s in range(1, 9):
            Ls, Rs = QSTR[q - s], QSTR[q + s]
            for key, sign in [((Ls, v), 1), ((v, Rs), 1), ((Ls, t), -1), ((t, Rs), -1)]:
                out[(s,) + key] = out.get((s,) + key, 0) + sign
        return out
    dv1 = site_dv(q1, 'A', 'C'); dv2 = site_dv(q2, 'C', 'A')
    for s in range(1, 9):
        assert QSTR[q1 - s] != QSTR[q1 + s]                      # site-1 neighbours mixed
        assert QSTR[q2 - s] == QSTR[q1 + s] and QSTR[q2 + s] == QSTR[q1 - s]  # site-2 swapped
        for a_ in 'AC':
            for b_ in 'AC':
                assert dv1.get((s, a_, b_), 0) + dv2.get((s, a_, b_), 0) == 0, (s, a_, b_)
    ok("template [J]: mixed/swapped site neighbours; lag variations of the two sites cancel for s=1..8 (exact)")
    # Marker K occurrences in QQ and QPQ (every length-24 window of any
    # S_a=Q^a P lies in one of these two words; note Section 6.3).
    Kmark = QSTR[54:78]
    assert len(Kmark) == 24 and PSTR[54:78] == Kmark
    def occ_list(word, pat):
        return [i for i in range(len(word) - len(pat) + 1) if word[i:i+len(pat)] == pat]
    assert occ_list(QSTR + QSTR, Kmark) == [54, 54 + Mblk]
    assert occ_list(QSTR + PSTR + QSTR, Kmark) == [54, 54 + Mblk, 54 + 2 * Mblk]
    ok("template [J]: marker K=Q[54:78] occurs in QQ and QPQ exactly at aligned starts (exact)")
    # Per-block 9-mer contributions by starting block, and delta_w=P-Q.
    def block9(block, nxt):
        WW = block + nxt
        return Counter(WW[i:i+9] for i in range(Mblk))
    fq9 = block9(QSTR, QSTR); fp9 = block9(PSTR, QSTR)
    delta9 = {w: fp9.get(w, 0) - fq9.get(w, 0) for w in set(fq9) | set(fp9)}
    delta9 = {w: v for w, v in delta9.items() if v != 0}
    Dmax = max(abs(v) for v in delta9.values())
    assert delta9 and Dmax == 1 and all(fq9[w] >= 1 for w in delta9)
    print(f"    NUMERIC-INT template: M={Mblk}, differing-per-block patterns={len(delta9)}, Dmax={Dmax}, min fq on delta patterns={min(fq9[w] for w in delta9)}")
    ok("template [J]: delta_w patterns nonempty, |delta_w|<=1, fq[w]>=1 on every delta pattern (dictionary segment, exact)")

    # [K] Small instances a=2,3 of the family g_a=Q^{a-1}P, S_a=Q^a P:
    # Delta=0, 9-mer count formulas cg=a*fq+delta, cs=(a+1)*fq+delta,
    # distinct (L-1)-mers of S_a (hence S_a in C_506 and primitive),
    # marker occurrences, P-block uniqueness, and W_block(S_a)=68/h.
    for a_ in (2, 3):
        gg = QSTR * (a_ - 1) + PSTR; SS = QSTR * a_ + PSTR
        LL, hh = len(gg), len(SS); gg0 = hh - LL
        assert (LL, hh, gg0) == (a_ * Mblk, (a_ + 1) * Mblk, Mblk) and gcd(LL, hh) == Mblk
        for ch in 'ACGT':
            assert Fr(gg.count(ch), LL) == Fr(SS.count(ch), hh)
        for s in range(1, 9):
            lg = lag_counts(gg, s, 'ACGT'); lS = lag_counts(SS, gg0 + s, 'ACGT')
            for aa in 'ACGT':
                for bb in 'ACGT':
                    assert Fr(lS.get((bb, aa), 0), hh) == Fr(lg.get((bb, aa), 0), LL), (s, aa, bb)
        cg9 = kcounts(gg, 9); cs9 = kcounts(SS, 9)
        for w in set(cg9) | set(cs9):
            assert cg9.get(w, 0) == a_ * fq9.get(w, 0) + delta9.get(w, 0), w
            assert cs9.get(w, 0) == (a_ + 1) * fq9.get(w, 0) + delta9.get(w, 0), w
        assert sum(1 for w in cg9 if delta9.get(w, 0) != 0) == len(delta9)
        mersL1 = {(SS + SS)[i:i + LL - 1] for i in range(hh)}
        assert len(mersL1) == hh and not is_periodic(SS)
        assert [i for i in range(hh) if (SS + SS)[i:i+24] == Kmark] == [54 + i * Mblk for i in range(a_ + 1)]
        assert [i for i in range(hh) if (SS + SS)[i:i+Mblk] == PSTR] == [a_ * Mblk]
        # W_block: B_r = letter-count vector of the length-Mblk window at r.
        SS2 = SS + SS
        Bvecs = []
        for i in range(hh):
            win = SS2[i:i+Mblk]
            Bvecs.append((win.count('A'), win.count('C')))
        meanA = Fr(sum(v[0] for v in Bvecs), hh); meanC = Fr(sum(v[1] for v in Bvecs), hh)
        Wblock = sum((Fr(v[0]) - meanA) ** 2 + (Fr(v[1]) - meanC) ** 2 for v in Bvecs) / hh
        assert Wblock == Fr(68, hh), (a_, Wblock)
    ok("small instances a=2,3 [K]: Delta=0, 9-mer formulas, distinct (L-1)-mers, marker/P uniqueness, W_block=68/h (exact)")

    # [L] Parametric certified-scale failure for all block counts a>=A1
    # (note Section 6.3).  For a delta pattern w: cg=a*fq[w]+delta_w>=a-1,
    # Nred=-delta_w, d=M, L=a*M, h=(a+1)*M.  The exact threshold ratio at
    # exponent u is ratio_lower*(u+Bw)/u with
    # ratio_lower = 4*LAM9*52500*(cg+1)*L^2/(C0*d^2*h^2*delta_w^2)
    # and (u+Bw)/u>=1 for all u>=1, so ratio_lower>1 implies threshold
    # failure at n0 for every u>=3 (and every B>=h at the minimal B=h
    # certified scale).  Both factors (cg+1) and (L/h)^2 increase in a.
    A1 = (C0 * Mblk * Mblk * Dmax * Dmax) // (LAM9 * 52500) + Dmax + 2
    LLp, hhp = A1 * Mblk, (A1 + 1) * Mblk
    assert gcd(LLp, hhp) == Mblk and A1 >= 2
    minratio = None
    for w, dw_ in delta9.items():
        cgp = A1 * fq9[w] + dw_
        assert cgp > 1000, w
        rl = Fr(4 * LAM9 * 52500 * (cgp + 1) * LLp * LLp, C0 * Mblk * Mblk * hhp * hhp * dw_ * dw_)
        assert rl > 1, w
        if minratio is None or rl < minratio: minratio = rl
    Bmaxp = ceil_log2(2 * LLp)
    # (LARGE) fails at A1, hence for all larger a (RHS increases with L).
    assert Mblk * Mblk * 3 * C0 <= 4 * LAM9 * 52500 * (LLp + 1) * (3 + Bmaxp)
    # Letter gap lambda^2*W_block = (196/225)*(68/h) is below 1/(250*sqrt(L))
    # at A1 (integer form), hence for all larger a (ratio decreases in a).
    assert (13328 * 250) ** 2 * LLp < (225 * hhp) ** 2
    print(f"    NUMERIC-INT parametric family: A1={A1}, L(A1) digits={len(str(LLp))}, min ratio_lower numerator/denominator digits={len(str(minratio.numerator))}/{len(str(minratio.denominator))}, ratio_lower>1 exact")
    ok("parametric a>=A1 [L]: every differing w has cg>1000, uniform-in-u certified threshold ratio>1; (LARGE) fails; letter gap below 1/(250 sqrt L) (exact)")

    print("OK: all MI checks passed")

if __name__ == '__main__':
    main()
