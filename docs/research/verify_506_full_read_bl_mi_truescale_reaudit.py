#!/usr/bin/env python3
"""Independent re-audit verifier for the repaired true-scale note (#506, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic in every assert (float() is used only for two diagnostic
magnitudes printed to the terminal, never in a decision).

Blocks:
[A] ln2 bracket and channel E[M^2] constants (replacement tight bracket).
[B] Template pattern data re-derived from Q (36 differing 9-mers, w* offsets).
[C] Theorem A' constants: B_w range/stability, MI exponent, letter ratio
    exactly 16, letter-variance coefficients, LIN9/UM acceptance constants,
    N_rej = 16*N_acc^rep, and the exact counterexample to old Theorem A(i).
[D] Straddle at B=h_a: Coeff/Cltr/Cup coefficients, the (A1,3) ratio,
    eventual lo<N_acc^rep thresholds, upper-straddle bound, and the
    unconditional replacements for the shipped [G](v)/(vii) asserts.
[E] Spliced colour-0 ranges: segment residue formula, brute T/Nc0/E for
    a=2..20 (direct unwrapped-distance definition), the S_2,r=125 canonical
    counterexample, a modular segment enumeration (range<=3 for every a),
    congruence validation of that enumeration against brute T(r), and the
    two-sided Var(T^(0)) bounds (conditional constants, f bounds, Popoviciu
    polynomial coefficients, exact Var at a=2,3).
"""
from collections import Counter
from fractions import Fraction as Fr


def ok(msg):
    print(f"[ok] {msg}")


def ceil_log2_frac(num, den):
    """ceil(log2(num/den)) for positive integers."""
    k = 0
    while (1 << k) * den < num:
        k += 1
    return k


def main():
    C02 = 5 * 2 ** 40
    LAM9 = 10 ** 4
    M0 = 490
    A1 = 502843320

    # ---------------- [A] ln2 bracket (tight, unconditional) ----------------
    # ln2 = 2*atanh(1/3) = 2*sum_{k>=0} 1/((2k+1)*3^(2k+1)); partial sum is a
    # lower bound, geometric tail (ratio < 1/9 between successive terms,
    # times the 1/(2k+1) decrease) bounds the remainder.
    s = Fr(0)
    K = 24
    for k in range(K + 1):
        s += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
    lo2 = 2 * s
    t_next = Fr(1, (2 * K + 3) * 3 ** (2 * K + 3))
    hi2 = lo2 + 2 * t_next * Fr(9, 8)
    assert lo2 > Fr(693147, 1000000) and hi2 < Fr(693148, 1000000), (lo2, hi2)
    assert lo2 > Fr(69, 100) and hi2 < Fr(7, 10)
    assert Fr(8, 3) > 2  # e > 2, used to pass exp(-x) to 2^{-x}
    ok(f"[A] ln2 tight bracket unconditional (diag {float(lo2):.7f}<ln2<"
       f"{float(hi2):.7f}); 69/100<ln2<7/10")

    # Channel constants, from K (diag 19/20, off 1/60) and M=K^-1
    # (diag 59/56, off -1/56): per-letter E[M(w,Y)^2 | clean].
    e_match = Fr(19, 20) * Fr(59, 56) ** 2 + 3 * Fr(1, 60) * Fr(1, 56) ** 2
    e_mis = (Fr(1, 60) * Fr(59, 56) ** 2 + Fr(19, 20) * Fr(1, 56) ** 2
             + 2 * Fr(1, 60) * Fr(1, 56) ** 2)
    assert e_match == Fr(3307, 3136) and e_mis == Fr(59, 3136)
    assert e_match ** 9 < Fr(17, 10)
    assert e_match ** 9 >= 1 + Fr(1539, 3136)  # (1+171/3136)^9 >= 1+9*171/3136
    assert e_mis * e_match ** 8 <= Fr(3, 50)
    ok("[A] E[M^2]=3307/3136 (match), 59/3136 (mismatch); bounds <17/10, "
       ">=1+1539/3136, mismatch product <=3/50")

    # ---------------- [B] template pattern data ----------------
    QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAACAACCACCACAAAAACAAAAC'
            'AAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACACAAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCA'
            'CAACCCCACCACAACCCCCACACACAAAAACCACACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAA'
            'ACCAAAAACCCACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCCAAACCCACCCCC'
            'AACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAAAACACCCCCCAAAAACCCCCCACCCACCACCACA')
    assert len(QSTR) == M0 == 490
    assert QSTR[20] == 'A' and QSTR[37] == 'C'
    _pl = list(QSTR)
    _pl[20] = 'C'
    _pl[37] = 'A'
    PSTR = ''.join(_pl)

    def block9(block, nxt):
        WW = block + nxt
        return Counter(WW[i:i + 9] for i in range(M0))

    fq9 = block9(QSTR, QSTR)
    fp9 = block9(PSTR, QSTR)
    delta9 = {w: fp9.get(w, 0) - fq9.get(w, 0) for w in set(fq9) | set(fp9)}
    delta9 = {w: v for w, v in delta9.items() if v != 0}
    assert len(delta9) == 36 and all(abs(v) == 1 for v in delta9.values())
    qd_pairs = sorted({(fq9[w], delta9[w]) for w in delta9})
    assert qd_pairs == [(2, 1), (3, -1), (3, 1), (4, -1), (4, 1), (5, -1)], qd_pairs
    assert all(2 <= q <= 5 for q, _ in qd_pairs)
    wstar_list = [w for w in delta9 if fq9[w] == 2 and delta9[w] == 1]
    assert 'AACCCCCAC' in wstar_list and min(wstar_list) == 'AACCCCCAC', wstar_list
    wstar = 'AACCCCCAC'

    def occ_offsets(block, nxt, pat):
        WW = block + nxt
        return [i for i in range(M0) if WW[i:i + 9] == pat]

    OQ = occ_offsets(QSTR, QSTR, wstar)
    OP = occ_offsets(PSTR, QSTR, wstar)
    assert OQ == [122, 208] and OP == [18, 122, 208], (OQ, OP)
    ok("[B] 36 differing patterns, pairs as claimed, w*=AACCCCCAC, "
       "O^Q=[122,208], O^P=[18,122,208]")

    # ---------------- [C] Theorem A' constants ----------------
    # A1 = floor(2^40 * 490^2 / (10^4 * 52500)) + 3.
    assert (2 ** 40 * M0 * M0) // (LAM9 * 52500) + 3 == A1

    def Bw(a_, q_, d_):
        return ceil_log2_frac(2 * a_ * M0, a_ * q_ + d_)

    # B_w(a): R(a)=980/(q+d/a) is monotone in a (denominator q+d/a moves
    # monotonically), so for a>=2 it lies between R(2) and the limit 980/q;
    # for a>=12 between R(12) and the limit. Check those endpoints lie in
    # the claimed dyadic intervals.
    for (q_, d_) in qd_pairs:
        r2 = Fr(1960, 2 * q_ + d_)
        rinf = Fr(980, q_)
        for rr in (r2, rinf):
            assert rr > 128 and rr <= 1024, (q_, d_, rr)
        assert 8 <= Bw(2, q_, d_) <= 10
        k12 = Bw(12, q_, d_)
        assert k12 == ceil_log2_frac(980, q_)
        r12 = Fr(980 * 12, 12 * q_ + d_)
        assert 2 ** (k12 - 1) < min(r12, rinf) and max(r12, rinf) <= 2 ** k12
    # w*: R(a) in (392,490] subset (256,512], so B=9 for all a>=2.
    assert ceil_log2_frac(1960, 5) == 9 and ceil_log2_frac(980, 2) == 9
    ok("[C] B_w in [8,10] all a>=2, constant a>=12; B_{w*}=9 throughout")

    # MI-9 exponent never binds: ratio <= [400*(13/12)+17/360]/10^4 <= 1/20,
    # using gap/(F+1/L) = 1/((a+1)(aq+d+1)) <= 1/12 (a>=2 gives a+1>=3 and
    # aq+d+1>=2a>=4, so the product is >=12) and (u'+1)/(u'+B)<=1.
    coeff_exp = Fr(400 * 13, 12) + Fr(17, 360)
    assert coeff_exp * 20 <= LAM9
    ok("[C] MI-9 exponent: n_exp1 <= n_thr/20 (factor 13/12, 17/360 exact)")

    def gapL(a_):
        return Fr(13328, 225) / ((a_ + 1) * M0)  # lambda^2 * 68/h, h=(a+1)M0

    assert Fr(14, 15) ** 2 * 68 == Fr(13328, 225)
    # Letter variance coefficients (Section 3.2 of the repaired note).
    lam = Fr(14, 15)
    assert Fr(532, 1125) * lam * 490 <= 217
    assert Fr(116, 300) * gapL(2) <= Fr(1, 50)
    assert lam ** 2 * 2 * 490 ** 2 * gapL(2) <= 17640
    assert Fr(1, 5) + 217 + Fr(1, 50) + 18 <= 236
    ok("[C] letter Var(Z)<=L^2/100+236L coefficients (cov<=217L, "
       "E4Var<=L/50, VarE<=18L)")

    def Vfun(a_):
        return Fr(1, 100) + Fr(236, a_ * M0)

    assert Vfun(2) <= Fr(13, 50)  # V decreasing in a, max at a=2
    assert Vfun(4) <= Fr(147, 992)
    # 49u/(32(6u+13)) >= 147/992 for u>=3 iff 20384u>=61152 iff u>=3
    # (boundary equality at u=3, slope 20384>0; cross-multiplied here).
    assert 49 * 992 * 3 == 147 * 32 * (6 * 3 + 13)
    assert 49 * 992 - 147 * 32 * 6 == 20384
    # Median exponent: (6u+13)/8 >= (u+2)ln2 via ln2<7/10 iff
    # 5(6u+13)>=28(u+2) iff 2u+9>=0; boundary value 15 at u=3, slope 2.
    assert 5 * (6 * 3 + 13) - 28 * (3 + 2) == 15
    # Letter ratio exactly 16: second term always dominates because
    # 32GV/(196u) <= 32*(13/50)*(31/3)/196 < 1, using V<=13/50 and
    # G/u = 6+13/u <= 31/3 for u>=3 (13u>=39, boundary at u=3).
    assert Fr(32 * 13 * 31, 50 * 3 * 196) < 1
    assert Fr(196, 1) / Fr(49, 4) == 16

    def n_letter_acc(a_, u_):
        g_ = gapL(a_)
        return Fr(49 * (a_ * M0) ** 2 * u_, 4) / (g_ * g_)

    def n_letter_rej(a_, u_):
        g_ = gapL(a_)
        G_ = 6 * u_ + 13
        t1 = Fr(32 * G_ * (a_ * M0) ** 2, 1) * Vfun(a_) / (g_ * g_)
        t2 = Fr(196 * (a_ * M0) ** 2 * u_, 1) / (g_ * g_)
        return max(t1, t2)

    for (a_, u_) in ((2, 3), (4, 3), (4, 100), (A1, 3)):
        assert n_letter_rej(a_, u_) == 16 * n_letter_acc(a_, u_), (a_, u_)
    ok("[C] letter rej = 16*acc exactly (max is 196-term; V(4) bound, "
       "median exponent linear in u)")

    # LIN9/UM acceptance constants.
    # Exponent >= 10^4 (u'+B) / (1600*13/12 + 4*121/1000) >= 5(u'+B).
    assert Fr(1600 * 13, 12) + Fr(4 * 121, 1000) <= 2000
    # tau/(F+1/L) <= 121/1000: square <= (1/100)*(29/20), and
    # (u'+B)/(u'+lnL) <= 29/20 reduces (B<=log2(2L)+1, u'>=5) to
    # 2 <= (9/20)u' + (29/20-1/ln2)lnL; first term >=9/4>2, second >=0
    # since 1/ln2 < 100/69 < 29/20 (2000<2001).
    assert Fr(121, 1000) ** 2 >= Fr(29, 2000)
    assert Fr(100, 69) < Fr(29, 20) and lo2 > Fr(69, 100)
    assert Fr(9, 20) * 5 > 2
    # UM: sigma^2 <= 1/(20L) (boundary L=980, second term decreases in L);
    # tau1<=3/(40L) from gate9 n>=10^6*L*u' (256*1600<=9*10^6);
    # exponent >= (256u'/L)/(3/(20L)) = 5120u'/3 >= 1706u'.
    assert Fr(19, 400) + Fr(34, 980 * 980) <= Fr(1, 20)
    assert 256 * 1600 <= 9 * 10 ** 6
    assert Fr(5120, 3) >= 1706
    # Failure totals: LIN9 <=2^{-5u'-3} (in fact the (F/2)^5<=F/32 sum
    # gives -4; -3 is the weaker bound used), UM <=2^{-(u+3)} via
    # 1706(u+2)-3>=u+3 (boundary 8521 at u=3, slope 1705).
    assert 5 * (3 + 2) + 3 - (3 + 3) == 22
    assert 1706 * (3 + 2) - 3 - (3 + 3) == 8521
    assert Fr(1, 2) + Fr(1, 4) + Fr(1, 8) + Fr(1, 8) == 1
    ok("[C] LIN9 exponent/union, UM sigma/exponent, failure sum = 2^-u")

    def n_thr(a_, q_, d_, up):
        c = a_ * q_ + d_
        return 40000 * (c + 1) * M0 * a_ * (a_ + 1) ** 2 * (up + Bw(a_, q_, d_))

    for (a_, u_) in ((2, 3), (4, 3), (12, 5), (A1, 3)):
        tmin = min(n_thr(a_, q_, d_, u_ + 2) for (q_, d_) in qd_pairs)
        acc = n_letter_acc(a_, u_)
        rej = n_letter_rej(a_, u_)
        assert min(Fr(tmin), rej) == 16 * min(Fr(tmin, 16), acc), (a_, u_)
    ok("[C] N_rej = 16*N_acc^rep exactly (min(x,16y)=16min(x/16,y))")

    # Exact counterexample to old Theorem A(i) at (A1,3), n=n_thr(w*).
    a_c, u_c, up_c = A1, 3, 5
    nthr_star = n_thr(a_c, 2, 1, up_c)
    nthr_min = min(n_thr(a_c, q_, d_, up_c) for (q_, d_) in qd_pairs)
    assert nthr_star == nthr_min
    L_c = a_c * M0
    gate2 = 10 ** 7 * L_c * (u_c + ceil_log2_frac(L_c, 1) + 1)
    assert nthr_min >= gate2
    assert Fr(nthr_min) <= n_letter_acc(a_c, u_c)
    F_c = Fr(2 * a_c + 1, L_c)
    gap_c = Fr(1, M0 * a_c * (a_c + 1))
    tau2_c = Fr(LAM9) * (F_c + Fr(1, L_c)) * (up_c + 9) / nthr_star
    assert tau2_c == gap_c * gap_c / 4
    f_c = Fr(2 * a_c + 3, (a_c + 1) * M0)
    assert f_c + Fr(1, L_c) <= Fr(13, 12) * (F_c + Fr(1, L_c))
    acc_bound = Fr(200 * 13, 12) / Fr(LAM9 * (up_c + 9))
    assert acc_bound == Fr(13, 8400) and acc_bound < Fr(7, 8)
    nacc_rep_c = min(Fr(nthr_min, 16), n_letter_acc(a_c, u_c))
    assert Fr(nthr_min) > nacc_rep_c
    print(f"    COUNTEREXAMPLE (exact): a=A1, u=3, n=n_thr(w*)<=old N_acc, "
          f"n>=gate2, tau=gap/2, Pr[accept]<={acc_bound}<7/8; "
          f"n>N_acc^rep={nacc_rep_c if nacc_rep_c.denominator<10**6 else 'min(nthr/16,acc)'}")
    ok("[C] old Theorem A(i) false (13/8400); repaired threshold excludes n")

    # ---------------- [D] Straddle at B=h_a ----------------
    def c02nlo(a_, u_):
        return Fr(C02 * (a_ + 1) ** 4 * M0 ** 3 * u_, 52500 * a_)

    Coeff = Fr(40000 * 2 * 52500, 5 * 2 ** 40 * M0 * M0)
    assert Coeff * (A1 - 2) > 1
    assert Coeff * (A1 - 2) > Fr(8, 5)  # cross-diff is exactly 1 (see printed)
    Cltr = Fr(49 * 50625 * 52500 * M0, 4 * 13328 ** 2 * 5 * 2 ** 40)
    assert Cltr * (A1 - 2) > 1
    # a^3-(a-2)(a+1)^2 = 3a+2 >= 0, so a^3/(a+1)^2 >= a-2>=A1-2 for a>=A1.
    for a_ in (2, 3, 12, A1):
        assert a_ ** 3 - (a_ - 2) * (a_ + 1) ** 2 == 3 * a_ + 2
    # At (A1,3): LIN9 branch binds and exact ratio >1, yet lo < N_rej.
    assert Fr(nthr_min, 16) <= n_letter_acc(A1, 3)
    ratio_rep = c02nlo(A1, 3) * 16 / nthr_min
    assert ratio_rep == Fr(539923904676757504, 251964489465703125), ratio_rep
    assert ratio_rep > 1
    nrej_c = min(Fr(nthr_min), n_letter_rej(A1, 3))
    assert c02nlo(A1, 3) < nrej_c
    print(f"    EXACT (A1,3): C02Nlo/(n_thr_min/16)={ratio_rep} > 1 "
          f"(~2.14), C02Nlo<N_rej; Coeff*(A1-2)={Coeff * (A1 - 2)}")
    # Eventual lo < N_acc^rep: both branch lower-bound ratios are
    # >= (Coeff/16)(a-2) and >= Cltr(a-2); exhibit a threshold a0 where
    # both exceed 1 (then monotone in a-2 for all larger a, all u>=3).
    def _floor_frac(x):
        return x.numerator // x.denominator

    a0 = max(2 + _floor_frac(Fr(16, 1) / Coeff) + 1,
             2 + _floor_frac(Fr(1, 1) / Cltr) + 1)
    assert Coeff * (a0 - 2) / 16 > 1 and Cltr * (a0 - 2) > 1
    print(f"    EVENTUAL: lo<N_acc^rep for a>={a0} by branch lower bounds")
    # Upper straddle: ratio >= Cup * (a+1)^2/((5a+2)a) >= Cup/7 > 1,
    # using (a+1)^2>=a^2 and 7a^2-(5a+2)a=2a(a-1)>=0; (u+12) cancels.
    Cup = Fr(5 * 2 ** 40 * 225 * 7 * M0 ** 3, 98 * 10 * 40000)
    assert Cup / 7 > 1
    for (a_, u_) in ((A1, 3), (A1, 100)):
        B_ = (a_ + 1) * M0
        lo_val = Fr(C02 * 225 * B_ ** 4 * 7, 98 * 10) * (u_ + 12)
        hi_nrej = 40000 * (5 * a_ + 2) * M0 * a_ * (a_ + 1) ** 2 * (u_ + 12)
        assert lo_val > hi_nrej, (a_, u_)
    ok("[D] straddle of N_crit for all a>=A1, u>=3 at B=h_a; "
       "lo<N_acc^rep false at (A1,3), true eventually")

    # A_rej ratio identity (replacement for the shipped `or True` line):
    # C02*Nlo/n_thr(w*) = Crej*(a+1)/a^2*u/(u+11) exactly, and (a+1)/a^2>=1/a.
    Crej = Fr(5 * 2 ** 40 * M0 * M0, 52500 * 80000)
    for u_ in (3, 4, 5, 10, 100):
        a_ = (Crej * u_) // (u_ + 11)
        ratio_ = c02nlo(a_, u_) / n_thr(a_, 2, 1, u_ + 2)
        assert ratio_ == Crej * Fr(a_ + 1, a_ * a_) * Fr(u_, u_ + 11)
        assert ratio_ >= 1 and Fr(a_ + 1, a_ * a_) >= Fr(1, a_)
    assert (Crej * 3) // 14 == 67345087
    ok("[D] A_rej identity exact, >=1 at floor values; A_rej(3)=67345087")

    # Unconditional replacements for shipped [G] (v) and (vii):
    # (v) kappa=5u+60<=25u for u>=3 (60=20*3, slope 20), and
    #     2*n*Var>=2*BaseVar*u with 2*BaseVar>=25*10^6.
    assert 20 * 3 == 60
    BaseVar = Fr(5 * 2 ** 40 * M0 * M0 * 9, 52500 * 1000)
    assert 2 * BaseVar >= 25 * 10 ** 6
    assert (BaseVar / 24 - 6) * 3 >= 62 and BaseVar / 24 >= 6
    assert (BaseVar / 84 - Fr(7, 10)) * 3 >= Fr(7, 10)
    # (vii) 63L <= 64(L-8) for L>=980: difference = L-512 = 468+(L-980).
    assert 64 * 972 - 63 * 980 == 468
    assert Fr(17, 1900) + Fr(3, 50) <= Fr(7, 100)
    ok("[D] replacements for shipped [G]-(v)/(vii) are unconditional chains")

    # ---------------- [E] Spliced colour-0 ranges and Var ----------------
    # Segment formula: N consecutive integers from start residue s0 contain
    # target residue t exactly floor(N/9) + extra times.
    def seg_count(N_, s0_, t_):
        return N_ // 9 + (1 if ((t_ - s0_) % 9) < (N_ % 9) else 0)

    for N_ in range(0, 61):
        for s0_ in range(9):
            for t_ in range(9):
                _st = 999 + s0_
                _br = sum(1 for b_ in range(_st, _st + N_) if b_ % 9 == t_)
                assert _br == seg_count(N_, s0_, t_)
    ok("[E] interval residue-count formula (brute N<=60)")

    def occ_positions(word):
        WW = word + word
        return [i for i in range(len(word)) if WW[i:i + 9] == wstar]

    def spliced_lists(word, L_):
        """Direct unwrapped-distance definition: d=(s-r)%H in [0,H) is the
        representative of occurrence s in [r,r+H); it counts for T(r) iff
        d%9==0, and for Nc0(r) iff also d<L-8."""
        H_ = len(word)
        occ_ = occ_positions(word)
        tvals, nvals = [], []
        for r_ in range(H_):
            cT = cN = 0
            for s_ in occ_:
                d_ = (s_ - r_) % H_
                if d_ % 9 == 0:
                    cT += 1
                    if d_ < L_ - 8:
                        cN += 1
            tvals.append(cT)
            nvals.append(cN)
        return occ_, tvals, nvals

    # Canonical-identity counterexample: S_2, r=125.
    _SS2 = QSTR * 2 + PSTR
    _occ2, _t2, _n2 = spliced_lists(_SS2, 2 * M0)
    _tot125 = sum(1 for s_ in _occ2 if s_ % 9 == 125 % 9)
    assert _n2[125] == 1 and _tot125 == 1 and _t2[125] == 2
    assert _t2[125] - _n2[125] == 1 and _tot125 - 1 == 0 and 0 != _n2[125]
    ok("[E] canonical total_phi counterexample S_2 r=125: Nc0=1, "
       "total_8=1, spliced T=2, E=1, canonical-E=0")

    # Brute ranges a=2..20 (evidence; all-a proof is the enumeration below).
    max_trange = 0
    for a_ in range(2, 21):
        for _word, _tag in ((QSTR * a_ + PSTR, 'S'),
                            (QSTR * (a_ - 1) + PSTR, 'g')):
            _occ_, _tv_, _nv_ = spliced_lists(_word, a_ * M0)
            _ev_ = [t_ - n_ for t_, n_ in zip(_tv_, _nv_)]
            _lim = 11 if _tag == 'S' else 4
            assert max(_nv_) - min(_nv_) <= _lim, (a_, _tag)
            assert max(_tv_) - min(_tv_) <= 3, (a_, _tag)
            assert min(_ev_) >= 0 and max(_ev_) <= (7 if _tag == 'S' else 1)
            max_trange = max(max_trange, max(_tv_) - min(_tv_))
    ok(f"[E] brute a=2..20: T range<={max_trange}, Nc0 ranges<=11/<=4, "
       f"E_S<=7, E_g<=1 (exact, evidence)")

    # Tail block-touch lemma (finite over start offset mod 490): an interval
    # of length 498 starting at offset s0 in [0,490) touches at most 3
    # blocks; length 8 contains at most one integer in a given mod-9 class.
    assert max((s0 + 497) // 490 + 1 for s0 in range(490)) <= 3
    assert max(sum(1 for x in range(s0, s0 + 8) if x % 9 == t)
               for s0 in range(9) for t in range(9)) <= 1
    ok("[E] tail block-touch <=3 (length 498), <=1 step-9 point (length 8)")

    # Parametric enumeration. Segments partition all (block,offset)
    # occurrences. For a segment of N blocks starting at residue s0 with
    # target block-residue t, 9*(count) - N = -Nmod + 9*extra depends only
    # on N mod 9, s0, t. Summing over segments gives 9*T(r) - occ, which
    # therefore depends only on (a mod 9, B mod 9, R, P-case); R ranges over
    # all of [0,490) below (superset of the actual residue/region combos).
    def inv4(x_):
        return (7 * x_) % 9

    def segments_mod(truth, amod, Bmod, R_, caseP):
        """Yield (Nmod, startmod, targetmod) per segment, scaled form."""
        if truth == 'S':
            Hres = (4 * (amod + 1)) % 9
            pmod = amod
            nQmod = amod
        else:
            Hres = (4 * amod) % 9
            pmod = (amod - 1) % 9
            nQmod = (amod - 1) % 9
        rres = (4 * Bmod + R_) % 9
        segs = []
        if not caseP:
            aftermod = ((amod - Bmod - 1) % 9 if truth == 'S'
                        else (amod - Bmod - 2) % 9)
            for o_ in OQ:
                segs.append((Bmod, 0, inv4((rres - o_ - Hres) % 9)))
                segs.append((aftermod, (Bmod + 1) % 9, inv4((rres - o_) % 9)))
                shift = 0 if o_ >= R_ else Hres
                segs.append((1, Bmod, inv4((rres - o_ - shift) % 9)))
            for o_ in OP:
                segs.append((1, pmod, inv4((rres - o_) % 9)))
        else:
            for o_ in OQ:
                segs.append((nQmod, 0, inv4((rres - o_ - Hres) % 9)))
            for o_ in OP:
                shift = 0 if o_ >= R_ else Hres
                segs.append((1, pmod, inv4((rres - o_ - shift) % 9)))
        return segs

    def fluct9_mod(truth, amod, Bmod, R_, caseP):
        total = 0
        for (nmod, s0_, t_) in segments_mod(truth, amod, Bmod, R_, caseP):
            extra = 1 if ((t_ - s0_) % 9) < nmod else 0
            total += 9 * extra - nmod
        return total

    for truth in ('S', 'g'):
        for amod in range(9):
            pmod = amod if truth == 'S' else (amod - 1) % 9
            vals = []
            for Bmod in range(9):
                for R_ in range(490):
                    vals.append(fluct9_mod(truth, amod, Bmod, R_, False))
            for R_ in range(490):
                vals.append(fluct9_mod(truth, amod, pmod, R_, True))
            assert max(vals) - min(vals) <= 27, (truth, amod,
                                                 max(vals) - min(vals))
    ok("[E] spliced-T range <=3 (scaled <=27) both truths, every a mod 9; "
       "hence every a>=2")

    # Validate the segment construction against brute T(r), a=2..12, all r,
    # using actual segment lengths (independent count formula application).
    def fluct9_concrete(truth, a_, B_, R_, caseP):
        Hres = ((a_ + 1) * 4) % 9 if truth == 'S' else (4 * a_) % 9
        p_ = a_ if truth == 'S' else a_ - 1
        nQ_ = a_ if truth == 'S' else a_ - 1
        rres = (490 * B_ + R_) % 9
        total = 0

        def add(N_, start_, shift_, o_):
            nonlocal total
            t_ = inv4((rres - o_ - shift_) % 9)
            total += 9 * seg_count(N_, start_ % 9, t_) - N_

        if not caseP:
            for o_ in OQ:
                add(B_, 0, Hres, o_)
                add(nQ_ - B_ - 1, B_ + 1, 0, o_)
                add(1, B_, 0 if o_ >= R_ else Hres, o_)
            for o_ in OP:
                add(1, p_, 0, o_)
        else:
            for o_ in OQ:
                add(nQ_, 0, Hres, o_)
            for o_ in OP:
                add(1, p_, 0 if o_ >= R_ else Hres, o_)
        return total

    for a_ in range(2, 13):
        for truth, _word in (('S', QSTR * a_ + PSTR),
                             ('g', QSTR * (a_ - 1) + PSTR)):
            _occ_, _tv_, _nv_ = spliced_lists(_word, a_ * M0)
            p_ = a_ if truth == 'S' else a_ - 1
            for r_ in range(len(_word)):
                B_, R_ = divmod(r_, M0)
                _f = fluct9_concrete(truth, a_, B_, R_, B_ == p_)
                assert _f == 9 * _tv_[r_] - len(_occ_), (a_, truth, r_)
    ok("[E] segment formulas match brute T(r) for a=2..12, all r")

    # Var bounds: f_{w*} bounds (equalities at a=2, monotone cross-products).
    # S: (2a+3)/(490(a+1)) in [1/490, 1/210]; g: (2a+1)/(490a) in [1/490,1/196].
    assert 210 * (2 * 2 + 3) == 490 * (2 + 1)  # a=2 boundary, slope: 70a>=140
    assert 196 * (2 * 2 + 1) == 490 * 2        # a=2 boundary, slope: 98a>=196
    # Conditional lower: f*(1539/3136)/m0 >= (1/490)*(1539/3136)*(9/L) >= 9/(1000L).
    assert Fr(13851, 1536640) >= Fr(9, 1000)
    # Conditional upper coefficient and (vii) chain checked in [D].
    assert Fr(17, 10) * Fr(1, 190) + Fr(3, 50) <= Fr(7, 100)
    # Popoviciu, shipped ranges 13/6: substitute L=980+t, t>=0; every
    # polynomial coefficient is positive (asserted), hence >0 for all t>=0.
    # S: 16(L-8)^2 - 13689L = 16t^2 + (32*972-13689)t + (16*972^2-13689*980)
    assert 16 > 0 and 32 * 972 - 13689 > 0 and 16 * 972 ** 2 - 13689 * 980 > 0
    # g: (L-8)^2 - 81L = t^2 + (2*972-81)t + (972^2-81*980)
    assert 2 * 972 - 81 > 0 and 972 ** 2 - 81 * 980 > 0
    assert Fr(64, 100) + 4 <= 5
    ok("[E] Var constants: cond. in [9/(1000L),64/(100L)], mean-part "
       "Popoviciu <=4/L (S) / <=1/L (g), total <=5/L, all a>=2")

    # Exact Var(T^(0)) at a=2,3 by direct mask enumeration over starts
    # (binary alphabet; Hamming distance via 9-bit masks).
    E2NUM = {d: 3307 ** (9 - d) * 59 ** d for d in range(10)}
    DEN9 = 3136 ** 9

    def exact_var(word, L_):
        H_ = len(word)
        assert set(word) <= {'A', 'C'}
        bits = [1 if c == 'C' else 0 for c in word * 4]
        wmask = 0
        for c in wstar:
            wmask = (wmask << 1) | (1 if c == 'C' else 0)
        maxstart = H_ + L_ - 10
        masks = [0] * (maxstart + 1)
        m_ = 0
        for j in range(9):
            m_ = (m_ << 1) | bits[j]
        masks[0] = m_
        for i_ in range(1, maxstart + 1):
            m_ = ((m_ << 1) & 0x1FF) | bits[i_ + 8]
            masks[i_] = m_
        m0_ = -(-(L_ - 8) // 9)
        xs_ = list(range(0, L_ - 8, 9))
        assert len(xs_) == m0_
        ncs, evs = [], []
        for r_ in range(H_):
            nc_ = 0
            evnum_ = 0
            for x_ in xs_:
                d_ = bin(masks[r_ + x_] ^ wmask).count('1')
                if d_ == 0:
                    nc_ += 1
                evnum_ += E2NUM[d_] - (DEN9 if d_ == 0 else 0)
            ncs.append(nc_)
            evs.append(Fr(evnum_, DEN9 * m0_ * m0_))
        mean_et = Fr(sum(ncs), H_ * m0_)
        var_et = sum((Fr(nc_, m0_) - mean_et) ** 2 for nc_ in ncs) / H_
        var_tot = var_et + sum(evs) / H_
        return min(ncs), max(ncs), mean_et, var_tot

    for a_ in (2, 3):
        for _word, _tag, _fexp in (
                (QSTR * a_ + PSTR, 'S', Fr(2 * a_ + 3, (a_ + 1) * M0)),
                (QSTR * (a_ - 1) + PSTR, 'g', Fr(2 * a_ + 1, a_ * M0))):
            L_ = a_ * M0
            ncmin_, ncmax_, mean_et_, var_tot_ = exact_var(_word, L_)
            assert mean_et_ == _fexp, (a_, _tag, mean_et_, _fexp)
            assert Fr(9, 1000 * L_) <= var_tot_ <= Fr(5, L_), (a_, _tag)
            print(f"    EXACT a={a_} truth={_tag}: Nc0 [{ncmin_},{ncmax_}], "
                  f"Var*L diag {float(var_tot_ * L_):.4f}")
    ok("[E] exact Var(T^(0)) in [9/(1000L),5/L] at a=2,3 both truths")

    print("OK: all truescale-reaudit checks passed")


if __name__ == '__main__':
    main()
