#!/usr/bin/env python3
"""Independent audit verifier for full-read-bl-mi-truescale-506.md (#506, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point anywhere.

Blocks:
[A] channel constants, E[M^2] ingredients, ln 2 bracket.
[B] template family S_a=Q^a P, g_a=Q^(a-1)P: finite checks at a=2,3
    (Delta=0, 9-mer formulas, W_block=68/h, distinct (L-1)-mers,
    exact Var(T^(0))), and colour-0 ranges at a=2..12 by occurrences.
[C] MI-9 thresholds: B_w, exponent-never-binds, n_thr algebra, A1,
    and an exact counterexample to Theorem A(i) as stated
    (N_acc must use n_thr_min/16 for the LIN9 acceptance side).
[D] letter component constants and the Psi_2 gate at the true scale.
[E] Psi_9 acceptance constants (repaired LIN9 acceptance at tau/2).
[F] N* bounds arithmetic: A_rej(u), lower/upper straddle coefficients,
    including failure of C02*Nlo < n_thr_min/16 at (A1,3).
[G] Psi*: variance constants and the spliced colour-0 range proof
    (finite residue enumeration, all a), threshold arithmetic.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import gcd


def ok(msg):
    print(f"[ok] {msg}")


def ceil_log2_frac(num, den):
    k = 0
    while (1 << k) * den < num:
        k += 1
    return k


def main():
    C0 = 2 ** 40
    C02 = 5 * 2 ** 40
    LAM9 = 10 ** 4
    M0 = 490
    lam = Fr(14, 15)

    # ---------------- [A] channel and ln2 ----------------
    Kd = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
    Md = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]

    def matmul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)]
                for i in range(4)]

    assert matmul(Kd, Md) == [[Fr(1) if i == j else Fr(0) for j in range(4)]
                              for i in range(4)]
    e_match = Fr(19, 20) * Fr(59, 56) ** 2 + 3 * Fr(1, 60) * Fr(1, 56) ** 2
    e_mis = (Fr(1, 60) * Fr(59, 56) ** 2 + Fr(19, 20) * Fr(1, 56) ** 2
             + 2 * Fr(1, 60) * Fr(1, 56) ** 2)
    assert e_match == Fr(3307, 3136) and e_mis == Fr(59, 3136)
    assert Fr(59, 56) ** 9 < Fr(17, 10)
    assert Fr(3307, 3136) ** 9 < Fr(17, 10)
    assert Fr(3307, 3136) ** 9 >= 1 + Fr(1539, 3136)   # (1+171/3136)^9 >= 1+9*171/3136
    assert Fr(59, 3136) * Fr(3307, 3136) ** 8 <= Fr(3, 50)
    assert Fr(3307, 3136) < 2                          # hence squares <= 4 below
    ok("[A] KM=I; E[M^2]=3307/3136 (match), 59/3136 (mismatch); "
       "(3307/3136)^9<17/10, >=1+1539/3136; mismatch product<=3/50 (exact)")

    def ln2_bracket(K=24):
        s = Fr(0)
        for k in range(K + 1):
            s += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
        lower = 2 * s
        t_next = Fr(1, (2 * K + 3) * 3 ** (2 * K + 3))
        upper = lower + 2 * t_next * Fr(9, 8)  # term ratio < 1/9, geometric tail
        return lower, upper

    lo2, hi2 = ln2_bracket()
    assert lo2 > Fr(69, 100) and hi2 < Fr(7, 10), (lo2, hi2)
    assert Fr(8, 3) > 2  # e > partial sum 8/3 > 2, so exp(-x) <= 2^{-x}
    ok("[A] 69/100 < ln2 < 7/10 (exact atanh series, geometric tail); e>8/3>2")

    # ---------------- [B] template family finite checks ----------------
    QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAA'
            'CAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACAC'
            'AAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCA'
            'CACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCC'
            'ACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCC'
            'AAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAA'
            'AACACCCCCCAAAAACCCCCCACCCACCACCACA')
    assert len(QSTR) == M0 == 490, len(QSTR)
    q1, q2 = 20, 37
    assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
    Pl = list(QSTR); Pl[q1] = 'C'; Pl[q2] = 'A'; PSTR = ''.join(Pl)
    assert q1 >= 9 and q2 - q1 >= 17 and M0 - q2 >= 9 and M0 - (q2 - q1) >= 17
    assert PSTR[:8] == QSTR[:8]

    def site_dv(q, t, v):
        out = {}
        for s in range(1, 9):
            Ls, Rs = QSTR[q - s], QSTR[q + s]
            for key, sign in [((Ls, v), 1), ((v, Rs), 1), ((Ls, t), -1), ((t, Rs), -1)]:
                out[(s,) + key] = out.get((s,) + key, 0) + sign
        return out

    dv1, dv2 = site_dv(q1, 'A', 'C'), site_dv(q2, 'C', 'A')
    for s in range(1, 9):
        assert QSTR[q1 - s] != QSTR[q1 + s]
        assert QSTR[q2 - s] == QSTR[q1 + s] and QSTR[q2 + s] == QSTR[q1 - s]
        for aa in 'ACGT':
            for bb in 'ACGT':
                assert dv1.get((s, aa, bb), 0) + dv2.get((s, aa, bb), 0) == 0
    ok("[B] template: sites 20 (A->C), 37 (C->A), spacing>=17/>=9; "
       "mixed/swapped neighbours; lag variations cancel for s=1..8 (exact)")

    Kmark = QSTR[54:78]

    def occ_list(word, pat):
        return [i for i in range(len(word) - len(pat) + 1) if word[i:i + len(pat)] == pat]

    assert occ_list(QSTR + QSTR, Kmark) == [54, 54 + M0]
    assert occ_list(QSTR + PSTR + QSTR, Kmark) == [54, 54 + M0, 54 + 2 * M0]
    ok("[B] marker K=Q[54:78] occurs in QQ, QPQ exactly at aligned starts (exact)")

    def block9(block, nxt):
        WW = block + nxt
        return Counter(WW[i:i + 9] for i in range(M0))

    fq9, fp9 = block9(QSTR, QSTR), block9(PSTR, QSTR)
    delta9 = {w: fp9.get(w, 0) - fq9.get(w, 0) for w in set(fq9) | set(fp9)}
    delta9 = {w: v for w, v in delta9.items() if v != 0}
    assert len(delta9) == 36 and all(abs(v) == 1 for v in delta9.values())
    qd_pairs = sorted({(fq9[w], delta9[w]) for w in delta9})
    assert qd_pairs == [(2, 1), (3, -1), (3, 1), (4, -1), (4, 1), (5, -1)], qd_pairs
    wstar = 'AACCCCCAC'
    assert fq9[wstar] == 2 and delta9[wstar] == 1, (fq9.get(wstar), delta9.get(wstar))

    def occ_offsets(block, nxt, pat):
        WW = block + nxt
        return [i for i in range(M0) if WW[i:i + 9] == pat]

    OQ = occ_offsets(QSTR, QSTR, wstar)
    OP = occ_offsets(PSTR, QSTR, wstar)
    assert OQ == [122, 208] and OP == [18, 122, 208], (OQ, OP)
    ok("[B] per-block 9-mer data: 36 differing patterns, q in [2,5], pairs as in note; "
       "w*=AACCCCCAC (q,delta)=(2,+1), O^Q=[122,208], O^P=[18,122,208] (exact)")

    def lag_counts(w, t):
        out = Counter()
        n = len(w)
        for i in range(n):
            out[(w[i], w[(i + t) % n])] += 1
        return out

    def kcounts(w, k):
        n = len(w)
        WW = w + w[:k - 1]
        return Counter(WW[i:i + k] for i in range(n))

    def is_periodic(w):
        n = len(w)
        return any(all(w[i] == w[(i + d) % n] for i in range(n)) for d in range(1, n))

    E2NUM = {d: 3307 ** (9 - d) * 59 ** d for d in range(10)}
    DEN9 = 3136 ** 9

    def colour0_stats(word, L, pat):
        h = len(word)
        WW = word + word
        m0 = -(-(L - 8) // 9)
        xs = list(range(0, L - 8, 9))
        assert len(xs) == m0
        nc_list, et_list, ev_list = [], [], []
        for r in range(h):
            W = WW[r:r + L]
            nc = 0
            ev_num = 0
            for x in xs:
                clean = W[x:x + 9]
                if clean == pat:
                    nc += 1
                    d = 0
                else:
                    d = sum(1 for j in range(9) if clean[j] != pat[j])
                ev_num += E2NUM[d] - (DEN9 if d == 0 else 0)
            nc_list.append(nc)
            et_list.append(Fr(nc, m0))
            ev_list.append(Fr(ev_num, DEN9 * m0 * m0))
        mean_et = sum(et_list) / h
        var_et = sum((v - mean_et) ** 2 for v in et_list) / h
        mean_ev = sum(ev_list) / h
        return min(nc_list), max(nc_list), mean_et, var_et + mean_ev

    for a_ in (2, 3):
        gg = QSTR * (a_ - 1) + PSTR
        SS = QSTR * a_ + PSTR
        LL, hh = len(gg), len(SS)
        assert (LL, hh, hh - LL) == (a_ * M0, (a_ + 1) * M0, M0) and gcd(LL, hh) == M0
        for ch in 'ACGT':
            assert Fr(gg.count(ch), LL) == Fr(SS.count(ch), hh)
        for s in range(1, 9):
            lg = lag_counts(gg, s)
            lS = lag_counts(SS, M0 + s)
            for aa in 'ACGT':
                for bb in 'ACGT':
                    assert Fr(lS.get((bb, aa), 0), hh) == Fr(lg.get((bb, aa), 0), LL)
        cg9, cs9 = kcounts(gg, 9), kcounts(SS, 9)
        for w in set(cg9) | set(cs9):
            assert cg9.get(w, 0) == a_ * fq9.get(w, 0) + delta9.get(w, 0), w
            assert cs9.get(w, 0) == (a_ + 1) * fq9.get(w, 0) + delta9.get(w, 0), w
        mers = {(SS + SS)[i:i + LL - 1] for i in range(hh)}
        assert len(mers) == hh and not is_periodic(SS)
        assert [i for i in range(hh) if (SS + SS)[i:i + 24] == Kmark] == \
               [54 + i * M0 for i in range(a_ + 1)]
        assert [i for i in range(hh) if (SS + SS)[i:i + M0] == PSTR] == [a_ * M0]
        SS2 = SS + SS
        Bvecs = []
        for i in range(hh):
            win = SS2[i:i + M0]
            Bvecs.append((win.count('A'), win.count('C')))
        meanA = Fr(sum(v[0] for v in Bvecs), hh)
        meanC = Fr(sum(v[1] for v in Bvecs), hh)
        Wblock = sum((Fr(v[0]) - meanA) ** 2 + (Fr(v[1]) - meanC) ** 2
                     for v in Bvecs) / hh
        assert Wblock == Fr(68, hh), (a_, Wblock)
        for word, tag, fexp in ((SS, 'S_a', Fr((a_ + 1) * 2 + 1, hh)),
                                (gg, 'g_a', Fr(a_ * 2 + 1, LL))):
            ncmin, ncmax, mean_et, var_tot = colour0_stats(word, LL, wstar)
            assert mean_et == fexp, (a_, tag, mean_et, fexp)
            assert Fr(9, 1000 * LL) <= var_tot <= Fr(5, LL), (a_, tag, var_tot * LL)
            print(f"    EXACT a={a_} truth={tag}: Nc0 range [{ncmin},{ncmax}], "
                  f"Var(T0)*L={var_tot * LL}")
        ok(f"[B] a={a_}: Delta=0 all s,a,b; order-1 equal; 9-mer formulas; "
           f"distinct (L-1)-mers; marker/P uniqueness; W_block=68/h; "
           f"exact Var(T^(0)) in [9/(1000L),5/L] (exact)")

    def occ_positions(word, pat):
        h = len(word)
        WW = word + word
        return [i for i in range(h) if WW[i:i + 9] == pat]

    def nc0_and_splice(word, L, pat):
        """Return (Nc0 range, T range, E=T-Nc0 min/max) via occurrence positions."""
        h = len(word)
        occ = occ_positions(word, pat)
        nc_vals, t_vals, e_vals = [], [], []
        for r in range(h):
            phi = r % 9
            cN = cT = 0
            for s in occ:
                if s >= r:
                    if s % 9 == phi:
                        cT += 1
                        if s - r < L - 8:
                            cN += 1
                else:
                    if (s + h) % 9 == phi:
                        cT += 1
                        if s + h - r < L - 8:
                            cN += 1
            nc_vals.append(cN); t_vals.append(cT); e_vals.append(cT - cN)
        return (max(nc_vals) - min(nc_vals), max(t_vals) - min(t_vals),
                min(e_vals), max(e_vals))

    for a_ in range(2, 13):
        SS = QSTR * a_ + PSTR
        gg = QSTR * (a_ - 1) + PSTR
        nrS, trS, eminS, emaxS = nc0_and_splice(SS, a_ * M0, wstar)
        nrG, trG, eminG, emaxG = nc0_and_splice(gg, a_ * M0, wstar)
        assert nrS <= 13 and eminS >= 0 and emaxS <= 8, (a_, nrS, eminS, emaxS)
        assert nrG <= 6 and eminG >= 0 and emaxG <= 1, (a_, nrG, eminG, emaxG)
        assert trS <= 5 and trG <= 5, (a_, trS, trG)
    ok("[B] a=2..12: Nc0 ranges within 13 (S_a) / 6 (g_a), spliced-T ranges <=5, "
       "excluded counts E_S<=8, E_g<=1 (exact, evidence; proof in [G])")

    # ---------------- [C] MI-9 thresholds + counterexample ----------------
    A1 = (C0 * M0 * M0) // (LAM9 * 52500) + 1 + 2
    assert A1 == 502843320, A1

    def Bw_of(a_, q_, d_):
        return ceil_log2_frac(2 * a_ * M0, a_ * q_ + d_)

    def nthr_val(a_, q_, d_, u_):
        # u_ is the Psi_9 exponent (u' in the note); B_w computed exactly.
        c = a_ * q_ + d_
        return 40000 * (c + 1) * M0 * a_ * (a_ + 1) ** 2 * (u_ + Bw_of(a_, q_, d_))

    for (q_, d_) in qd_pairs:
        r2 = Fr(980 * 2, 2 * q_ + d_)
        rinf = Fr(980, q_)
        for rr in (r2, rinf):
            assert rr > 128 and rr <= 1024, (q_, d_, rr)
        assert 8 <= Bw_of(2, q_, d_) <= 10 and 8 <= ceil_log2_frac(980, q_) <= 10
        k12 = Bw_of(12, q_, d_)
        kinf = ceil_log2_frac(980, q_)
        assert k12 == kinf
        r12 = Fr(980 * 12, 12 * q_ + d_)
        assert 2 ** (k12 - 1) < min(r12, rinf) and max(r12, rinf) <= 2 ** k12
    # w*: R(a)=980/(2+1/a) increasing, endpoints in (256,512]
    assert Fr(1960, 5) > 256 and Fr(980, 2) <= 512
    assert Bw_of(2, 2, 1) == 9 and ceil_log2_frac(980, 2) == 9
    ok("[C] B_w(a) in [8,10] (a>=2), constant for a>=12; B_{w*}=9 throughout (exact)")

    coeff_exp = Fr(400 * 13, 12) + Fr(17, 360)
    assert coeff_exp * 20 <= LAM9            # (u'+1)/(u'+B) <= 1 since B>=8
    assert (2 + 1) * (2 * 2) >= 12           # (a+1)(aq+d+1) >= (a+1)*2a >= 12 (a>=2)
    ok("[C] MI-9 exponent: n_exp1 <= n_thr/20 (factor (13/12) and 17/360 exact)")

    # n_thr algebra spot identity (exact Fractions) at several parameters.
    for (a_, q_, d_, up) in ((2, 2, 1, 5), (3, 5, -1, 7), (12, 3, -1, 5), (A1, 2, 1, 5)):
        L_ = a_ * M0
        Fw = Fr(a_ * q_ + d_, L_)
        gap = Fr(1, M0 * a_ * (a_ + 1))
        lhs = Fr(LAM9) * (Fw + Fr(1, L_)) * (up + Bw_of(a_, q_, d_)) * 4 / (gap * gap)
        assert lhs == nthr_val(a_, q_, d_, up), (a_, q_, d_, up)
    ok("[C] n_thr(w)=40000(aq+d+1)M0 a(a+1)^2(u'+B_w) identity (exact spot checks)")

    LLp, hhp = A1 * M0, (A1 + 1) * M0
    for w, dw_ in delta9.items():
        cgp = A1 * fq9[w] + dw_
        assert cgp > 1000
        rl = Fr(4 * LAM9 * 52500 * (cgp + 1) * LLp * LLp,
                C0 * M0 * M0 * hhp * hhp * dw_ * dw_)
        assert rl > 1, w
    ok("[C] certified scale: a>=A1 => MI-9 threshold ratio>1 at n0, uniform u>=3 (exact)")

    def gapL(a_):
        return Fr(13328, 225) / ((a_ + 1) * M0)

    def n_letter_acc(a_, u_):
        L_ = a_ * M0
        g = gapL(a_)
        return Fr(49 * L_ * L_ * u_, 4) / (g * g)

    def c02nlo(a_, u_):
        return Fr(C02 * (a_ + 1) ** 4 * M0 ** 3 * u_, 52500 * a_)

    # COUNTEREXAMPLE to Theorem A(i) with N_acc=min(n_thr_min, letter_acc):
    # at (a,u)=(A1,3), n=n_thr(w*) satisfies the gate and n<=N_acc_orig, and
    # w* minimises n_thr, yet Psi_2 acceptance <= Var/(n*tau^2) < 7/8 by
    # Chebyshev + guard3 Lemma 3.1(2) (Var(T_w) <= 200(f+1/L)).
    a_c, u_c, up_c = A1, 3, 5
    nthr_all = {(q_, d_): nthr_val(a_c, q_, d_, up_c) for (q_, d_) in qd_pairs}
    nthr_min_c = min(nthr_all.values())
    assert nthr_all[(2, 1)] == nthr_min_c
    n_c = nthr_min_c
    gate2_c = 10 ** 7 * (a_c * M0) * (u_c + ceil_log2_frac(a_c * M0, 1) + 1)
    assert n_c >= gate2_c
    assert Fr(n_c) <= n_letter_acc(a_c, u_c)     # so n_c <= min(n_thr_min, letter_acc)
    # Var/(n tau^2) = 200(f+1/L) / (LAM9 (F+1/L)(u'+B)) <= 200*(13/12)/(10000*14)
    acc_bound = Fr(200 * 13, 12) / Fr(LAM9 * (up_c + 9))
    assert acc_bound < 1 - Fr(1, 8)
    print(f"    COUNTEREXAMPLE (exact): a=A1, u=3, n=n_thr(w*)=n_thr_min<=N_acc_orig, "
          f"n>=gate2, but Pr[Psi_2 accepts] <= {acc_bound} < 7/8 = 1-2^-3. "
          f"Hence Theorem A(i) as stated (with N_acc=n_thr (no /16)) is FALSE; "
          f"LIN9 acceptance needs tau>=2*gap, i.e. n_thr/16.")
    ok("[C] exact counterexample to Theorem A(i) as stated (see printed bound)")

    # ---------------- [D] letter constants and gate ----------------
    assert lam ** 2 * 68 == Fr(13328, 225)
    assert Fr(532, 1125) * lam * 490 <= 217
    assert Fr(116, 300) * gapL(2) <= Fr(1, 50)
    assert lam ** 2 * 2 * 490 ** 2 * gapL(2) <= 17640
    assert Fr(1, 5) + 217 + Fr(1, 50) + 18 <= 236
    ok("[D] Var(Z) <= L^2/100+236L: cov<=217L, E[4Var]<=L/50, Var(E[Z|W])<=18L (exact)")

    def Vfun(a_):
        return Fr(1, 100) + Fr(236, a_ * M0)

    assert Vfun(2) <= Fr(13, 50)
    assert Vfun(4) <= Fr(147, 992)
    # 49u/(32(6u+13)) >= 147/992  <=>  20384u >= 61152  <=>  u>=3 (linear, exact)
    assert 20384 * 3 >= 61152 and 20384 > 0
    # median: 5(6u+13) >= 28(u+2) <=> 2u+9>=0; hence exp(-G/8) <= 2^{-(u+2)} (ln2<7/10)
    assert 2 * 3 + 9 >= 0
    # first rej term <= second: ratio <= (32*(13/50)*(31/3))/196 <= 1, using G/u<=31/3 (u>=3)
    assert Fr(32 * 13 * 31, 50 * 3 * 196) <= 1
    assert Fr(196, 1) / Fr(49, 4) == 16   # hence n_letter_rej = 16*n_letter_acc exactly
    ok("[D] V(2)<=13/50, V(4)<=147/992<=49u/(32G) (u>=3); median exponent; "
       "letter rej/acc = 16 exactly (exact)")

    # Gate: C02*Nlo >= 10^7 L(u+ceil(log2L)+1). Chain (note [D]):
    # ceil(log2L)<=L; u+L+1<=u(L+4)/3 iff (u-3)(L+1)>=0;
    # ratio >= 15*2^40*M0^2*3/(525*10^9*490) using (a+1)^4/(a^2(L+4)) >= (a+1)^3/(490a^2) >= 3/490.
    assert Fr(15 * 2 ** 40 * 490 * 3, 525 * 10 ** 9) >= 1
    ok("[D] Psi_2 gate <= C02*Nlo(a,u) for a>=2, u>=3 (exact crude-constant check)")

    # ---------------- [E] Psi_9 acceptance (repaired) ----------------
    assert Fr(19, 400) + Fr(34, 980 * 980) <= Fr(1, 20)     # sigma_a^2 <= 1/(20L)
    assert 256 * 1600 <= 9 * 10 ** 7                          # tau_1 <= 3/(40L) above gate2
    assert Fr(5120, 3) >= 1706                                # UM Bernstein exponent >=1706 u'
    assert Fr(1600 * 13, 12) + Fr(4 * 121, 1000) <= 2000      # LIN9 denominator factor
    assert Fr(121, 1000) ** 2 >= Fr(10000 * 29, 20 * 10 ** 6)
    assert Fr(100, 69) < Fr(29, 20)                           # 1/ln2 < 100/69 < 29/20
    assert Fr(29, 20) - Fr(100, 69) == Fr(1, 1380) and Fr(9, 20) * 5 > 2
    assert 5 * 5 + 3 >= 3 + 2                                 # 5u'+3 >= u+2 (u'=u+2, u>=3 by slope)
    # lag: xi products of {59/56,-1/56}; range exact:
    prods = [x * y for x in (Fr(59, 56), Fr(-1, 56)) for y in (Fr(59, 56), Fr(-1, 56))]
    assert max(prods) - min(prods) <= 2
    assert 10 ** 7 * 18 >= 64 * 250000                        # tau_lag <= 1/500 above gate
    ok("[E] UM sigma/exponent, LIN9 denom+tau/(F+1/L) bound, lag range/tau (exact)")

    # ---------------- [F] N* arithmetic ----------------
    Crej = Fr(5 * 2 ** 40 * M0 * M0, 52500 * 80000)
    arej_expected = {3: 67345087, 4: 83807219, 5: 98211585, 10: 149655749, 100: 283132498}
    for u_, exp_ in arej_expected.items():
        got = (5 * 2 ** 40 * M0 * M0 * u_) // (52500 * 80000 * (u_ + 11))
        assert got == exp_, (u_, got, exp_)
    ok("[F] A_rej(u)=floor(Crej*u/(u+11)): u=3:67345087, 5:98211585, 10:149655749 (exact)")

    # Rejection ratio at a=A_rej(u) (exact, sample u) and algebra a<=A_rej => ratio>=1.
    for u_ in (3, 4, 5, 10, 100):
        a_ = arej_expected[u_]
        ratio = c02nlo(a_, u_) / nthr_val(a_, 2, 1, u_ + 2)
        assert ratio >= 1, (u_, ratio)
        # identity: ratio = Crej*(a+1)/a^2 * u/(u+11)
        assert ratio == Crej * Fr(a_ + 1, a_ * a_) * Fr(u_, u_ + 11)
    ok("[F] C02*Nlo/n_thr(w*) = Crej*(a+1)/a^2*u/(u+11) >= 1 at a=A_rej(u) (exact)")

    Coeff = Fr(40000 * 2 * 52500, 5 * 2 ** 40 * M0 * M0)
    Cltr = Fr(49 * 50625 * 52500 * M0, 4 * 13328 ** 2 * 5 * 2 ** 40)
    assert Coeff * (A1 - 2) > 1 and Cltr * (A1 - 2) > 1
    ok("[F] lower straddle vs ORIGINAL thresholds: Coeff*(A1-2)>1, Cltr*(A1-2)>1 (exact)")

    # Repaired acceptance threshold Nacc_rep=min(n_thr_min/16, letter_acc):
    # at (A1,3) C02*Nlo > n_thr_min/16 (exact), so lo < Nacc_rep FAILS there;
    # but C02*Nlo < Nrej still holds (exact samples + coeff proof above).
    assert c02nlo(A1, 3) > Fr(nthr_min_c, 16)
    nrej_c = min(Fr(nthr_min_c), 16 * n_letter_acc(A1, 3))
    assert c02nlo(A1, 3) < nrej_c
    print(f"    EXACT (repaired thresholds): at (A1,3), C02*Nlo > n_thr_min/16 "
          f"(ratio C02Nlo/(n_thr_min/16) = {c02nlo(A1, 3) * 16 / nthr_min_c}), "
          f"yet C02*Nlo < Nrej. So 'lo < Nacc' is false after the /16 repair at A1.")
    ok("[F] repaired-threshold check at (A1,3): C02*Nlo > Nacc_rep, C02*Nlo < Nrej (exact)")

    Cup = Fr(5 * 2 ** 40 * 225 * 7 * M0 ** 3, 98 * 10 * 40000)
    assert Cup / 7 > 1   # (a+1)^2/((5a+2)a) >= 1/7 for a>=1, (u+12) cancels
    for (a_, u_) in ((A1, 3), (A1, 100)):
        B_ = (a_ + 1) * M0
        lo_val = Fr(C02 * 225 * B_ ** 4 * 7, 98 * 10) * (u_ + 12)
        hi_nrej = 40000 * (5 * a_ + 2) * M0 * a_ * (a_ + 1) ** 2 * (u_ + 12)
        assert lo_val > hi_nrej, (a_, u_)
    ok("[F] upper straddle: C02*Nhi(B=h_a) > Nrej for a>=A1 (Cup/7>1 uniform; exact)")

    # ---------------- [G] Psi* variance + spliced ranges ----------------
    # f_{w*} bounds by linear equivalence in a (a>=2):
    # S: (2a+3)/(490(a+1))<=1/210 <=> 140<=70a;  g: (2a+1)/(490a)<=1/196 <=> 196<=98a
    assert 70 * 2 >= 140 and 98 * 2 >= 196
    assert Fr(7, 1470) == Fr(1, 210) and Fr(5, 980) == Fr(1, 196)
    assert Fr(1, 196) < Fr(1, 190)
    # lower cond var: (1/490)*(1539/3136)*9 >= 9/1000
    assert Fr(1539, 3136) * Fr(9, 490) >= Fr(9, 1000)
    # upper cond var constants: (17/10)(1/190)+3/50 <= 7/100
    assert Fr(17, 1900) + Fr(3, 50) <= Fr(7, 100)
    # (7/100)*(9/(L-8)) <= 64/(100L)  <=>  63L <= 64(L-8)  <=>  L>=512 (linear)
    assert 63 * 980 <= 64 * 972
    # mean-part: (13/2)^2*81/(L-8)^2 <= 4/L at L=980; (L-8)^2/L increasing (diff numerator L^2+L-64>0)
    assert 169 * 81 * 980 <= 16 * 972 * 972
    assert 980 * 980 + 980 - 64 > 0
    # g case: 9/m0^2 <= 81/(L-8)^2 <= 1/L at L=980
    assert 81 * 980 <= 972 * 972
    ok("[G] conditional-variance constants and mean-part L=980 bases (exact)")

    # Spliced colour-0 range: T(r) over unwrapped [r,r+h), step 9.
    # Segment count: N consecutive b's starting at s0, b==t (mod 9):
    # count = N//9 + (1 if (t-s0)%9 < N%9 else 0). Brute-validated here.
    def seg_extra(N, s0mod, tmod):
        return N // 9 + (1 if ((tmod - s0mod) % 9) < (N % 9) else 0)

    for N in range(0, 41):
        for s0mod in range(9):
            for tmod in range(9):
                brute = 0
                start = 999 + s0mod
                for b in range(start, start + N):
                    if b % 9 == tmod:
                        brute += 1
                assert brute == seg_extra(N, s0mod, tmod), (N, s0mod, tmod)
    ok("[G] interval residue-count formula (brute-validated N<=40, exact)")

    def inv4(x):
        return (7 * x) % 9

    def extra1(Nmod, s0mod, tmod):
        return 1 if ((tmod - s0mod) % 9) < Nmod else 0

    # Flags o>=R by R-region (regions split at the offsets themselves).
    def region_flags(offs, R):
        return [o >= R for o in offs]

    def splice_fluct_S(alpha, beta, rho, flagsQ, flagsP, caseP):
        """T - 2a/9 for S_a, from (a mod 9, B mod 9, R mod 9, regions)."""
        rmod = (4 * beta + rho) % 9 if not caseP else (4 * alpha + rho) % 9
        hmod = (4 * ((alpha + 1) % 9)) % 9
        if not caseP:
            beta_up = (alpha - 1 - beta) % 9
            fluct = Fr(-2 * (beta + beta_up), 9) - Fr(2, 9)
            for o in OP:
                if (4 * alpha + o) % 9 == rmod:
                    fluct += 1
            for idx, o in enumerate(OQ):
                fluct += extra1(beta, 0, inv4((rmod - o - hmod) % 9))
                fluct += extra1(beta_up, (beta + 1) % 9, inv4((rmod - o) % 9))
                if flagsQ[idx]:
                    if (4 * beta + o) % 9 == rmod:
                        fluct += 1
                else:
                    if (4 * beta + o + hmod) % 9 == rmod:
                        fluct += 1
            return fluct
        fluct = Fr(-2 * alpha, 9)
        for o in OQ:
            fluct += extra1(alpha, 0, inv4((rmod - o - hmod) % 9))
        for idx, o in enumerate(OP):
            if flagsP[idx]:
                if (4 * alpha + o) % 9 == rmod:
                    fluct += 1
            else:
                if (4 * alpha + o + hmod) % 9 == rmod:
                    fluct += 1
        return fluct

    def splice_fluct_G(alpha, beta, rho, flagsQ, flagsP, caseP):
        """T - 2(a-1)/9 for g_a."""
        hmod = (4 * alpha) % 9
        am1 = (alpha - 1) % 9
        if not caseP:
            rmod = (4 * beta + rho) % 9
            beta_up = (alpha - 2 - beta) % 9
            fluct = Fr(-2 * (beta + beta_up), 9) - Fr(2, 9)
            for o in OP:
                if (4 * am1 + o) % 9 == rmod:
                    fluct += 1
            for idx, o in enumerate(OQ):
                fluct += extra1(beta, 0, inv4((rmod - o - hmod) % 9))
                fluct += extra1(beta_up, (beta + 1) % 9, inv4((rmod - o) % 9))
                if flagsQ[idx]:
                    if (4 * beta + o) % 9 == rmod:
                        fluct += 1
                else:
                    if (4 * beta + o + hmod) % 9 == rmod:
                        fluct += 1
            return fluct
        rmod = (4 * am1 + rho) % 9
        fluct = Fr(-2 * am1, 9)
        for o in OQ:
            fluct += extra1(am1, 0, inv4((rmod - o - hmod) % 9))
        for idx, o in enumerate(OP):
            if flagsP[idx]:
                if (4 * am1 + o) % 9 == rmod:
                    fluct += 1
            else:
                if (4 * am1 + o + hmod) % 9 == rmod:
                    fluct += 1
        return fluct

    # Canonical flag lists from R-regions (representative R in each region).
    def flag_options(offs):
        regions = []
        lo = 0
        bounds = []
        for p in sorted(set(offs)):
            bounds.append((lo, p)); lo = p + 1
        bounds.append((lo, 489))
        for (lo_, hi_) in bounds:
            regions.append([o >= lo_ for o in offs])
        return regions

    flagsQ_opts = flag_options(OQ)
    flagsP_opts = flag_options(OP)
    for alpha in range(9):
        valsS, valsG = [], []
        for beta in range(9):
            for rho in range(9):
                for fq in flagsQ_opts:
                    for fp in flagsP_opts:
                        valsS.append(splice_fluct_S(alpha, beta, rho, fq, fp, False))
                        valsG.append(splice_fluct_G(alpha, beta, rho, fq, fp, False))
                for fp in flagsP_opts:
                    valsS.append(splice_fluct_S(alpha, beta, rho, flagsQ_opts[0], fp, True))
                    valsG.append(splice_fluct_G(alpha, beta, rho, flagsQ_opts[0], fp, True))
        assert max(valsS) - min(valsS) <= 3, (alpha, max(valsS) - min(valsS))
        assert max(valsG) - min(valsG) <= 3, (alpha, max(valsG) - min(valsG))
    ok("[G] spliced-T range <= 3 for both truths, all a (residue enumeration superset, exact)")

    # Validate fluct formulas against brute T(r) for a=2..12, all r.
    for a_ in range(2, 13):
        for truth in ('S', 'g'):
            word = QSTR * a_ + PSTR if truth == 'S' else QSTR * (a_ - 1) + PSTR
            h = len(word)
            occ = occ_positions(word, wstar)
            occset = set(occ)
            for r in range(h):
                phi = r % 9
                cT = 0
                for s in occ:
                    if s >= r:
                        if s % 9 == phi:
                            cT += 1
                    else:
                        if (s + h) % 9 == phi:
                            cT += 1
                B_, R_ = divmod(r, M0)
                fq = region_flags(OQ, R_)
                fp = region_flags(OP, R_)
                if truth == 'S':
                    caseP = (B_ == a_)
                    fluct = splice_fluct_S(a_ % 9, B_ % 9, R_ % 9, fq, fp, caseP)
                    assert Fr(cT) - Fr(2 * a_, 9) == fluct, (a_, truth, r, cT, fluct)
                else:
                    caseP = (B_ == a_ - 1)
                    fluct = splice_fluct_G(a_ % 9, B_ % 9, R_ % 9, fq, fp, caseP)
                    assert Fr(cT) - Fr(2 * (a_ - 1), 9) == fluct, (a_, truth, r, cT, fluct)
    ok("[G] spliced-T fluctuation formulas match brute T(r) for a=2..12, all r (exact)")

    # Psi* threshold arithmetic at n >= C02*Nlo. BaseVar: n*Var >= BaseVar*u,
    # using ((a+1)^4/a^2) >= 1 and Var >= 9/(1000L).
    BaseVar = Fr(5 * 2 ** 40 * M0 * M0 * 9, 52500 * 1000)
    # (R1) nVar/24 >= 6u+62 for u>=3
    assert (BaseVar / 24 - 6) * 3 >= 62 and BaseVar / 24 >= 6
    # (A1) nVar/84 >= (7/10)(u+1): suffices coeff>=1 and slack at u=3
    assert (BaseVar / 84 - Fr(7, 10)) * 3 >= Fr(7, 10)
    # (A2) nVar >= 2500000(u+12)  [t/Var <= 1/1000]
    assert (BaseVar - 2500000) * 3 >= 30000000
    # (R2) nLgap^2/44 >= 5(u+12): coeff C2=2^40*M0^2/(52500*44), C2*u >= u+12
    C2 = Fr(2 ** 40 * M0 * M0, 52500 * 44)
    assert (C2 - 1) * 3 >= 12
    # (R3a) nLgap^2/(1280*kappa) >= C3 * u/(u+12), u/(u+12)>=1/5
    assert Fr(11 * 3, 1) >= 12  # u/(u+12)>=1/5 <=> 11u>=12 for u>=3 (linear check at u=3+slope)
    C3 = Fr(2 ** 40 * M0 * M0, 52500 * 1280 * 5)
    assert C3 >= 1
    # (R3b) C02Nlo*gap/(56*kappa) >= C4*((a+1)^3/a^2), (a+1)^3/a^2>=1
    C4 = Fr(2 ** 40 * M0 * M0, 52500 * 56 * 5)
    assert C4 >= 2
    # C02Nlo >= 2 (crude: bracket (a+1)^4/a >= 27, u>=3)
    assert Fr(5 * 2 ** 40 * M0 ** 3 * 3 * 27, 52500) >= 2
    # (A3) n >= 2*kappa: ratio >= [5*2^40*M0^3*27/(52500*10)] * (1/5)
    assert Fr(5 * 2 ** 40 * M0 ** 3 * 27, 52500 * 10 * 5) >= 1
    ok("[G] Psi* Bernstein/threshold conditions (R1,R2,R3,A1,A2,A3) at n>=C02*Nlo (exact)")

    print("OK: all truescale-audit checks passed "
          "(including the exact Theorem A(i) counterexample in [C])")


if __name__ == '__main__':
    main()
