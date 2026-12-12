#!/usr/bin/env python3
"""Verifier for full-read-bl-mi-truescale-506.md (#506 milestone 2, eps=1/20).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision (float() is
used only to print diagnostic magnitudes, never in an assert).

Blocks:
[A] channel constants, E[M^2] ingredients, ln 2 bracket (atanh series).
[B] template family S_a=Q^a P, g_a=Q^(a-1) P: finite checks at a=2,3,4
    (template [J] properties, Delta=0, 9-mer formulas, W_block=68/h,
    distinct (L-1)-mers, colour-0 count ranges, exact Var(T^(0)) bounds).
[C] exact Psi_2 thresholds on the family: B_w intervals/stability,
    exponent-never-binding ratio, certified-scale A1 re-check,
    true-scale straddle coefficients, rejection crossing A_rej(u),
    and the exact counterexample to the old Theorem A(i) (audit 2.3).
[D] letter component constants: Var(Z) coefficients, V(a) conditions,
    median-of-means exponent, gate arithmetic, rej=16*acc exactly.
[E] Psi_9 acceptance constants (LIN9 exponent/union, UM, lag gate).
[F] two-sided N* bound arithmetic at B=h_a (upper-bound straddle),
    repaired N_acc^rep/N_crit straddle checks.
[G] studentized colour-0 statistic Psi*: threshold arithmetic at the
    true scale, spliced-interval colour-0 ranges (counterexample to the
    canonical identity, residue enumeration <=3, brute validation).
"""
from collections import Counter
from fractions import Fraction as Fr
from math import gcd


def ok(msg):
    print(f"[ok] {msg}")


def ceil_log2_frac(num, den):
    """ceil(log2(num/den)) for positive integers num, den."""
    k = 0
    while (1 << k) * den < num:
        k += 1
    return k


def main():
    C0 = 2 ** 40
    C02 = 5 * 2 ** 40
    LAM9 = 10 ** 4
    LAM1 = 256
    M0 = 490

    # ---------------- [A] channel and ln2 ----------------
    # K (diag 19/20, off 1/60) and M=K^{-1} (diag 59/56, off -1/56) on 4 letters.
    def matmul(X, Y):
        n = len(X)
        return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)]
                for i in range(n)]

    Kd = [[Fr(19, 20) if i == j else Fr(1, 60) for j in range(4)] for i in range(4)]
    Md = [[Fr(59, 56) if i == j else Fr(-1, 56) for j in range(4)] for i in range(4)]
    assert matmul(Kd, Md) == [[Fr(1) if i == j else Fr(0) for j in range(4)]
                              for i in range(4)]
    # E[M(w,Y)^2 | clean] : match / mismatch (Section 5 of the note).
    e_match = Fr(19, 20) * Fr(59, 56) ** 2 + 3 * Fr(1, 60) * Fr(1, 56) ** 2
    e_mis = (Fr(1, 60) * Fr(59, 56) ** 2 + Fr(19, 20) * Fr(1, 56) ** 2
             + 2 * Fr(1, 60) * Fr(1, 56) ** 2)
    assert e_match == Fr(3307, 3136) and e_mis == Fr(59, 3136)
    # alpha^9 < 17/10 and the two E[Z^2] ingredients used in guard3 Lemma 3.1(2).
    assert Fr(59, 56) ** 9 < Fr(17, 10)
    assert Fr(3307, 3136) ** 9 < Fr(17, 10)
    assert Fr(3307, 3136) ** 9 >= 1 + Fr(1539, 3136)          # Bernoulli (1+171/3136)^9
    assert Fr(59, 3136) * Fr(3307, 3136) ** 8 <= Fr(3, 50)     # >=1 mismatch factor
    ok("[A] KM=I; E[M^2]=3307/3136 (match), 59/3136 (mismatch); "
       "(3307/3136)^9<17/10, >=1+1539/3136; mismatch product<=3/50 (exact)")

    # ln 2 = 2*atanh(1/3): partial sums give lower bound; geometric tail upper.
    def ln2_bracket(K=24):
        s = Fr(0)
        for k in range(K + 1):
            s += Fr(1, (2 * k + 1) * 3 ** (2 * k + 1))
        lower = 2 * s
        # tail <= 2 * term_{K+1} / (1 - 1/9)  (ratio of successive terms < 1/9 * 1)
        t_next = Fr(1, (2 * K + 3) * 3 ** (2 * K + 3))
        upper = lower + 2 * t_next * Fr(9, 8)
        return lower, upper

    lo2, hi2 = ln2_bracket()
    assert lo2 > Fr(69, 100) and hi2 < Fr(7, 10), (lo2, hi2)
    # tight unconditional bracket (replaces the shipped conditional-expression
    # assert, which was true under either branch): 693147/10^6 < ln2 < 693148/10^6
    assert lo2 > Fr(693147, 1000000) and hi2 < Fr(693148, 1000000), (lo2, hi2)
    # e > 2 (partial sum 1+1+1/2+1/6 = 8/3 > 2), used as exp(-x) <= 2^{-x}.
    assert Fr(8, 3) > 2
    ok(f"[A] ln2 bracket: {float(lo2):.7f} < ln2 < {float(hi2):.7f}; "
       f"69/100 < ln2 < 7/10 (exact atanh series); e>8/3>2")

    # ---------------- [B] template family finite checks ----------------
    QSTR = ('CCACCCCCCAACAAACAAAAACCCCACCCCCCACCCCCAAAACAAAAACACAACCACCCACCCAAACACCACAAAAA'
            'CAACCACCACAAAAACAAAACAAAAACCCCACAAAACCCCAACAAAACCCCCACAAACAAAAAACAAACAAAACAC'
            'AAACCCCACACAAACCCCCAACAACAAAAACACAACAAAACCACAACCCCACCACAACCCCCACACACAAAAACCA'
            'CACAAAACCCACACCCCAAAAACACCCCACCCACACCCCCAAAACACCCCCACCACCAAAAACAAACCAAAAACCC'
            'ACCAAAACAAAACCAAAACCCCACCACCCCAAAACCACCCCCAAACCCAAAAACAACCCAAAACAAACCCACCCC'
            'AAACCCACCCCCAACCCCAAAAACACCCCAAAACAACCCCACCCCAACCCCACCCCCACCCCCAAAAAACCCCCAA'
            'AACACCCCCCAAAAACCCCCCACCCACCACCACA')
    assert len(QSTR) == M0 == 490
    q1, q2 = 20, 37
    assert QSTR[q1] == 'A' and QSTR[q2] == 'C'
    Pl = list(QSTR); Pl[q1] = 'C'; Pl[q2] = 'A'; PSTR = ''.join(Pl)
    assert q1 >= 9 and q2 - q1 >= 17 and M0 - q2 >= 9 and M0 - (q2 - q1) >= 17
    assert PSTR[:8] == QSTR[:8]                       # common length-8 prefix
    # mixed/swapped neighbours and per-lag variation cancellation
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
        for aa in 'AC':
            for bb in 'AC':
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
    qvals = sorted(fq9[w] for w in delta9)
    assert qvals[0] == 2 and qvals[-1] == 5, qvals
    qd_pairs = sorted({(fq9[w], delta9[w]) for w in delta9})
    wstar_candidates = [w for w in delta9 if fq9[w] == 2 and delta9[w] == 1]
    assert wstar_candidates, qd_pairs
    wstar = min(wstar_candidates)
    print(f"    NUMERIC-INT template: differing=36, q in [2,5], (q,delta) pairs={qd_pairs}, "
          f"w*={wstar} (q,delta)=(2,+1)")
    ok("[B] per-block 9-mer data: 36 differing patterns, |delta|=1, q_w in [2,5] (exact)")

    def lag_counts(w, t, letters):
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
        return any(all(w[i] == w[(i + d) % n] for i in range(n))
                   for d in range(1, n))

    # occurrence offsets of w* per block type (for the colour-0 range proof)
    def occ_offsets(block, nxt, pat):
        WW = block + nxt
        return [i for i in range(M0) if WW[i:i + 9] == pat]

    OQ = occ_offsets(QSTR, QSTR, wstar)
    OP = occ_offsets(PSTR, QSTR, wstar)
    assert wstar == 'AACCCCCAC', wstar
    assert OQ == [122, 208] and OP == [18, 122, 208], (OQ, OP)
    assert len(OQ) == 2 and len(OP) == 3, (OQ, OP)
    ok(f"[B] w* occurrence offsets: |O^Q|=2 {OQ}, |O^P|=3 {OP} (exact)")

    # hamming-distance numerators for E[Z^2|W] = prod_j e_j, e in {3307,59}/3136
    E2NUM = {d: 3307 ** (9 - d) * 59 ** d for d in range(10)}   # over 3136^9
    DEN9 = 3136 ** 9

    def colour0_stats(word, L, pat):
        """Nc0 range and exact Var(T^(0)) components over uniform starts."""
        h = len(word)
        WW = word + word
        m0 = (L - 8 + 8) // 9 if (L - 8) % 9 == 0 else (L - 8) // 9 + 1  # ceil((L-8)/9)
        m0 = -(-(L - 8) // 9)
        xs = list(range(0, L - 8, 9))
        assert len(xs) == m0
        nc_list, et_list, ev_list = [], [], []
        for r in range(h):
            W = WW[r:r + L]
            nc = 0
            ev_num = 0          # sum_x (E[Z_x^2|W]*(3136^9) - ind*3136^9) as integer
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
        g0 = hh - LL
        assert (LL, hh, g0) == (a_ * M0, (a_ + 1) * M0, M0) and gcd(LL, hh) == M0
        for ch in 'ACGT':
            assert Fr(gg.count(ch), LL) == Fr(SS.count(ch), hh)
        for s in range(1, 9):
            lg = lag_counts(gg, s, 'ACGT')
            lS = lag_counts(SS, g0 + s, 'ACGT')
            for aa in 'ACGT':
                for bb in 'ACGT':
                    assert Fr(lS.get((bb, aa), 0), hh) == Fr(lg.get((bb, aa), 0), LL)
        cg9, cs9 = kcounts(gg, 9), kcounts(SS, 9)
        for w in set(cg9) | set(cs9):
            assert cg9.get(w, 0) == a_ * fq9.get(w, 0) + delta9.get(w, 0), w
            assert cs9.get(w, 0) == (a_ + 1) * fq9.get(w, 0) + delta9.get(w, 0), w
        assert sum(1 for w in cg9 if delta9.get(w, 0) != 0) == 36
        mers = {(SS + SS)[i:i + LL - 1] for i in range(hh)}
        assert len(mers) == hh and not is_periodic(SS)
        assert [i for i in range(hh) if (SS + SS)[i:i + 24] == Kmark] == \
               [54 + i * M0 for i in range(a_ + 1)]
        assert [i for i in range(hh) if (SS + SS)[i:i + M0] == PSTR] == [a_ * M0]
        # W_block via length-M0 missing blocks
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
        # colour-0 statistic for w*: exact mean/variance under both truths
        for word, LLw, tag, fexp in ((SS, LL, 'S_a', Fr((a_ + 1) * 2 + 1, hh)),
                                     (gg, LL, 'g_a', Fr(a_ * 2 + 1, LL))):
            ncmin, ncmax, mean_et, var_tot = colour0_stats(word, LLw, wstar)
            assert mean_et == fexp, (a_, tag, mean_et, fexp)
            assert Fr(9, 1000 * LLw) <= var_tot <= Fr(5, LLw), (a_, tag, var_tot * LLw)
            print(f"    NUMERIC-INT a={a_} truth={tag}: Nc0 range [{ncmin},{ncmax}], "
                  f"Var(T0)*L={float(var_tot * LLw):.4f}")
        ok(f"[B] a={a_}: Delta=0 all s,a,b; order-1 equal; 9-mer formulas cg=a*q+delta, "
           f"cs=(a+1)*q+delta; distinct (L-1)-mers; marker/P uniqueness; W_block=68/h; "
           f"exact Var(T^(0)) in [9/(1000L),5/L] under both truths (exact)")

    # Nc0 range at a=4 (evidence for the all-a range bound; a=2,3 above are exact Var)
    for a_ in (4,):
        SS = QSTR * a_ + PSTR
        gg = QSTR * (a_ - 1) + PSTR
        for word, tag in ((SS, 'S_a'), (gg, 'g_a')):
            LLw = len(word) if tag == 'g_a' else a_ * M0
            ncmin, ncmax, mean_et, _ = colour0_stats(word, LLw, wstar)
            lim = 13 if tag == 'S_a' else 6
            assert ncmax - ncmin <= lim, (a_, tag, ncmin, ncmax)
            print(f"    NUMERIC-INT a={a_} truth={tag}: Nc0 range [{ncmin},{ncmax}] (<= {lim})")
    ok("[B] a=4: Nc0 ranges within the proved bounds 13 (S_a) / 6 (g_a) (exact, evidence)")

    # ---------------- [C] Psi_2 thresholds on the family ----------------
    A1 = (C0 * M0 * M0) // LAM9 // 52500 + 3
    # recompute A1 exactly as in the MI note: floor(C0*M0^2/(LAM9*52500))+1+2
    A1 = (C0 * M0 * M0) // (LAM9 * 52500) + 1 + 2
    assert A1 == 502843320, A1
    LLp, hhp = A1 * M0, (A1 + 1) * M0
    for w, dw_ in delta9.items():
        cgp = A1 * fq9[w] + dw_
        assert cgp > 1000
        rl = Fr(4 * LAM9 * 52500 * (cgp + 1) * LLp * LLp,
                C0 * M0 * M0 * hhp * hhp * dw_ * dw_)
        assert rl > 1, w
    ok("[C] certified scale re-check: a>=A1=502843320 => MI-9 threshold ratio>1 "
       "at n0 for every differing w, uniform in u>=3 (exact)")

    # B_w(a) = ceil(log2(2*a*M0/(a*q+delta))): global range and stability a>=12.
    for (q_, d_) in qd_pairs:
        def Bw(a_, q_=q_, d_=d_):
            return ceil_log2_frac(2 * a_ * M0, a_ * q_ + d_)
        # ratio R(a)=980/(q+d/a) is monotone in a; range between R(2) and limit 980/q
        # (endpoints as fractions); both endpoints in (128,1024] dyadic terms:
        r2 = Fr(980 * 2, 2 * q_ + d_)       # R(2) = 1960/(2q+delta)
        rinf = Fr(980, q_)
        for rr in (r2, rinf):
            assert rr > 128 and rr <= 1024, (q_, d_, rr)
        assert 8 <= Bw(2) <= 10 and 8 <= ceil_log2_frac(980, q_) <= 10
        # stability for a>=12: R(12) and limit in the same dyadic interval
        k12 = Bw(12)
        kinf = ceil_log2_frac(980, q_)
        assert k12 == kinf, (q_, d_, k12, kinf)
        # R(a) monotone between R(12) and limit => Bw(a)=k12 for all a>=12
        r12 = Fr(980 * 12, 12 * q_ + d_)
        lo_r, hi_r = min(r12, rinf), max(r12, rinf)
        assert 2 ** (k12 - 1) < lo_r and hi_r <= 2 ** k12, (q_, d_, lo_r, hi_r)
    ok("[C] B_w(a) in [8,10] for all a>=2, and B_w(a)=ceil(log2(980/q_w)) "
       "constant for all a>=12, for every occurring (q,delta) (exact)")

    # exponent part never binds: n_exp1(w)/n_thr(w) <= 1/20.
    # ratio = (u'+1)*D/(LAM9*(F+1/L)*(u'+B_w)), D<=400*(F+1/L)*(13/12)+(17/360)*(F+1/L)
    # [gap/(F+1/L)=1/((a+1)(aq+delta+1))<=1/12; (17gap/30)/(F+1/L)<=17/360]
    coeff = Fr(400 * 13, 12) + Fr(17, 360)
    assert coeff * 20 <= LAM9, coeff          # (u'+1)/(u'+B_w) <= 1
    # gap/(F+1/L) <= 1/12 for a>=2, q>=2, delta>=-1:
    # (a+1)(aq+delta+1) >= 3*(2a) >= 12
    assert (2 + 1) * (2 * 2 - 1 + 1) >= 12
    ok("[C] MI-9 exponent part: n_exp1(w) <= n_thr(w)/20 for all differing w "
       "(D/(F+1/L) <= 400*13/12+17/360; exact bound)")

    # n_thr(w) closed form and lower bound; straddle coefficient at a>=A1.
    # n_thr(w) = 40000*(a*q+delta+1)*M0*a*(a+1)^2*(u'+B_w)  (u'=u+2)
    # >= 40000*M0*2*a^2*(a+1)^2*(u+10)     [aq+delta+1>=2a, B_w>=8]
    # C02*Nlo(a,u) = 5*2^40*(a+1)^4*M0^3*u/(52500*a)
    # ratio >= Coeff * a^3/(a+1)^2 * (u+10)/u,  Coeff=40000*2*52500/(5*2^40*M0^2)
    Coeff = Fr(40000 * 2 * 52500, 5 * 2 ** 40 * M0 * M0)
    assert Coeff * (A1 - 2) > 1, (Coeff, float(Coeff * (A1 - 2)))
    # letter component: n_letter_acc/(C02*Nlo) = Cltr * a^3/(a+1)^2,
    # Cltr = 49*50625*52500*M0/(4*13328^2*5*2^40); a^3/(a+1)^2 >= a-2
    Cltr = Fr(49 * 50625 * 52500 * M0, 4 * 13328 ** 2 * 5 * 2 ** 40)
    assert Cltr * (A1 - 2) > 1, float(Cltr * (A1 - 2))
    # a^3/(a+1)^2 >= a-2 for a>=2  [a^3-(a-2)(a+1)^2 = 3a+2 >= 0]
    ok(f"[C] straddle (lower): C02*N*_lo < n_thr_min for all a>=A1, all u>=3 "
       f"(coeff*(A1-2)={float(Coeff * (A1 - 2)):.4f}>1; exact)")

    # rejection crossing via the q=2,delta=+1 pattern (B_w=9 for all a>=2:
    # R(a)=980/(2+1/a) in (392,490] subset (256,512])
    assert ceil_log2_frac(980 * 2, 2 * 2 + 1) == 9
    assert ceil_log2_frac(980, 2) == 9
    Crej = Fr(5 * 2 ** 40 * M0 * M0, 52500 * 80000)
    # C02*Nlo >= n_thr(w*) iff Crej*(a+1)/a^2*u/(u+11) >= 1; (a+1)/a^2 >= 1/a
    Arej = {}
    for u_ in (3, 4, 5, 10, 100):
        Arej[u_] = (Crej * u_) // (u_ + 11)   # floor
        assert Arej[u_] >= (Crej * u_ / (u_ + 11)) - 1
    print(f"    NUMERIC-INT A_rej(u)=floor(Crej*u/(u+11)): "
          + ", ".join(f"u={u_}:{Arej[u_]}" for u_ in (3, 4, 5, 10, 100)))
    assert Arej[3] < A1
    def n_thr_val(a_, q_, d_, up):
        c = a_ * q_ + d_
        Bw = ceil_log2_frac(2 * a_ * M0, c)
        return 40000 * (c + 1) * M0 * a_ * (a_ + 1) ** 2 * (up + Bw)
    def c02nlo(a_, u_):
        return Fr(C02 * (a_ + 1) ** 4 * M0 ** 3 * u_, 52500 * a_)
    def gapL_val(a_):
        return Fr(13328, 225) / ((a_ + 1) * M0)   # lambda^2 * 68/h
    def n_letter_acc_v(a_, u_):
        g_ = gapL_val(a_)
        return Fr(49 * (a_ * M0) ** 2 * u_, 4) / (g_ * g_)
    a3 = Arej[3]
    assert c02nlo(a3, 3) >= n_thr_val(a3, 2, 1, 5)
    # Real replacement for the shipped `... or True` line: the exact identity
    # C02*Nlo/n_thr(w*) = Crej*(a+1)/a^2 * u/(u+11) (Fraction equality at
    # samples) and ratio>=1 at a=A_rej(u). The proof that a<=A_rej(u) implies
    # ratio>=1 uses (a+1)/a^2 >= 1/a (checked below), not a spot-check at
    # A_rej+1, where the sufficient floor bound need not be sharp.
    for u_ in (3, 4, 5, 10, 100):
        a_ = Arej[u_]
        ratio_ = c02nlo(a_, u_) / n_thr_val(a_, 2, 1, u_ + 2)
        assert ratio_ == Crej * Fr(a_ + 1, a_ * a_) * Fr(u_, u_ + 11), u_
        assert ratio_ >= 1, (u_, ratio_)
        assert Fr(a_ + 1, a_ * a_) >= Fr(1, a_)
    ok("[C] rejection via X5(2) lower bound for a <= A_rej(u)=floor(Crej*u/(u+11)) "
       f"(A_rej(3)={Arej[3]} < A1; exact ratio identity, >=1 at A_rej(u))")

    # COUNTEREXAMPLE to Theorem A(i) as originally stated (audit Section 2.3,
    # independently re-derived here): at (a,u)=(A1,3), w* attains n_thr_min,
    # n=n_thr(w*) is above the Psi_2 gate and <= n_letter_acc, hence
    # <= min(n_thr_min, letter_acc) (the old N_acc), yet Psi_2 acceptance is
    # <=13/8400 < 7/8. At n=n_thr(w*) tau=gap/2 exactly (checked below), the
    # mean is F+gap=2*tau from the centre, and Chebyshev with guard3
    # Lemma 3.1(2) Var(T_w)<=200(f+1/L), f+1/L<=(13/12)(F+1/L), u'+B=14 gives
    # the bound. LIN9 acceptance needs tau>=2*gap, i.e. n<=n_thr/16.
    a_c, u_c, up_c = A1, 3, 5
    nthr_all_c = {(q_, d_): n_thr_val(a_c, q_, d_, up_c) for (q_, d_) in qd_pairs}
    nthr_min_c = min(nthr_all_c.values())
    assert nthr_all_c[(2, 1)] == nthr_min_c
    gate2_c = 10 ** 7 * (a_c * M0) * (u_c + ceil_log2_frac(a_c * M0, 1) + 1)
    assert nthr_min_c >= gate2_c
    assert Fr(nthr_min_c) <= n_letter_acc_v(a_c, u_c)
    # tau^2 = gap^2/4 at n=n_thr(w*), exact Fractions:
    _L = a_c * M0
    _F = Fr(a_c * 2 + 1, _L)
    _gap = Fr(1, M0 * a_c * (a_c + 1))
    _tau2 = Fr(LAM9) * (_F + Fr(1, _L)) * (up_c + 9) / nthr_all_c[(2, 1)]
    assert _tau2 == _gap * _gap / 4
    acc_bound_c = Fr(200 * 13, 12) / Fr(LAM9 * (up_c + 9))
    assert acc_bound_c == Fr(13, 8400) and acc_bound_c < 1 - Fr(1, 8)
    # the counterexample n exceeds the repaired acceptance threshold:
    assert Fr(nthr_min_c) > Fr(nthr_min_c, 16)
    print(f"    COUNTEREXAMPLE (exact): a=A1=502843320, u=3, n=n_thr(w*)=n_thr_min "
          f"<= old min(n_thr_min,letter_acc), n>=gate2, tau=gap/2, but "
          f"Pr[Psi_2 accepts] <= {acc_bound_c} < 7/8=1-2^-3")
    ok("[C] exact counterexample to old Theorem A(i) (N_acc without /16); "
       "repaired N_acc^rep=min(n_thr_min/16,letter_acc) excludes this n (exact)")

    # ---------------- [D] letter component constants ----------------
    lam = Fr(14, 15)
    gapL = lambda a_: Fr(13328, 225) / ((a_ + 1) * M0)   # lambda^2 * 68/h
    assert lam ** 2 * 68 == Fr(13328, 225)
    # Var(Z) <= L^2/100 + 236 L : coefficient arithmetic (Section 3 of note)
    cov_coeff = Fr(532, 1125) * lam * 490
    assert cov_coeff <= 217
    gapL2 = gapL(2)
    term_e4var = Fr(116, 300) * gapL2          # (116L/300)*gap <= coeff*L
    assert term_e4var <= Fr(1, 50)
    term_vare = lam ** 2 * 2 * 490 ** 2 * gapL2
    assert term_vare <= 17640                  # <= 18L for L>=980 (18*980=17640)
    assert Fr(1, 5) + 217 + Fr(1, 50) + 18 <= 236
    ok("[D] letter Var(Z) <= L^2/100 + 236L for a>=2: "
       "cov coeff (532/1125)*lambda*490<=217; E[4Var]<=L/50; Var(E[Z|W])<=18L (exact)")

    def V(a_):
        return Fr(1, 100) + Fr(236, a_ * M0)
    assert V(2) <= Fr(13, 50)
    assert V(4) <= Fr(147, 992)
    # 49u/(32(6u+13)) >= 147/992 for u>=3  [48608u >= 4704(6u+13) iff 20384u>=61152]
    for u_ in (3, 4, 10, 1000):
        assert Fr(49 * u_, 32 * (6 * u_ + 13)) >= Fr(147, 992)
    # median-of-means: exp(-G/8) <= 2^{-(u+2)} via ln2<7/10:
    # (6u+13)/8 >= (7/10)(u+2)  iff  2u+9>=0 (times 40)
    for u_ in (3, 4, 10, 1000):
        assert 5 * (6 * u_ + 13) >= 28 * (u_ + 2)
    # rej/acc ratio <= 16: max(32GV,196u)/(49u/4) <= 16 with V<=13/50
    for u_ in (3, 4, 10, 1000):
        assert Fr(128 * 13 * (6 * u_ + 13), 50 * 49 * u_) <= 16
    # Sharpening (audit Section 2.2): the max is always the second term, so
    # n_letter_rej = 16*n_letter_acc exactly. 32GV/(196u) <= 32*(13/50)*(31/3)/196
    # <= 1 using V<=13/50 and G/u = 6+13/u <= 31/3 for u>=3 (linear: at u=3,
    # 6+13/3=31/3, decreasing in u).
    assert Fr(32 * 13 * 31, 50 * 3 * 196) <= 1
    assert Fr(6 * 3 + 13, 3) == Fr(31, 3)
    assert Fr(196, 1) / Fr(49, 4) == 16
    ok("[D] V(a)<=13/50 (a>=2), V(4)<=147/992<=49u/(32G); median exponent; "
       "letter rej/acc ratio<=16, and rej=16*acc exactly (exact)")

    # gate2 <= C02*Nlo for L>=980: suffices 15*2^40*L^2 >= 525*10^9*(L+4)
    # [ceil(log2 L)<=L; u+L+1 <= u(L+4)/3 iff (u-3)(L+1)>=0]
    assert 15 * 2 ** 40 * 980 ** 2 >= 525 * 10 ** 9 * (980 + 4)
    # L^2/(L+4) increasing for L>=4 [difference numerator L^2+8L>0]; base case above.
    ok("[D] Psi_2 gate <= C02*N*(h,L,2^-u) at the true scale for a>=2 (exact)")

    # ---------------- [E] Psi_9 acceptance constants ----------------
    # LIN9: E >= 10000*(u'+B)/(1600*13/12 + 4*121/1000) >= 5*(u'+B)
    assert Fr(1600 * 13, 12) + Fr(4 * 121, 1000) <= 2000
    # tau/(F+1/L) <= 121/1000: sqrt(10000*(29/20)/10^6) <= 121/1000
    # [(u'+B)/(u'+lnL) <= 29/20 via B<=log2(2L)+1, 1/ln2<100/69<29/20]
    assert Fr(100 * 20, 69 * 29) < 1           # 2000 < 2001
    assert Fr(121, 1000) ** 2 >= Fr(10000 * 29, 20 * 10 ** 6)
    # UM: sigma^2 <= 1/(20L) for L>=980; tau1<=3/(40L) from gate; exponent>=1706u'
    assert Fr(19, 400) + Fr(34, 980 * 980) <= Fr(1, 20)
    assert 10 ** 6 * 9 >= 256 * 1600           # gate9 implies tau1<=3/(40L)
    assert Fr(256 * 20, 3) >= 1706
    # lag: tau_lag<=1/500 above gate2 (n>=10^7*L*u, L>=18)
    assert 10 ** 7 * 18 >= 64 * 250000
    # LIN9 union exponent (audit Sections 2.4/7.2): per-pattern exponent
    # >=5(u'+B_w) with sum_w F_w=1 over supp_9 gives failure <=2^{-5u'-3}
    # (the shipped note printed -4; -3 is what its display gives and suffices:
    # 5u'+3>=u+3 for u>=3, linear difference 4u+10>0; likewise UM 1706u'>=u+3).
    for u_ in (3, 4, 100):
        assert 5 * (u_ + 2) + 3 >= u_ + 3 and 1706 * (u_ + 2) >= u_ + 3
    assert (5 * 3 + 13) - (3 + 3) > 0 and 5 - 1 > 0
    ok("[E] Psi_9/letter acceptance constants: LIN9 exponent>=5(u'+B), "
       "union<=2^{-5u'-3} (not -4), UM sigma^2<=1/(20L), exponent>=1706u', lag tau<=1/500 (exact)")

    # ---------------- [F] two-sided N* bound arithmetic ----------------
    # N*_hi(B,u) = ceil(225 B^4 (7(B+1)/5 + 7u/10)/98) >= that value (no ceil needed
    # for lower bounds on it). Straddle: C02*N*_hi > N_rej for a>=A1, all u>=3,
    # via N_rej <= 40000*(5a+2)*M0*a*(a+1)^2*(u+12) and
    # 7(B+1)/5+7u/10 = (7/10)(u+2B+2) >= (7/10)(u+12) for B>=5.
    Cup = Fr(5 * 2 ** 40 * 225 * 7 * M0 ** 3, 98 * 10 * 40000)
    # ratio C02*N*_hi/N_rej >= Cup * (a+1)^2/((5a+2)*a) >= Cup/7 for all a>=1, u>=3
    # [(a+1)^2>=a^2; 5a+2<=7a for a>=1; (u+12) cancels]
    assert Cup / 7 > 1
    # ratio >= Cup * (a+1)^2/((5a+2)*a) * [490^4/490^4 folded]; check >=1 at A1
    # using (a+1)^2>=a^2 and (5a+2)<=7a (a>=1): ratio >= Cup*M0^3/(490*7) form below.
    # Direct exact check: C02 * 225*B^4*(7/10)*(u+12)/98  vs  40000*(5a+2)*M0*a*(a+1)^2*(u+12)
    for (a_, u_) in ((2, 3), (A1, 3), (A1, 100)):
        B_ = (a_ + 1) * M0
        lo_val = Fr(C02 * 225 * B_ ** 4 * 7, 98 * 10) * (u_ + 12)
        hi_nrej = 40000 * (5 * a_ + 2) * M0 * a_ * (a_ + 1) ** 2 * (u_ + 12)
        if a_ >= A1:
            assert lo_val > hi_nrej, (a_, u_)
    ok("[F] straddle (upper): C02*N*_hi(B=h_a) > N_rej for a>=A1 (checked at a=A1,u=3,100; "
       "monotone factors in note) (exact)")

    # Repaired thresholds (audit Section 3.2): N_acc^rep=min(n_thr_min/16,
    # letter_acc), N_rej=16*N_acc^rep exactly (letter rej=16*acc, [D]).
    # At (A1,3) C02*Nlo > n_thr_min/16, so C02*Nlo < N_acc^rep FAILS there,
    # yet C02*Nlo < N_rej still holds: the bounds straddle N_crit=N_rej/C02
    # for all a>=A1, not both window endpoints at A1.
    _ratio_rep = c02nlo(A1, 3) * 16 / nthr_min_c
    assert _ratio_rep == Fr(539923904676757504, 251964489465703125), _ratio_rep
    assert _ratio_rep > 1
    _nrej_c = min(Fr(nthr_min_c), 16 * n_letter_acc_v(A1, 3))
    assert c02nlo(A1, 3) < _nrej_c
    assert c02nlo(A1, 3) > Fr(nthr_min_c, 16)
    for (a_, u_) in ((2, 3), (3, 3), (A1, 3)):
        _tmin = min(n_thr_val(a_, q_, d_, u_ + 2) for (q_, d_) in qd_pairs)
        _acc = n_letter_acc_v(a_, u_)
        assert min(Fr(_tmin), 16 * _acc) == 16 * min(Fr(_tmin, 16), _acc)
    print(f"    EXACT (repaired thresholds): at (A1,3), C02*Nlo/(n_thr_min/16)="
          f"{_ratio_rep} > 1, yet C02*Nlo < N_rej (straddle of N_crit)")
    ok("[F] repaired straddle: C02*Nlo<N_rej<C02*N*_hi(B=h_a) for a>=A1 (N_crit "
       "straddle); C02*Nlo<N_acc^rep false at (A1,3) (exact)")

    # ---------------- [G] studentized colour-0 statistic Psi* ----------------
    # kappa = 5(u+12). Threshold conditions at n2 >= C02*Nlo(a,u), a>=2, u>=3,
    # reduced to boundary integer inequalities (monotone factors >=1 in note):
    # (i)  n2*L*gap^2 >= 1280*kappa:  LHS >= 5*2^40*M0^2*u/52500 (times ((a+1)/a)^2>=1)
    assert 5 * 2 ** 40 * M0 * M0 * 3 >= 52500 * 1280 * 5 * 15
    # (ii) n2*gap >= 56*kappa: LHS >= 5*2^40*M0^2*u*(a+1)^3/(52500*a^2),
    #      (a+1)^3/a^2 >= 27/4 for a>=2
    assert Fr(5 * 2 ** 40 * M0 * M0 * 3 * 27, 52500 * 4) >= 56 * 5 * 15
    # (iii) n2*L*gap^2/44 >= kappa (rejection Bernstein exponent)
    assert 5 * 2 ** 40 * M0 * M0 * 3 >= 52500 * 44 * 5 * 15
    # (iv) n2*Var/L-scale: n2*(9/(1000L)) >= 84*(u+13) for u>=3:
    #      LHS >= 5*2^40*M0^2*9*u/(52500*1000) * ((a+1)^4/a^2 >= 1)
    assert Fr(5 * 2 ** 40 * M0 * M0 * 9 * 3, 52500 * 1000 * 84) >= 16
    # (v) acceptance Bernstein: sqrt(kappa/(2*n*Var)) <= 1/1000 iff
    #     kappa/(2*n*Var) <= 10^-6. Unconditional chain (replaces the shipped
    #     or-disjunction assert): kappa=5(u+12)<=25u for u>=3 (linear);
    #     n*Var >= BaseVar*u, BaseVar:=5*2^40*M0^2*9/(52500*1000), using
    #     ((a+1)^4/a^2)>=1 and Var>=9/(1000L); hence 2*n*Var/kappa >=
    #     2*BaseVar/25, and 2*BaseVar>=25*10^6 suffices. Also the two linear
    #     Bernstein conditions used in Section 5.3 (R1, A1):
    #     nVar/24 >= 6u+62 and nVar/84 >= (7/10)(u+1), both linear in u.
    assert 5 * 3 + 60 <= 25 * 3 and 25 - 5 > 0
    BaseVar = Fr(5 * 2 ** 40 * M0 * M0 * 9, 52500 * 1000)
    assert 2 * BaseVar >= 25 * 10 ** 6
    assert (BaseVar / 24 - 6) * 3 >= 62 and BaseVar / 24 >= 6
    assert (BaseVar / 84 - Fr(7, 10)) * 3 >= Fr(7, 10)
    # (vi) Var(E[T|W]) range constants: (13/2)^2*81/(L-8)^2 <= 4/L and
    #      (6/2)^2*81/(L-8)^2 <= 1/L for L>=980 [(L-8)^2/L increasing]
    assert 13 * 13 * 81 * 980 <= 16 * 972 * 972
    assert 9 * 81 * 980 <= 972 * 972
    # (vii) EVar(T|W) <= (9/(L-8))*(7/100) <= 64/(100L) for L>=980.
    #     Unconditional form (replaces the shipped or-disjunction assert):
    #     (17/10)(1/190)+3/50<=7/100, and 63L<=64(L-8) iff L>=512, checked at
    #     L=980 with slope 63<64.
    assert Fr(17, 1900) + Fr(3, 50) <= Fr(7, 100)
    assert 63 * 980 <= 64 * 972 and 64 - 63 > 0
    ok("[G] Psi* threshold arithmetic at true scale: kappa=5(u+12) conditions "
       "(i)-(vii) reduced Fractions all hold (exact)")

    # ---- spliced colour-0 ranges (Section 5.2 repaired proof) ----
    # T(r) counts step-9 w* occurrences in the unwrapped interval [r,r+H);
    # N_c0(r) counts those in [r,r+L-8); E(r)=T(r)-N_c0(r) is the excluded
    # tail. The shipped canonical identity N=total_{r mod 9}-E is FALSE
    # (wrapped starts shift residue by H mod 9): exact counterexample below.
    def occ_positions_v(word, pat):
        h_ = len(word)
        WW_ = word + word
        return [i for i in range(h_) if WW_[i:i + 9] == pat]

    def splice_TR(word, L_):
        h_ = len(word)
        occ_ = occ_positions_v(word, wstar)
        tvals, nvals = [], []
        for r_ in range(h_):
            phi_ = r_ % 9
            cT = cN = 0
            for s_ in occ_:
                if s_ >= r_:
                    if s_ % 9 == phi_:
                        cT += 1
                        if s_ - r_ < L_ - 8:
                            cN += 1
                else:
                    if (s_ + h_) % 9 == phi_:
                        cT += 1
                        if s_ + h_ - r_ < L_ - 8:
                            cN += 1
            tvals.append(cT)
            nvals.append(cN)
        return occ_, tvals, nvals

    # exact counterexample to the canonical identity: S_2, r=125 (phi=8)
    _SS2 = QSTR * 2 + PSTR
    _occ2, _t2, _n2 = splice_TR(_SS2, 2 * M0)
    _phi125 = 125 % 9
    _tot125 = sum(1 for s_ in _occ2 if s_ % 9 == _phi125)
    assert _n2[125] == 1 and _tot125 == 1 and _t2[125] == 2
    assert _t2[125] - _n2[125] == 1 and _tot125 - 1 == 0 != _n2[125]
    print(f"    COUNTEREXAMPLE (exact, spliced identity): S_2 r=125: Nc0=1, "
          f"canonical total_8=1, spliced T=2, E=1; canonical-E=0 != 1")
    ok("[G] exact counterexample to canonical total_phi identity (S_2,r=125) (exact)")

    # brute spliced ranges for a=2..12 (evidence; all-a proof is enumeration)
    for a_ in range(2, 13):
        for _word, _tag in ((QSTR * a_ + PSTR, 'S'), (QSTR * (a_ - 1) + PSTR, 'g')):
            _occ_, _tv_, _nv_ = splice_TR(_word, a_ * M0)
            _ev_ = [t_ - n_ for t_, n_ in zip(_tv_, _nv_)]
            assert max(_nv_) - min(_nv_) <= (13 if _tag == 'S' else 6), (a_, _tag)
            assert max(_tv_) - min(_tv_) <= 5, (a_, _tag)
            assert min(_ev_) >= 0 and max(_ev_) <= (8 if _tag == 'S' else 1), (a_, _tag)
    ok("[G] a=2..12 brute: Nc0 ranges <=13/<=6, spliced-T ranges <=5, "
       "E_S<=8, E_g<=1 (exact, evidence)")

    # segment residue-count formula: N consecutive b's from s0, b==t (mod 9)
    def seg_count_v(N_, s0mod_, tmod_):
        return N_ // 9 + (1 if ((tmod_ - s0mod_) % 9) < (N_ % 9) else 0)
    for N_ in range(0, 41):
        for s0mod_ in range(9):
            for tmod_ in range(9):
                _start = 999 + s0mod_
                _brute = sum(1 for b_ in range(_start, _start + N_) if b_ % 9 == tmod_)
                assert _brute == seg_count_v(N_, s0mod_, tmod_)
    ok("[G] interval residue-count formula (brute-validated N<=40, exact)")

    def inv4_v(x_):
        return (7 * x_) % 9   # 4*7=28==1 (mod 9)

    def extra1_v(Nmod_, s0mod_, tmod_):
        return 1 if ((tmod_ - s0mod_) % 9) < Nmod_ else 0

    def region_flags_v(offs_, R_):
        return [o_ >= R_ for o_ in offs_]

    def splice_fluct_S_v(alpha_, beta_, rho_, flagsQ_, flagsP_, caseP_):
        # T(r)-2a/9 for S_a; alpha=a mod9, beta=B mod9 (r=490B+R), rho=R mod9
        rmod_ = (4 * beta_ + rho_) % 9 if not caseP_ else (4 * alpha_ + rho_) % 9
        hmod_ = (4 * ((alpha_ + 1) % 9)) % 9
        if not caseP_:
            beta_up_ = (alpha_ - 1 - beta_) % 9
            fluct_ = Fr(-2 * (beta_ + beta_up_), 9) - Fr(2, 9)
            for o_ in OP:
                if (4 * alpha_ + o_) % 9 == rmod_:
                    fluct_ += 1
            for idx_, o_ in enumerate(OQ):
                fluct_ += extra1_v(beta_, 0, inv4_v((rmod_ - o_ - hmod_) % 9))
                fluct_ += extra1_v(beta_up_, (beta_ + 1) % 9, inv4_v((rmod_ - o_) % 9))
                if flagsQ_[idx_]:
                    if (4 * beta_ + o_) % 9 == rmod_:
                        fluct_ += 1
                else:
                    if (4 * beta_ + o_ + hmod_) % 9 == rmod_:
                        fluct_ += 1
            return fluct_
        fluct_ = Fr(-2 * alpha_, 9)
        for o_ in OQ:
            fluct_ += extra1_v(alpha_, 0, inv4_v((rmod_ - o_ - hmod_) % 9))
        for idx_, o_ in enumerate(OP):
            if flagsP_[idx_]:
                if (4 * alpha_ + o_) % 9 == rmod_:
                    fluct_ += 1
            else:
                if (4 * alpha_ + o_ + hmod_) % 9 == rmod_:
                    fluct_ += 1
        return fluct_

    def splice_fluct_G_v(alpha_, beta_, rho_, flagsQ_, flagsP_, caseP_):
        # T(r)-2(a-1)/9 for g_a
        hmod_ = (4 * alpha_) % 9
        am1_ = (alpha_ - 1) % 9
        if not caseP_:
            rmod_ = (4 * beta_ + rho_) % 9
            beta_up_ = (alpha_ - 2 - beta_) % 9
            fluct_ = Fr(-2 * (beta_ + beta_up_), 9) - Fr(2, 9)
            for o_ in OP:
                if (4 * am1_ + o_) % 9 == rmod_:
                    fluct_ += 1
            for idx_, o_ in enumerate(OQ):
                fluct_ += extra1_v(beta_, 0, inv4_v((rmod_ - o_ - hmod_) % 9))
                fluct_ += extra1_v(beta_up_, (beta_ + 1) % 9, inv4_v((rmod_ - o_) % 9))
                if flagsQ_[idx_]:
                    if (4 * beta_ + o_) % 9 == rmod_:
                        fluct_ += 1
                else:
                    if (4 * beta_ + o_ + hmod_) % 9 == rmod_:
                        fluct_ += 1
            return fluct_
        rmod_ = (4 * am1_ + rho_) % 9
        fluct_ = Fr(-2 * am1_, 9)
        for o_ in OQ:
            fluct_ += extra1_v(am1_, 0, inv4_v((rmod_ - o_ - hmod_) % 9))
        for idx_, o_ in enumerate(OP):
            if flagsP_[idx_]:
                if (4 * am1_ + o_) % 9 == rmod_:
                    fluct_ += 1
            else:
                if (4 * am1_ + o_ + hmod_) % 9 == rmod_:
                    fluct_ += 1
        return fluct_

    def flag_options_v(offs_):
        bounds_, lo_ = [], 0
        for p_ in sorted(set(offs_)):
            bounds_.append((lo_, p_))
            lo_ = p_ + 1
        bounds_.append((lo_, 489))
        return [[o_ >= lo2_ for o_ in offs_] for (lo2_, _hi_) in bounds_]

    _fq_opts, _fp_opts = flag_options_v(OQ), flag_options_v(OP)
    for alpha_ in range(9):
        valsS_, valsG_ = [], []
        for beta_ in range(9):
            for rho_ in range(9):
                for fq_ in _fq_opts:
                    for fp_ in _fp_opts:
                        valsS_.append(splice_fluct_S_v(alpha_, beta_, rho_, fq_, fp_, False))
                        valsG_.append(splice_fluct_G_v(alpha_, beta_, rho_, fq_, fp_, False))
                for fp_ in _fp_opts:
                    valsS_.append(splice_fluct_S_v(alpha_, beta_, rho_, _fq_opts[0], fp_, True))
                    valsG_.append(splice_fluct_G_v(alpha_, beta_, rho_, _fq_opts[0], fp_, True))
        assert max(valsS_) - min(valsS_) <= 3, (alpha_, max(valsS_) - min(valsS_))
        assert max(valsG_) - min(valsG_) <= 3, (alpha_, max(valsG_) - min(valsG_))
    ok("[G] spliced-T range <=3 for both truths, all a (residue enumeration "
       "superset, exact)")

    # validate fluctuation formulas against brute T(r), a=2..12, all r
    for a_ in range(2, 13):
        for _tag in ('S', 'g'):
            _word = QSTR * a_ + PSTR if _tag == 'S' else QSTR * (a_ - 1) + PSTR
            _occ_, _tv_, _nv_ = splice_TR(_word, a_ * M0)
            for r_ in range(len(_word)):
                _B, _R = divmod(r_, M0)
                _fq = region_flags_v(OQ, _R)
                _fp = region_flags_v(OP, _R)
                if _tag == 'S':
                    _fl = splice_fluct_S_v(a_ % 9, _B % 9, _R % 9, _fq, _fp, _B == a_)
                    assert Fr(_tv_[r_]) - Fr(2 * a_, 9) == _fl, (a_, _tag, r_)
                else:
                    _fl = splice_fluct_G_v(a_ % 9, _B % 9, _R % 9, _fq, _fp,
                                           _B == a_ - 1)
                    assert Fr(_tv_[r_]) - Fr(2 * (a_ - 1), 9) == _fl, (a_, _tag, r_)
    ok("[G] spliced-T fluctuation formulas match brute T(r) for a=2..12, "
       "all r (exact)")

    print("OK: all true-scale MI checks passed")


if __name__ == '__main__':
    main()
