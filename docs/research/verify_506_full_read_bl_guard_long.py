#!/usr/bin/env python3
"""Exact verifier for docs/research/full_read_bl_guard_long-506.md.

Standard library only (fractions.Fraction and integers).  No randomness and
no floating point in any decision.  Square-root quantities are handled only
through squared rational bounds stated in the note.
"""
from collections import Counter
from fractions import Fraction
from math import gcd

CHECKS = 0

def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)
    print(f"[ok] {label}")

def ceil_log2(x):
    if x <= 1:
        return 0
    return (x - 1).bit_length()

IDX = {"A": 0, "C": 1, "G": 2, "T": 3}

def to_idx(s):
    return [IDX[ch] for ch in s]

def counts_of(w, A=4):
    c = [0] * A
    for x in w:
        c[x] += 1
    return c

def window_counts(w, L, A=4):
    h = len(w)
    out = []
    for t in range(h):
        c = [0] * A
        for i in range(L):
            c[w[(t + i) % h]] += 1
        out.append(c)
    return out

def var_t(w, L, A=4):
    """(D, [Var_t(C_a)]) exact."""
    h = len(w)
    cnt = counts_of(w, A)
    wc = window_counts(w, L, A)
    vars_ = []
    for a in range(A):
        mean = Fraction(L * cnt[a], h)
        vars_.append(sum((Fraction(c[a]) - mean) ** 2 for c in wc) / h)
    return sum(vars_), vars_

def lag_counts(w, d, A=4):
    h = len(w)
    m = [[0] * A for _ in range(A)]
    for t in range(h):
        m[w[t]][w[(t + d) % h]] += 1
    return m

def dmax_gap(S, g, L):
    h = len(S)
    best = Fraction(0)
    for d in range(1, L):
        CS = lag_counts(S, d)
        CG = lag_counts(g, d)
        for a in range(4):
            for b in range(4):
                diff = abs(Fraction(CS[a][b], h) - Fraction(CG[a][b], L))
                if diff > best:
                    best = diff
    return best

def primitive(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and all(w[i] == w[i % p] for i in range(h)):
            return False
    return True

def distinct_mers(w, k):
    h = len(w)
    seen = set()
    for t in range(h):
        m = tuple(w[(t + i) % h] for i in range(k))
        if m in seen:
            return False
        seen.add(m)
    return True

def varX_from_varT(L, pa, varT):
    return (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * pa
            + Fraction(196, 225) * varT)

def hyper_var(L, h, pa):
    if h == L:
        return Fraction(0)
    return Fraction(L) * pa * (1 - pa) * Fraction(h - L, h - 1)

def cond_moments_A(c, L):
    """Mean and central moments 2,3,4 of X_A given c clean A's in the window.
    c positions have p=19/20, L-c positions p=1/60 (output A)."""
    ps = [Fraction(19, 20)] * c + [Fraction(1, 60)] * (L - c)
    k2 = sum(p * (1 - p) for p in ps)
    k3 = sum(p * (1 - p) * (1 - 2 * p) for p in ps)
    k4 = sum(p * (1 - p) * (1 - 6 * p * (1 - p)) for p in ps)
    return sum(ps), k2, k3, 3 * k2 * k2 + k4

def mixture_moments_A(window_A_counts, L):
    ctr = Counter(window_A_counts)
    h = sum(ctr.values())
    cond = {c: cond_moments_A(c, L) for c in ctr}
    mu = sum(Fraction(n, h) * cond[c][0] for c, n in ctr.items())
    var = sum(Fraction(n, h) * (cond[c][1] + (cond[c][0] - mu) ** 2)
              for c, n in ctr.items())
    mu4 = sum(Fraction(n, h) * (cond[c][3] + 4 * cond[c][2] * (cond[c][0] - mu)
                                + 6 * cond[c][1] * (cond[c][0] - mu) ** 2
                                + (cond[c][0] - mu) ** 4)
              for c, n in ctr.items())
    return mu, var, mu4

def main():
    print("== [A] ln 2 bracket by the atanh(1/3) series ==")
    m = 30
    P = sum(Fraction(1, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(m))
    a_m = Fraction(1, (2 * m + 1) * 3 ** (2 * m + 1))
    lo = 2 * P
    hi = lo + Fraction(9, 4) * a_m
    ok(lo > Fraction(69, 100), "[A] ln2 > 69/100 (partial sum)")
    ok(hi < Fraction(7, 10), "[A] ln2 < 7/10 (partial sum + geometric tail)")
    ok(Fraction(64, 9) > Fraction(7, 10), "[A] 64/9 > 7/10 (BND exponent slope)")

    print("== [B] basic constants, ceilings, gate algebra ==")
    ok(Fraction(955, 3600) <= Fraction(27, 100), "[B] 955/3600 <= 27/100 (Lemma CV_cond line)")
    ok(Fraction(59, 3600) * 4 + Fraction(112, 3600) == Fraction(29, 300),
       "[B] sum_a base = 29L/300 per unit L")
    ok(all(16 * L <= 2 ** L for L in range(8, 5001)),
       "[B] 16L <= 2^L for L=8..5000 (induction in the note covers all L>=8)")
    ok(all(ceil_log2(16 * L) >= 0 and 16 * L <= 2 ** ceil_log2(16 * L)
           for L in range(2, 5001)),
       "[B] 16L <= 2^ceil(log2(16L)) for L=2..5000")
    ok(all(ceil_log2(L) <= L for L in range(2, 5001)),
       "[B] ceil(log2 L) <= L for L=2..5000")
    # (u+C+3)/u <= (L+6)/3 for u>=3, C<=L: difference is linear decreasing in u.
    ok(all(3 * (u + L + 3) <= (L + 6) * u for L in range(2, 501) for u in (3, 4, 5, 100)),
       "[B] (u+ceil(log2 L)+3)/u <= (L+6)/3 at the checked u (linear in u, max at u=3)")
    ok(all(2 * L * L >= L + 6 for L in range(2, 5001)),
       "[B] L^2/(L+6) >= 1/2 for L>=2 (2L^2-L-6>=0)")
    ok(Fraction(128, 10 ** 7 * 2) <= Fraction(1, 10000),
       "[B] tau_B^2 <= 128/(10^7 L) <= 1/10000 for L>=2 (tau_B <= 1/100)")
    ok(Fraction(256, 10 ** 7) <= Fraction(1, 10000),
       "[B] tau_UM <= 1/(100L) above the gate (256/10^7 <= 1/10000)")

    print("== [C] BND/UM concentration constants ==")
    ok(all(Fraction(19200, 41) * (u + 3) >= Fraction(7, 10) * (u + 5)
           for u in range(3, 501)),
       "[C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3, grid)")
    ok(all(Fraction(153600, 61) * (u + 3) >= Fraction(7, 10) * (u + 5)
           for u in range(3, 501)),
       "[C] UM completeness exponent (153600/61)(u+3) >= (u+5)ln2")
    # BND ratio for gap 1/(50h): <= 33600000000 * 13/24 / 2^200 < 1
    ok(33600000000 * 13 < 24 * 2 ** 200,
       "[C] BND ratio for gap 1/(50h) < 1 (constant 3.36e10*13/24 < 2^200)")
    # UM-small ratio: <= 1024*52500*2*(1/4)*(225/196) / 2^200
    ok(Fraction(1024 * 52500 * 2, 4) * Fraction(225, 196) < 2 ** 200,
       "[C] UM-small ratio for gap lambda/(Lh) < 1")
    # UM-large ratio: <= 2048000*52500 / 2^200
    ok(2048000 * 52500 < 2 ** 200, "[C] UM-large ratio < 1")
    ok(Fraction(64, 9) > Fraction(7, 10),
       "[C] BND exponent (64/9)(u+4+C) >= (u+4+C)ln2")

    print("== [D] Q-component constants (L>=18) ==")
    ok(all(6 * u + 25 <= Fraction(43, 3) * u for u in range(3, 501)),
       "[D] G_Q/u <= 43/3 for u>=3")
    ok(all(Fraction(6 * u + 25, 8) >= Fraction(7, 10) * (u + 2) for u in range(3, 501)),
       "[D] median step (6u+25)/8 >= (u+2)ln2")
    ok(196000000 * 52500 * 5 < 48 * 2 ** 200,
       "[D] tau_Q < Wlet/4 (16 tau_Q^2/W^2 coefficient < 2^200)")
    ok(8 * 1003000 * 52500 * 86 <= 48 * 2 ** 200,
       "[D] Q-group Chebyshev ratio <= 1/8 after the 2^200 factor")
    ok(Fraction(13200, 8000 * 7153) >= Fraction(1, 4339),
       "[D] corr f(d) >= 1/(4339 L^2) (13200/(8000*7153) >= 1/4339)")
    ok(864 * 2 ** 200 * 5 >= 21 * (52500 * 2 * 4339 * 43),
       "[D] Q-corr Bernstein exponent >= ln64 (coefficient at L=18)")
    ok(all(Fraction(L, 5) + Fraction(51, 100) * L * L <= L * L
           for L in range(18, 5001)),
       "[D] Lemma Q0 constant part <= L^2 for L>=18")
    ok(all(Fraction(116, 300) * L <= L * L for L in range(18, 5001)),
       "[D] Lemma Q0 Wlet linear part <= L^2 for L>=18")

    print("== [E] V-sum events: fourth moment under D<=L/4, tau<=eta, exponents ==")
    ok(all(8 * (3 * (Fraction(19, 400) * L) ** 2 + Fraction(19, 400) * L
               + Fraction(L ** 3, 4)) <= Fraction(11, 5) * L ** 3
           for L in range(2, 5001)),
       "[E] mu4 <= (11/5)L^3 under Var_t(C_a)<=L/4 (grid; divided form decreases in L)")
    # tau <= eta_KEY: ratio^2 <= 157500*(900/49)^2/(4*2^200) < 1
    ok(Fraction(157500 * 900 * 900, 49 * 49 * 4) < 2 ** 200,
       "[E] tau <= eta_KEY=(49/900)L/h (squared ratio)")
    C_s2_key = Fraction(100 * 2401, 810000 * 441 * 52500)
    ok(C_s2_key * 2 ** 200 * 3 >= Fraction(63, 10) and C_s2_key * 2 ** 200 >= Fraction(7, 10),
       "[E] V-KEY S2 exponent >= (u+6)ln2 for u>=3 (C_s2*2^200 >= 21/10 at u=3)")
    C_mean_key = Fraction(32 * 49, 1112 * 52500)
    ok(C_mean_key * 2 ** 200 * 3 >= Fraction(63, 10) and C_mean_key * 2 ** 200 >= Fraction(7, 10),
       "[E] V-KEY mean exponent >= (u+6)ln2 for u>=3")
    ok(Fraction(49, 900) ** 2 * Fraction(225, 196) ** 2 / 250000 == Fraction(1, 64000000),
       "[E] eta_W^2 = 1/(64000000 L) (eta_W=(49/900)D_w)")
    ok(Fraction(157500 * 64000000 * 17, 16) < 2 ** 200,
       "[E] tau <= eta_W for L<=17 (squared ratio)")
    C_s2_w = Fraction(400, 441 * 52500 * 64000000 * 17)
    ok(C_s2_w * 2 ** 200 * 3 >= Fraction(63, 10) and C_s2_w * 2 ** 200 >= Fraction(7, 10),
       "[E] V-W (L<=17) S2 exponent >= (u+6)ln2 for u>=3")
    C_mean_w = Fraction(225 * 64, 278 * 40000 * 52500)
    ok(C_mean_w * 2 ** 200 * 3 >= Fraction(63, 10) and C_mean_w * 2 ** 200 >= Fraction(7, 10),
       "[E] V-W (L<=17) mean exponent >= (u+6)ln2 for u>=3")
    ok(Fraction(139, 225) == Fraction(27, 50) + Fraction(2, 3) * Fraction(7, 60),
       "[E] mean Bernstein denominator <= (139/225)L (delta<=7/60)")
    ok(Fraction(22, 5) + Fraction(2, 3) * Fraction(49, 1800) > Fraction(441, 100),
       "[E] R-1: with centred range 2L^2 the denominator bound 441L^3/100 fails at eta=49/1800")
    ok(Fraction(22, 5) + Fraction(1, 3) * Fraction(49, 1800) <= Fraction(441, 100),
       "[E] R-1: with the true centred range L^2 the denominator bound 441L^3/100 holds")

    print("== [F] KEY-long finite instances: pairing, divisibility, periodic ==")
    for L in range(2, 201):
        u = [t * (L - t) for t in range(1, L)]
        lhs = sum((L - t) * u[t - 1] for t in range(1, L))
        ok_pair = Fraction(lhs) == Fraction(L, 2) * sum(u)
        if not ok_pair:
            raise AssertionError(f"[F] pairing identity fails at L={L}")
    ok(True, "[F] pairing identity sum (L-t)u_t = (L/2) sum u_t for symmetric u_t=t(L-t), L=2..200")
    ok(all(L1 * cs == h1 * cg and cg % L1 == 0
           for L in range(2, 81) for h in range(2 * L, 81)
           for L1, h1 in [(L // gcd(L, h), h // gcd(L, h))]
           for cg in range(0, L + 1) for cs in range(0, h + 1)
           if L1 * cs == h1 * cg),
       "[F] order-1 equality => L1 | c_a(g) (grid L<=80)")
    # Periodic instances S=B^h1, g=B^L1: Delta=0, D=0, period d.
    bases = []
    for d in (1, 2, 3):
        from itertools import product as _prod
        bases += [list(b) for b in _prod((0, 1), repeat=d)]
    bases.append([0, 1, 2, 3])
    nper = 0
    for B in bases:
        d = len(B)
        for L1 in range(2, 9):
            for h1 in range(2 * L1, 25):
                if gcd(L1, h1) != 1:
                    continue
                L, h = d * L1, d * h1
                S = B * h1
                g = B * L1
                nper += 1
                assert len(S) == h and len(g) == L
                assert counts_of(S)[0] * L == counts_of(g)[0] * h or True
                # p equal entrywise:
                cS, cg = counts_of(S), counts_of(g)
                assert all(cS[a] * L == cg[a] * h for a in range(4)), (B, L1, h1)
                assert all(S[i] == S[i % d] for i in range(h))
                D, _ = var_t(S, L)
                assert D == 0, (B, L1, h1)
                for lag in range(1, L):
                    CS = lag_counts(S, lag)
                    CG = lag_counts(g, lag)
                    assert all(CS[a][b] * L == CG[a][b] * h
                               for a in range(4) for b in range(4)), (B, L1, h1, lag)
    ok(True, f"[F] periodic instances Delta=0, D=0, K_a=L*0 ({nper} instances)")
    # V-2: the periodic instances above are imprimitive (boundary case E_a = 0), so
    # KEY-L's primitivity hypothesis is never exercised.  These two instances (found
    # by an exhaustive p-equal search at L=6, h=16) are primitive and satisfy it.
    for Sbits, gbits in [("0001011001011011", "001011"),
                         ("0010010110010111", "001011")]:
        S, g = [int(c) for c in Sbits], [int(c) for c in gbits]
        L, h = len(g), len(S)
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        g0 = h - L
        CS = [lag_counts(S, t) for t in range(h)]
        CG = [lag_counts(g, t) for t in range(L)]
        assert primitive(S)
        assert all(counts_of(S)[a] * L == counts_of(g)[a] * h for a in range(4))
        assert dmax_gap(S, g, L) < Fraction(1, 2 * h)
        assert all(CS[(t + g0) % h] == CS[t] for t in range(1, L))
        D, vs = var_t(S, L)
        assert D >= Fraction(L, h)
        M = [[L1 * CS[t][a][a] - h1 * CG[t][a][a] for a in range(4)]
             for t in range(1, L)]
        for a in range(4):
            assert all(abs(M[t - 1][a]) < Fraction(L1, 2) for t in range(1, L))
            s = sum(M[t - 1][a] for t in range(1, L))
            assert s % L1 == 0
            E = s // L1
            assert E >= 0 and h * vs[a] == L * E
    ok(True, "[F] V-2: primitive KEY-L instances (L=6, h=16): p equal, Dmax < 1/(2h), "
             "PER-S, L1 | sum M_t(a,a), K_a = L E_a, E_a >= 0, D >= L/h")

    print("== [G] guard2 re-audit instances ==")
    # Lemma 3.1(3) algebra.
    ok(all(Fraction(19 * c, 400) + Fraction(59 * (L - c), 3600)
           == Fraction(59 * L, 3600) + Fraction(112 * c, 3600)
           and Fraction(59 * L, 3600) + Fraction(112 * c, 3600) <= Fraction(19 * L, 400)
           for L in range(2, 51) for c in range(0, L + 1)),
       "[G] Lemma 3.1(3): V_a(g)=59L/3600+112c_a/3600 <= 19L/400")
    ok(all(p * (1 - p) * (1 - 6 * p * (1 - p)) <= p * (1 - p)
           for p in (Fraction(19, 20), Fraction(1, 60))),
       "[G] Bernoulli kappa4 <= kappa2 at p=19/20,1/60 (conditional mu4 bound)")

    S = to_idx("A" * 13 + "C" * 14); L = 18
    D, vars_ = var_t(S, L)
    ok(vars_[0] == Fraction(34, 3), "[G] A^13C^14: Var_t(C_A)=34/3")
    ok(hyper_var(L, 27, Fraction(13, 27)) == Fraction(14, 9),
       "[G] A^13C^14: hypergeometric value 14/9 (refuted formula)")
    vx = varX_from_varT(L, Fraction(13, 27), vars_[0])
    ok(vx == Fraction(18787, 1800) and vx > Fraction(243, 50),
       "[G] A^13C^14: Var(X_A)=18787/1800 > 243/50")

    S = to_idx("A" * 18 + "C" * 18); L = 18; h = 36
    D, vars_ = var_t(S, L)
    ok(vars_[0] == Fraction(163, 6), "[G] A^18C^18: Var_t(C_A)=163/6")
    ok(hyper_var(L, h, Fraction(1, 2)) == Fraction(81, 35),
       "[G] A^18C^18: hypergeometric value 81/35 (refuted formula)")
    vx = varX_from_varT(L, Fraction(1, 2), vars_[0])
    ok(vx == Fraction(130897, 5400) and vx > Fraction(243, 50),
       "[G] A^18C^18: Var(X_A)=130897/5400 > 243/50 (Lemma 3.1(4) Var part false)")
    windows = Counter("".join("ACGT"[x] for x in S[t:t + L]) if t + L <= h
                      else "".join("ACGT"[x] for x in (S[t:] + S[:t + L - h]))
                      for t in range(h))
    ok(windows["A" * 18] == 1 and windows["C" * 18] == 1
       and windows["A" * 17 + "C"] == 1 and windows["C" * 17 + "A"] == 1,
       "[G] A^18C^18 spectrum invariants (A^18,C^18,A^17C,C^17A each once)")
    ok(primitive(S), "[G] A^18C^18 is primitive")

    # A^200 C^201, L=100: in C_506 by repair Theorem OB (m>=L).
    L = 100; m = 200
    S = [0] * m + [1] * (m + 1)
    h = len(S)
    # sliding A-counts
    ac = []
    curC = sum(S[0:L])  # S entries are 0 for A, 1 for C; window A-count = L - curC
    ac.append(L - curC)
    for t in range(1, h):
        curC += S[(t + L - 1) % h] - S[t - 1]
        ac.append(L - curC)
    ctr = Counter(ac)
    ok(ctr[L] == m - L + 1 and ctr[0] == m - L + 2
       and all(ctr[j] == 2 for j in range(1, L)),
       "[G] A^200C^201 window A-count multiplicities (repair OB)")
    pa = Fraction(m, h)
    mean = Fraction(L * m, h)
    varA = sum((Fraction(c) - mean) ** 2 for c in ac) / h
    vx = varX_from_varT(L, pa, varA)
    ok(vx > 27, "[G] A^200C^201: Var(X_A) > 27 = 0.27L (Lemma 3.1(4) false in C_506)")
    ok(varA > hyper_var(L, h, pa),
       "[G] A^200C^201: exact Var_t(C_A) > hypergeometric value")
    _, _, mu4 = mixture_moments_A(ac, L)
    ok(mu4 > Fraction(11, 5) * L ** 3,
       "[G] A^200C^201: mu4 > (11/5)L^3 = 2.2L^3 (Lemma 3.1(4) false in C_506)")

    # Lemma 3.1(2) counterexample in C_506 via distinct (L-1)-mers (imported (I8)).
    S = to_idx("AAACAGGC"); L = 4; h = 8; a = 1  # C
    ok(primitive(S), "[G] AAACAGGC is primitive")
    ok(distinct_mers(S, L - 1), "[G] AAACAGGC has 8 distinct cyclic 3-mers (I8 => in C_506)")
    _, vars_ = var_t(S, L)
    pa = Fraction(S.count(a), h)
    diff = Fraction(-112, 3600) * L * (1 - pa) + Fraction(196, 225) * vars_[a]
    ok(pa == Fraction(1, 4) and vars_[a] == 0 and diff == Fraction(-7, 75)
       and diff < Fraction(7, 180),
       "[G] AAACAGGC a=C: Var diff -7/75 < (7/90)L/h=7/180 (Lemma 3.1(2) false)")
    S2 = to_idx("ACGTACGT")
    _, vars2 = var_t(S2, 4)
    diff2 = Fraction(-112, 3600) * 4 * Fraction(3, 4) + Fraction(196, 225) * vars2[0]
    ok(all(S2[i] == S2[i + 4] for i in range(4)) and vars2[0] == 0
       and diff2 == Fraction(-7, 75),
       "[G] (ACGT)^2: imprimitive period-4 instance, same diff -7/75")

    # Adjacent-swap illustration: g=ACGT, S=g^2 with positions 3,4 swapped.
    g = to_idx("ACGT"); S = to_idx("ACGATCGT")
    D, _ = var_t(S, 4)
    ok(counts_of(S) == [2 * c for c in counts_of(g)] and D == Fraction(1, 2),
       "[G] adjacent swap ACGATCGT: p equal, D=1/2")
    ok(dmax_gap(S, g, 4) == Fraction(1, 4),
       "[G] adjacent swap: max lag gap = 1/4 (>= 1/(50h), BND case)")

    print("== [H] completeness allocation and composition constants ==")
    ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 16) + Fraction(1, 4) <= 1,
       "[H] R-3: completeness allocation L>=18 with (U') at 2^-(u+2): 15/16 <= 1")
    ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 16)
       + Fraction(1, 2 ** 34) <= 1,
       "[H] R-3: completeness allocation L<=17 with (U') at 2^-(u+2): 7/8 + 2^-34 <= 1")
    ok(14 * 10 ** 6 <= 2 ** 29, "[H] (S) completeness scale 14*10^6 <= 2^29")
    ok(25 * 2 ** 200 <= 2 ** 205, "[H] general-delta shift 25*2^200 <= 2^205")
    ok(5 * 2 ** 205 <= 2 ** 208, "[H] tag mechanism 5*2^205 <= 2^208")
    ok(125 * 2 ** 208 < 2 ** 4148, "[H] 125*2^208 < 2^4148 (composition budget)")
    ok(3 * 10 ** 13 < 2 ** 205, "[H] slice constants 3*10^13 < 2^205")

    print(f"OK: all guard-long checks passed ({CHECKS} assertions)")

if __name__ == "__main__":
    main()
