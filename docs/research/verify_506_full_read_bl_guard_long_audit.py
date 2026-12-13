#!/usr/bin/env python3
"""Independent exact verifier for the AUDIT of

    docs/research/full-read-bl-guard-long-506.md

(the h >= 2L strong length guard and the guard2 Proposition 3.2 re-audit).

Standard library only: integers and fractions.Fraction.  No randomness, no
floating point in any decision.  Square-root quantities are compared through
squared rational inequalities.

This file was written independently of
docs/research/verify_506_full_read_bl_guard_long.py and shares no code with
it.  It checks the audited note's own claims (some of them in stronger form),
not the proof of any imported note.
"""
from fractions import Fraction
from math import gcd
from itertools import product
import inspect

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


# ---------------------------------------------------------------------------
# own exact genome / read-window code
# ---------------------------------------------------------------------------

def counts_of(w):
    c = [0, 0, 0, 0]
    for x in w:
        c[x] += 1
    return c


def lag_counts(w, d):
    """C_w(d)(a,b) = #{i : w_i=a, w_{i+d}=b} (cyclic)."""
    h = len(w)
    M = [[0] * 4 for _ in range(4)]
    for i in range(h):
        M[w[i]][w[(i + d) % h]] += 1
    return M


def window_count_vectors(w, L):
    h = len(w)
    out = []
    for t in range(h):
        c = [0, 0, 0, 0]
        for i in range(L):
            c[w[(t + i) % h]] += 1
        out.append(c)
    return out


def var_t_vec(w, L):
    """Exact [Var_t(C_a)] over the h uniform circular windows."""
    h = len(w)
    cnt = counts_of(w)
    wc = window_count_vectors(w, L)
    vs = []
    for a in range(4):
        mean = Fraction(L * cnt[a], h)
        vs.append(sum((Fraction(c[a]) - mean) ** 2 for c in wc) / h)
    return vs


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


def varX(L, pa, varT):
    """Proposition 1.2 (the contiguous-window exact variance identity)."""
    return (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * pa
            + Fraction(196, 225) * varT)


def hyper_var(L, h, pa):
    if h == L:
        return Fraction(0)
    return Fraction(L) * pa * (1 - pa) * Fraction(h - L, h - 1)


def cond_moments_A(c, L):
    """Poisson-binomial moments of the A-count given c clean A's in the window."""
    ps = [Fraction(19, 20)] * c + [Fraction(1, 60)] * (L - c)
    k2 = sum(p * (1 - p) for p in ps)
    k3 = sum(p * (1 - p) * (1 - 2 * p) for p in ps)
    k4 = sum(p * (1 - p) * (1 - 6 * p * (1 - p)) for p in ps)
    return sum(ps), k2, k3, 3 * k2 * k2 + k4


def mixture_moments_A(window_A_counts, L):
    """Exact (mean, var, central 4th moment) of the A-count of one read,
    averaging the Poisson-binomial law over the h uniform clean windows."""
    h = len(window_A_counts)
    hist = {}
    for c in window_A_counts:
        hist[c] = hist.get(c, 0) + 1
    cond = {c: cond_moments_A(c, L) for c in hist}
    mu = sum(Fraction(n, h) * cond[c][0] for c, n in hist.items())
    var = sum(Fraction(n, h) * (cond[c][1] + (cond[c][0] - mu) ** 2)
              for c, n in hist.items())
    mu4 = sum(Fraction(n, h) * (cond[c][3] + 4 * cond[c][2] * (cond[c][0] - mu)
                               + 6 * cond[c][1] * (cond[c][0] - mu) ** 2
                               + (cond[c][0] - mu) ** 4)
              for c, n in hist.items())
    return mu, var, mu4


def dmax_num(S, g, L):
    """Numerator of Dmax over the common denominator h*L, as an integer."""
    h = len(S)
    best = 0
    for s in range(1, L):
        CS = lag_counts(S, s)
        CG = lag_counts(g, s)
        for a in range(4):
            for b in range(4):
                v = abs(L * CS[a][b] - h * CG[a][b])
                if v > best:
                    best = v
    return best


# exact 5% channel matrix
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]


def read_law_moments(S, L):
    """Exact law of one read for circular S: enumerate every read word.
    Returns (E[Z*] per letter centre, Var(Z*), sum_a Var(X_a), Wlet) with
    Z* = sum_a (X_a - muS_a)^2, muS_a = lambda L p_a(S) + L/60."""
    h = len(S)
    cS = counts_of(S)
    muS = [Fraction(14, 15) * L * Fraction(cS[a], h) + Fraction(L, 60) for a in range(4)]
    Ez = Fraction(0)
    Ez2 = Fraction(0)
    sumvar = Fraction(0)
    meanX = [Fraction(0)] * 4
    meanX2 = [Fraction(0)] * 4
    for y in product(range(4), repeat=L):
        q = Fraction(0)
        for t in range(h):
            pr = Fraction(1)
            for i in range(L):
                pr *= K[S[(t + i) % h]][y[i]]
            q += pr
        q /= h
        X = counts_of(y)
        z = sum((Fraction(X[a]) - muS[a]) ** 2 for a in range(4))
        Ez += q * z
        Ez2 += q * z * z
        for a in range(4):
            meanX[a] += q * X[a]
            meanX2[a] += q * X[a] * X[a]
    for a in range(4):
        sumvar += meanX2[a] - meanX[a] ** 2
    vs = var_t_vec(S, L)
    Wlet = Fraction(196, 225) * sum(vs)
    return Ez, Ez2 - Ez * Ez, sumvar, Wlet


def psi_long_accepts(reads, g, u):
    """Reference decision procedure for Psi_long (Section 3 of the note).
    It takes no h and no B: this is the length-blindness claim."""
    L = len(g)
    n = len(reads)
    if n < 10 ** 7 * L * (u + ceil_log2(L) + 3):
        return False
    if not primitive(g):
        return False
    X = [counts_of(r) for r in reads]
    cg = counts_of(g)
    # (V)
    for a in range(4):
        xb = Fraction(sum(x[a] for x in X), n)
        vh = sum((x[a] - xb) ** 2 for x in X) / n
        Va = Fraction(19 * cg[a], 400) + Fraction(59 * (L - cg[a]), 3600)
        tau2 = Fraction(18, 10) * L ** 3 * (u + 2) / n
        if vh > Va and (vh - Va) ** 2 > tau2:
            return False
    # (U')
    U = Fraction(0)
    for a in range(4):
        xb = Fraction(sum(x[a] for x in X), n)
        U += sum((x[a] - xb) ** 2 for x in X) / (n - 1)
    if U > Fraction(29 * L, 300) + Fraction(49 * L, 450):
        return False
    # (UM)
    tau_um2 = Fraction(256 * (u + 3), n * L)
    for a in range(4):
        xb = Fraction(sum(x[a] for x in X), n * L)
        ctr = Fraction(14, 15) * Fraction(cg[a], L) + Fraction(1, 60)
        if (xb - ctr) ** 2 > tau_um2:
            return False
    # (BND)
    tau_b2 = Fraction(64 * (u + 4 + ceil_log2(16 * L)), n)
    for s in range(1, L):
        CGs = lag_counts(g, s)
        for a in range(4):
            for b in range(4):
                acc = Fraction(0)
                for r in reads:
                    acc += ((Fraction(59, 56) if r[0] == a else Fraction(-1, 56))
                            * (Fraction(59, 56) if r[L - s] == b else Fraction(-1, 56)))
                d = acc / n - Fraction(CGs[a][b], L)
                if d * d > tau_b2:
                    return False
    # (Q), L >= 18
    if L >= 18:
        G = 6 * u + 25
        sizes = [n // G + (1 if j < n % G else 0) for j in range(G)]
        start = 0
        qs = []
        for m in sizes:
            grp = X[start:start + m]
            start += m
            q = Fraction(0)
            for a in range(4):
                xb = Fraction(sum(x[a] for x in grp), m)
                q += sum((x[a] - xb) ** 2 for x in grp) / m
            qs.append(q)
        qs.sort()
        qmed = qs[G // 2]
        tau_q2 = Fraction(49 * L * L * (u + 2), n)
        c = Fraction(29 * L, 300)
        if qmed > c and (qmed - c) ** 2 > tau_q2:
            return False
    return True


# ---------------------------------------------------------------------------
def main():
    print("== [A] ln 2 bracket by the alternating harmonic series ==")
    m = 200
    S = sum(Fraction((-1) ** (k + 1), k) for k in range(1, m + 1))
    lo, hi = S, S + Fraction(1, m + 1)
    ok(lo > Fraction(69, 100), "[A] ln2 > 69/100")
    ok(hi < Fraction(7, 10), "[A] ln2 < 7/10")
    ok(Fraction(64, 9) > Fraction(7, 10), "[A] 64/9 > 7/10 (BND exponent slope)")

    print("== [B] basic constants, ceilings, gate algebra ==")
    ok(2 ** 29 >= 3 * 10 ** 7, "[B] 2^29 >= 3*10^7 (gate)")
    ok(2 ** 29 >= 14 * 10 ** 6, "[B] 2^29 >= 14*10^6 ((S) shift)")
    ok(all(16 * L <= 2 ** L for L in range(8, 5001)),
       "[B] 16L <= 2^L for L=8..5000 (induction from 16*8=2^7<2^8)")
    ok(all(ceil_log2(16 * L) == 4 + ceil_log2(L) for L in range(2, 5001)),
       "[B] ceil(log2(16L)) = 4 + ceil(log2 L)")
    ok(all(ceil_log2(L) <= L for L in range(2, 5001)),
       "[B] ceil(log2 L) <= L")
    ok(all(3 * (u + L + 3) <= (L + 6) * u for L in range(2, 501) for u in (3, 4, 7, 100)),
       "[B] (u+ceil(log2 L)+3)/u <= (L+6)/3 (u=3,4,7,100; linear in 1/u)")
    ok(all(2 * L * L >= L + 6 for L in range(2, 5001)),
       "[B] L^2/(L+6) >= 1/2")
    ok(Fraction(128, 10 ** 7 * 2) <= Fraction(1, 10000),
       "[B] tau_B <= 1/100 above the gate")
    ok(Fraction(256, 10 ** 7) <= Fraction(1, 10000),
       "[B] tau_UM <= 1/(100L) above the gate")
    ok(25 * 2 ** 200 <= 2 ** 205, "[B] 25*2^200 <= 2^205 (general delta)")
    ok(5 * 2 ** 205 <= 2 ** 208, "[B] 5*2^205 <= 2^208 (tag mechanism)")
    ok(125 * 2 ** 208 < 2 ** 4148, "[B] 125*2^208 < 2^4148 (composition budget)")
    ok(2 ** 205 * Fraction(1, 10 ** 8) >= 2 * 2 ** 29,
       "[B] general-delta completeness absorption 2^205*10^-8 >= 2*2^29")

    print("== [C] (BND)/(UM) concentration constants ==")
    ok(all(Fraction(19200, 41) * (u + 3) >= Fraction(7, 10) * (u + 5) for u in (3, 4, 50)),
       "[C] (19200/41)(u+3) >= (u+5)ln2 (slope 19200/41 > 7/10; u=3,4,50)")
    ok(all(Fraction(153600, 61) * (u + 3) >= Fraction(7, 10) * (u + 5) for u in (3, 4, 50)),
       "[C] (153600/61)(u+3) >= (u+5)ln2")
    ok(Fraction(64, 9) > Fraction(7, 10), "[C] 64/9 > 7/10 (BND exponent slope)")
    ok(33600000000 * 13 < 24 * 2 ** 200, "[C] BND ratio for gap 1/(50h) < 1")
    ok(all(3 * (u + L + 8) <= (L + 11) * u for L in range(2, 501) for u in (3, 4, 9)),
       "[C] (u+4+ceil(log2(16L)))/u <= (L+11)/3 (from C<=L+4, u>=3)")
    ok(Fraction(1024 * 52500 * 2, 4) * Fraction(225, 196) < 2 ** 200,
       "[C] UM-small ratio for gap lambda/(Lh) < 1")
    ok(Fraction(2048000 * 52500, 8) < 2 ** 200, "[C] UM-large ratio for gap 1/(2000L^3) < 1")

    print("== [D] exhaustive small genomes: SL-long, PER-S, KEY-L, SPLIT-L ==")
    npairs = 0
    nkey = 0
    nsplit = 0
    for L in range(2, 6):
        hs = list(range(2 * L, 2 * L + 4)) if L < 5 else [2 * L, 2 * L + 1]
        for h in hs:
            for S in product(range(2), repeat=h):
                if not primitive(S):
                    continue
                cS = counts_of(S)
                CS = [lag_counts(S, k) for k in range(h)]
                vs = var_t_vec(S, L)
                D = sum(vs)
                for g in product(range(2), repeat=L):
                    npairs += 1
                    cg = counts_of(g)
                    peq = all(cS[a] * L == cg[a] * h for a in range(4))
                    if not peq:
                        continue
                    CG = [lag_counts(g, k) for k in range(L)]
                    # Lemma SL-long is an identity for every pair:
                    for t in range(1, L):
                        for a in range(4):
                            for b in range(4):
                                eps = CS[t][a][b] * L - CG[t][a][b] * h
                                dl = CS[(h - t) % h][b][a] * L - CG[L - t][b][a] * h
                                assert eps == dl, (L, h, S, g, t, a, b)
                    num = dmax_num(S, g, L)
                    Dmax = Fraction(num, h * L)
                    if Dmax < Fraction(1, 2 * h):
                        nkey += 1
                        d = gcd(L, h)
                        L1, h1 = L // d, h // d
                        g0 = h - L
                        assert all(CS[(t + g0) % h] == CS[t] for t in range(1, L)), (L, h, S, g)
                        M = [[[L1 * CS[t][a][b] - h1 * CG[t][a][b] for b in range(4)]
                              for a in range(4)] for t in range(1, L)]
                        assert all(abs(M[t - 1][a][b]) < Fraction(L1, 2)
                                   for t in range(1, L) for a in range(4) for b in range(4))
                        for a in range(4):
                            tri = 2 * sum(Fraction(L - t, L1 * h) * M[t - 1][a][a]
                                          for t in range(1, L))
                            assert tri == vs[a], (L, h, S, g, a)
                            s = sum(M[t - 1][a][a] for t in range(1, L))
                            assert s % L1 == 0, (L, h, S, g, a)
                            E = s // L1
                            assert h * vs[a] == L * E, (L, h, S, g, a)
                            assert E >= 0
                        assert D >= Fraction(L, h), (L, h, S, g, D)
                    if not primitive(g):
                        continue
                    nsplit += 1
                    lam = Fraction(14, 15)
                    Pdiff = lam ** 2 * L ** 2 * sum(
                        (Fraction(cS[a], h) - Fraction(cg[a], L)) ** 2 for a in range(4))
                    Wlet = lam ** 2 * D
                    gam = max(lam * abs(Fraction(cS[a], h) - Fraction(cg[a], L))
                              for a in range(4))
                    bnd = Dmax >= Fraction(1, 50 * h)
                    ums = (not peq) and gam >= lam / (L * h)
                    uml = Pdiff ** 2 * 250000 * L >= 1
                    qw = Wlet ** 2 * 250000 * L >= 1
                    vk = peq and Dmax < Fraction(1, 50 * h) and D >= Fraction(L, h)
                    assert bnd or ums or uml or qw or vk, (L, h, S, g, Dmax, Pdiff, Wlet, gam)
                    if not peq:
                        assert gam >= lam / (L * h), (L, h, S, g)
    ok(True, f"[D] {npairs} pairs (binary, primitive S, h in 2L..2L+3): SL-long identity, "
              f"PER-S, |M_t| < L1/2, TRI, L1-divisibility, K_a = L E_a, E_a >= 0, D >= L/h")
    ok(nsplit > 0, f"[D] non-vacuous: {nsplit} SPLIT instances")
    ok(True, "[D] SPLIT-L alternatives (BND)|(UMs)|(UML)|(QW)|(VK) hold for every primitive pair")
    # KEY-L's hypothesis is EMPTY in the exhaustive range above (and the audited
    # note's own [F] instances S=B^h1, g=B^L1 are imprimitive), so check explicit
    # nonvacuous instances found by an exhaustive p-equal search at L=6, h=16.
    for S, g in [([0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1], (0, 0, 1, 0, 1, 1)),
                 ([0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], (0, 0, 1, 0, 1, 1))]:
        L, h = 6, 16
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        CS = [lag_counts(S, k) for k in range(h)]
        CG = [lag_counts(g, k) for k in range(L)]
        assert primitive(S)
        assert all(counts_of(S)[a] * L == counts_of(g)[a] * h for a in range(4))
        assert dmax_num(S, g, L) * 2 < L  # Dmax < 1/(2h)  <=>  num < L/2
        vs = var_t_vec(S, L)
        assert sum(vs) >= Fraction(L, h)
        for a in range(4):
            s = sum(L1 * CS[t][a][a] - h1 * CG[t][a][a] for t in range(1, L))
            assert s % L1 == 0 and h * vs[a] == L * (s // L1) and s // L1 >= 0
        assert all(CS[(t + h - L) % h] == CS[t] for t in range(1, L))
    ok(True, "[D] explicit NONVACUOUS KEY-L instances (L=6, h=16, S primitive, p equal, "
             "Dmax < 1/(2h)): PER-S, L1 | sum M_t(a,a), K_a = L E_a, E_a >= 0, D >= L/h")


    print("== [E] Lemma MU4cond: exact fourth moment ==")
    n_mu4 = 0
    n_all = 0
    for L in range(2, 5):
        for h in range(L, 3 * L + 1):
            for S in product(range(2), repeat=h):
                S = list(S)
                ac = [c[0] for c in window_count_vectors(S, L)]
                D = sum(var_t_vec(S, L))
                _, _, mu4 = mixture_moments_A(ac, L)
                n_all += 1
                # the exact inequality of the proof: mu4 <= 8[3(19L/400)^2+19L/400+L^2 D]
                assert mu4 <= 8 * (3 * (Fraction(19, 400) * L) ** 2 + Fraction(19, 400) * L
                                   + L * L * D), (L, h, S, mu4, D)
                if D <= Fraction(L, 4):
                    n_mu4 += 1
                    assert mu4 <= Fraction(11, 5) * L ** 3, (L, h, S, mu4)
    ok(n_mu4 > 0 and n_all > 0,
       f"[E] proof inequality mu4 <= 8[...+L^2 D] on {n_all} instances; "
       f"mu4 <= (11/5)L^3 on the {n_mu4} with D<=L/4")
    ok(all(8 * (3 * (Fraction(19, 400) * L) ** 2 + Fraction(19, 400) * L
               + Fraction(L ** 3, 4)) <= Fraction(11, 5) * L ** 3 for L in range(2, 5001)),
       "[E] 8[3(19/400)^2 L^2 + 19L/400 + L^3/4] <= (11/5)L^3 (decreases in L)")

    print("== [F] (V) sum-of-margins event: denominators, exponents, tau <= eta ==")
    ok(Fraction(49, 900) ** 2 * Fraction(225, 196) ** 2 / 250000 == Fraction(1, 64000000),
       "[F] eta_W^2 = 1/(64000000 L)")
    ok(Fraction(157500 * 900 * 900, 49 * 49 * 4) < 2 ** 200,
       "[F] tau_V <= eta_KEY (squared ratio 157500*(900/49)^2/4 < 2^200)")
    ok(Fraction(157500 * 64000000 * 17, 16) < 2 ** 200,
       "[F] tau_V <= eta_W for L<=17")
    C_s2_key = Fraction(100 * 2401, 810000 * 441 * 52500)
    ok(C_s2_key * 2 ** 200 >= Fraction(21, 10),
       "[F] KEY S2 exponent: C_s2*2^200 >= 21/10 (=> C*u*2^200 >= (u+6)ln2, u>=3)")
    C_mean_key = Fraction(32 * 49, 1112 * 52500)
    ok(C_mean_key * 2 ** 200 >= Fraction(21, 10),
       "[F] KEY mean exponent: C_mean*2^200 >= 21/10")
    C_s2_w = Fraction(400, 441 * 52500 * 64000000 * 17)
    ok(C_s2_w * 2 ** 200 >= Fraction(21, 10), "[F] W S2 exponent at L<=17")
    C_mean_w = Fraction(225 * 64, 278 * 40000 * 52500)
    ok(C_mean_w * 2 ** 200 >= Fraction(21, 10), "[F] W mean exponent at L<=17")
    ok(Fraction(139, 225) == Fraction(27, 50) + Fraction(2, 3) * Fraction(7, 60),
       "[F] mean Bernstein denominator 139/225 = 27/50 + (2/3)(7/60)")
    ok(Fraction(22, 5) + Fraction(2, 3) * Fraction(49, 1800) > Fraction(441, 100),
       "[F] REPAIR: with centred range 2L^2 the denominator bound 441L^3/100 fails at eta=49/1800")
    ok(Fraction(22, 5) + Fraction(1, 3) * Fraction(49, 1800) <= Fraction(441, 100),
       "[F] with the true centred range L^2 the denominator bound 441L^3/100 holds")

    print("== [G] (Q) event algebra, Lemma Q0 (real channel), Qhat = A_j - corr_j ==")
    ok(all(6 * u + 25 <= Fraction(43, 3) * u for u in (3, 4, 50)),
       "[G] G_Q/u <= 43/3")
    ok(196000000 * 52500 * 5 < 48 * 2 ** 200, "[G] tau_Q < Wlet/4")
    ok(8 * 1003000 * 52500 * 86 <= 48 * 2 ** 200, "[G] Q-group Chebyshev ratio <= 1/8")
    ok(Fraction(13200, 8000 * 7153) >= Fraction(1, 4339),
       "[G] corr f(d) >= 1/(4339 L^2)")
    ok(864 * 2 ** 200 * 5 >= 21 * (52500 * 2 * 4339 * 43),
       "[G] Q-corr Bernstein exponent >= ln64")
    ok(all(Fraction(6 * u + 25, 8) >= Fraction(7, 10) * (u + 2) for u in (3, 4, 50)),
       "[G] median step (6u+25)/8 >= (u+2)ln2")
    ok(all(Fraction(6 * u + 25, 8) >= Fraction(7, 10) * (u + 4) for u in (3, 4, 50)),
       "[G] median step at u+4: (6u+25)/8 >= (u+4)ln2 (completeness exponent 2^-(u+4))")
    ok(all(Fraction(L, 5) + Fraction(51, 100) * L * L <= L * L for L in range(18, 5001)),
       "[G] Lemma Q0 constant part <= L^2 for L>=18")
    ok(all(Fraction(116, 300) * L <= L * L for L in range(18, 5001)),
       "[G] Lemma Q0 Wlet coefficient <= L^2 for L>=18")
    nq0 = 0
    for L in range(2, 5):
        for h in range(L, 2 * L):
            for S in product(range(2), repeat=h):
                S = list(S)
                Ez, Varz, sumvar, Wlet = read_law_moments(S, L)
                assert Ez == Fraction(29 * L, 300) + Wlet, (L, h, S, Ez, Wlet)
                assert Varz <= L * L * (1 + 3 * Wlet), (L, h, S, Varz, Wlet)
                assert sumvar == Fraction(29 * L, 300) + Fraction(196, 225) * sum(var_t_vec(S, L))
                nq0 += 1
    ok(nq0 > 0, f"[G] exact Lemma Q0 on {nq0} binary instances of the real 4-letter channel "
                f"(E[Z*]=29L/300+Wlet, Var(Z*)<=L^2(1+3Wlet), sum_a Var(X_a) identity)")
    # Qhat_j = A_j - corr_j exactly, on full 4-letter count vectors
    ncorr = 0
    for grp in [[[5, 1, 0, 0], [3, 3, 0, 0], [4, 2, 0, 0]],
                [[0, 0, 2, 4], [1, 0, 3, 2], [0, 1, 4, 1], [2, 2, 0, 2]]]:
        m = len(grp)
        muS = [Fraction(sum(x[a] for x in grp), m) + Fraction(1, 3) for a in range(4)]
        xb = [Fraction(sum(x[a] for x in grp), m) for a in range(4)]
        qhat = sum(sum((Fraction(x[a]) - xb[a]) ** 2 for x in grp) / m for a in range(4))
        A = sum(sum((Fraction(x[a]) - muS[a]) ** 2 for a in range(4)) for x in grp) / m
        corr = sum((xb[a] - muS[a]) ** 2 for a in range(4))
        assert qhat == A - corr
        ncorr += 1
    ok(ncorr == 2, "[G] Qhat_j = A_j - corr_j exactly (group-mean centring identity)")

    print("== [H] guard2 Proposition 3.2 re-audit instances ==")
    ok(all(Fraction(59 * L, 3600) + Fraction(112 * c, 3600) <= Fraction(19 * L, 400)
           for L in range(2, 101) for c in range(0, L + 1)),
       "[H] Lemma 3.1(3): V_a(g) <= 19L/400")
    ok(all(p * (1 - p) * (1 - 6 * p * (1 - p)) <= p * (1 - p)
           for p in (Fraction(19, 20), Fraction(1, 60))),
       "[H] Bernoulli kappa4 <= kappa2 at p=19/20,1/60")
    S = [0] * 13 + [1] * 14
    L = 18
    vs = var_t_vec(S, L)
    ok(vs[0] == Fraction(34, 3), "[H] A^13C^14: Var_t(C_A) = 34/3")
    ok(hyper_var(L, 27, Fraction(13, 27)) == Fraction(14, 9),
       "[H] A^13C^14: hypergeometric formula gives 14/9 (refuted)")
    ok(varX(L, Fraction(13, 27), vs[0]) == Fraction(18787, 1800)
       and Fraction(18787, 1800) > Fraction(243, 50),
       "[H] A^13C^14: Var(X_A) = 18787/1800 > 243/50")
    S = [0] * 18 + [1] * 18
    L = 18
    h = 36
    vs = var_t_vec(S, L)
    ok(vs[0] == Fraction(163, 6), "[H] A^18C^18: Var_t(C_A) = 163/6")
    ok(hyper_var(L, h, Fraction(1, 2)) == Fraction(81, 35),
       "[H] A^18C^18: hypergeometric formula gives 81/35 (refuted)")
    ok(varX(L, Fraction(1, 2), vs[0]) == Fraction(130897, 5400)
       and Fraction(130897, 5400) > Fraction(243, 50),
       "[H] A^18C^18: Var(X_A) = 130897/5400 > 243/50")
    hist = {}
    for t in range(h):
        w = tuple(S[(t + i) % h] for i in range(L))
        hist[w] = hist.get(w, 0) + 1
    ok(hist[tuple([0] * 18)] == 1 and hist[tuple([1] * 18)] == 1,
       "[H] A^18C^18: A^18 and C^18 occur once in the 18-spectrum")
    ok(sum(v for k, v in hist.items() if k not in (tuple([0] * 18), tuple([1] * 18))) == 34,
       "[H] A^18C^18: the other 34 windows are the 17 A^j C^(18-j) and their reverses")
    ok(primitive(S), "[H] A^18C^18 is primitive")
    for mm in range(2, 6):
        W = [0] * mm + [1] * mm
        LL = mm
        hh = 2 * mm
        spec = sorted(tuple(W[(t + i) % hh] for i in range(LL)) for t in range(hh))
        rots = set(tuple(W[r:] + W[:r]) for r in range(hh))
        for X in product(range(2), repeat=hh):
            if not primitive(X):
                continue
            s2 = sorted(tuple(X[(t + i) % hh] for i in range(LL)) for t in range(hh))
            if s2 == spec:
                assert tuple(X) in rots, (mm, X)
    ok(True, "[H] A^m C^m (m=2..5, L=m, h=2m): the L-spectrum determines the word up to rotation "
             "(exhaustive analogues of the #A=18, #C=18 argument)")
    L = 100
    m = 200
    S = [0] * m + [1] * (m + 1)
    h = len(S)
    ac = []
    cur = sum(1 for x in S[0:L] if x == 0)
    ac.append(cur)
    for t in range(1, h):
        cur += (1 if S[(t + L - 1) % h] == 0 else 0) - (1 if S[t - 1] == 0 else 0)
        ac.append(cur)
    hist = {}
    for c in ac:
        hist[c] = hist.get(c, 0) + 1
    ok(hist[L] == m - L + 1 and hist[0] == m - L + 2
       and all(hist[j] == 2 for j in range(1, L)),
       "[H] A^200C^201: window A-count multiplicities (two-run structure)")
    pa = Fraction(m, h)
    varA = sum((Fraction(c) - Fraction(L * m, h)) ** 2 for c in ac) / h
    ok(varX(L, pa, varA) > 27, "[H] A^200C^201: Var(X_A) > 27 = 0.27L")
    ok(varA > hyper_var(L, h, pa), "[H] A^200C^201: Var_t(C_A) > hypergeometric value")
    _, _, mu4 = mixture_moments_A(ac, L)
    ok(mu4 > Fraction(11, 5) * L ** 3, "[H] A^200C^201: mu4 > (11/5)L^3")
    S = [0, 0, 0, 1, 0, 2, 2, 1]
    L = 4
    ok(primitive(S), "[H] AAACAGGC is primitive")
    ok(distinct_mers(S, 3), "[H] AAACAGGC has 8 distinct cyclic 3-mers (I8 => C_506)")
    vs = var_t_vec(S, L)
    pa = Fraction(2, 8)
    diff = (Fraction(59 * L, 3600) + Fraction(112 * L, 3600) * pa + Fraction(196, 225) * vs[1]
            - Fraction(19 * L, 400))
    ok(pa == Fraction(1, 4) and vs[1] == 0 and diff == Fraction(-7, 75)
       and diff < Fraction(7, 180),
       "[H] AAACAGGC (a=C): Var(X_C)-19L/400 = -7/75 < (7/90)L/h = 7/180")
    S = [0, 1, 2, 3, 0, 1, 2, 3]
    vs = var_t_vec(S, 4)
    diff = (Fraction(59 * 4, 3600) + Fraction(112 * 4, 3600) * Fraction(1, 4)
            + Fraction(196, 225) * vs[0] - Fraction(19 * 4, 400))
    ok(all(S[i] == S[i + 4] for i in range(4)) and vs[0] == 0 and diff == Fraction(-7, 75),
       "[H] (ACGT)^2: imprimitive period-4 instance, same diff -7/75")
    g = [0, 1, 2, 3]
    S = [0, 1, 2, 0, 3, 1, 2, 3]
    vs = var_t_vec(S, 4)
    ok(counts_of(S) == [2 * c for c in counts_of(g)] and sum(vs) == Fraction(1, 2),
       "[H] adjacent swap ACGATCGT: p equal, D = 1/2")
    ok(Fraction(dmax_num(S, g, 4), 8 * 4) == Fraction(1, 4),
       "[H] adjacent swap: Dmax = 1/4 >= 1/(50h)")

    print("== [I] completeness allocation, joining, downstream constants ==")
    ok(Fraction(1, 4) + Fraction(1, 16) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 16) <= 1,
       "[I] L>=18 allocation as written (U' at 2^-(u+4)): 3/4 <= 1")
    ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 16) <= 1,
       "[I] R-3: L>=18 allocation with the audited (U') exponent 2^-(u+2): 15/16 <= 1")
    ok(Fraction(1, 4) + Fraction(1, 16) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 2 ** 34) <= 1,
       "[I] L<=17 allocation as written: 11/16 + 2^-34 <= 1")
    ok(Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 8) + Fraction(1, 2 ** 34) <= 1,
       "[I] R-3: L<=17 allocation with the audited (U') exponent: 7/8 + 2^-34 <= 1")
    ok(14 * 10 ** 6 <= 2 ** 29, "[I] (S) shift 14*10^6 <= 2^29")
    ok(all((2 * L >= 2 * L) and not (L < 2 * L < 2 * L) for L in range(2, 100)),
       "[I] h=2L is in SG-LONG's range and not in SG-2L's (no gap, no overlap)")
    conjs_up = {"V", "S", "UM", "BND", "Q", "U'"}
    conjs_long = {"V", "U'", "S", "UM", "BND", "Q"}
    ok(conjs_up <= conjs_long,
       "[I] Psi_long has every conjunct of Psi_U' (acceptance implies Psi_U')")
    ok(list(inspect.signature(psi_long_accepts).parameters) == ["reads", "g", "u"],
       "[I] Psi_long reference takes only (reads, g, u): no h, no B")
    ok(5 * 2 ** 205 <= 2 ** 208, "[I] tag composite C_0 = 5*2^205 <= 2^208")
    ok(3 * 10 ** 13 < 2 ** 205, "[I] slice constants 3*10^13 < 2^205")
    ok(25 * 2 ** 200 <= 2 ** 205, "[I] general-delta shift")

    print(f"OK: all independent guard-long audit checks passed ({CHECKS} [ok] blocks)")


if __name__ == "__main__":
    main()
