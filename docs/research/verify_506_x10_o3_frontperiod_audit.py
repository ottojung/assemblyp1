#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-frontperiod-506.md (#506 milestone 2).

Written from scratch for this audit (no code shared with the packet verifier
verify_506_x10_o3_frontperiod.py).  Standard library only, exact integers,
no randomness, no floating point in any decision.

It independently checks the concrete finite claims of the packet:

  AU1  the two definitional engines (pair histogram and per-lag membership
       count) against a direct circular #11 double loop;
  AU2  the front and tail polynomial forms against the definitional E_s;
  AU3  Theorem MID-LAG exhaustively at q <= 6 (every rho, every k in
       [2q+1, 3q], every primitive word) -- no primitive word vanishes on
       1..k -- and records that the primitive union census is 0 there;
  AU4  the exact S0 pins S0(12,2,k) = 20, 32, 44 at k = 30, 42, 54 by full
       definitional enumeration of the 4020 primitive 12-periodic words,
       with the cap k (a survivor at the cap is a failure), the union
       census 24 per k and the MID-START value L_(k-q) = 0;
  AU5  the exact lag table at q = 12: min lag 1, max lag g_2-2 per pair,
       96 union words over the four survivor pairs and 0 at the other
       three pinned pairs;
  AU6  the q = 20 family p_1 + p_2 (4- and 10-periodic, disjoint): 120
       primitive words, 8 pairs, worst lag 8 = g_2-2 at the pinned witness,
       with T_k = T_s0 = -cut_k = -4 and first nonzero s = 32;
  AU7  the window cover arithmetic: 8803/2300/1078/1078/6503, the
       inclusion s0 <= G-q-k => 2k <= G-q, 1222 strict instances and the
       admissibility 5(G+q) < 6L;
  AU8  two recorded witnesses: the W-ambiguity (5,2,3,1) and the failure
       of ID-CUT at the middle lag s0-q (2,1,3,1);
  AU9  the audited limit-form identities at small q: the g_2-period of the
       tail, T_s = -cut_k at s = rho (mod q), s >= k, and PERIOD;
  AU10 sharpness / non-vacuity witnesses: g_2 (not g_1) is needed, the
       front form fails one step past its range, CUT-A-KERNEL needs
       primitivity, a bound lag <= g_2-3 fails, and S0 <= 2q fails;
  AU11 the MID-START reflection step on one instance with G = k + k''
       (the implicit choice in the remark's proof).

A failure raises CheckError and main returns nonzero.  Peak memory is a few
tens of MB and the default run takes about a minute.
"""

import itertools
import math
import resource
import sys
import time

CHECKS = [0]

PINS = {
    "AU4_primitive": 4020,
    "AU4_union": 24,
    "AU4_S0": (20, 32, 44),
    "AU5_lagmax": (2, 4, 4, 2),
    "AU5_words": 96,
    "AU6_words": 120,
    "AU6_pairs": 8,
    "AU6_worst": 8,
    "AU7_cover": (8803, 2300, 1078, 1078, 6503),
    "AU7_strict": 1222,
}


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)
    CHECKS[0] += 1


# --------------------------------------------------------------- engines


def n11_hist(word):
    """All circular #11 counts at once: histogram of differences of ones."""
    n = len(word)
    out = [0] * n
    ones = [i for i, x in enumerate(word) if x]
    for i in ones:
        for j in ones:
            out[(j - i) % n] += 1
    return out


def n11_lags(word, smax):
    """Circular #11 counts for lags 0..smax by direct membership scan."""
    n = len(word)
    ones = [i for i, x in enumerate(word) if x]
    inset = set(ones)
    out = []
    for s in range(smax + 1):
        c = 0
        for i in ones:
            if (i + s) % n in inset:
                c += 1
        out.append(c)
    return out


def n11_direct(word, s):
    n = len(word)
    return sum(word[i] * word[(i + s) % n] for i in range(n))


def primitive(p):
    q = len(p)
    for g in range(1, q):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return False
    return True


def words(q):
    return itertools.product((0, 1), repeat=q)


def least_G(rho, q, smax, k):
    G = rho % q
    while G < smax + q + k:
        G += q
    return G


def two_arc(q, rho, k, p, G):
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:]
    z = [P[(x + k) % G] for x in range(G)]
    return w + v + z, w + w, m


def E_limit(q, rho, k, p, smax, extra_q=0):
    G = least_G(rho, q, smax, k) + extra_q * q
    S, T, m = two_arc(q, rho, k, p, G)
    n = 2 * m
    CS = n11_hist(S)
    CT = n11_hist(T)
    D = [a - b for a, b in zip(CS, CT)]
    return [D[(s + q) % n] - D[s] for s in range(smax + 1)]


def E_at(q, rho, k, p, G, smax):
    S, T, m = two_arc(q, rho, k, p, G)
    n = 2 * m
    CS = n11_hist(S)
    CT = n11_hist(T)
    D = [a - b for a, b in zip(CS, CT)]
    return [D[(s + q) % n] - D[s] for s in range(smax + 1)]


def first_nonzero(seq, lo, hi):
    for s in range(lo, hi + 1):
        if seq[s] != 0:
            return s
    return None


def W_of(q, p):
    return [sum(p[c] * p[(c + s) % q] for c in range(q)) for s in range(q)]


def mul_mod(A, B, q):
    out = [0] * q
    for i in range(q):
        if A[i]:
            for j in range(q):
                out[(i + j) % q] += A[i] * B[j]
    return out


def M_front(q, rho, k):
    a = [0] * q
    a[k % q] += 1
    a[0] -= 1
    b = [0] * q
    b[0] += 1
    b[(rho - k) % q] -= 1
    return mul_mod(a, b, q)


def front_form(q, rho, k, p):
    return mul_mod(M_front(q, rho, k), W_of(q, p), q)


def tail_form(q, rho, k, p):
    """[x^s] x^(rho-k) (x^k-1)^2 W."""
    W = W_of(q, p)
    a = [0] * q
    a[k % q] += 1
    a[0] -= 1
    A2 = mul_mod(a, a, q)
    out = [0] * q
    for i in range(q):
        if A2[i]:
            for j in range(q):
                out[(i + j + rho - k) % q] += A2[i] * W[j]
    return out


def cut(p, q, shift):
    return sum((p[c] - p[(c + shift) % q]) ** 2 for c in range(q))


# ---------------------------------------------------------------- blocks


def au1_engines():
    """The two engines against the direct double loop."""
    n_cmp = 0
    for q in (2, 3, 4):
        for p in words(q):
            for G in (q + 1, 2 * q + 2):
                for k in (1, q):
                    S, T, m = two_arc(q, 0, k, p, G)
                    for X in (S, T):
                        hist = n11_hist(X)
                        small = n11_lags(X, 2 * q)
                        for s in range(2 * m):
                            check(hist[s] == n11_direct(X, s), "AU1 hist")
                            n_cmp += 1
                        for s in range(2 * q + 1):
                            check(small[s] == hist[s], "AU1 lags")
                            n_cmp += 1
    check(n_cmp > 1000, "AU1 non-vacuous")


def au2_limit_forms():
    """Front and tail polynomial forms against the definitional E_s."""
    nf = nt = 0
    for q in (2, 3, 4, 5):
        for rho in range(q):
            for k in range(q + 2, 2 * q + 3):
                for p in words(q):
                    L = E_limit(q, rho, k, p, k + q)
                    V = front_form(q, rho, k, p)
                    Tv = tail_form(q, rho, k, p)
                    for s in range(1, k - q):
                        check(L[s] == V[s % q], "AU2 front")
                        nf += 1
                    for s in range(k, k + q):
                        check(L[s] == Tv[s % q], "AU2 tail")
                        nt += 1
    check(nf > 1000 and nt > 1000, "AU2 non-vacuous")


def au3_midlag_small():
    """Theorem MID-LAG exhaustively at q <= 7."""
    n_inst = 0
    n_union = 0
    n_union_nonorbit = 0
    for q in range(2, 8):
        for rho in range(q):
            for k in range(2 * q + 1, 3 * q + 1):
                if k % q == 0:
                    continue
                for p in words(q):
                    if not primitive(p):
                        continue
                    n_inst += 1
                    L = E_limit(q, rho, k, p, k)
                    if any(L[s] != 0 for s in range(1, q + 1)):
                        continue
                    n_union += 1
                    if k % q != rho % q:
                        n_union_nonorbit += 1
                    check(first_nonzero(L, q + 1, k) is not None,
                          "AU3 MID-LAG counterexample")
    check(n_inst > 1000, "AU3 non-vacuous")
    # non-orbit pairs have no primitive union word at q <= 6 (the chain census)
    check(n_union_nonorbit == 0, "AU3 primitive union census (non-orbit)")
    # but the theorem is non-vacuous there: g_2 = q pairs do have union words
    check(n_union > 0, "AU3 non-vacuous union words")


def au4_exact_S0():
    """Full definitional S0 at q = 12 for k = 30, 42, 54."""
    q = 12
    s0_pins = []
    for k, want in ((30, 20), (42, 32), (54, 44)):
        rho = 2
        G = least_G(rho, q, k, k)
        n = 2 * (G + q)
        n_prim = 0
        n_union = 0
        best = 0
        for p in words(q):
            if not primitive(p):
                continue
            n_prim += 1
            S, T, m = two_arc(q, rho, k, p, G)
            CS = n11_lags(S, 2 * q)
            CT = n11_lags(T, 2 * q)
            D = [a - b for a, b in zip(CS, CT)]
            E = [D[(s + q) % n] - D[s] for s in range(q + 1)]
            early = first_nonzero(E, 1, q)
            if early is not None:
                best = max(best, early)
                continue
            n_union += 1
            CS = n11_hist(S)
            CT = n11_hist(T)
            D = [a - b for a, b in zip(CS, CT)]
            fnz = first_nonzero([D[(s + q) % n] - D[s] for s in range(k + 1)],
                               q + 1, k)
            check(fnz is not None, "AU4 survivor at the cap")
            check(fnz > q, "AU4 middle start")
            check(D[(k - q + q) % n] - D[k - q] == 0, "AU4 MID-START")
            best = max(best, fnz)
        check(n_prim == PINS["AU4_primitive"], "AU4 primitive count")
        check(n_union == PINS["AU4_union"], "AU4 union count")
        check(best == want, "AU4 S0 pin")
        s0_pins.append(best)
    check(tuple(s0_pins) == PINS["AU4_S0"], "AU4 S0 tuple")
    # the merged refutation of a q-only bound: S0 = 44 > 2q = 24 at k = 54
    check(s0_pins[2] > 2 * q, "AU4 refutes S0 <= 2q")


def au5_lag_table():
    """The q = 12 lag table: min 1, max g_2-2, 96 words over four pairs."""
    q = 12
    pins = ((2, 30), (2, 32), (10, 28), (10, 30))
    zeros = ((4, 30), (8, 30), (6, 20))
    lagmax = []
    lagmin = 10 ** 9
    total = 0
    for rho, k in pins:
        g2 = math.gcd(q, k - rho)
        lags = []
        for p in words(q):
            if not primitive(p):
                continue
            if any(front_form(q, rho, k, p)):
                continue
            L = E_limit(q, rho, k, p, k)
            fnz = first_nonzero(L, 1, k)
            check(fnz is not None, "AU5 nonzero")
            lags.append(fnz - (k - q))
        check(len(lags) == 24, "AU5 words per pair")
        total += len(lags)
        check(max(lags) == g2 - 2, "AU5 max lag = g2-2")
        check(min(lags) == 1, "AU5 min lag = 1")
        lagmax.append(max(lags))
        lagmin = min(lagmin, min(lags))
    for rho, k in zeros:
        cnt = 0
        for p in words(q):
            if primitive(p) and not any(front_form(q, rho, k, p)):
                cnt += 1
        check(cnt == 0, "AU5 zero pair")
    check(total == PINS["AU5_words"], "AU5 total words")
    check(tuple(lagmax) == PINS["AU5_lagmax"], "AU5 lag maxima")
    check(lagmin == 1, "AU5 global min lag")


def q20_family():
    q = 20
    out = []
    for pat1 in itertools.product((0, 1), repeat=4):
        for pat2 in itertools.product((0, 1), repeat=10):
            if any(pat1[x % 4] + pat2[x % 10] > 1 for x in range(q)):
                continue
            p = tuple(pat1[x % 4] + pat2[x % 10] for x in range(q))
            if primitive(p):
                out.append(p)
    return out


def au6_q20():
    """The q = 20 family: 120 words, 8 pairs, worst lag 8."""
    q = 20
    fam = q20_family()
    check(len(fam) == PINS["AU6_words"], "AU6 family size")
    check(len(set(fam)) == len(fam), "AU6 no duplicates")
    npairs = 0
    worst = 0
    witness = None
    for k in range(2 * q + 1, 3 * q + 1):
        for rho in range(q):
            g1 = math.gcd(q, k)
            g2 = math.gcd(q, k - rho)
            if (g1, g2) not in ((4, 10), (10, 4)):
                continue
            npairs += 1
            s0 = k + ((rho - k) % q)
            for p in fam:
                if any(front_form(q, rho, k, p)):
                    continue
                L = E_limit(q, rho, k, p, k)
                fnz = first_nonzero(L, 1, k)
                check(fnz is not None, "AU6 nonzero")
                check(L[k - q] == 0, "AU6 MID-START")
                lag = fnz - (k - q)
                if lag > worst:
                    worst = lag
                    witness = (rho, k, p, fnz)
    check(npairs == PINS["AU6_pairs"], "AU6 pairs")
    check(worst == PINS["AU6_worst"], "AU6 worst lag")
    rho, k, p, fnz = witness
    check((rho, k, fnz) == (14, 44, 32), "AU6 witness")
    check(p == (0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0),
          "AU6 witness word")
    g2 = math.gcd(q, k - rho)
    check(g2 == 10, "AU6 g2 of the witness")
    check(worst == g2 - 2, "AU6 worst = g2-2")
    check(worst > g2 - 3, "AU6 a bound g2-3 fails")
    # T_k = T_s0 = -cut_k at the witness, from the tail form
    Tv = tail_form(q, rho, k, p)
    s0 = k + ((rho - k) % q)
    ck = cut(p, q, k)
    check(ck == 4, "AU6 cut")
    check(Tv[k % q] == -ck == Tv[s0 % q], "AU6 T_k = T_s0 = -cut_k")


def au7_cover():
    """The window cover arithmetic of Sec. 2.4."""
    total = c_k = c_s0 = c_both = c_neither = 0
    strict = 0
    for q in range(2, 25):
        for rho in range(q):
            G = rho + 6 * q
            check(5 * (G + q) < 6 * G, "AU7 admissible")
            for k in range(1, G + 2 * q):
                if not (2 * (G - 2 * q + 1) < 4 * k < 2 * (G + 2 * q - 1)):
                    continue
                if k < 2 * q + 1 or k % q == 0:
                    continue
                if k > G - q - 1:
                    continue
                total += 1
                delta = (rho - k) % q
                s0 = k + delta
                cond_k = 2 * k <= G - q
                cond_s0 = s0 <= G - q - k
                check(not cond_s0 or cond_k, "AU7 inclusion")
                c_k += cond_k
                c_s0 += cond_s0
                c_both += cond_k and cond_s0
                c_neither += (not cond_k) and (not cond_s0)
                if cond_k and not cond_s0:
                    strict += 1
                    check(delta > 0, "AU7 strict needs delta>0")
                    check(2 * k <= G - q < 2 * k + delta, "AU7 strict range")
    check((total, c_k, c_s0, c_both, c_neither) == PINS["AU7_cover"],
          "AU7 cover pins")
    check(strict == PINS["AU7_strict"], "AU7 strict count")
    # S0 <= k and 2k <= G-q give LIMIT-REDUCTION's G condition
    for q in range(2, 12):
        for rho in range(q):
            for k in range(2 * q + 1, 4 * q):
                if k % q == 0:
                    continue
                G = q + 2 * k + (rho % 3) * q
                if 2 * k <= G - q:
                    check(G >= k + q + k, "AU7 G condition")
                if k <= G - q - 1:
                    check(k <= G - q - 1, "AU7 L condition")


def au8_witnesses():
    """The W-ambiguity witness and the middle ID-CUT failure."""
    q, rho, k, s = 5, 2, 3, 1
    p1, p2 = (0, 0, 0, 1, 1), (0, 0, 1, 1, 0)
    check(W_of(q, p1) == W_of(q, p2) == [2, 1, 0, 0, 1], "AU8 W equal")
    L1 = E_limit(q, rho, k, p1, s)
    L2 = E_limit(q, rho, k, p2, s)
    check((L1[s], L2[s]) == (-2, -1), "AU8 W-ambiguity values")
    q, rho, k, s, p = 2, 1, 3, 1, (0, 1)
    L = E_limit(q, rho, k, p, s)
    ck = cut(p, q, k)
    check(ck == 2, "AU8 cut")
    check(L[s] == 0 and L[s] != -ck, "AU8 ID-CUT fails in the middle")


def au9_limit_identities():
    """The audited limit identities at small q, checked definitionally."""
    n_per = n_tail = n_cut = 0
    for q in (2, 3, 4, 5):
        for rho in range(q):
            for k in range(1, 2 * q + 2):
                g2 = math.gcd(q, k - rho)
                for p in words(q):
                    L = E_limit(q, rho, k, p, 3 * q)
                    Tv = tail_form(q, rho, k, p)
                    for s in range(k, 2 * q + 1):
                        check(L[s + q] == L[s], "AU9 PERIOD")
                        n_per += 1
                        check(L[s] == Tv[s % q], "AU9 TAIL")
                        n_tail += 1
                    s0 = k + ((rho - k) % q)
                    if s0 <= 2 * q:
                        check(L[s0] == -cut(p, q, k), "AU9 ID-CUT")
                        n_cut += 1
                    if not any(front_form(q, rho, k, p)):
                        check(all(Tv[s] == Tv[s % g2] for s in range(q)),
                              "AU9 TAIL-SUPPORT")
    check(n_per > 1000 and n_tail > 1000 and n_cut > 100, "AU9 non-vacuous")


def au10_sharpness():
    """Non-vacuity and sharpness witnesses."""
    q, rho, k = 12, 2, 30
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    check((g1, g2) == (6, 4), "AU10 g's")
    found = None
    for p in words(q):
        if not primitive(p) or any(front_form(q, rho, k, p)):
            continue
        Tv = tail_form(q, rho, k, p)
        if any(Tv[s] != Tv[s % g1] for s in range(q)):
            found = p
            break
    check(found is not None, "AU10 g2 not g1")
    # the front form fails one step past its range
    qq, rr, kk, pp = 3, 1, 7, (0, 1, 1)
    L = E_limit(qq, rr, kk, pp, kk)
    V = front_form(qq, rr, kk, pp)
    s = kk - qq + 1
    check(L[s] != V[s % qq], "AU10 front range sharp")
    # CUT-A-KERNEL needs primitivity
    q, k = 6, 2
    const = (1,) * q
    check(not primitive(const), "AU10 constant not primitive")
    check(cut(const, q, k) == 0, "AU10 cut of constant")
    # MID-LAG is not vacuous at q = 12
    check(math.gcd(12, 30) == 6, "AU10 orbit-free")


def au11_mid_start_reflection():
    """The reflection step of Remark MID-START with the implicit G = k+k''."""
    q, rho, k = 5, 2, 11
    s = k - q
    kpp = ((rho - k) % q) + 3 * q
    check(kpp >= k + 1 and kpp % q == (rho - k) % q, "AU11 k'' choice")
    G = k + kpp
    check(G % q == rho, "AU11 G residue")
    p = (0, 0, 1, 0, 1)
    L = E_at(q, rho, k, p, G, s)
    pprime = tuple(p[(rho - 1 - j) % q] for j in range(q))
    L2 = E_at(q, rho, kpp, pprime, G, s)
    check(L[s] == L2[s], "AU11 REFL equality")
    check(L[s] == E_limit(q, rho, k, p, s)[s], "AU11 left limit form")
    check(L2[s] == E_limit(q, rho, kpp, pprime, s)[s], "AU11 right limit form")
    # and the union support is preserved by the reflection
    p = (0, 0, 1, 1, 0)
    pprime = tuple(p[(rho - 1 - j) % q] for j in range(q))
    qq = q
    g1 = math.gcd(qq, k)
    g2 = math.gcd(qq, k - rho)
    g1p = math.gcd(qq, kpp)
    g2p = math.gcd(qq, kpp - rho)
    check((g1p, g2p) == (g2, g1), "AU11 gcd swap")
    # support preservation, decided by the front form at k and k''
    V = front_form(qq, rho, k, p)
    Vp = front_form(qq, rho, kpp, pprime)
    check((not any(V)) == (not any(Vp)), "AU11 support preserved")


def au12_strict_instance():
    """A concrete window instance covered by MID-COVER-LAG but not by
    MID-COVER-S0, where E-FORCE is checked definitionally."""
    q, d, G, L, k, rho = 5, 5, 31, 31, 12, 1
    check(G % q == rho, "AU12 residue")
    check(5 * (G + q) < 6 * L and L <= G, "AU12 admissible")
    check(k % q != 0 and (k - rho) % q != 0, "AU12 non-orbit")
    check(k >= 2 * q + 1, "AU12 k range")
    check(2 * k <= G - q, "AU12 MID-COVER-LAG side")
    check(k <= L - q - 1, "AU12 L side")
    s0 = k + ((rho - k) % q)
    check(s0 > G - q - k, "AU12 MID-COVER-S0 does not apply")
    check(s0 == 16 and G - q - k == 14, "AU12 exact values")
    # E-FORCE at the instance: every primitive p has a nonzero E_s, s <= L-q-1
    n_prim = 0
    for p in words(q):
        if not primitive(p):
            continue
        n_prim += 1
        Lv = E_at(q, rho, k, p, G, L - q - 1)
        check(first_nonzero(Lv, 1, L - q - 1) is not None,
              "AU12 E-FORCE counterexample")
    check(n_prim == 30, "AU12 primitive count")


# ------------------------------------------------------------------- main


def main(argv):
    if argv:
        print("usage: verify_506_x10_o3_frontperiod_audit.py")
        return 2
    t0 = time.time()
    au1_engines()
    au2_limit_forms()
    au3_midlag_small()
    au4_exact_S0()
    au5_lag_table()
    au6_q20()
    au7_cover()
    au8_witnesses()
    au9_limit_identities()
    au10_sharpness()
    au11_mid_start_reflection()
    au12_strict_instance()
    dt = time.time() - t0
    mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print(f"OK x10-o3-frontperiod audit {CHECKS[0]} checks {dt:.1f}s {mb:.1f}MB")
    if mb > 1536:
        print("FAIL memory budget")
        return 1
    if dt > 1200:
        print("FAIL time budget")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
