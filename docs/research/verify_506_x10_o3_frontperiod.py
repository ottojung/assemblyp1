#!/usr/bin/env python3
"""Exact verifier for x10-o3-frontperiod-506.md (#506 milestone 2, eps=1/20).

Checks, with exact integers only (no randomness, no floating point in any
decision):

  A  the fast correlation engine against the naive circular ``n_11`` loop,
     and the limit form against the published ``E-ID-BAND`` decomposition;
  B  the audited front/tail polynomial forms at small ``q``;
  C  Theorem MID-LAG at ``q = 12``: for every primitive union word,
     ``T`` is ``g_2``-periodic, ``T_k = T_s0 = -cut_k != 0`` and the first
     nonzero lag is at most ``k``;
  D  the exact first-nonzero lag data at ``q = 12`` (pinned per pair);
  E  the exact ``S0(12,2,k)`` pins ``20, 32, 44`` at ``k = 30, 42, 54`` by
     full enumeration of the primitive words, with the cap ``k`` of
     Theorem MID-LAG asserted (a survivor at the cap raises);
  F  the ``q = 20`` family (``p_1`` 4-periodic + ``p_2`` 10-periodic): the
     theorem is instantiated at a second ``q`` and the exact worst lag is
     pinned (it already reaches ``8``);
  G  semantic mutations (``--mutate``), each of which must be detected.

Every block value is compared with PINS.  A failure raises CheckError and
main returns nonzero.  Standard library only.
"""

import itertools
import math
import resource
import sys
import time
from collections import Counter

CHECKS = [0]

PINS = {
    "A_naive": 4736,
    "A_band": 39192,
    "B_front": 4608,
    "B_tail": 6416,
    "C_words": 96,
    "C_pairs": 7,
    "D_maxlag": 4,
    "D_minlag": 1,
    "E_S0": (20, 32, 44),
    "F_words": 120,
    "F_pairs": 8,
    "F_worst": 8,
    "H_cover": (8803, 2300, 1078, 1078, 6503),
}


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- engines


def n11_naive(X, s):
    n = len(X)
    return sum(X[i] * X[(i + s) % n] for i in range(n))


def correlations(X):
    """C[t] = sum_i X_i X_{i+t} for 0 <= t < n, by one big-integer product."""
    n = len(X)
    b = n.bit_length() + 1
    N = 0
    M = 0
    for i, xi in enumerate(X):
        if xi:
            N |= xi << (b * i)
            M |= xi << (b * (n - 1 - i))
    prod = N * M
    mask = (1 << b) - 1
    return [(prod >> (b * (n - 1 + t))) & mask for t in range(n)]


def n11_all(X):
    n = len(X)
    C = correlations(X)
    out = [0] * n
    out[0] = C[0]
    for s in range(1, n):
        out[s] = C[s] + C[n - s]
    return out


def instance(q, rho, k, p, G):
    """The d=q limit instance; returns (D, E, m) on the 2m circle."""
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    n = 2 * m
    assert len(S) == n and len(T) == n
    DS = n11_all(S)
    DT = n11_all(T)
    D = [a - b for a, b in zip(DS, DT)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return D, E, m


def least_G(rho, q, smax, k):
    G = rho % q
    while G < smax + q + k:
        G += q
    return G


def Lvals(q, rho, k, p, smax, extra=0):
    G = least_G(rho, q, smax, k) + extra * q
    D, E, m = instance(q, rho, k, p, G)
    return E[: smax + 1]


# ------------------------------------------------------------ limit forms


def W_of(q, p):
    return [sum(p[c] * p[(c + s) % q] for c in range(q)) for s in range(q)]


def poly_mul_mod(W, M, q):
    out = [0] * q
    for i, mi in enumerate(M):
        if mi:
            for j, wj in enumerate(W):
                out[(i + j) % q] += mi * wj
    return out


def M_front(q, rho, k):
    km, rm = k % q, rho % q
    a = [0] * q
    a[km] += 1
    a[0] -= 1
    b = [0] * q
    b[0] += 1
    b[(rm - km) % q] -= 1
    return poly_mul_mod(a, b, q)


def M_tail(q, rho, k):
    km, rm = k % q, rho % q
    M = [0] * q
    for c, coeff in ((2 * km, 1), (km, -2), (0, 1)):
        M[(c + rm - km) % q] += coeff
    return M


def front_seq(q, rho, k, p):
    W = W_of(q, p)
    return poly_mul_mod(W, M_front(q, rho, k), q)


def tail_seq(q, rho, k, p):
    W = W_of(q, p)
    return poly_mul_mod(W, M_tail(q, rho, k), q)


def cut(p, q, shift):
    return sum((p[c] - p[(c + shift) % q]) ** 2 for c in range(q))


def primitive(p):
    q = len(p)
    for g in range(1, q):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return False
    return True


def words(q):
    return itertools.product((0, 1), repeat=q)


def g_2_of(q, rho, k):
    return math.gcd(q, k - rho)


def first_nonzero(seq, lo, cap):
    for s in range(lo, cap + 1):
        if seq[s] != 0:
            return s
    return None


# ---------------------------------------------------------------- blocks


def block_A():
    """Fast engine vs naive n11; limit form vs E-ID-BAND."""
    n_naive = 0
    for q in (2, 3, 4):
        for p in words(q):
            for G in (q + 1, 2 * q + 3):
                m = G + q
                w = [p[i % q] for i in range(m)]
                P = w[:G]
                v = w[G:m]
                for k in (1, q + 1):
                    z = [P[(x + k) % G] for x in range(G)]
                    S = w + v + z
                    T = w + w
                    fast = n11_all(S)
                    for s in range(2 * m):
                        check(fast[s] == n11_naive(S, s), "A naive n11 S")
                        n_naive += 1
                    fastT = n11_all(T)
                    for s in range(2 * m):
                        check(fastT[s] == n11_naive(T, s), "A naive n11 T")
                        n_naive += 1
    check(n_naive == PINS["A_naive"], f"A_naive pin {n_naive}")

    n_band = 0
    for q in (2, 3, 4, 5):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                for p in words(q):
                    smax = 2 * q
                    G = least_G(rho, q, smax, k)
                    m = G + q
                    w = [p[i % q] for i in range(m)]
                    P = w[:G]
                    v = w[G:m]
                    z = [P[(x + k) % G] for x in range(G)]
                    e = [z[x] - P[x] for x in range(G)]
                    Delta = [p[(a + rho) % q] - p[a] for a in range(q)]
                    D, E, _ = instance(q, rho, k, p, G)
                    for s in range(0, G - q + 1):
                        band = (
                            sum(e[x] * e[x + s + q] for x in range(G - s - q))
                            - sum(e[x] * e[x + s] for x in range(G - s))
                            + sum(Delta[a] * e[s + a] for a in range(q))
                            - sum(Delta[a] * e[G - s - q + a] for a in range(q))
                        )
                        check(E[s] == band, "A E-ID-BAND")
                        n_band += 1
    check(n_band == PINS["A_band"], f"A_band pin {n_band}")


def block_B():
    """Audited front and tail polynomial forms at small q."""
    nf = 0
    nt = 0
    for q in (2, 3, 4, 5):
        for rho in range(q):
            for k in range(q + 2, 2 * q + 3):
                for p in words(q):
                    L = Lvals(q, rho, k, p, k + q)
                    V = front_seq(q, rho, k, p)
                    Tv = tail_seq(q, rho, k, p)
                    for s in range(1, k - q):
                        check(L[s] == V[s % q], "B front")
                        nf += 1
                    for s in range(k, k + q):
                        check(L[s] == Tv[s % q], "B tail")
                        nt += 1
    check(nf == PINS["B_front"], f"B_front pin {nf}")
    check(nt == PINS["B_tail"], f"B_tail pin {nt}")


def block_C():
    """Theorem MID-LAG at q=12 on the pinned union pairs."""
    q = 12
    pairs = ((2, 30), (2, 32), (10, 28), (10, 30), (4, 30), (8, 30), (6, 20))
    total_words = 0
    npairs = 0
    for rho, k in pairs:
        g2 = g_2_of(q, rho, k)
        s0 = k + ((rho - k) % q)
        cnt = 0
        for p in words(q):
            if not primitive(p):
                continue
            V = front_seq(q, rho, k, p)
            if any(V):
                continue
            cnt += 1
            Tv = tail_seq(q, rho, k, p)
            for s in range(q):
                check(Tv[s] == Tv[s % g2], "C tail g2-periodic")
            ck = cut(p, q, k)
            check(ck > 0, "C cut_k nonzero")
            check(Tv[k % q] == -ck, "C T_k = -cut_k")
            check(Tv[s0 % q] == -ck, "C T_s0 = -cut_k")
            L = Lvals(q, rho, k, p, k)
            fnz = first_nonzero(L, 1, k)
            check(fnz is not None, "C first nonzero <= k")
        total_words += cnt
        npairs += 1
    check(total_words == PINS["C_words"], f"C_words pin {total_words}")
    check(npairs == PINS["C_pairs"], f"C_pairs pin {npairs}")


def block_D():
    """Exact first-nonzero lag after the front at q=12 (pinned per pair)."""
    q = 12
    pins = {(2, 30): 2, (2, 32): 4, (10, 28): 4, (10, 30): 2}
    maxlag = 0
    minlag = 10 ** 9
    for (rho, k), want in pins.items():
        lags = []
        for p in words(q):
            if not primitive(p):
                continue
            V = front_seq(q, rho, k, p)
            if any(V):
                continue
            L = Lvals(q, rho, k, p, k)
            fnz = first_nonzero(L, 1, k)
            check(fnz is not None, "D survivor")
            lags.append(fnz - (k - q))
        check(max(lags) == want, f"D max lag {(rho, k)}")
        maxlag = max(maxlag, max(lags))
        minlag = min(minlag, min(lags))
    check(maxlag == PINS["D_maxlag"], "D maxlag pin")
    check(minlag == PINS["D_minlag"], "D minlag pin")


def exact_S0(q, rho, k):
    """Exact S0 by full enumeration, capped at k (Theorem MID-LAG)."""
    best = 0
    seen = 0
    for p in words(q):
        if not primitive(p):
            continue
        L = Lvals(q, rho, k, p, k)
        fnz = first_nonzero(L, 1, k)
        if fnz is None:
            raise CheckError(f"E survivor at the cap: {p}")
        best = max(best, fnz)
        seen += 1
    return best, seen


def block_E():
    q, rho = 12, 2
    got = tuple(exact_S0(q, rho, k)[0] for k in (30, 42, 54))
    check(got == PINS["E_S0"], f"E S0 pins {got}")
    check(all(v <= k for v, k in zip(got, (30, 42, 54))), "E S0 <= k")


def q20_family():
    q = 20
    out = set()
    for pat1 in itertools.product((0, 1), repeat=4):
        for pat2 in itertools.product((0, 1), repeat=10):
            if any(pat1[x % 4] + pat2[x % 10] > 1 for x in range(q)):
                continue
            p = tuple(pat1[x % 4] + pat2[x % 10] for x in range(q))
            if primitive(p):
                out.add(p)
    return sorted(out)


def block_F():
    q = 20
    fam = q20_family()
    check(len(fam) == PINS["F_words"], f"F_words pin {len(fam)}")
    npairs = 0
    worst = 0
    for k in range(2 * q + 1, 3 * q + 1):
        for rho in range(q):
            g1 = math.gcd(q, k)
            g2 = g_2_of(q, rho, k)
            if (g1, g2) not in ((4, 10), (10, 4)):
                continue
            npairs += 1
            s0 = k + ((rho - k) % q)
            for p in fam:
                V = front_seq(q, rho, k, p)
                if any(V):
                    continue
                Tv = tail_seq(q, rho, k, p)
                for s in range(q):
                    check(Tv[s] == Tv[s % g2], "F tail g2-periodic")
                ck = cut(p, q, k)
                check(ck > 0, "F cut nonzero")
                check(Tv[k % q] == -ck == Tv[s0 % q], "F T_k = -cut_k = T_s0")
                L = Lvals(q, rho, k, p, k)
                fnz = first_nonzero(L, 1, k)
                check(fnz is not None, "F first nonzero <= k")
                worst = max(worst, fnz - (k - q))
    check(npairs == PINS["F_pairs"], f"F_pairs pin {npairs}")
    check(worst == PINS["F_worst"], f"F_worst pin {worst}")


def block_H():
    """Window cover counts of the pinned sample (Sec. 2.4 of the note)."""
    total = c_k = c_s0 = c_both = c_neither = 0
    for q in range(2, 25):
        for rho in range(q):
            G = rho + 6 * q
            check(G > 5 * q, "H admissibility")
            for k in range(1, G + 2 * q):
                if not (2 * (G - 2 * q + 1) < 4 * k < 2 * (G + 2 * q - 1)):
                    continue
                if k < 2 * q + 1 or k % q == 0:
                    continue
                if k > G - q - 1:
                    continue
                total += 1
                cond_k = 2 * k <= G - q
                s0 = k + ((rho - k) % q)
                cond_s0 = s0 <= G - q - k
                c_k += cond_k
                c_s0 += cond_s0
                c_both += cond_k and cond_s0
                c_neither += (not cond_k) and (not cond_s0)
    check((total, c_k, c_s0, c_both, c_neither) == PINS["H_cover"],
          f"H_cover pin {(total, c_k, c_s0, c_both, c_neither)}")
    check(c_s0 == c_both, "H s0 covered subset of 2k <= G-q")


# -------------------------------------------------------------- mutations


def mutate():
    q = 12
    rho, k = 2, 30
    p = None
    for cand in words(q):
        if primitive(cand) and not any(front_seq(q, rho, k, cand)):
            p = cand
            break
    check(p is not None, "M find union word")
    g1 = math.gcd(q, k)
    g2 = g_2_of(q, rho, k)
    s0 = k + ((rho - k) % q)
    Tv = tail_seq(q, rho, k, p)

    def m1_wrong_period():
        s_wrong = k + ((rho - k) % g1)
        check(Tv[k % q] == Tv[s_wrong % q], "M1 g1 instead of g2")

    def m2_front_past_range():
        qq, rr, kk, pp = 3, 1, 7, (0, 1, 1)
        L = Lvals(qq, rr, kk, pp, kk)
        V = front_seq(qq, rr, kk, pp)
        check(L[kk - qq + 1] == V[(kk - qq + 1) % qq], "M2 front past range")

    def m3_s0_off_by_one():
        got = block_E_value_30() - 1
        check(got == 20, "M3 S0 off by one")

    def m4_census_without_primitivity():
        cnt = 0
        for cand in words(q):
            if not any(front_seq(q, rho, k, cand)):
                cnt += 1
        check(cnt == 24, "M4 census without primitivity")

    def m5_cut_sign():
        ck = cut(p, q, k)
        check(Tv[k % q] == ck, "M5 ID-CUT sign flip")

    def m6_lag_off_by_one():
        L = Lvals(q, rho, k, p, k)
        fnz = first_nonzero(L, 1, k)
        check(fnz - (k - q) == 3, "M6 lag off by one")

    def m7_tail_at_middle():
        L = Lvals(q, rho, k, p, k)
        check(L[k - q] == Tv[(k - q) % q], "M7 tail formula in the middle")

    muts = [
        ("g1_period", m1_wrong_period),
        ("front_past_range", m2_front_past_range),
        ("s0_off_by_one", m3_s0_off_by_one),
        ("census_without_primitivity", m4_census_without_primitivity),
        ("cut_sign", m5_cut_sign),
        ("lag_off_by_one", m6_lag_off_by_one),
        ("tail_in_middle", m7_tail_at_middle),
    ]
    caught = []
    for name, fn in muts:
        try:
            fn()
        except CheckError:
            caught.append(name)
    if len(caught) != len(muts):
        print(f"FAIL mutations caught {len(caught)}/{len(muts)} "
              f"survivors {[n for n, _ in muts if n not in caught]}")
        return 1
    print(f"OK x10-o3-frontperiod mutate {len(caught)}/{len(muts)} "
          + " ".join(caught))
    return 0


_E30 = []


def block_E_value_30():
    if not _E30:
        _E30.append(exact_S0(12, 2, 30)[0])
    return _E30[0]


# ------------------------------------------------------------------- main


def main(argv):
    if "--mutate" in argv:
        return mutate()
    t0 = time.time()
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_H()
    dt = time.time() - t0
    mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print(f"OK x10-o3-frontperiod default {CHECKS[0]} "
          f"{ {k: v for k, v in PINS.items()} } {dt:.1f}s {mb:.1f}MB")
    if mb > 1536:
        print("FAIL memory budget")
        return 1
    if dt > 1200:
        print("FAIL time budget")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
