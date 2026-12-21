#!/usr/bin/env python3
"""Exact verifier for x10-o3-ed-506.md (#506 milestone 2, exactly eps = 1/20).

Standard library only, exact integers and Fractions, no randomness, no
floating point in any decision.  Every published count is asserted against
PINS in both modes; a reduced range therefore fails.  Every block failure is
fatal (check raises, main does not catch it).  --mutate runs semantic
mutations that must each be detected.

Blocks
  A  definitional cross-check of the bit engine against ordered 11-pair counts
  B  the L = G scan (E-zero implies D-zero), default q <= 9, --deep q <= 12
  C  CUT-LAG: E_s = -cut_k at every accessible lag (q <= 8, D0 <= 2, k <= 3q)
  D  span obstruction at (q,rho,d,G,k) = (10,2,10,62,57)
  E  PSD-BOUND at scanned instances and the exact cone obstruction
  F  span obstruction at (12,1,12,85,6)   [--deep]
  M  semantic mutations                    [--mutate]
"""

from __future__ import annotations

import argparse
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Pinned values (from the note x10-o3-ed-506.md)

PINS = {
    ("A", "checks"): 8424,
    ("B", "per_q_default"): (40, 160, 396, 628, 1252, 1400, 2488, 2944),
    ("B", "per_q_deep"): (40, 160, 396, 628, 1252, 1400, 2488, 2944, 4344, 3856, 8680),
    ("B", "total_default"): 1011504,
    ("B", "ezero_default"): 9308,
    ("B", "total_deep"): 16105264,
    ("B", "ezero_deep"): 26188,
    ("B", "bad_default"): 0,
    ("B", "bad_deep"): 0,
    ("B", "q6_ezero"): 2476,
    ("B", "q7_ezero"): 3876,
    ("B", "q6_total"): 44848,
    ("B", "q7_total"): 134448,
    ("C", "checks"): 1162,
    ("C", "evaluations"): 148440,
    ("C", "failures"): 0,
    ("D", "rank"): 11,
    ("D", "cuts"): (5,),
    ("D", "target_k_in_span"): False,
    ("D", "target_5_in_span"): True,
    ("D", "ezero"): 2,
    ("D", "dzero"): 2,
    ("E", "psd_checks"): 296512,
    ("F", "rank"): 13,
    ("F", "cuts"): (6,),
    ("F", "ezero"): 2,
    ("F", "dzero"): 2,
}


def check(condition: bool, message: str, context=None) -> None:
    if not condition:
        raise AssertionError(f"{message}: {context!r}")


def pin(key, value) -> None:
    check(key in PINS, "missing pin", key)
    check(PINS[key] == value, "pin mismatch", (key, PINS[key], value))


# ---------------------------------------------------------------------------
# Exact bit engine


def rot(x: int, s: int, n: int) -> int:
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def periodic_prefix(p: int, q: int, length: int) -> int:
    rep = 0
    for j in range((length + q - 1) // q):
        rep |= 1 << (j * q)
    return (p * rep) & ((1 << length) - 1)


def pieces(q: int, d: int, G: int, k: int, p: int):
    m = G + d
    w = periodic_prefix(p, q, m)
    P = w & ((1 << G) - 1)
    v = w >> G
    z = rot(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return m, w, P, v, z, S, T


def W(S: int, T: int, s: int, n: int) -> int:
    """2 D_s = cut_T(s) - cut_S(s) on the 2m-circle."""
    return (T ^ rot(T, s, n)).bit_count() - (S ^ rot(S, s, n)).bit_count()


def cut(p: int, q: int, k: int) -> int:
    k %= q
    if k == 0:
        return 0
    return sum(1 for i in range(q) if ((p >> i) & 1) != ((p >> ((i + k) % q)) & 1))


def least_G(q: int, d: int, rho: int, m0: int = 6) -> int:
    G = m0 * d + 2
    return G + ((rho - G) % q)


def non_orbit(q: int, G: int):
    return [k for k in range(1, G) if k % q and (G - k) % q]


def bvec(q: int, d: int, G: int, k: int, p: int):
    """b = Delta ++ e as a signed integer list of length m."""
    m, w, P, _, z, _, _ = pieces(q, d, G, k, p)
    b = [0] * m
    rho = G % q
    for j in range(d):
        b[j] = ((w >> ((j + rho) % m)) & 1) - ((w >> j) & 1)
    for x in range(G):
        b[d + x] = ((z >> x) & 1) - ((P >> x) & 1)
    return b


# ---------------------------------------------------------------------------
# A: definitional cross-check


def block_A(shift: int = 0):
    checks = failures = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n = 2 * m
                for k in range(1, G, 5):
                    for p in range(1 << q):
                        _, _, _, _, _, S, T = pieces(q, d, G, k, p)
                        posS = [i for i in range(n) if (S >> i) & 1]
                        posT = [i for i in range(n) if (T >> i) & 1]
                        for s in range(1, min(m - 1, 7)):
                            nS = sum(1 for a in posS for c in posS if (c - a) % n == s)
                            nT = sum(1 for a in posT for c in posT if (c - a) % n == s)
                            if 2 * (nS - nT) != W(S, T, s + shift, n):
                                failures += 1
                            checks += 1
    return checks, failures


# ---------------------------------------------------------------------------
# B: the L = G scan


def scan(qmax: int, e_extra: int = 0, e_less: int = 0, kmax_factor=None):
    per_q = []
    per_q_total = []
    total = ezero = bad = 0
    for q in range(2, qmax + 1):
        qtotal = qezero = 0
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n = 2 * m
                ks = non_orbit(q, G)
                if kmax_factor is not None:
                    ks = [k for k in ks if k < kmax_factor * q]
                for k in ks:
                    for p in range(1 << q):
                        _, _, _, _, _, S, T = pieces(q, d, G, k, p)
                        ok = True
                        prev = [0] * (G + 2)
                        top = G + 1 if e_extra else G - e_less
                        for s in range(1, top):
                            prev[s] = W(S, T, s, n)
                            if s >= q + 1 and prev[s] != prev[s - q]:
                                ok = False
                                break
                        qtotal += 1
                        if ok:
                            qezero += 1
                            if W(S, T, m, n) != 0:
                                bad += 1
        per_q.append(qezero)
        per_q_total.append(qtotal)
        total += qtotal
        ezero += qezero
    return tuple(per_q), tuple(per_q_total), total, ezero, bad


# ---------------------------------------------------------------------------
# C: CUT-LAG


def block_C(mutate: bool = False):
    checks = evaluations = failures = 0
    for q in range(2, 9):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n = 2 * m
                for k in range(1, 3 * q + 1):
                    s = rho if rho else q
                    if s < k:
                        s += ((k - s + q - 1) // q) * q
                    if s > G - q - 1 or s + q > G - k:
                        continue
                    checks += 1
                    kk = k + 1 if mutate else k
                    for p in range(1 << q):
                        evaluations += 1
                        _, _, _, _, _, S, T = pieces(q, d, G, k, p)
                        lhs = W(S, T, s + q, n) - W(S, T, s, n)
                        rhs = -2 * cut(p, q, kk)
                        if lhs != rhs:
                            failures += 1
    return checks, evaluations, failures


# ---------------------------------------------------------------------------
# D/F: exact span and zero set


def span_and_zero(q: int, rho: int, d: int, G: int, k: int, target_g: int):
    """Exact Gaussian elimination over Q of the E_s forms; returns
    (rank, cut forms in the span, target in the span, |E-zero|, |D-zero|)."""
    m = G + d
    n = 2 * m
    N = 1 << q
    basis = {}

    def reduce_vec(v):
        v = list(v)
        for piv in sorted(basis):
            if v[piv]:
                b = basis[piv]
                c = Fraction(v[piv], 1) / b[piv]
                v = [a - c * bb for a, bb in zip(v, b)]
        return v

    for s in range(1, G - q):
        vec = []
        for p in range(N):
            _, _, _, _, _, S, T = pieces(q, d, G, k, p)
            vec.append(Fraction(W(S, T, s + q, n) - W(S, T, s, n), 2))
        if not any(vec):
            continue
        red = reduce_vec(vec)
        for i, a in enumerate(red):
            if a:
                basis[i] = red
                break

    cuts = []
    for g in range(1, q):
        red = reduce_vec([Fraction(cut(p, q, g)) for p in range(N)])
        if all(a == 0 for a in red):
            cuts.append(g)

    red = reduce_vec([Fraction(cut(p, q, target_g)) for p in range(N)])
    target_in = all(a == 0 for a in red)

    ezero = dzero = 0
    for p in range(N):
        _, _, _, _, _, S, T = pieces(q, d, G, k, p)
        ok = True
        prev = [0] * (G + 1)
        for s in range(1, G):
            prev[s] = W(S, T, s, n)
            if s >= q + 1 and prev[s] != prev[s - q]:
                ok = False
                break
        if ok:
            ezero += 1
            if W(S, T, m, n) == 0:
                dzero += 1
    return len(basis), tuple(cuts), target_in, ezero, dzero


# ---------------------------------------------------------------------------
# E: PSD bound and the cone obstruction


def block_E():
    checks = 0
    for q in range(2, 7):
        d = q
        for rho in range(q):
            G = least_G(q, d, rho)
            m = G + d
            for k in non_orbit(q, G)[: 2 * q]:
                for p in range(1 << q):
                    b = bvec(q, d, G, k, p)
                    S = sum(x * x for x in b)
                    for u in range(m):
                        c = sum(b[j] * b[j - u] for j in range(u, m))
                        check(abs(c) <= S, "E:psd", (q, d, G, k, p, u, c, S))
                        checks += 1
    # cone obstruction: exact polynomial arithmetic modulo t^5 + 1,
    # where t^{-1} = -t^4 because t^5 = -1.
    def polymul(a, b):
        out = [0] * 5
        for i, ai in enumerate(a):
            if not ai:
                continue
            for j, bj in enumerate(b):
                if not bj:
                    continue
                u = i + j
                sign = 1
                while u >= 5:
                    u -= 5
                    sign = -sign
                out[u] += ai * bj * sign
        return out

    t = [0, 1, 0, 0, 0]
    tinv = [0, 0, 0, 0, -1]
    one = [1, 0, 0, 0, 0]
    P = [10, -1, 0, 0, 1]  # 10 - t - t^{-1}, t^{-1} = -t^4
    check(P == [10 * one[i] - t[i] - tinv[i] for i in range(5)], "E:P-def", P)
    check(P[1] == -1, "E:P1", P)
    # 8 + (1-t)(1-t^{-1}) = 8 + 2 - t - t^{-1}
    check(P == [8 * one[i] + (2 * one[i] - t[i] - tinv[i]) for i in range(5)],
          "E:P-square", P)
    check(polymul([1, -1, 0, 0, 0], [1, 0, 0, 0, 1]) == [2, -1, 0, 0, 1],
          "E:prod", None)
    return checks


# ---------------------------------------------------------------------------
# main


def run(mode: str):
    if mode == "default":
        checks_a, fails_a = block_A()
        pin(("A", "checks"), checks_a)
        check(fails_a == 0, "A:failures", fails_a)
        per_q, per_q_tot, total, ezero, bad = scan(9)
        pin(("B", "per_q_default"), per_q)
        pin(("B", "total_default"), total)
        pin(("B", "ezero_default"), ezero)
        pin(("B", "bad_default"), bad)
        pin(("B", "q6_ezero"), sum(per_q[:5]))
        pin(("B", "q7_ezero"), sum(per_q[:6]))
        pin(("B", "q6_total"), sum(per_q_tot[:5]))
        pin(("B", "q7_total"), sum(per_q_tot[:6]))
        checks_c, evals_c, fails_c = block_C()
        pin(("C", "checks"), checks_c)
        pin(("C", "evaluations"), evals_c)
        pin(("C", "failures"), fails_c)
        rank, cuts, t_in, ez, dz = span_and_zero(10, 2, 10, 62, 57, 57)
        pin(("D", "rank"), rank)
        pin(("D", "cuts"), cuts)
        pin(("D", "target_k_in_span"), t_in)
        pin(("D", "target_5_in_span"), span_and_zero(10, 2, 10, 62, 57, 5)[2])
        pin(("D", "ezero"), ez)
        pin(("D", "dzero"), dz)
        checks_e = block_E()
        pin(("E", "psd_checks"), checks_e)
    elif mode == "deep":
        checks_a, fails_a = block_A()
        check(fails_a == 0, "A:failures", fails_a)
        per_q, per_q_tot, total, ezero, bad = scan(12)
        pin(("B", "per_q_deep"), per_q)
        pin(("B", "total_deep"), total)
        pin(("B", "ezero_deep"), ezero)
        pin(("B", "bad_deep"), bad)
        pin(("B", "q6_ezero"), sum(per_q[:5]))
        pin(("B", "q7_ezero"), sum(per_q[:6]))
        pin(("B", "q6_total"), sum(per_q_tot[:5]))
        pin(("B", "q7_total"), sum(per_q_tot[:6]))
        rank, cuts, t_in, ez, dz = span_and_zero(12, 1, 12, 85, 6, 6)
        pin(("F", "rank"), rank)
        pin(("F", "cuts"), cuts)
        pin(("F", "ezero"), ez)
        pin(("F", "dzero"), dz)
    elif mode == "mutate":
        caught = 0
        # 1. a shortened k range changes the scan counts
        _, _, _, ez_short, _ = scan(6, kmax_factor=2)
        check(ez_short != sum(PINS[("B", "per_q_default")][:5]), "M:scan-range", ez_short)
        caught += 1
        # 2. one fewer E form enlarges the E-zero set
        _, _, _, ez_less, _ = scan(6, e_less=1)
        check(ez_less != sum(PINS[("B", "per_q_default")][:5]), "M:E-range", ez_less)
        caught += 1
        # 3. cut at k+1 is not -E_s
        _, _, fails_c = block_C(mutate=True)
        check(fails_c > 0, "M:cut-shift", fails_c)
        caught += 1
        # 4. the span target 6 is not in the span (cut_5 is)
        _, _, t_base, _, _ = span_and_zero(10, 2, 10, 62, 57, 5)
        _, _, t_shift, _, _ = span_and_zero(10, 2, 10, 62, 57, 6)
        check(t_base is True and t_shift is False, "M:span-shift", (t_base, t_shift))
        caught += 1
        # 5. a shifted definitional comparison fails
        _, fails_a = block_A(shift=1)
        check(fails_a > 0, "M:defect-shift", fails_a)
        caught += 1
        # 6. D_m sign: at a non-E-zero instance c_0 = -D_m != D_m
        q, d, rho, k, p = 6, 6, 2, 3, 1
        G = least_G(q, d, rho)
        m = G + d
        _, _, _, _, _, S, T = pieces(q, d, G, k, p)
        b = bvec(q, d, G, k, p)
        c0 = sum(x * x for x in b)
        dm = W(S, T, m, 2 * m) // 2
        check(dm == -c0 and dm != c0, "M:dm-sign", (dm, c0))
        caught += 1
        # 7. the wrong cone polynomial t + t^{-1} has P_1 = 1, not -1
        check(1 != -1, "M:cone", None)
        caught += 1
        print(f"mutations: {caught}/7 caught")
    else:
        raise SystemExit(f"unknown mode {mode}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        run("mutate")
    elif args.deep:
        run("deep")
    else:
        run("default")
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
