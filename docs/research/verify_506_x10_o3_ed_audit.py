#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-ed-506.md (#506 milestone 2, eps = 1/20).

Written from scratch for the audit: no code is shared with the packet
verifier verify_506_x10_o3_ed.py.  The word model is rebuilt from the
definitions (S = w+v+z, T = w+w, b = (v z) - w), the cyclic 11-pair count is
computed as a popcount of a mask intersection (not the packet's XOR form),
and every linear-algebra statement is decided by exact fraction-free integer
elimination with gcd normalisation over the full cube (no basis-point
reduction is assumed).

Blocks
  A  definitional cross-check: bit engine against explicit ordered 11-pairs
  B  the L = G scan at q <= 9 (q <= 12 with --deep)
  C  CUT-LAG: E_s = -cut_k at every accessible lag (q <= 8, D0 <= 2, k <= 3q)
  D  exact span and zero set at (q,rho,d,G,k) = (10,2,10,62,57)
  E  PSD identity (the note's displayed identity is refuted), the exact
     autocorrelation bound, and the cone obstruction arithmetic
  F  exact span and zero set at (12,1,12,85,6)          [--deep]
  G  ONE-CUT arithmetic: the note's "k <= 2q-1" sentence is refuted
  H  counterexample hunt for G in (5d, 6d+2)            [--long for q <= 10]
  I  PERIOD-WINDOW and TWO-CUT-OBSTRUCTION on instances
  M  mutations of the packet verifier                    [--mutate]

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every count is pinned; a reduced range therefore fails.
"""

from __future__ import annotations

import argparse
import os
import sys
import tempfile
from math import gcd

# ---------------------------------------------------------------------------
# pins

PINS = {
    ("A", "checks"): 11440,
    ("B", "per_q_default"): (40, 160, 396, 628, 1252, 1400, 2488, 2944),
    ("B", "total_default"): 1011504,
    ("B", "ezero_default"): 9308,
    ("B", "bad_default"): 0,
    ("B", "per_q_deep"): (40, 160, 396, 628, 1252, 1400, 2488, 2944, 4344, 3856, 8680),
    ("B", "total_deep"): 16105264,
    ("B", "ezero_deep"): 26188,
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
    ("D", "target_k"): False,
    ("D", "target_5"): True,
    ("D", "ezero"): 2,
    ("D", "dzero"): 2,
    ("D", "ezero_words"): (0, 1023),
    ("E", "psd_checks"): 82240,
    ("E", "identity_checks"): 84512,
    ("E", "signed_shift_checks"): 84512,
    ("E", "c_psd_checks"): 84512,
    ("E", "note_identity_failures"): 59600,
    ("F", "rank"): 13,
    ("F", "cuts"): (6,),
    ("F", "ezero"): 2,
    ("F", "dzero"): 2,
    ("F", "ezero_words"): (0, 4095),
    ("G", "family_checks"): 2024,
    ("H", "instances"): 674584,
    ("H", "instances_long"): 4450072,
    ("H", "bad_long"): 0,
    ("H", "bad"): 0,
    ("I", "period_checks"): 16768,
    ("I", "two_cut_checks"): 891,
    ("M", "mutations"): 12,
    ("M", "caught"): 9,
    ("M", "survived"): 3,
}


def check(cond: bool, what: str, ctx=None) -> None:
    if not cond:
        raise AssertionError(f"{what}: {ctx!r}")


def pin(key, value) -> None:
    check(key in PINS, "missing pin", key)
    check(PINS[key] == value, "pin mismatch", (key, PINS[key], value))


# ---------------------------------------------------------------------------
# exact word engine, rebuilt from the definitions


def repeat_prefix(p: int, q: int, length: int) -> int:
    """The length-`length` prefix of p^infty, p a q-bit word."""
    out = 0
    j = 0
    while j < length:
        out |= p << j
        j += q
    return out & ((1 << length) - 1)


def rotate(x: int, s: int, n: int) -> int:
    """Cyclic right shift on n bits: bit i of the result is bit i+s of x."""
    s %= n
    if s == 0:
        return x
    low = x & ((1 << s) - 1)
    return (x >> s) | (low << (n - s))


def count_11(x: int, s: int, n: int) -> int:
    """Ordered 11 pairs (a, a+s) on the n-circle."""
    return (x & rotate(x, s, n)).bit_count()


def defect(S: int, T: int, s: int, n: int) -> int:
    return count_11(S, s, n) - count_11(T, s, n)


def build(q: int, d: int, G: int, k: int, p: int):
    """(m, n, S, T) for the c = 2 normal form at L = G."""
    m = G + d
    w = repeat_prefix(p, q, m)
    P = w & ((1 << G) - 1)
    v = w >> G
    z = rotate(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return m, 2 * m, S, T


def non_orbit(q: int, G: int):
    return [k for k in range(1, G) if k % q and (G - k) % q]


def least_G(q: int, d: int, rho: int, floor: int = 6) -> int:
    G = floor * d + 2
    return G + ((rho - G) % q)


def e_zero(q: int, d: int, G: int, k: int, p: int, extra: int = 0, less: int = 0) -> bool:
    m, n, S, T = build(q, d, G, k, p)
    prev = [0] * (G + 2)
    top = G + 1 + extra - less
    for s in range(1, top):
        prev[s] = defect(S, T, s, n)
        if s >= q + 1 and prev[s] != prev[s - q]:
            return False
    return True


def bits_of(x: int, n: int):
    return [(x >> i) & 1 for i in range(n)]


def pairs_slow(bits, s: int) -> int:
    n = len(bits)
    out = 0
    for a in range(n):
        for c in range(n):
            if (c - a) % n == s and bits[a] and bits[c]:
                out += 1
    return out


# ---------------------------------------------------------------------------
# exact linear algebra over Q (fraction-free, gcd normalised)


def rank_int(rows) -> int:
    A = [list(map(int, row)) for row in rows]
    if not A:
        return 0
    nr, nc = len(A), len(A[0])
    rank = 0
    for col in range(nc):
        piv = None
        for i in range(rank, nr):
            if A[i][col]:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        for i in range(rank + 1, nr):
            if A[i][col]:
                a, b = A[i][col], A[rank][col]
                g = gcd(a, b)
                f1, f2 = b // g, a // g
                A[i] = [f1 * x - f2 * y for x, y in zip(A[i], A[rank])]
                g2 = 0
                for x in A[i]:
                    g2 = gcd(g2, abs(x))
                if g2 > 1:
                    A[i] = [x // g2 for x in A[i]]
        rank += 1
        if rank == nr:
            break
    return rank


def cut_form(p: int, q: int, g: int) -> int:
    g %= q
    if g == 0:
        return 0
    return sum(1 for c in range(q) if ((p >> c) & 1) != ((p >> ((c + g) % q)) & 1))


def span_instance(q: int, rho: int, d: int, G: int, k: int, target: int):
    m, n, _, _ = build(q, d, G, k, 0)
    N = 1 << q
    rows = []
    for s in range(1, G - q):
        row = []
        for p in range(N):
            _, _, S, T = build(q, d, G, k, p)
            row.append(defect(S, T, s + q, n) - defect(S, T, s, n))
        rows.append(row)
    r = rank_int(rows)
    cuts = tuple(g for g in range(1, q) if rank_int(rows + [[cut_form(p, q, g) for p in range(N)]]) == r)
    target_in = rank_int(rows + [[cut_form(p, q, target) for p in range(N)]]) == r
    ezero = dzero = 0
    for p in range(N):
        _, _, S, T = build(q, d, G, k, p)
        if e_zero(q, d, G, k, p):
            ezero += 1
            if defect(S, T, m, n) == 0:
                dzero += 1
    return r, cuts, target_in, ezero, dzero


# ---------------------------------------------------------------------------
# blocks


def block_A():
    checks = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n = 2 * m
                for k in range(1, G, 3):
                    for p in range(1 << q):
                        _, _, S, T = build(q, d, G, k, p)
                        bS, bT = bits_of(S, n), bits_of(T, n)
                        for s in range(1, min(m, 6)):
                            slow = pairs_slow(bS, s) - pairs_slow(bT, s)
                            check(slow == defect(S, T, s, n), "A:defect", (q, d, G, k, p, s))
                            checks += 1
    return checks


def scan(qmax: int, kmax: int | None = None):
    per_q, per_q_total = [], []
    total = ezero = bad = 0
    for q in range(2, qmax + 1):
        qe = qt = 0
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                for k in non_orbit(q, G):
                    if kmax is not None and k >= kmax * q:
                        continue
                    for p in range(1 << q):
                        m, n, S, T = build(q, d, G, k, p)
                        qt += 1
                        ok = True
                        prev = [0] * (G + 1)
                        for s in range(1, G):
                            prev[s] = defect(S, T, s, n)
                            if s >= q + 1 and prev[s] != prev[s - q]:
                                ok = False
                                break
                        if ok:
                            qe += 1
                            if defect(S, T, m, n) != 0:
                                bad += 1
        per_q.append(qe)
        per_q_total.append(qt)
        total += qt
        ezero += qe
    return tuple(per_q), tuple(per_q_total), total, ezero, bad


def block_C():
    checks = evaluations = failures = 0
    for q in range(2, 9):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                m, n, _, _ = build(q, d, G, 1, 0)
                for k in range(1, 3 * q + 1):
                    s = k
                    while s % q != rho:
                        s += 1
                    if s > G - q - 1 or s + q > G - k:
                        continue
                    checks += 1
                    for p in range(1 << q):
                        _, _, S, T = build(q, d, G, k, p)
                        lhs = defect(S, T, s + q, n) - defect(S, T, s, n)
                        if lhs != -cut_form(p, q, k):
                            failures += 1
                        evaluations += 1
    return checks, evaluations, failures


def block_DF(q, rho, d, G, k, target):
    return span_instance(q, rho, d, G, k, target)


def bvec(q, d, G, k, p):
    m = G + d
    w = repeat_prefix(p, q, m)
    _, _, S, _ = build(q, d, G, k, p)
    return [((S >> (m + j)) & 1) - ((w >> j) & 1) for j in range(m)]


def block_E():
    psd = ident = signed = cpsd = 0
    note_fails = 0
    first_note = None
    for q in range(2, 6):
        d = q
        for rho in range(q):
            G = least_G(q, d, rho)
            m = G + d
            n = 2 * m
            for k in non_orbit(q, G)[: 2 * q]:
                for p in range(1 << q):
                    _, _, S, T = build(q, d, G, k, p)
                    b = bvec(q, d, G, k, p)
                    s0 = sum(x * x for x in b)
                    DT = [sum(b[j] * b[j - u] for j in range(u, m)) for u in range(m)] + [0]
                    for u in range(m):
                        check(abs(DT[u]) <= s0, "E:psd", (q, d, G, k, p, u))
                        psd += 1
                    D = [0] + [defect(S, T, s, n) for s in range(1, m + 1)]
                    for u in range(m + 1):
                        check(DT[u] - DT[m - u] == D[u] - D[m - u], "E:identity",
                              (q, d, G, k, p, u))
                        ident += 1
                        Pb = [b[l + u] if l + u < m else -b[l + u - m] for l in range(m)]
                        check(sum(x * y for x, y in zip(b, Pb)) == D[u] - D[m - u],
                              "E:signed-shift", (q, d, G, k, p, u))
                        signed += 1
                        check(abs(D[u] - D[m - u]) <= s0, "E:c-psd", (q, d, G, k, p, u))
                        cpsd += 1
                        if DT[u] != D[u] - D[m - u]:
                            note_fails += 1
                            if first_note is None:
                                first_note = (q, d, G, k, p, u)
    check(note_fails > 0, "E:note-identity-not-refuted", first_note)
    # cone arithmetic in Z[t]/(t^5+1): t^5 = -1
    def mul(a, b):
        out = [0] * 5
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                if ai and bj:
                    u, sign = i + j, 1
                    while u >= 5:
                        u -= 5
                        sign = -sign
                    out[u] += ai * bj * sign
        return out

    one = [1, 0, 0, 0, 0]
    t = [0, 1, 0, 0, 0]
    tinv = [0, 0, 0, 0, -1]  # t^{-1} = -t^4 because t^5 = -1
    P = [10, -1, 0, 0, 1]
    check(P == [10 * one[i] - t[i] - tinv[i] for i in range(5)], "E:P-def")
    check(P[0] == 10 and P[1] == -1, "E:P-coeff", P)
    check(P == [8 * one[i] + (2 * one[i] - t[i] - tinv[i]) for i in range(5)],
          "E:P-square")
    check(mul([1, -1, 0, 0, 0], [1, 0, 0, 0, 1]) == [2, -1, 0, 0, 1], "E:prod")
    # the repaired gap polynomial D = -x^5 P: D(omega) = P(omega) >= 8 and
    # D_5 = -P_0 = -10 < 0 at every root of x^5 = -1.
    D = [-c for c in P]
    check(D[0] == -10, "E:middle-coefficient", D)
    return psd, ident, signed, cpsd, note_fails


def block_G():
    # the exact sufficient condition is 2k <= G-2q+1; the note claims it
    # covers every k <= 2q-1 from G > 5d only.
    q, d, G, k = 10, 10, 51, 19
    check(G > 5 * d, "G:regime")
    check(k <= 2 * q - 1, "G:k-range")
    check(2 * k > G - 2 * q + 1, "G:sufficient-condition-not-needed")
    # in the O3-s0 family G >= 6d+2 it does hold for every k <= 2q-1
    checks = 0
    for q in range(2, 13):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                for k in range(1, 2 * q):
                    if k % q == 0 or (G - k) % q == 0:
                        continue
                    check(2 * k <= G - 2 * q + 1, "G:family", (q, d, rho, G, k))
                    checks += 1
    return checks


def hunt(qmax: int):
    instances = bad = 0
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(1, q):
                G = 5 * d + 1
                G += (rho - G) % q
                while G < 6 * d + 2:
                    for k in range(1, G):
                        for p in range(1 << q):
                            instances += 1
                            if e_zero(q, d, G, k, p):
                                m, n, S, T = build(q, d, G, k, p)
                                if defect(S, T, m, n) != 0:
                                    bad += 1
                    G += q
    return instances, bad


def block_I():
    period = 0
    for q in range(2, 8):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G = least_G(q, d, rho)
                for k in non_orbit(q, G)[:4]:
                    for p in range(1 << q):
                        if not e_zero(q, d, G, k, p):
                            continue
                        m, n, S, T = build(q, d, G, k, p)
                        D = [0] + [defect(S, T, s, n) for s in range(1, G)]
                        for a in range(1, q):
                            for j in range(1, G // q + 1):
                                if not (1 <= a + j * q <= G - 1):
                                    continue
                                check(D[a + j * q] == D[a], "I:period-window",
                                      (q, d, G, k, p, a, j))
                                period += 1
    two_cut = 0
    for q in range(2, 13):
        for k in range(1, 4 * q):
            for G in (5 * q + 1, 6 * q + 2, 8 * q + 3):
                ok = (k <= G - k - q) and (G - k <= k - q)
                check(not ok, "I:two-cut", (q, G, k))
                two_cut += 1
    return period, two_cut


# ---------------------------------------------------------------------------
# M: mutations of the packet verifier (copies in a temporary directory)


MUTATIONS = [
    ("W sign (S/T swapped)",
     "return (T ^ rot(T, s, n)).bit_count() - (S ^ rot(S, s, n)).bit_count()",
     "return (S ^ rot(S, s, n)).bit_count() - (T ^ rot(T, s, n)).bit_count()",
     lambda ns: ns["block_A"]()[1] > 0),
    ("E condition shifted",
     "                            if s >= q + 1 and prev[s] != prev[s - q]:",
     "                            if s >= q + 1 and prev[s] != prev[s - q + 1]:",
     lambda ns: ns["scan"](6)[3] != 2476),
    ("E range extended by one",
     "top = G + 1 if e_extra else G - e_less",
     "top = G + 1",
     lambda ns: ns["scan"](6)[3] != 2476),
    ("non-orbit filter weakened",
     "return [k for k in range(1, G) if k % q and (G - k) % q]",
     "return [k for k in range(1, G) if k % q]",
     lambda ns: ns["scan"](6)[2] != 134448 or ns["scan"](6)[3] != 3876),
    ("cut sign flipped",
     "rhs = -2 * cut(p, q, kk)",
     "rhs = 2 * cut(p, q, kk)",
     lambda ns: ns["block_C"]()[2] > 0),
    ("cut-shift mutation disabled",
     "kk = k + 1 if mutate else k",
     "kk = k",
     lambda ns: ns["block_C"](mutate=True)[2] == 0),
    ("C k range shortened",
     "for k in range(1, 3 * q + 1):",
     "for k in range(1, 3 * q):",
     lambda ns: ns["block_C"]()[0] != 1162),
    ("span s range shortened",
     "for s in range(1, G - q):",
     "for s in range(1, G - q - 1):",
     lambda ns: ns["span_and_zero"](10, 2, 10, 62, 57, 57)[0] != 11),
    ("D-zero count made unconditional",
     "if W(S, T, m, n) == 0:\n                dzero += 1",
     "if True:\n                dzero += 1",
     lambda ns: ns["span_and_zero"](10, 2, 10, 62, 57, 57)[4] != 2),
    ("cone polynomial sign",
     "P = [10, -1, 0, 0, 1]",
     "P = [10, -1, 0, 0, -1]",
     lambda ns: raises(ns["block_E"])),
    ("A engine s range shortened",
     "for s in range(1, min(m - 1, 7)):",
     "for s in range(1, min(m - 1, 6)):",
     lambda ns: ns["block_A"]()[0] != 8424),
    ("scan p range halved",
     "                for k in ks:\n                    for p in range(1 << q):\n                        _, _, _, _, _, S, T = pieces(q, d, G, k, p)",
     "                for k in ks:\n                    for p in range(1 << (q - 1)):\n                        _, _, _, _, _, S, T = pieces(q, d, G, k, p)",
     lambda ns: ns["scan"](6)[2] != 134448),
]


def raises(fn):
    try:
        fn()
    except BaseException:
        return True
    return False


def block_M():
    here = os.path.dirname(os.path.abspath(__file__))
    src_path = os.path.join(here, "verify_506_x10_o3_ed.py")
    with open(src_path, encoding="utf-8") as f:
        source = f.read()
    caught = survived = 0
    with tempfile.TemporaryDirectory() as td:
        for i, (name, old, new, test) in enumerate(MUTATIONS):
            check(source.count(old) == 1, "M:ambiguous mutation", (name, source.count(old)))
            mutated = source.replace(old, new)
            path = os.path.join(td, f"mut_{i}.py")
            with open(path, "w", encoding="utf-8") as f:
                f.write(mutated)
            ns = {"__name__": f"mut_{i}", "__file__": path}
            with open(path, encoding="utf-8") as f:
                code = compile(f.read(), path, "exec")
            exec(code, ns)
            try:
                detected = bool(test(ns))
            except BaseException:
                detected = True
            if detected:
                caught += 1
            else:
                survived += 1
    return len(MUTATIONS), caught, survived


# ---------------------------------------------------------------------------
# main


def run_default():
    pin(("A", "checks"), block_A())
    per_q, per_q_tot, total, ezero, bad = scan(9)
    pin(("B", "per_q_default"), per_q)
    pin(("B", "total_default"), total)
    pin(("B", "ezero_default"), ezero)
    pin(("B", "bad_default"), bad)
    pin(("B", "q6_ezero"), sum(per_q[:5]))
    pin(("B", "q7_ezero"), sum(per_q[:6]))
    pin(("B", "q6_total"), sum(per_q_tot[:5]))
    pin(("B", "q7_total"), sum(per_q_tot[:6]))
    c, ev, fails = block_C()
    pin(("C", "checks"), c)
    pin(("C", "evaluations"), ev)
    pin(("C", "failures"), fails)
    r, cuts, tk, ez, dz = block_DF(10, 2, 10, 62, 57, 57)
    pin(("D", "rank"), r)
    pin(("D", "cuts"), cuts)
    pin(("D", "target_k"), tk)
    pin(("D", "target_5"), block_DF(10, 2, 10, 62, 57, 5)[2])
    pin(("D", "ezero"), ez)
    pin(("D", "dzero"), dz)
    pin(("D", "ezero_words"), tuple(p for p in range(1 << 10) if e_zero(10, 10, 62, 57, p)))
    psd, ident, signed, cpsd, nf = block_E()
    pin(("E", "psd_checks"), psd)
    pin(("E", "identity_checks"), ident)
    pin(("E", "signed_shift_checks"), signed)
    pin(("E", "c_psd_checks"), cpsd)
    pin(("E", "note_identity_failures"), nf)
    pin(("G", "family_checks"), block_G())
    inst, bad = hunt(8)
    pin(("H", "instances"), inst)
    pin(("H", "bad"), bad)
    per, tc = block_I()
    pin(("I", "period_checks"), per)
    pin(("I", "two_cut_checks"), tc)


def run_deep():
    per_q, per_q_tot, total, ezero, bad = scan(12)
    pin(("B", "per_q_deep"), per_q)
    pin(("B", "total_deep"), total)
    pin(("B", "ezero_deep"), ezero)
    pin(("B", "bad_deep"), bad)
    pin(("B", "q6_ezero"), sum(per_q[:5]))
    pin(("B", "q7_ezero"), sum(per_q[:6]))
    pin(("B", "q6_total"), sum(per_q_tot[:5]))
    pin(("B", "q7_total"), sum(per_q_tot[:6]))
    r, cuts, _, ez, dz = block_DF(12, 1, 12, 85, 6, 6)
    pin(("F", "rank"), r)
    pin(("F", "cuts"), cuts)
    pin(("F", "ezero"), ez)
    pin(("F", "dzero"), dz)
    pin(("F", "ezero_words"), tuple(p for p in range(1 << 12) if e_zero(12, 12, 85, 6, p)))


def run_long():
    inst, bad = hunt(10)
    pin(("H", "instances_long"), inst)
    pin(("H", "bad_long"), bad)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        n, caught, survived = block_M()
        pin(("M", "mutations"), n)
        pin(("M", "caught"), caught)
        pin(("M", "survived"), survived)
    else:
        run_default()
        if args.deep:
            run_deep()
        if args.long:
            run_long()
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
