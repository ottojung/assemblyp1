#!/usr/bin/env python3
"""Exact verifier for x10-o3-phizero-506.md (#506 milestone 2, eps=1/20).

Standard library only, exact integers and Fractions, no randomness, no
floating point in any decision.  Every block value is compared with PINS; a
failure raises CheckError and ``main`` returns nonzero.

  P  pinned span census and lag data at q = 12 (four pairs)
  S  the start zero run of the middle block at the pins
  R  the refutation witnesses (a start zero run without Phi = 0)
  I  per-entry middle block values against the Theorem MID-ID identity
  M  semantic mutations (--mutate), each of which must be detected.
"""

import itertools
import math
import resource
import sys
import time
from fractions import Fraction

CHECKS = [0]

PINS = {
    "P_census": ((2, 30, 100, 24), (2, 32, 100, 24), (10, 28, 100, 24), (10, 30, 100, 24)),
    "P_maxlag": (2, 4, 4, 2),
    "S_startrun": (64, 16, 16, 64),
    "I_cases": 2224,
}

PIN_PAIRS = ((2, 30), (2, 32), (10, 28), (10, 30))
REFUTATION_INSTANCES = ((7, 6, 13), (8, 1, 13))


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)
    CHECKS[0] += 1


# ------------------------------------------------------------------ engines

def pair_counts(X):
    """n_11(X, s) on the circle, for every s, by exact big-integer correlation."""
    n = len(X)
    bits = n.bit_length() + 1
    fwd = 0
    rev = 0
    for i, x in enumerate(X):
        if x:
            fwd |= x << (bits * i)
            rev |= x << (bits * (n - 1 - i))
    prod = fwd * rev
    mask = (1 << bits) - 1
    out = [0] * n
    out[0] = (prod >> (bits * (n - 1))) & mask
    for s in range(1, n):
        out[s] = ((prod >> (bits * (n - 1 + s))) & mask) + ((prod >> (bits * (s - 1))) & mask)
    return out


def limit_G(q, rho, k):
    G = rho % q
    while G < 2 * k + 2 * q:
        G += q
    return G


def defect(q, rho, k, p, G):
    """D and E on the 2m circle at the d = q instance (definitional)."""
    m = G + q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    n = 2 * m
    cs = pair_counts(S)
    ct = pair_counts(T)
    D = [cs[s] - ct[s] for s in range(n)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return D, E


def cut(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))


def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q


# ------------------------------------------------------------- union span

def span_kernel(q, g1, g2):
    """Integer basis of (V_g1 + V_g2)^perp, by exact rational elimination."""
    rows = []
    for g in (g1, g2):
        for i in range(g):
            rows.append([Fraction(1 if j % g == i else 0) for j in range(q)])
    piv_cols = []
    piv = 0
    for col in range(q):
        sel = None
        for r in range(piv, len(rows)):
            if rows[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        rows[piv], rows[sel] = rows[sel], rows[piv]
        lead = rows[piv][col]
        rows[piv] = [x / lead for x in rows[piv]]
        for r in range(len(rows)):
            if r != piv and rows[r][col] != 0:
                c = rows[r][col]
                rows[r] = [a - c * b for a, b in zip(rows[r], rows[piv])]
        piv_cols.append(col)
        piv += 1
    kernel = []
    free = [c for c in range(q) if c not in piv_cols]
    for fc in free:
        y = [Fraction(0)] * q
        y[fc] = 1
        for r, pc in enumerate(piv_cols):
            y[pc] = -rows[r][fc]
        den = 1
        for v in y:
            den = den * v.denominator // math.gcd(den, v.denominator)
        kernel.append([int(v * den) for v in y])
    return kernel


def span_member(kernel, p):
    return all(sum(y[c] * p[c] for c in range(len(p))) == 0 for y in kernel)


def in_span(p, g1, g2):
    """Independent union test: p = a + b with a g1-periodic and b g2-periodic."""
    q = len(p)
    n = g1 + g2
    rows = []
    for i in range(q):
        row = [Fraction(0)] * n
        row[i % g1] = Fraction(1)
        row[g1 + i % g2] = Fraction(1)
        row.append(Fraction(p[i]))
        rows.append(row)
    piv = 0
    piv_cols = []
    for col in range(n):
        sel = None
        for r in range(piv, len(rows)):
            if rows[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        rows[piv], rows[sel] = rows[sel], rows[piv]
        lead = rows[piv][col]
        rows[piv] = [x / lead for x in rows[piv]]
        for r in range(len(rows)):
            if r != piv and rows[r][col] != 0:
                c = rows[r][col]
                rows[r] = [a - c * b for a, b in zip(rows[r], rows[piv])]
        piv_cols.append(col)
        piv += 1
    for r in range(piv, len(rows)):
        if all(x == 0 for x in rows[r][:n]) and rows[r][n] != 0:
            return False
    return True


def span_words(q, g1, g2):
    kernel = span_kernel(q, g1, g2)
    return [p for p in itertools.product((0, 1), repeat=q) if span_member(kernel, p)]


# ------------------------------------------------------- definitions

def sequences(q, rho, k, p):
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    h = [p[(c + k - rho) % q] - p[c] for c in range(q)]
    dl = [p[(c + rho) % q] - p[c] for c in range(q)]
    return f, h, dl


def phi_values(q, k, p):
    f = [p[(c + k) % q] - p[c] for c in range(q)]
    return [sum(f[c] * f[(c + t) % q] for c in range(q)) for t in range(q)]


def midblock(q, rho, k, p):
    """The middle block M_j := L_{k-q+j}, j = 0..q-1 (definiitional defect)."""
    G = limit_G(q, rho, k)
    _, E = defect(q, rho, k, p, G)
    return [E[k - q + j] for j in range(q)]


def midid_rhs(q, rho, k, p, j):
    """Theorem MID-ID (x10-o3-midid Sec 2.1) with s = k-q+j and r = q-j."""
    r = q - j
    s = k - r
    f, h, dl = sequences(q, rho, k, p)
    Phi_s = sum(f[c] * f[(c + s) % q] for c in range(q))
    C_s = sum(dl[c] * f[(c + s) % q] for c in range(q))
    rhs = -Phi_s + C_s
    rhs += sum(dl[u] * h[(rho - r + u) % q] for u in range(r))
    rhs -= sum(dl[jj] * f[(rho + r + jj - k) % q] for jj in range(q - r))
    rhs -= sum(dl[jj] * h[(rho + r + jj - k) % q] for jj in range(q - r, q))
    return rhs


def startrun_of(M, g2):
    """The zero run of length g_2-1 at the start: M_j = 0 for j < g_2-1."""
    L = g2 - 1
    if L < 1:
        return False
    return all(M[j] == 0 for j in range(L))


def first_nonzero(M):
    for j, v in enumerate(M):
        if v != 0:
            return j
    return None


# ------------------------------------------------------------------- blocks

def block_P():
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = span_words(q, g1, g2)
        check(len(sw) == PINS["P_census"][idx][2], "P census span count")
        prim = [p for p in sw if minperiod(p) == q]
        check(len(prim) == PINS["P_census"][idx][3], "P census primitive count")
        worst = None
        for p in prim:
            M = midblock(q, rho, k, p)
            j0 = first_nonzero(M)
            check(j0 is not None, "primitive span word with an all-zero middle block")
            check(j0 <= g2 - 2, "primitive span word with first nonzero beyond g_2-2")
            check(not startrun_of(M, g2), "primitive span word with the start zero run")
            worst = j0 if worst is None else max(worst, j0)
        check(worst == PINS["P_maxlag"][idx], "P maxlag pin")
        for p in sw:
            check(in_span(p, g1, g2), "span word fails the union decomposition test")


def block_S():
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = span_words(q, g1, g2)
        cnt = 0
        for p in sw:
            M = midblock(q, rho, k, p)
            check(2 * sum(M) == cut(p, k), "block sum != cut_k/2 at a pin span word")
            Ph = phi_values(q, k, p)
            check(Ph[0] == cut(p, k), "Phi(0) != cut_k at a pin span word")
            check(sum(Ph) == 0, "sum of Phi != 0 at a pin span word")
            if startrun_of(M, g2):
                cnt += 1
                check(all(v == 0 for v in M), "start-run word at a pin has a nonzero middle entry")
                check(all(t == 0 for t in Ph), "start-run word at a pin has Phi != 0")
        check(cnt == PINS["S_startrun"][idx], "S startrun count pin")


def block_R():
    # (q, rho, k) = (7, 6, 13): primitive span word 0000010 has the start zero
    # run (M_0..M_5 = 0) but Phi != 0.
    q, rho, k = 7, 6, 13
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    kernel = span_kernel(q, g1, g2)
    p = tuple(int(c) for c in "0000010")
    check(span_member(kernel, p), "refutation witness is not in the span")
    check(minperiod(p) == q, "refutation witness is not primitive")
    M = midblock(q, rho, k, p)
    check(M == [0, 0, 0, 0, 0, 0, 1], "refutation witness 1 exact M")
    check(all(M[j] == 0 for j in range(g2 - 1)), "refutation witness has a nonzero before g_2-1")
    check(M[g2 - 1] != 0, "refutation witness has no nonzero at g_2-1")
    Ph = phi_values(q, k, p)
    check(Ph == [2, -1, 0, 0, 0, 0, -1], "refutation witness 1 exact Phi")
    check(any(t != 0 for t in Ph), "Phi = 0 at the refutation witness")
    check(Ph[0] != 0, "Phi(0) = 0 at the refutation witness")
    # (q, rho, k) = (8, 1, 13): span word 00010001 has the start zero run
    # (M_0..M_2 = 0) but Phi != 0.
    q, rho, k = 8, 1, 13
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    kernel = span_kernel(q, g1, g2)
    p = tuple(int(c) for c in "00010001")
    check(span_member(kernel, p), "refutation witness 2 is not in the span")
    check(minperiod(p) != q, "refutation witness 2 is not primitive")
    M = midblock(q, rho, k, p)
    check(M == [0, 0, 0, 1, -2, 1, 0, 2], "refutation witness 2 exact M")
    check(all(M[j] == 0 for j in range(g2 - 1)), "refutation witness 2 has a nonzero before g_2-1")
    Ph = phi_values(q, k, p)
    check(Ph == [4, -2, 0, -2, 4, -2, 0, -2], "refutation witness 2 exact Phi")
    check(any(t != 0 for t in Ph), "Phi = 0 at refutation witness 2")
    check(Ph[0] == cut(p, k), "Phi(0) != cut_k at refutation witness 2")


def block_I():
    n = 0
    for (q, rho, k) in REFUTATION_INSTANCES + ((12, 2, 30),):
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = span_words(q, g1, g2)
        for p in sw:
            check(in_span(p, g1, g2), "span word fails the union decomposition test")
            M = midblock(q, rho, k, p)
            for j in range(q):
                check(M[j] == midid_rhs(q, rho, k, p, j),
                      "middle block entry differs from the MID-ID identity")
                n += 1
    check(n == PINS["I_cases"], "I cases pin")


# ------------------------------------------------------------------ mutations

def mut_census():
    """The wrong census pin (span count 99 instead of 100)."""
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = span_words(q, g1, g2)
        if len(sw) != 99:
            return True
    return False


def mut_maxlag():
    """The wrong max-lag pin (g_2-1 instead of the computed g_2-2)."""
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        prim = [p for p in span_words(q, g1, g2) if minperiod(p) == q]
        worst = max(first_nonzero(midblock(q, rho, k, p)) for p in prim)
        if worst != g2 - 1:
            return True
    return False


def mut_startrun_absent():
    """The wrong startrun pin (0 instead of the computed (64,16,16,64))."""
    for idx, (rho, k) in enumerate(PIN_PAIRS):
        q = 12
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        sw = span_words(q, g1, g2)
        cnt = sum(1 for p in sw if startrun_of(midblock(q, rho, k, p), g2))
        if cnt != 0:
            return True
    return False


def mut_midid_rhs():
    """The wrong MID-ID identity (the last Delta h term dropped)."""
    for (q, rho, k) in REFUTATION_INSTANCES + ((12, 2, 30),):
        g1 = math.gcd(q, k)
        g2 = math.gcd(q, k - rho)
        for p in span_words(q, g1, g2):
            M = midblock(q, rho, k, p)
            for j in range(q):
                wrong = midid_rhs(q, rho, k, p, j)
                r = q - j
                s = k - r
                f, h, dl = sequences(q, rho, k, p)
                Phi_s = sum(f[c] * f[(c + s) % q] for c in range(q))
                C_s = sum(dl[c] * f[(c + s) % q] for c in range(q))
                rhs = -Phi_s + C_s
                rhs += sum(dl[u] * h[(rho - r + u) % q] for u in range(r))
                rhs -= sum(dl[jj] * f[(rho + r + jj - k) % q] for jj in range(q - r))
                if M[j] != rhs:
                    return True
    return False


def mut_witness():
    """The wrong refutation witness (0000000 instead of 0000010)."""
    q, rho, k = 7, 6, 13
    g1 = math.gcd(q, k)
    g2 = math.gcd(q, k - rho)
    p = tuple(int(c) for c in "0000000")
    M = midblock(q, rho, k, p)
    Ph = phi_values(q, k, p)
    holds = startrun_of(M, g2) and any(t != 0 for t in Ph)
    return not holds


def run_mutations():
    muts = [mut_census, mut_maxlag, mut_startrun_absent, mut_midid_rhs, mut_witness]
    caught = 0
    for fun in muts:
        if fun():
            caught += 1
            CHECKS[0] += 1
    return caught, len(muts)


# ----------------------------------------------------------------------- main

def main(argv):
    mutate = "--mutate" in argv
    start = time.time()
    if mutate:
        caught, total = run_mutations()
        check(caught == total, "not every mutation was caught")
        print("mutations caught %d/%d" % (caught, total))
        return 0
    else:
        block_P()
        block_S()
        block_R()
        block_I()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0
    print("OK %d checks in %.1f s, peak %.1f MB" % (CHECKS[0], time.time() - start, peak))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as error:
        print("FAILED: %s" % error)
        sys.exit(1)
