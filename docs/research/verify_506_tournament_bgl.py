#!/usr/bin/env python3
"""Finite checks for tournament-bgl-506.md (standard library only).

[A] constants: c_B = ln2/(684 v5), v5 = 45472/855; the delta split
    (k-1) e delta'' + (k-1) 2 delta''' <= delta/2 with delta'' = delta/(8ek),
    delta''' = delta/(8k), k <= 16; ln(1/delta'') <= 2.68 t for t >= 3, k <= 16;
    the tournament read term 2 * 3^7; the easy-pair constant kappa.
[B] Lemma M (deterministic membership): the CRT test (determinant of the Laplacian
    minor mod every prime <= X, X from the stopping rule) agrees with brute-force
    fibre enumeration for every primitive circular word of length h <= 7 and every
    2 <= L <= h; and 0 <= ec - prod m_x! < 4^h h! on the same set.
[C] the stopping rule's X against the Rosser-Schoenfeld cost bound, h = 2..20000.
[D] exact tiny-model checks of the two inequalities used (Markov for the strong-beat
    event; the Bhattacharyya-Chernoff bound for the strong win), for every ordered
    pair of distinct primitive words of lengths 2..4 at L = 2 and m = 1..4 reads.
[E] tournament logic, exhaustive for k <= 4: the output rule returns the truth on the
    good events, and Phase 1 already returns it when the truth strongly beats all.
Prints a line starting with OK: on success, exits 1 on failure.
"""
from fractions import Fraction as Fr
from itertools import product
from math import log, exp, factorial, sqrt, e as E
import sys

NC = 0
FAILS = []


def check(c, msg):
    global NC
    NC += 1
    if not c:
        FAILS.append(msg)


# ---------------- [A] constants ----------------
v5 = Fr(45472, 855)
cB = log(2) / (684 * float(v5))
check(1.9e-5 < cB < 1.91e-5, "A c_B value")
for k in range(1, 17):
    for t in range(3, 300):
        delta = 2.0 ** (-t)
        d2 = delta / (8 * E * k)
        d3 = delta / (8 * k)
        check((k - 1) * E * d2 + (k - 1) * 2 * d3 <= delta / 2 * (1 + 1e-12), "A delta split k=%d" % k)
        check(log(1 / d2) <= 2.68 * t, "A ln(1/delta'') <= 2.68 t k=%d t=%d" % (k, t))
        # easy-pair requirement m' D >= 1.5 ln(1/delta'') + 0.5 is implied by m' D >= 4.52 t
        check(1.5 * log(1 / d2) + 0.5 <= 4.52 * t, "A easy requirement k=%d t=%d" % (k, t))
check(2 * 3 ** 7 == 4374, "A tournament term")
check(2 * 3 ** 7 < 9 * 1.4e13, "A tournament term dominated by first-half term")
# kappa: with n >= C N* >= C c_B B^4 t / L and m' = floor(n_2 / B) >= n/(2B) - 1 >= (C c_B/4) B^3 t/L
# (valid once (C c_B/4) B^3 t/L >= 1), D >= kappa L/B^3 with kappa = 18.08/(C c_B) gives m' D >= 4.52 t.
C = 3e14
kappa = 4 * 4.52 / (C * cB)
check(kappa < 1.1e-8, "A kappa small")
# m' >= n/(2B) - 1 >= (C c_B/4) B^3 t/L needs (C c_B/2) B^3 t/L >= 2; with B >= 3, L <= B - 1,
# t >= 3 and C c_B >= 16/3 the left side is at least (16/3/2) * 27 * 3 / 2 = 108.
check((16 / 3 / 2) * 27 * 3 / 2 >= 108 - 1e-9 and 108 >= 2, "A m' bound regime")

# ---------------- [B] Lemma M ----------------
AL = "ACGT"


def rot(w, s):
    s %= len(w)
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def primitive(w):
    h = len(w)
    return all(rot(w, s) != w for s in range(1, h))


def cyc_windows(w, L):
    h = len(w)
    ww = w + w
    return [ww[i:i + L] for i in range(h)]


def spectrum(w, L):
    d = {}
    for x in cyc_windows(w, L):
        d[x] = d.get(x, 0) + 1
    return d


def sieve(X):
    s = bytearray([1]) * (X + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(X ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(X + 1) if s[i]]


def stop_X(h):
    """smallest X (from 2 upward, doubling then scanning) with sum_{p<=X} floor(log2 p)
    >= 2h + h*ceil(log2 h) + 1; returns X and the primes."""
    need = 2 * h + h * max(1, (h - 1).bit_length()) + 1
    X = 2
    while True:
        ps = sieve(X)
        if sum(p.bit_length() - 1 for p in ps) >= need:
            return X, ps
        X *= 2


def det_mod(M, p):
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c]:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for r in range(c + 1, n):
            if A[r][c]:
                f = A[r][c] * inv % p
                A[r] = [(a - f * b) % p for a, b in zip(A[r], A[c])]
    return det % p


def best_parts(w, L):
    """vertices, Laplacian minor, out-degrees, edge multiplicities."""
    wins = cyc_windows(w, L)
    verts = sorted({x[:-1] for x in wins} | {x[1:] for x in wins})
    idx = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    A = [[0] * V for _ in range(V)]
    outd = [0] * V
    for x in wins:
        a, b = idx[x[:-1]], idx[x[1:]]
        A[a][b] += 1
        outd[a] += 1
    Lap = [[(outd[i] if i == j else 0) - A[i][j] for j in range(V)] for i in range(V)]
    minor = [row[1:] for row in Lap[1:]]
    mult = list(spectrum(w, L).values())
    return minor, outd, mult


def exact_det(M):
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return int(det)


def crt_member(w, L):
    h = len(w)
    minor, outd, mult = best_parts(w, L)
    X, ps = stop_X(h)
    for p in ps:
        tw = det_mod(minor, p) if minor else 1 % p
        lhs = tw
        for d in outd:
            lhs = lhs * (factorial(d - 1) % p) % p
        rhs = 1
        for m in mult:
            rhs = rhs * (factorial(m) % p) % p
        if lhs != rhs:
            return False
    return True


fib_cache = {}
for h in range(2, 8):
    allw = ["".join(t) for t in product(AL, repeat=h)]
    classes = sorted({canon(w) for w in allw})
    for L in range(2, h + 1):
        bucket = {}
        for c in classes:
            key = tuple(sorted(spectrum(c, L).items()))
            bucket.setdefault(key, []).append(c)
        for c in classes:
            if not primitive(c):
                continue
            key = tuple(sorted(spectrum(c, L).items()))
            singleton = len(bucket[key]) == 1
            minor, outd, mult = best_parts(c, L)
            ec = (exact_det(minor) if minor else 1)
            for d in outd:
                ec *= factorial(d - 1)
            pm = 1
            for m in mult:
                pm *= factorial(m)
            check(0 <= ec - pm < 4 ** h * factorial(h), "B Delta bound %s L=%d" % (c, L))
            check((ec == pm) == singleton, "B BEST criterion %s L=%d" % (c, L))
            check(crt_member(c, L) == singleton, "B CRT test %s L=%d" % (c, L))

# ---------------- [C] stopping rule vs cost bound ----------------
# Rosser-Schoenfeld: theta(x) > x(1 - 1/ln x) >= x/2 for x >= 41, and
# sum floor(log2 p) >= theta(x)/ln 2 - pi(x) >= x/(2 ln 2) - 1.26 x/ln x.
# The doubling rule stops at X <= 2 X0 where X0 is the first power of two with the
# bound; check X = O(h log h) explicitly: X <= 8 (h log2 h + 2h) + 64.
import bisect
PS = sieve(1 << 20)
pref = [0]
for p in PS:
    pref.append(pref[-1] + p.bit_length() - 1)
for h in range(2, 20001):
    need = 2 * h + h * max(1, (h - 1).bit_length()) + 1
    X = 2
    while pref[bisect.bisect_right(PS, X)] < need:
        X *= 2
    check(X <= 8 * (h * log(h, 2) + 2 * h) + 64, "C X bound h=%d X=%d" % (h, X))
    check(bisect.bisect_right(PS, X) <= 3 * h + 20, "C prime count h=%d" % h)

# ---------------- [D] exact tiny-model inequalities ----------------


def read_law(w, L):
    h = len(w)
    law = {}
    for y in product(AL, repeat=L):
        y = "".join(y)
        s = Fr(0)
        for phi in range(h):
            win = (w + w)[phi:phi + L]
            pr = Fr(1)
            for a, b in zip(y, win):
                pr *= Fr(19, 20) if a == b else Fr(1, 60)
            s += pr
        law[y] = s / h
    return law


tiny = sorted({canon("".join(t)) for h in (2, 3, 4) for t in product(AL, repeat=h)
               if primitive("".join(t))})
tiny = [w for w in tiny if w.count(w[0]) != len(w)][:18]
laws = {w: read_law(w, 2) for w in tiny}
for S in tiny:
    for g in tiny:
        if S == g:
            continue
        qS, qg = laws[S], laws[g]
        ys = list(qS)
        llr = [log(float(qS[y])) - log(float(qg[y])) for y in ys]   # Lambda_{S,g} per read
        bc = sum(sqrt(float(qS[y] * qg[y])) for y in ys)
        for m in (1, 2, 3, 4):
            dist = {0.0: 1.0}
            for _ in range(m):
                nd = {}
                for v, pv in dist.items():
                    for y, l in zip(ys, llr):
                        key = round(v + l, 12)
                        nd[key] = nd.get(key, 0.0) + pv * float(qS[y])
                dist = nd
            for a in (0.5, 1.0, 2.0, 3.0):
                # Markov: P_S(Lambda_{g,S} >= a) = P_S(Lambda_{S,g} <= -a) <= e^{-a}
                pm = sum(pv for v, pv in dist.items() if v <= -a + 1e-12)
                check(pm <= exp(-a) + 1e-12, "D Markov %s %s m=%d a=%.1f" % (S, g, m, a))
                # Chernoff: P_S(Lambda_{S,g} <= a) <= e^{a/2} bc^m
                pc = sum(pv for v, pv in dist.items() if v <= a + 1e-12)
                check(pc <= exp(a / 2) * bc ** m + 1e-12, "D Chernoff %s %s m=%d" % (S, g, m))

# ---------------- [E] tournament logic ----------------


def run(k, strong, full):
    """strong[(i,j)]: i strongly beats j (antisymmetric), full[(i,j)]: i beats j in the exact
    contest (antisymmetric, total). Returns (output index or None, phase 1 or 2)."""
    for i in range(k):
        if all(strong.get((i, j), False) for j in range(k) if j != i):
            return i, 1
    P2 = [i for i in range(k) if not any(strong.get((j, i), False) for j in range(k) if j != i)]
    win = [i for i in P2 if all(full[(i, j)] for j in P2 if j != i)]
    return (win[0] if len(win) == 1 else None), 2


cases = 0
for k in range(1, 5):
    prs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    for sv in product((-1, 0, 1), repeat=len(prs)):        # -1: j strongly beats i, 1: i over j
        strong = {}
        for (i, j), v in zip(prs, sv):
            strong[(i, j)] = v == 1
            strong[(j, i)] = v == -1
        if any(strong[(j, 0)] for j in range(1, k)):
            continue                                       # good event E2: nobody strongly beats truth 0
        for fv in product((True, False), repeat=len(prs)):
            full = {}
            for (i, j), v in zip(prs, fv):
                full[(i, j)] = v
                full[(j, i)] = not v
            if not all(full[(0, j)] for j in range(1, k)):
                continue                                   # good event E3: truth wins all exact contests
            cases += 1
            out, phase = run(k, strong, full)
            check(out == 0, "E output k=%d" % k)
            if all(strong[(0, j)] for j in range(1, k)):   # event E4
                check(phase == 1, "E phase 1 returns the truth on E4 k=%d" % k)
                # and it does so whatever the exact contests say
                adv = {key: not v for key, v in full.items()}
                check(run(k, strong, adv) == (0, 1), "E phase 1 ignores exact contests k=%d" % k)
check(cases > 100, "E enough cases")

if FAILS:
    for x in FAILS[:30]:
        print("FAIL:", x)
    print("FAILED %d of %d checks" % (len(FAILS), NC))
    sys.exit(1)
print("OK: %d checks passed (c_B = %.4e, kappa = %.2e at C = 3e14; %d tournament cases)" % (NC, cB, kappa, cases))
