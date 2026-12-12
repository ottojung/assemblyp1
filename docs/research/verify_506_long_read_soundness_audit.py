#!/usr/bin/env python3
"""Independent exact checks for the audit of long-read-soundness-506.md.

Issue #506 milestone 2, exactly epsilon = 1/20.  Standard library only.
Exact integers and Fractions throughout; no floating point, no randomness,
and no import of the audited verifier or of any shipped verifier.

This script checks the finite claims of the audit
(long-read-soundness-audit-506.md); it does not check any analytical proof.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from collections import Counter

N = 0


def ok(cond, msg):
    global N
    if not cond:
        raise AssertionError("FAILED: " + msg)
    N += 1


# ---------- exact helpers ----------
def ceil_log2(x):
    assert x >= 1
    return (x - 1).bit_length()


def ceil_sqrt(x):
    r = isqrt(x)
    return r if r * r == x else r + 1


def primitive(w):
    h = len(w)
    for d in range(1, h):
        if h % d == 0 and w == w[:d] * (h // d):
            return False
    return True


def windows(w, L):
    ww = w + w
    return [ww[s:s + L] for s in range(len(w))]


def rotations(w):
    return {w[s:] + w[:s] for s in range(len(w))}


def hamming(x, y):
    return sum(p != q for p, q in zip(x, y))


def det_frac(M):
    """Exact determinant by Gaussian elimination over Fraction."""
    n = len(M)
    if n == 0:
        return F(1)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            if f:
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    return d


def best_euler_count(w, L):
    """BEST theorem: number of Euler circuits (cyclic edge sequences)."""
    sp = windows(w, L)
    edges = Counter(sp)
    verts = sorted({e[:-1] for e in sp} | {e[1:] for e in sp})
    idx = {v: i for i, v in enumerate(verts)}
    outd = Counter()
    loops = Counter()
    for e in sp:
        u, v = e[:-1], e[1:]
        outd[u] += 1
        if u == v:
            loops[u] += 1
    n = len(verts)
    Lap = [[0] * n for _ in range(n)]
    for e in edges:
        u, v = e[:-1], e[1:]
        if u != v:
            Lap[idx[u]][idx[v]] -= edges[e]
    for v in verts:
        Lap[idx[v]][idx[v]] = outd[v] - loops[v]
    minor = [row[1:] for row in Lap[1:]]
    prod = 1
    for v in verts:
        prod *= factorial(outd[v] - 1)
    return det_frac(minor) * prod


def round_half_up(x):
    assert x > 0
    return (x + F(1, 2)).__floor__()


# =====================================================================
# A. X9' length-stage witnesses: L = 71 (the note) and L = 400 (scope)
# =====================================================================
def band_minimizer(L, Q0, hmin=None):
    """Least minimizer of |c/h - 1| over 1 <= c <= Q0, hmin <= h, 5h < 6L."""
    if hmin is None:
        hmin = L + 1
    best = None
    for c in range(1, Q0 + 1):
        for h in range(hmin, 2 * L + 1):
            if 5 * h >= 6 * L:
                continue
            r = F(c, h)
            if best is None or r > best[0]:
                best = (r, c, h)
    return best


def ac_window_structure(h, L):
    """Exact fibre check for S = A^{h-1} C: the length-L spectrum graph is the
    loop at A^{L-1} with multiplicity h-L plus one simple L-cycle through it,
    exactly one edge ends in C and all others in A.  Hence every Euler circuit
    spells a word with exactly one C and h-1 A's, i.e. a rotation of S."""
    S = "A" * (h - 1) + "C"
    sp = windows(S, L)
    ok(len(sp) == h, "h windows (h=%d,L=%d)" % (h, L))
    ok(sp.count("A" * L) == h - L, "loop multiplicity h-L")
    rest = [w for w in sp if w != "A" * L]
    ok(len(rest) == L and len(set(rest)) == L, "L distinct one-C windows")
    ok(all(w.count("C") == 1 for w in rest), "one C per non-loop window")
    edges = Counter(sp)
    outd = Counter()
    ind = Counter()
    for e, m in edges.items():
        outd[e[:-1]] += m
        ind[e[1:]] += m
    ok(set(outd) == set(ind) and all(outd[v] == ind[v] for v in outd), "balanced")
    loopv = "A" * (L - 1)
    nonloop = [e for e in edges if e[:-1] != e[1:]]
    succ = {}
    for e in nonloop:
        ok(e[:-1] not in succ, "distinct path tails")
        succ[e[:-1]] = e[1:]
    ok(len(succ) == L and len(set(succ.values())) == L, "path is a simple L-cycle")
    v = loopv
    for _ in range(L):
        v = succ[v]
    ok(v == loopv, "cycle returns to the loop vertex")
    endsC = [e for e in edges if e[-1] == "C"]
    ok(len(endsC) == 1 and edges[endsC[0]] == 1, "exactly one edge ends in C")
    for k in range(h - L + 1):
        # A circuit that traverses k loops before the path spells the
        # linearisation A^{L-1+k} C A^{h-1-k} (length L+h-1); its length-h
        # prefix is the circular word starting there.
        u = "A" * (L - 1 + k) + "C" + "A" * (h - 1 - k)
        w = u[:h]
        ok(len(u) == L + h - 1 and u.count("C") == 1, "linearisation k=%d" % k)
        ok(u[h:] == u[:L - 1], "linearisation is L-1-periodic at the seam")
        ok(w in rotations(S), "Euler word k=%d is a rotation" % k)
    return S


def brute_fibre(h, L):
    """All words of length h (alphabet A,C suffices) with the same L-spectrum."""
    S = "A" * (h - 1) + "C"
    sp = Counter(windows(S, L))
    out = set()
    for x in range(2 ** h):
        w = "".join("C" if (x >> i) & 1 else "A" for i in range(h))
        if Counter(windows(w, L)) == sp:
            out.add(w)
    return out


for h, L in [(3, 2), (4, 2), (5, 2), (4, 3), (5, 3), (6, 3), (6, 4), (7, 4), (8, 5)]:
    ok(brute_fibre(h, L) == rotations("A" * (h - 1) + "C"),
       "brute-force singleton fibre h=%d L=%d" % (h, L))

for L, h in [(71, 84), (400, 479)]:
    S = ac_window_structure(h, L)
    ok(primitive(S), "S primitive")
    ok(h > L and 5 * h < 6 * L and h < 2 * L, "h in near-full band")
    for s in range(1, h):
        ok(hamming(S, S[s:] + S[:s]) == 2, "D_s = 2, s=%d" % s)
    b = ceil_log2(L)
    a = ceil_sqrt(16 * L * b)
    T0m = F(29, 300) * L + 2 * a
    ok(T0m > L, "T_0^- = %s > L=%d" % (T0m, L))
    for Q0 in range(1, 6):
        ok(F(Q0 + 1, Q0) >= F(6, 5), "no exact alias for Q0<=5")
    for Q0 in range(1, 7):
        ok(band_minimizer(L, Q0) == (F(Q0, L + 1), Q0, L + 1),
           "unique length minimizer (Q0,L+1), L=%d Q0=%d" % (L, Q0))
        # the source's written band is L <= h (bounded-ambiguity note Sec. 4
        # and its verifier); under that convention the minimizer is (Q0,L)
        ok(band_minimizer(L, Q0, hmin=L) == (F(Q0, L), Q0, L),
           "h=L convention gives (Q0,L), L=%d Q0=%d" % (L, Q0))
    # separated: 1/z = 1 is outside [L, 6L/5)
    ok(1 < L, "reciprocal fallback 1 < L")

# the note's specific numerals
ok(ceil_log2(71) == 7 and ceil_sqrt(16 * 71 * 7) == 90, "b=7, a=90 at L=71")
ok(F(29, 300) * 71 + 2 * 90 == F(56059, 300), "T_0^- = 56059/300")
ok(ceil_log2(400) == 9 and ceil_sqrt(16 * 400 * 9) == 240, "b=9, a=240 at L=400")
ok(F(29, 300) * 400 + 2 * 240 == F(1556, 3), "T_0^- = 1556/3 at L=400")
ok(F(7, 84) == F(6, 72) == F(1, 12), "7/84 = 6/72 = 1/12")

# =====================================================================
# B. Premise thresholds: A_Q from the partial-rotation formula
# =====================================================================
def A_Q(Q):
    r = Q.bit_length()              # floor(log2 Q) + 1
    R = 6 * (2 ** r)
    inner = r + 10 + ceil_log2(128 * Q * r * (4 ** r))
    C = 8 * Q * Q * R * R * inner
    return 32 + ceil_log2(C + 1)


ok([A_Q(Q) for Q in range(1, 7)] == [47, 51, 53, 56, 56, 57],
   "near-full A_Q table 47,51,53,56,56,57")

for L, h in [(71, 84), (400, 479)]:
    bh = ceil_log2(h)
    k = h - L
    amin = min(ceil_sqrt(A_Q(Q) * h * bh) for Q in range(1, 7))
    ok(amin >= 167 if L == 71 else amin >= 450, "a_h >= %d at L=%d" % (amin, L))
    for Q0 in range(1, 7):
        ah = ceil_sqrt(A_Q(Q0) * h * bh)
        ok(2 * k + 12 * (Q0 + 1) * ah > 2, "bounded premise fails, Q0=%d" % Q0)
    ah = ceil_sqrt(16 * h * bh)
    ok(2 * k + 5 * ah > 2, "separated premise fails")
    if L == 71:
        ok(ah == 97 and 2 * k + 5 * ah == 511, "separated a_h=97, threshold 511")

# ==================================================================
# C. X7' at Q = 2: numerals, minimality, Q >= 3 exceedance
# ==================================================================
def KQ(Q):
    return 8 * Q * Q * (2 ** (4 * Q)) + 2


ok(KQ(1) == 130 and KQ(2) == 8194 and KQ(3) == 294914, "K_Q values")
CQ2 = 626502316
ok(12 * CQ2 - 56 * (2 ** 14) * KQ(2) == 16, "guard absorption = 16 >= 7")
ok(12 * (CQ2 - 1) - 56 * (2 ** 14) * KQ(2) == 4, "minimality fails at C_Q-1")
ok((7 + 56 * (2 ** 14) * KQ(2) + 11) // 12 == CQ2, "C_Q(2) is the exact ceiling")
ok(CQ2 >= 9 * 16384, "condition (i)")
ok(CQ2 < 10 ** 9, "condition (iii) C_Q < G")
C07 = CQ2 * 52500
c7 = 2 * CQ2 * 52500
ok(C07 == 32891371590000, "C_{0,7}(2) = 32891371590000")
ok(c7 == 65782743180000, "c_7(2) = 65782743180000")
ok(C07 // 52500 == CQ2 and c7 // 52500 == 2 * CQ2, "definitions")
ok(F(1, 128) + F(1, 16) == F(9, 128) and F(9, 128) < 1, "failure budget")
ok(F(256 * KQ(2), (2 ** 14) * KQ(2)) == F(1, 64), "short-pattern per-group 1/64")
ok(16 * 64 <= (2 ** 14) * KQ(2), "large-gap per-group <= 1/64")
ok(125 * c7 < 2 ** 4148 and 125 * C07 < 2 ** 4148, "envelope")

minC3 = (7 + 56 * (2 ** 14) * KQ(3) + 11) // 12
ok(minC3 == 22548731222, "minimal C_Q(3) = 22548731222")
ok(minC3 > 10 ** 9, "Q=3 exceeds G")
for Q in range(1, 12):
    ok(KQ(Q + 1) > KQ(Q), "K_Q increasing at Q=%d" % Q)

# variance algebra Var(Z) <= K_Q d^2/L for r <= 2Q, q >= L/2, d >= 1, L >= 2
for Q in [1, 2, 3, 4]:
    R = 2 ** (2 * Q)
    K = 8 * Q * Q * R * R + 2
    for L in [2, 3, 5, 10, 71, 400]:
        for q in [(L + 1) // 2, L]:
            for r in [1, 2 * Q]:
                for d in [1, 2, 5]:
                    ok(F(r * r * R * R, q) + F(d * d, q * q) <= F(K * d * d, L),
                       "variance algebra Q=%d L=%d q=%d r=%d d=%d" % (Q, L, q, r, d))

# ==================================================================
# D. Gap-marker: Lemma 4.1 consequences, literal defect, alias, instance
# ==================================================================
ok(F(2 * 12, 2) == 12, "h/c = L at h=2L, c=2")
for L in range(2, 501):
    hmax = (4 * L - 1) // 3
    for h in range(L, hmax + 1):
        if 3 * h < 4 * L:
            ok(F(h, 2) < L and F(2 * L, 3) < L, "in-band c>=2 is rejected")

# exact grid of Lemma 4.1 under its hypothesis (ii)
for L in range(2, 101):
    eps = F(1, 16 * L * L)
    for h in range(L, (4 * L - 1) // 3 + 1):
        if 3 * h >= 4 * L:
            continue
        for c in range(1, h + 1):
            for delta in (F(1, 32 * L * L), -F(1, 32 * L * L)):
                z = F(c, h) + delta
                if z <= 0:
                    continue
                ok(abs(z - F(c, h)) < eps, "inside hypothesis (ii)")
                r = round_half_up(1 / z)
                ok(abs(1 / z - F(h, c)) < F(1, 2), "inversion < 1/2")
                if c == 1:
                    ok(r == h, "c=1 recovers h")
                else:
                    ok(r < L, "c>=2 does not certify an in-band length")

# literal defect: round(1/z) is an integer, so it cannot equal h/c unless c | h
L, h, c = 10, 12, 5
z = F(c, h)
ok(abs(z - F(c, h)) < F(1, 16 * L * L), "counterexample inside (ii)")
ok(round_half_up(1 / z) != F(h, c), "literal round(1/z) = h/c fails")
ok(round_half_up(1 / z) < L, "but the group still rejects")


# the source's rare-marker variance bound does not give (ii) at 1/64 for c >= 2
def crude_chebyshev(L):
    R = 8
    q = (L + 9) // 10                # q >= L/10 is the premise band's floor
    m = (2 ** 14) * 5860 * L ** 3     # source group size
    var = F(9 * R * R, q) + F(1, 4)   # Popoviciu on the conditional mean
    return var * F((16 * L * L) ** 2, m)


ok(crude_chebyshev(400) == F(1, 64), "crude bound is exactly 1/64 at L=400")
for L in [1000, 4000]:
    ok(crude_chebyshev(L) > F(1, 64),
       "crude c>=2 Chebyshev bound exceeds 1/64 at L=%d" % L)

# explicit count-2 C_506 instance at L = 12, h = 24
W1 = "AACGAAAATAAAATAAAAAAAAAA"
ok(len(W1) == 24 and primitive(W1), "gap word primitive length 24")
ok(best_euler_count(W1, 12) == 1, "gap word fibre-1 (BEST count 1)")
sp1 = windows(W1, 12)
ok(sum(w.count("T") for w in sp1) == 24, "single-T total count 24")
ok(W1.count("T") == 2 and F(24, 2) == 12, "mean T count 2, h/c = 12 = L")
ok(12 <= F(24, 2) < F(4 * 12, 3), "h/c in accepted band at L=12")

# ==================================================================
# E. Composition numerals
# ==================================================================
scheduled_c = [2 ** 42, 215040000, 215040000, 14 * 10 ** 12,
               2 ** 26 * 52500, 2 ** 4140]
for c in scheduled_c:
    ok(125 * c < 2 ** 4148, "125 c_q < 2^4148")
ok(2 ** 4148 + 1 <= 2 ** 4149, "ceiling step")
ok((4 * 10 ** 9 * 52500) % 3 == 0 and (4 * 10 ** 9 * 52500) // 3 == 7 * 10 ** 13,
   "dispatch (4/3)G/c_B = 7e13")
ok(4 * 10 ** 5 * 10 ** 8 == 4 * 10 ** 13, "dispatch 4G_/c_ = 4e13")
V = F(3307, 3136)
v = F(1)
for L in range(1, 501):
    v *= V
    if L >= 2:
        ok(F(L * L) * v > (F(6 * L, 5) - 1) ** 2, "K >= 6L/5 at L=%d" % L)
for L in [1000, 4000]:
    ok(F(L * L) * V ** L > (F(6 * L, 5) - 1) ** 2, "K >= 6L/5 at L=%d" % L)

print("OK: %d long-read-soundness audit checks passed" % N)
