#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-wholeread-decoder-506.md (#506, X10' whole-read).

Standard library and fractions.Fraction only.  Every decision uses exact
integers or Fractions; there is no randomness and no floating point in any
decision.  The checks are finite evidence for the displayed instances; the
all-parameter statements are the proofs in the note.

Blocks:
  [A] channel algebra: K M = I, lambda = 14/15, alpha = 59/56.
  [B] Theorem A (reversal symmetry of the read law), exact enumeration:
      q_{refl S}(y) = q_S(refl y) for every read y at several (h, L); the
      oriented law differs for chiral pairs at h = L; and at h = L the
      oriented law separates rotation classes (binary census).
  [C] the mirror family S_m, T_m: membership in H_10(L), primitivity,
      distinct rotation classes, exclusion from H_V, H_ACAG^bal,
      NP1-home, A_dag, H_R1 for several m.
  [D] Theorem B (mirror depth L/2): cyclic k-window multisets of S_m and
      T_m agree for every 1 <= k <= 3m and differ at k = 3m + 1.
  [E] the shared window multiset is reflection-palindromic.
  [F] separating long-range statistics: the fixed-offset (C,C,C) count at an
      asymmetric offset set differs; arithmetic-progression offset sets
      agree.
  [G] AP-symmetry lemma: the reversal of an AP offset set is itself.
  [H] output-size bookkeeping: 4^(3m+1) exceeds the O(nL) budget at the
      yardstick n = C L (u + ln L).
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import math

CHECKS = 0


def ok(msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)
    ok(msg)


ALPHA = "ACGT"


def rotations(w):
    L = len(w)
    return [w[s:] + w[:s] for s in range(L)]


def canon(w):
    return min(rotations(w))


def divisors(n):
    out = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            if d != n // d:
                out.append(n // d)
        d += 1
    return sorted(out)


def primitive(w):
    L = len(w)
    return all(any(w[i] != w[(i + d) % L] for i in range(L)) for d in divisors(L) if d < L)


def windows(w, k):
    """Multiset of cyclic length-k windows (oriented strings)."""
    L = len(w)
    c = Counter()
    for s in range(L):
        c["".join(w[(s + j) % L] for j in range(k))] += 1
    return c


def rev(w):
    """Plain reversal (the read reversal of Theorem A)."""
    return w[::-1]


def refl_word(w):
    """S_{-i}: a rotation of rev(w); q depends only on the rotation class."""
    return w[0] + w[:0:-1]


# ----------------------------------------------------------------------
# [A] channel algebra
# ----------------------------------------------------------------------
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60)) for a in ALPHA for b in ALPHA}
M = {(a, b): (Fraction(59, 56) if a == b else Fraction(-1, 56)) for a in ALPHA for b in ALPHA}
lam = 1 - Fraction(4, 3) * Fraction(1, 20)

require(all(sum(K[(w, y)] * M[(y, v)] for y in ALPHA) == (1 if w == v else 0)
            for w in ALPHA for v in ALPHA), "[A] K M = I (exact Fractions)")
require(lam == Fraction(14, 15), "[A] lambda = 1 - (4/3)(1/20) = 14/15")
require(M[("A", "A")] == Fraction(59, 56), "[A] alpha = 59/56")


# ----------------------------------------------------------------------
# [B] Theorem A: reversal symmetry of the read law, exact enumeration
# ----------------------------------------------------------------------
def read_law(w, L):
    """Exact q_w(y) for every length-L read y over ALPHA (h = len(w))."""
    h = len(w)
    law = {}
    for tup in product(ALPHA, repeat=L):
        y = "".join(tup)
        tot = Fraction(0)
        for s in range(h):
            p = Fraction(1)
            for j in range(L):
                p *= K[(w[(s + j) % h], y[j])]
            tot += p
        law[y] = tot / h
    return law


def all_reads(L):
    return ["".join(t) for t in product(ALPHA, repeat=L)]


for (w, L) in [("AC", 2), ("AAC", 2), ("ACGT", 3), ("AACG", 3), ("ACGTA", 4),
               ("AAAAC", 4), ("ACGTA", 5)]:
    law = read_law(w, L)
    lawr = read_law(rev(w), L)
    require(all(lawr[y] == law[rev(y)] for y in all_reads(L)),
            f"[B] h={len(w)} L={L}: q_rev(S)(y) = q_S(rev y) for all 4^{L} reads (exact)")
    require(sum(law.values()) == 1, f"[B] h={len(w)} L={L}: q_S is a probability law")

for (w, L) in [("ACGT", 4), ("AACG", 4), ("AACGT", 5), ("AAAACG", 6)]:
    if canon(w) == canon(rev(w)):
        continue
    require(read_law(w, L) != read_law(rev(w), L),
            f"[B] L={L} S={w}: chiral pair has q_S != q_rev(S) (orientation is informative)")

for L in (3, 4, 5):
    laws = {}
    for tup in product("AC", repeat=L):
        w = "".join(tup)
        if not primitive(w):
            continue
        laws.setdefault(tuple(sorted(read_law(w, L).items())), set()).add(canon(w))
    require(all(len(group) == 1 for group in laws.values()),
            f"[B] L={L}: at h=L equality of oriented read laws iff same rotation class (binary census, exact)")


# ----------------------------------------------------------------------
# [C] the mirror family
# ----------------------------------------------------------------------
def family(m):
    L = 6 * m
    S = ["A"] * L
    for p in (0, m, 4 * m):
        S[p] = "C"
    T = ["A"] * L
    for p in (2 * m, 3 * m, 5 * m):
        T[p] = "C"
    return "".join(S), "".join(T)


def nonloop_out_mult(w, vertex):
    out = Counter()
    for e, mult in windows(w, 9).items():
        v, nxt = e[:8], e[1:]
        if v != nxt:
            out[v] += mult
    return out[vertex]


def d_q(w, q):
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + q) % L])


for m in (67, 68, 100, 200):
    L = 6 * m
    S, T = family(m)
    require(len(S) == L and len(T) == L and L >= 400, f"[C] m={m}: |S| = |T| = L = 6m = {L} >= 400")
    require(primitive(S) and primitive(T),
            f"[C] m={m}: S and T primitive (hence in C_506 at h=L, i.e. H_10)")
    require(canon(S) != canon(T), f"[C] m={m}: [S] != [T]")
    require(Counter(S) == Counter(T) == Counter({"A": L - 3, "C": 3}),
            f"[C] m={m}: both are A^(L-3) C^3 (letter counts identical)")
    require(nonloop_out_mult(S, "A" * 8) == 3 and nonloop_out_mult(T, "A" * 8) == 3,
            f"[C] m={m}: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V")
    sp = windows(S, 9)
    require(min(sp.values()) >= 2,
            f"[C] m={m}: no unique 9-mer (min count {min(sp.values())} >= 2): not A_dag")
    require(sum(1 for c in sp.values() if c == 3) == 9, f"[C] m={m}: exactly 9 junction 9-mer types of count 3")
    require(S.count("G") == 0 and T.count("G") == 0,
            f"[C] m={m}: G-count 0 < ceil(L/8): not H_ACAG^bal")
    ds = {q: d_q(S, q) for q in divisors(L) if q <= m}
    require(all(d >= 4 for d in ds.values()),
            f"[C] m={m}: D_q >= 4 for every divisor q <= m (all q <= sqrt(L/ln L)): not NP1-home")
    require(d_q(S, 1) == 6 and d_q(T, 1) == 6, f"[C] m={m}: D_1 = 6 (counts (L-3,3), not (L-1,1))")

e5 = sum(Fraction(5) ** k / math.factorial(k) for k in range(40))
require(e5 < 402, "[C] e^5 < 402 (exact partial sum; tail positive), so ln L > 5 for L >= 402")
require(all(6 * m <= 5 * m * m for m in (2, 3, 67)),
        "[C] q^2 < L/5 = 6m/5 <= m^2, so q <= sqrt(L/lnL) implies q < m (exact)")


# ----------------------------------------------------------------------
# [D] mirror depth
# ----------------------------------------------------------------------
for m in (9, 30, 67):
    S, T = family(m)
    L = 6 * m
    require(all(windows(S, k) == windows(T, k) for k in range(1, 3 * m + 1)),
            f"[D] m={m}: cyclic window multisets agree for every k = 1..3m = {3 * m}")
    require(windows(S, 3 * m + 1) != windows(T, 3 * m + 1),
            f"[D] m={m}: window multisets differ at k = 3m+1 = {3 * m + 1} (sharp)")
    require(windows(S, L) != windows(T, L), f"[D] m={m}: differ at k = L (full rotation content)")


# ----------------------------------------------------------------------
# [E] reflection-palindromic window multisets
# ----------------------------------------------------------------------
m = 67
S, T = family(m)
for k in (1, 50, 100, 201, 202):
    if k <= 3 * m:
        ws = windows(S, k)
        require(ws == Counter({rev(w): c for w, c in ws.items()}),
                f"[E] m={m} k={k}: W_k(S) is reflection-palindromic, so W_k(T) = W_k(S)")


# ----------------------------------------------------------------------
# [F] separating long-range statistics
# ----------------------------------------------------------------------
def offset_count(w, offsets, letters):
    L = len(w)
    return sum(1 for x in range(L) if all(w[(x + d) % L] == a for d, a in zip(offsets, letters)))


m = 67
S, T = family(m)
L = 6 * m
require(offset_count(S, (0, m, 4 * m), "CCC") == 1 and offset_count(T, (0, m, 4 * m), "CCC") == 0,
        "[F] (C,C,C) at asymmetric offsets (0, m, 4m) separates the pair: 1 vs 0")


def triple(w, t):
    Lw = len(w)
    c = Counter()
    for x in range(Lw):
        c[(w[x], w[(x + t) % Lw], w[(x + 2 * t) % Lw])] += 1
    return c


for t in (m, 2 * m, 3 * m, 150):
    require(triple(S, t) == triple(T, t), f"[F] AP offsets (0, t, 2t), t={t}: triple profile agrees")


# ----------------------------------------------------------------------
# [G] AP-symmetry lemma: the reversal of {0, t, 2t} is itself
# ----------------------------------------------------------------------
def ap_palindromic(w, t):
    Lw = len(w)
    c = Counter()
    for x in range(Lw):
        c[(w[x], w[(x + t) % Lw], w[(x + 2 * t) % Lw])] += 1
    return c == Counter({(c3, c2, c1): n for (c1, c2, c3), n in c.items()})


require(all(ap_palindromic(w, t)
            for w in ("AACC", "ACGTAC", "AAACGGTA", "ACGT")
            for t in range(1, len(w)) if 3 * t % len(w) == 0),
        "[G] AP triple profile is reversal-palindromic when 3t = 0 mod L (offset set symmetric)")
require(any(not ap_palindromic(w, t)
            for w in ("AACC", "ACGTAC", "AAACGGTA", "ACGT")
            for t in range(1, len(w)) if 3 * t % len(w) != 0),
        "[G] and it can fail when 3t != 0 mod L (offset set asymmetric): AP symmetry is not automatic")


# ----------------------------------------------------------------------
# [H] output-size bookkeeping
# ----------------------------------------------------------------------
m = 67
L = 6 * m
k = 3 * m + 1
u = 3
require(4 ** k > 14000 * L * L * (u + 7), f"[H] 4^(3m+1) = 4^{k} > 14000 L^2 (u+ln L) budget (exact integers)")
require(4 ** 9 <= 14000 * 402 ** 2 * 3,
        "[H] 4^9 <= 14000 L^2 u at L = 402, u = 3 (the (I-FE) order fits the yardstick budget)")


print(f"OK: all x10-wholeread checks passed ({CHECKS} checks)")
