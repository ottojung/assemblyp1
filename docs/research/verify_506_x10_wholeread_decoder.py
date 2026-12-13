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
      oriented law differs for chiral pairs at h = L; at h = L the
      oriented law separates rotation classes (binary census); the unrotated
      reversal y_0 y_{L-1} ... y_1 fails; unordered profiles and oriented
      k-mer multisets are not reversal-invariant in general.
  [C] the mirror family S_m, T_m (literal words and C positions): membership
      in H_10(L), primitivity, distinct rotation classes, exclusion from H_V
      (multiplicity reading of R1), H_ACAG^bal, NP1-home, A_dag, H_R1 for
      several m, for both S_m and T_m; the A^9 count L-27; certified
      e^5 < 402 < e^7.
  [D] Theorem B (mirror depth L/2): cyclic k-window multisets of S_m and
      T_m agree for every 1 <= k <= 3m and differ at k = 3m + 1; the
      structural 3-C window at k = 3m+1.
  [E] the shared window multiset is reflection-palindromic; Lemma B1
      (exhaustive for L <= 10) and its |A| = 1 count mu(a) = n_C - T2(a).
  [F] separating long-range statistics: the fixed-offset (C,C,C) count at an
      asymmetric offset set differs; arithmetic-progression offset sets
      agree.
  [G] AP-symmetry lemma: the reversal of an AP offset set is itself iff
      3t = 0 or 2t = 0 mod L; the piece-decomposition Boolean identity.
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

# The unrotated reversal y_0 y_{L-1} ... y_1 is not the correct statement.
w = "ACGT"
L = 3
law = read_law(w, L)
lawr = read_law(rev(w), L)
require(any(lawr[y] != law[y[0] + y[:0:-1]] for y in all_reads(L)),
        "[B] h=4 L=3: the unrotated reversal y_0 y_{L-1}...y_1 fails (recorded in Section 7)")

# R-4 examples: unordered profiles and oriented k-mer multisets are not
# reversal-invariant in general.
def profile(w, D):
    c = Counter()
    for x in range(len(w)):
        c[tuple(sorted(w[(x + d) % len(w)] for d in D))] += 1
    return c


y = "AAAAAAACACC"
require(profile(y, (0, 1, 3)) == Counter({("A", "A", "A"): 5, ("A", "A", "C"): 3, ("A", "C", "C"): 3})
        and profile(rev(y), (0, 1, 3)) == Counter({("A", "A", "A"): 4, ("A", "A", "C"): 6, ("C", "C", "C"): 1}),
        "[B] unordered 3-point profile at D={0,1,3} is not reversal-invariant: y=AAAAAAACACC gives {AAA:5, AAC:3, ACC:3}, rev y gives {AAA:4, AAC:6, CCC:1}")
y = "AABC"
require(windows(y, 2) == Counter({"AA": 1, "AB": 1, "BC": 1, "CA": 1})
        and windows(rev(y), 2) == Counter({"AA": 1, "AC": 1, "BA": 1, "CB": 1}),
        "[B] oriented 2-mer multiset is not reversal-invariant: y=AABC gives {AA,AB,BC,CA}, rev y gives {AA,AC,BA,CB}")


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


# Literal words (R-1) and the reversal rotation (R-2).
def literal_S(m):
    return "C" + "A" * (m - 1) + "C" + "A" * (3 * m - 1) + "C" + "A" * (2 * m - 1)


def literal_T(m):
    return "C" + "A" * (m - 1) + "C" + "A" * (2 * m - 1) + "C" + "A" * (3 * m - 1)


for m in (1, 2, 67):
    L = 6 * m
    Sl, Tl = literal_S(m), literal_T(m)
    require(len(Sl) == L and len(Tl) == L,
            f"[C] m={m}: the literal words S_m, T_m have length 6m = {L}")
    require([i for i, ch in enumerate(Sl) if ch == "C"] == [0, m, 4 * m],
            f"[C] m={m}: literal S_m has C at {{0, m, 4m}}")
    require([i for i, ch in enumerate(Tl) if ch == "C"] == [0, m, 3 * m],
            f"[C] m={m}: literal T_m (read from its C at 2m) has C at {{0, m, 3m}}")
    S, T = family(m)
    require(rotations(Tl)[(4 * m) % L] == T,
            f"[C] m={m}: placing the literal T_m back (right rotation by 2m) gives C at {{2m, 3m, 5m}}")
    require(T in rotations(rev(S)),
            f"[C] m={m}: T_m is a rotation of rev S_m")
    require(next(s for s in range(L) if rotations(rev(S))[s] == T) == 3 * m - 1,
            f"[C] m={m}: the rotation is by 3m-1 = {3 * m - 1} (rev S_m has C at L-1-c)")

for m in (67, 68, 71, 100, 200, 334):
    L = 6 * m
    S, T = family(m)
    require(len(S) == L and len(T) == L and L >= 400, f"[C] m={m}: |S| = |T| = L = 6m = {L} >= 400")
    require(primitive(S) and primitive(T),
            f"[C] m={m}: S and T primitive (hence in C_506 at h=L, i.e. H_10)")
    require(canon(S) != canon(T), f"[C] m={m}: [S] != [T]")
    require(Counter(S) == Counter(T) == Counter({"A": L - 3, "C": 3}),
            f"[C] m={m}: both are A^(L-3) C^3 (letter counts identical)")
    require(nonloop_out_mult(S, "A" * 8) == 3 and nonloop_out_mult(T, "A" * 8) == 3,
            f"[C] m={m}: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V (multiplicity reading)")
    sp = windows(S, 9)
    spT = windows(T, 9)
    require(min(sp.values()) >= 2 and min(spT.values()) >= 2,
            f"[C] m={m}: no unique 9-mer in S or T (min count {min(sp.values())} >= 2): not A_dag")
    require(sum(1 for c in sp.values() if c == 3) == 9 and sum(1 for c in spT.values() if c == 3) == 9,
            f"[C] m={m}: exactly 9 junction 9-mer types of count 3 in S and in T")
    require(sp["A" * 9] == L - 27 and spT["A" * 9] == L - 27,
            f"[C] m={m}: A^9 occurs L-27 = {L - 27} times in S and in T")
    require(S.count("G") == 0 and T.count("G") == 0,
            f"[C] m={m}: G-count 0 < ceil(L/8): not H_ACAG^bal")
    ds = {q: d_q(S, q) for q in range(1, m + 1)}
    dsT = {q: d_q(T, q) for q in range(1, m + 1)}
    require(all(d >= 4 for d in ds.values()) and all(d >= 4 for d in dsT.values()),
            f"[C] m={m}: D_q >= 4 for every q <= m (not only divisors), for S and T: not NP1-home")
    require(d_q(S, m) == 4 and all(d_q(S, q) == 6 for q in range(1, m)),
            f"[C] m={m}: D_m = 4 and D_q = 6 for q < m (S)")
    require(d_q(T, m) == 4 and all(d_q(T, q) == 6 for q in range(1, m)),
            f"[C] m={m}: D_m = 4 and D_q = 6 for q < m (T)")
    require(d_q(S, 1) == 6 and d_q(T, 1) == 6, f"[C] m={m}: D_1 = 6 (counts (L-3,3), not (L-1,1))")

N = 40
partial = sum(Fraction(5) ** k / math.factorial(k) for k in range(N + 1))
tail = Fraction(5) ** (N + 1) / math.factorial(N + 1) / (1 - Fraction(5, N + 2))
require(partial + tail < 402,
        "[C] e^5 < 402 certified by a partial sum plus a geometric tail bound, so ln L > 5 for L >= 402")
partial7 = sum(Fraction(7) ** k / math.factorial(k) for k in range(20))
require(partial7 > 402, "[C] e^7 > 402 (positive partial sum), so ln L < 7")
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

# Structural sharpness at k = 3m+1 (R-7): the unique 3-C window has offsets
# {0, 2m, 3m}; the reversed pattern {0, m, 3m} is never a window.
for m in (9, 67, 334, 1000):
    S, _ = family(m)
    L = 6 * m
    k = 3 * m + 1
    doubled = S + S
    w3 = [doubled[s:s + k] for s in range(L)]
    three = [w for w in w3 if w.count("C") == 3]
    require(len(three) == 1 and [i for i, ch in enumerate(three[0]) if ch == "C"] == [0, 2 * m, 3 * m],
            f"[D] m={m}: at k=3m+1 exactly one window contains three C's, with offsets {{0, 2m, 3m}}")
    require(not any([i for i, ch in enumerate(w) if ch == "C"] == [0, m, 3 * m] for w in w3),
            f"[D] m={m}: the reversed pattern {{0, m, 3m}} is not a window, so W_k(S_m) is not reflection-palindromic at k=3m+1")

m = 334
S, T = family(m)
require(windows(S, 3 * m + 1) != windows(T, 3 * m + 1),
        f"[D] m={m}: window multisets differ at k = 3m+1 = {3 * m + 1} (sharp)")
ws = windows(S, 3 * m + 1)
require(ws != Counter({rev(w): c for w, c in ws.items()}),
        f"[D] m={m}: W_k(S) is not reflection-palindromic at k = 3m+1")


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

# Lemma B1 statement (R-6): exhaustive search for a counterexample (L <= 10).
bad = []
for L in range(3, 11):
    for tup in product("AC", repeat=L):
        X = "".join(tup)
        for k in range(1, L + 1):
            ws = windows(X, k)
            if max(w.count("C") for w in ws.elements()) <= 2 and ws != Counter({rev(w): c for w, c in ws.items()}):
                bad.append((X, k))
                break
        if bad and bad[-1][0] == X:
            break
    if bad:
        break
require(not bad,
        "[E] Lemma B1 statement: exhaustive binary words L<=10, every k-window at most two C's => W_k reflection-palindromic (no counterexample)")

# Lemma B1, |A| = 1 case (R-6): mu(a) = n_C - T2(a) exactly.
def c_positions(w):
    return [i for i, ch in enumerate(w) if ch == "C"]


for X in ("CACAAA", "ACCACA", "CCAAAA"):
    L = len(X)
    for k in range(1, L + 1):
        ws = windows(X, k)
        if max(w.count("C") for w in ws.elements()) > 2:
            continue
        P = Counter()
        for c1 in c_positions(X):
            for c2 in c_positions(X):
                if c1 != c2:
                    P[(c2 - c1) % L] += 1
        nC = len(c_positions(X))
        checks = []
        for a in range(k):
            mu = sum(n for w, n in ws.items() if w.count("C") == 1 and w.index("C") == a)
            T2 = sum(P[d] for d in range(1, k - a)) + sum(P[d] for d in range(1, a + 1))
            checks.append(mu == nC - T2)
        require(all(checks), f"[E] Lemma B1 |A|=1 count: X={X} k={k}: mu(a) = n_C - T2(a) for every a")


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
            for t in range(1, len(w)) if 3 * t % len(w) == 0 or 2 * t % len(w) == 0),
        "[G] AP triple profile is reversal-palindromic when 3t = 0 or 2t = 0 mod L (offset set symmetric)")
require(any(not ap_palindromic(w, t)
            for w in ("AACC", "ACGTAC", "AAACGGTA", "ACGT")
            for t in range(1, len(w)) if 3 * t % len(w) != 0 and 2 * t % len(w) != 0),
        "[G] and it can fail when 3t != 0 and 2t != 0 mod L (offset set asymmetric): AP symmetry is not automatic")
require(ap_palindromic("AACC", 2) and ap_palindromic("ACGTAC", 3),
        "[G] the t = L/2 case (2t = 0, 3t != 0 mod L) is reversal-invariant")

# The piece-decomposition Boolean identity used by Corollary B2.
patterns = 0
for inV in (0, 1):
    for inNP1 in (0, 1):
        for inA in (0, 1):
            for inR in (0, 1):
                for inS in (0, 1):
                    H = 1
                    VC = inV or inA or inR
                    COVER = inV or inNP1
                    RES = H and not (COVER or inS or inA)
                    lhs = H and not VC
                    rhs = (RES and not inR) or (inS and not COVER and not (inA or inR)) or (inNP1 and not VC)
                    assert lhs == rhs
                    patterns += 1
require(patterns == 32,
        "[G] H_10 \\ VC = (RES \\ H_R1) u ((SUPERLIN \\ COVER) \\ (A_dag u H_R1)) u (NP1-home \\ VC) for all 32 membership patterns")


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
