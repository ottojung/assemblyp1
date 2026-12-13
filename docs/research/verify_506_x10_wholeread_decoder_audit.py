#!/usr/bin/env python3
"""Exact independent checks for docs/research/x10-wholeread-decoder-audit-506.md (#506).

Standard library and fractions.Fraction only.  Exact integers and Fractions;
no randomness, no floating point in any decision.  This script imports neither
the audited verifier nor any other branch verifier; every check is
re-implemented from the statements in the audited note
docs/research/x10-wholeread-decoder-506.md.

Blocks:
  [A] notation and geometry of S_m, T_m: the literal A-power parse against the
      intended C-position word, the reversal-rotation relation, gap cycles.
  [B] Theorem A (exact Fraction enumeration), Corollary A1 on a toy statistic,
      Lemma A3 and the AP symmetry criterion.
  [C] Lemma B1: exhaustive search for a counterexample (L <= 14), and the
      failure of the note's proof step for the |A| = 1 case, with the corrected
      count formula checked exactly.
  [D] Theorem B1 membership for m = 67, 68, 71, 100, 200, 334 (including
      m = 334, where L = 2004 >= 2000 and NP1-home is non-empty as a class).
  [E] Theorem B2: window-multiset equality for all k <= 3m, difference at
      3m+1, reflection palindromicity, and the structural sharpness witness.
  [F] Theorem C and the AP triple remark.
  [G] the set identity used for the open pieces.
  [H] the exact budget arithmetic and a certified e^5 < 402 < e^7.

A [gap] line records an exact discrepancy between the audited note's text and
the checked fact.  [gap] lines are findings, not failures: every assertion
itself is an exact fact and the script exits 0 only if all pass.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

CHECKS = 0


def ok(condition, message):
    global CHECKS
    if not condition:
        raise AssertionError(message)
    CHECKS += 1
    print(f"[ok] {message}")


def gap(message):
    print(f"[gap] {message}")


ALPHA = "ACGT"


# ---------------------------------------------------------------- words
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
    """Multiset of cyclic length-k windows (as strings)."""
    L = len(w)
    w2 = w + w
    c = Counter()
    for s in range(L):
        c[w2[s:s + k]] += 1
    return c


def rev(w):
    return w[::-1]


def reflection_palindromic(counter):
    return counter == Counter({w[::-1]: n for w, n in counter.items()})


def intended_family(m):
    """The family the note's proofs and verifier actually use: C at the stated positions."""
    L = 6 * m
    S = ["A"] * L
    T = ["A"] * L
    for p in (0, m, 4 * m):
        S[p] = "C"
    for p in (2 * m, 3 * m, 5 * m):
        T[p] = "C"
    return "".join(S), "".join(T)


def displayed_word(m, gaps):
    """Literal parse of C A^g1 C A^g2 C A^g3 (the displayed formula)."""
    w = "C"
    for g in gaps[:-1]:
        w += "A" * g + "C"
    w += "A" * gaps[-1]
    return w


def c_positions(w):
    return [i for i, c in enumerate(w) if c == "C"]


def d_q(w, q):
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + q) % L])


# ---------------------------------------------------------------- [A]
print("# [A] notation and geometry of S_m, T_m")
for m in (1, 2, 67):
    S_lit = displayed_word(m, (m, 3 * m, 2 * m))
    T_lit = displayed_word(m, (2 * m, m, 3 * m))
    ok(len(S_lit) == 6 * m + 3 and len(T_lit) == 6 * m + 3,
       f"[A] m={m}: the literal parse of C A^m C A^(3m) C A^(2m) has length 6m+3 = {6*m+3}, not L = 6m = {6*m}")
    gap(f"m={m}: the note writes 'L = 6m' but the displayed word has length {6*m+3} (non-literal A-power notation, as in the SUPERLIN note)")
    ok(c_positions(S_lit) == [0, m + 1, 4 * m + 2],
       f"[A] m={m}: literal C positions of S_m are {{0, m+1, 4m+2}} = {c_positions(S_lit)}, not the note's {{0, m, 4m}}")
    S, T = intended_family(m)
    ok(len(S) == len(T) == 6 * m and c_positions(S) == [0, m, 4 * m] and c_positions(T) == [2 * m, 3 * m, 5 * m],
       f"[A] m={m}: the intended word (C at the stated positions) has length L = 6m = {6*m} and C positions {{0,m,4m}}, {{2m,3m,5m}}")
    ok(T in rotations(rev(S)),
       f"[A] m={m}: T_m is a rotation of rev S_m (intended reading)")
    shift = next(s for s in range(len(S)) if rotations(rev(S))[s] == T)
    ok(shift == 3 * m - 1,
       f"[A] m={m}: the rotation is by 3m-1 = {3*m-1} (rev S has C at L-1-c = {sorted(6*m-1-c for c in (0,m,4*m))})")
    note_claim = sorted({(6 * m - c) % (6 * m) for c in (0, m, 4 * m)})
    gap(f"m={m}: the note computes rev S_m's C positions as L-c = {note_claim} and rotates by 3m; the correct positions are L-1-c = {sorted(6*m-1-c for c in (0,m,4*m))} and the rotation is 3m-1")
    ok(T_lit not in rotations(rev(S_lit)),
       f"[A] m={m}: under the literal reading T_m is NOT a rotation of rev S_m (the mirror claim fails without the notation repair)")

S67, T67 = intended_family(67)
ok(c_positions(S67) == [0, 67, 268] and c_positions(T67) == [134, 201, 335],
   "[A] m=67: intended S_67, T_67 are exactly the SUPERLIN pair C at {0,67,268} / {134,201,335}")

# C-gap cycle and pairwise distances
for m in (1, 2, 67):
    S, T = intended_family(m)
    cs = c_positions(S)
    gaps = [(cs[(i + 1) % 3] - cs[i]) % (6 * m) for i in range(3)]
    ok(gaps == [m, 3 * m, 2 * m], f"[A] m={m}: S_m C-gap cycle is (m, 3m, 2m)")
    cs = c_positions(T)
    gaps = [(cs[(i + 1) % 3] - cs[i]) % (6 * m) for i in range(3)]
    ok(gaps == [m, 2 * m, 3 * m], f"[A] m={m}: T_m C-gap cycle is (m, 2m, 3m)")
    def pairdist(w):
        c = sorted(c_positions(w))
        L = len(w)
        return sorted((c[j] - c[i]) % L for i in range(3) for j in range(i + 1, 3)) + sorted((c[i] - c[j]) % L for i in range(3) for j in range(i + 1, 3))
    ok(sorted(x for x in pairdist(S) if x <= 3 * m) == sorted(x for x in pairdist(T) if x <= 3 * m),
       f"[A] m={m}: pairwise C-distance multiset {{m, 2m, 3m, 3m, 4m, 5m}} is the same for S and T")
    ok(sorted({(-d) % (6 * m) for d in (0, m, 4 * m)}) != [0, m, 4 * m],
       f"[A] m={m}: the offset set {{0, m, 4m}} is asymmetric (its negation is {{0, 2m, 5m}})")

# ---------------------------------------------------------------- [B]
print("# [B] Theorem A: q_{rev S}(y) = q_S(rev y), exact Fractions")
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60)) for a in ALPHA for b in ALPHA}


def read_law(w, L):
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


for (w, L) in [("AC", 3), ("ACG", 2), ("ACGT", 3), ("AACG", 3), ("ACGT", 4), ("ACGTA", 5), ("AAAAC", 4)]:
    law = read_law(w, L)
    lawr = read_law(rev(w), L)
    reads = ["".join(t) for t in product(ALPHA, repeat=L)]
    ok(all(lawr[y] == law[rev(y)] for y in reads) and sum(law.values()) == 1,
       f"[B] h={len(w)} L={L}: q_rev(S)(y) = q_S(rev y) for all 4^{L} reads (exact Fractions)")

# Corollary A1 on a toy: a reversal-invariant statistic has the same law.
def toy_distribution(w, L, n):
    reads = ["".join(t) for t in product(ALPHA, repeat=L)]
    law = read_law(w, L)
    dist = Counter()
    for tup in product(reads, repeat=n):
        p = Fraction(1)
        for y in tup:
            p *= law[y]
        # reversal-invariant statistic: sorted multiset of each read up to reversal
        stat = tuple(sorted(tuple(sorted(y, key=str)) for y in tup))
        dist[stat] += p
    return dist


for (w, L, n) in [("ACG", 2, 2), ("AACG", 2, 2)]:
    ok(toy_distribution(w, L, n) == toy_distribution(rev(w), L, n),
       f"[B] h={len(w)} L={L} n={n}: a reversal-invariant statistic has the same exact distribution under S and rev S (Corollary A1)")

# Lemma A3: cnt_{D,a}(rev y) = cnt_{-D,a}(y)
def cnt(w, D, letters):
    L = len(w)
    return sum(1 for x in range(L) if all(w[(x + d) % L] == a for d, a in zip(D, letters)))


for w in ("AACC", "ACGTAC", "AAACGGTA"):
    L = len(w)
    for D in [(0, 1, 3), (0, 2, 4), (1, 2)]:
        letters = "".join("ACGT"[i % 4] for i in range(len(D)))
        ok(cnt(rev(w), D, letters) == cnt(w, tuple(-d for d in D), letters),
           f"[B] Lemma A3: cnt_(D,a)(rev y) = cnt_(-D,a)(y) for y={w}, D={D}")

# AP offset set is symmetric iff 3t = 0 mod L
for L in (6, 8, 9, 11):
    for t in range(1, L):
        D = (0, t, 2 * t)
        symmetric = sorted({(-d) % L for d in D}) == sorted({d % L for d in D})
        ok(symmetric == (3 * t % L == 0 or 2 * t % L == 0),
           f"[B] L={L} t={t}: AP offset set {{0,t,2t}} equals its negation iff 3t = 0 or 2t = 0 mod L")
        if 2 * t % L == 0 and 3 * t % L != 0:
            gap(f"L={L} t={t}: the note's Lemma A3 says D = -D iff 3t = 0, but (0,t,2t) = (0,-t,-2t) also when 2t = 0 mod L")

# chiral pair at h = L, and the h = L census of Lemma 2.2
for w in ("ACGT", "AACG", "AAAACG"):
    L = len(w)
    ok(canon(w) != canon(rev(w)) and read_law(w, L) != read_law(rev(w), L),
       f"[B] L={L} S={w}: chiral pair has q_S != q_rev(S) (orientation is informative)")
for L in (3, 4, 5):
    laws = {}
    for tup in product("AC", repeat=L):
        w = "".join(tup)
        if not primitive(w):
            continue
        laws.setdefault(tuple(sorted(read_law(w, L).items())), set()).add(canon(w))
    ok(all(len(g) == 1 for g in laws.values()),
       f"[B] L={L}: at h=L equality of oriented read laws iff same rotation class (binary census, exact)")

# ---------------------------------------------------------------- [C]
print("# [C] Lemma B1")
bad = []
for L in range(3, 15):
    for tup in product("AC", repeat=L):
        X = "".join(tup)
        for k in range(1, L + 1):
            ws = windows(X, k)
            if max(sum(1 for ch in w if ch == "C") for w in ws) <= 2 and not reflection_palindromic(ws):
                bad.append((X, k))
                break
        if bad and bad[-1][0] == X:
            break
ok(not bad, "[C] Lemma B1 statement: exhaustive binary words L<=14, every k-window at most two C's => W_k reflection-palindromic (no counterexample)")
X = "CACAAA"
k = 4
cs = c_positions(X)
offsets = [(c2 - cs[0]) % len(X) for c2 in cs[1:]]
ok(offsets == [2] and sorted({2, (-2) % len(X)}) != sorted(offsets),
   f"[C] the proof's |A|=1 step is false as written: for X={X}, k={k}, the other C from C at 0 is at offset {offsets}, not at +-d for one d")
gap("Lemma B1 is true but the note's proof of the |A|=1 case is invalid; a correct argument: mu(a) = n_C - T2(a) with T2(a) = sum_{d<=k-1-a} P_d + sum_{d<=a} P_d, symmetric in a <-> k-1-a")
# check the corrected formula on an example
for X in ("CACAAA", "ACCACA", "CCAAAA"):
    L = len(X)
    for k in range(1, L + 1):
        ws = windows(X, k)
        if max(sum(1 for ch in w if ch == "C") for w in ws) > 2:
            continue
        P = Counter()
        for c1 in c_positions(X):
            for c2 in c_positions(X):
                if c1 != c2:
                    P[(c2 - c1) % L] += 1
        nC = len(c_positions(X))
        for a in range(k):
            mu = sum(n for w, n in ws.items() if sum(1 for ch in w if ch == "C") == 1 and w.index("C") == a)
            T2 = sum(P[d] for d in range(1, k - a)) + sum(P[d] for d in range(1, a + 1))
            ok(mu == nC - T2, f"[C] corrected |A|=1 count for X={X} k={k} a={a}: mu(a) = n_C - T2(a)")

# ---------------------------------------------------------------- [D]
print("# [D] Theorem B1 membership")
def nonloop_out_mult(w, vertex):
    out = Counter()
    for e, mult in windows(w, 9).items():
        v, nxt = e[:8], e[1:]
        if v != nxt:
            out[v] += mult
    return out[vertex]


def nine(w):
    return windows(w, 9)


for m in (67, 68, 71, 100, 200, 334):
    L = 6 * m
    S, T = intended_family(m)
    ok(len(S) == L and primitive(S) and primitive(T),
       f"[D] m={m}: |S| = |T| = L = {L}, both primitive, hence in C_506 at h=L (Lemma 2.1) and in H_10")
    ok(canon(S) != canon(T), f"[D] m={m}: [S] != [T]")
    ok(Counter(S) == Counter(T) == Counter({"A": L - 3, "C": 3}), f"[D] m={m}: letter counts A^(L-3) C^3 identical")
    ok(nonloop_out_mult(S, "A" * 8) == 3 and nonloop_out_mult(T, "A" * 8) == 3,
       f"[D] m={m}: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V")
    sp = nine(S)
    ok(min(sp.values()) >= 2 and sum(1 for c in sp.values() if c == 3) == 9,
       f"[D] m={m}: no unique 9-mer, exactly 9 junction types of count 3: not A_dag")
    a9 = sp["A" * 9]
    ok(a9 == L - 27, f"[D] m={m}: A^9 occurs L-27 = {L-27} times")
    gap(f"m={m}: the note says A^9 occurs L-9 = {L-9} times; exact count is L-27 = {a9}")
    ok(S.count("G") == 0 and T.count("G") == 0, f"[D] m={m}: G-count 0: not H_ACAG^bal")
    ds = {q: d_q(S, q) for q in range(1, m + 1)}
    ok(all(d >= 4 for d in ds.values()),
       f"[D] m={m}: D_q >= 4 for every q <= m (not only divisors), so no NP1-home period p <= sqrt(L/ln L)")
    ok(d_q(S, m) == 4 and all(d_q(S, q) == 6 for q in range(1, m)),
       f"[D] m={m}: D_m = 4 and D_q = 6 for q < m (exact)")

# m = 334 has L = 2004 >= 2000, so NP1-home is non-empty as a class
m = 334
L = 6 * m
ok(L >= 2000, "[D] m=334: L = 2004 >= 2000, so the NP1-home regime applies and the NP1 step is required there")

# full spectrum separates the classes, and the 9-mer vectors agree
for m in (67, 334):
    S, T = intended_family(m)
    L = 6 * m
    ok(windows(S, L) != windows(T, L), f"[D] m={m}: W_L(S) != W_L(T) (full rotation content)")
    ok(windows(S, 9) == windows(T, 9), f"[D] m={m}: the 9-mer count vectors agree (tag-8/tag-12/anchor front end is blind)")

# ---------------------------------------------------------------- [E]
print("# [E] Theorem B2 mirror depth")
for m in list(range(1, 13)) + [30, 67]:
    S, T = intended_family(m)
    L = 6 * m
    eq = all(windows(S, k) == windows(T, k) for k in range(1, 3 * m + 1))
    pal = all(reflection_palindromic(windows(S, k)) for k in range(1, 3 * m + 1))
    ok(eq and pal, f"[E] m={m}: W_k(S) = W_k(T) and W_k(S) is reflection-palindromic for every k = 1..3m = {3*m}")
    ok(windows(S, 3 * m + 1) != windows(T, 3 * m + 1),
       f"[E] m={m}: W_k differs at k = 3m+1 = {3*m+1}")

# structural sharpness at k = 3m+1 for larger m
for m in (9, 67, 334, 1000):
    S, _ = intended_family(m)
    L = 6 * m
    k = 3 * m + 1
    doubled = S + S
    w3 = [doubled[s:s + k] for s in range(L)]
    three = [w for w in w3 if w.count("C") == 3]
    ok(len(three) == 1 and [i for i, ch in enumerate(three[0]) if ch == "C"] == [0, 2 * m, 3 * m],
       f"[E] m={m}: at k=3m+1 exactly one window contains three C's, with offsets {{0, 2m, 3m}}")
    ok(not any([i for i, ch in enumerate(w) if ch == "C"] == [0, m, 3 * m] for w in w3),
       f"[E] m={m}: the reversed pattern {{0, m, 3m}} is not a window, so W_k(S) is not reflection-palindromic at k=3m+1")

# large m, selected k
for m in (334,):
    S, T = intended_family(m)
    for k in (1, m, 2 * m, 3 * m):
        ok(windows(S, k) == windows(T, k), f"[E] m={m}: W_k(S) = W_k(T) at k={k}")
    ok(windows(S, 3 * m + 1) != windows(T, 3 * m + 1), f"[E] m={m}: W_k differs at k=3m+1")

# the Lemma B1 hypothesis and the arc claim used in the Theorem B2 proof
for m in (1, 5, 67):
    S, _ = intended_family(m)
    L = 6 * m
    ok(all(max(sum(1 for ch in w if ch == "C") for w in windows(S, k).elements()) <= 2 for k in range(1, 3 * m + 1)),
       f"[E] m={m}: every k-window (k <= 3m) of S has at most two C's (Lemma B1 hypothesis)")
    ok(all(any(S[(s + j) % L] == "C" for j in range(3 * m)) for s in range(L)),
       f"[E] m={m}: every arc of 3m consecutive positions contains a C (max open C-gap <= 3m-1)")

# ---------------------------------------------------------------- [F]
print("# [F] Theorem C and the AP remark")
def offset_count(w, offsets, letters):
    L = len(w)
    return sum(1 for x in range(L) if all(w[(x + d) % L] == a for d, a in zip(offsets, letters)))


for m in (9, 67, 334):
    S, T = intended_family(m)
    ok(offset_count(S, (0, m, 4 * m), "CCC") == 1 and offset_count(T, (0, m, 4 * m), "CCC") == 0,
       f"[F] m={m}: (C,C,C) at offsets (0,m,4m) is 1 for S and 0 for T (O(nL) separation)")

# AP triple profiles agree on the pair (the note's [F] remark)
def triple(w, t):
    Lw = len(w)
    c = Counter()
    for x in range(Lw):
        c[(w[x], w[(x + t) % Lw], w[(x + 2 * t) % Lw])] += 1
    return c


m = 67
S, T = intended_family(m)
for t in (m, 2 * m, 3 * m, 150):
    ok(triple(S, t) == triple(T, t), f"[F] m=67 AP offsets (0,t,2t), t={t}: triple profile agrees")

# ---------------------------------------------------------------- [G]
print("# [G] the set identity used for the open pieces")
count = 0
for inV in (0, 1):
    for inNP1 in (0, 1):
        for inA in (0, 1):
            for inR in (0, 1):
                for inS in (0, 1):
                    H = 1  # the identity is on H_10; V, NP1, A, R, S are subsets of H
                    VC = inV or inA or inR
                    COVER = inV or inNP1
                    RES = H and not (COVER or inS or inA)
                    lhs = H and not VC
                    rhs = (RES and not inR) or (inS and not COVER and not (inA or inR)) or (inNP1 and not VC)
                    assert lhs == rhs
                    count += 1
ok(count == 32, "[G] H_10 \\ VC = (RES \\ H_R1) u ((SUPERLIN \\ COVER) \\ (A_dag u H_R1)) u (NP1-home \\ VC) for all 32 membership patterns")

# ---------------------------------------------------------------- [H]
print("# [H] budget arithmetic")
m = 67
L = 6 * m
k = 3 * m + 1
u = 3
ok(4 ** k > 14000 * L * L * (u + 7), f"[H] 4^(3m+1) = 4^{k} > 14000 L^2 (u + 7) > 14000 L^2 (u + ln L) (exact integers)")
ok(4 ** 9 <= 14000 * L * L * u, f"[H] 4^9 <= 14000 L^2 u at L = {L}, u = {u}")

# e^5 < 402 needs an upper bound, not only a partial sum
N = 40
partial = sum(Fraction(5) ** k / __import__("math").factorial(k) for k in range(N + 1))
tail = Fraction(5) ** (N + 1) / __import__("math").factorial(N + 1) / (1 - Fraction(5, N + 2))
ok(partial + tail < 402, "[H] e^5 < 402 certified by a partial sum plus a geometric tail bound (so ln 402 > 5)")
partial7 = sum(Fraction(7) ** k / __import__("math").factorial(k) for k in range(20))
ok(partial7 > 402, "[H] e^7 > 402 (positive partial sum), so ln 402 < 7 (used for u+7 > u+ln L)")
gap("the note's verifier [C] checks only the 40-term partial sum e5 < 402 with 'tail positive'; that does not imply e^5 < 402 (a tail bound is needed, supplied here)")

print(f"OK: {CHECKS} independent audit checks passed")
