#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-whole-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O4, E22, first piece RES \\ H_R1).

This is a fresh implementation written from the definitions in the note and
the literal read law.  It shares no code with the packet verifier
verify_506_x10_o4_whole.py (which it only reruns as a black box).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.  Every failure is fatal and the total
check count is asserted per mode.

Blocks:
[A] channel constants, exact inverse (Gauss-Jordan), eigen-structure;
[B] the piece word S at L = 2000, recomputed from the run structure;
[C] the exact false-match weight FW(S, A^9 T), by a window histogram and by
    literal enumeration of the read law on small words;
[D] the multiplicity criterion on exhaustive small instances;
[E] the expected score, by literal enumeration of the read law (n reads,
    truth length h) and the exhaustive one-read max-score instance;
[F] exact spectrum-inversion amplification;
[G] classification examples;
[H] whole-statement pins of the note, with statement-level mutations;
[I] scope, labels and the tag registry;
[J] the O4 gap-map entry and the E22 label;
[K] rerun of the packet verifier, and (--target-mutations) a mutation
    campaign against it.

Usage: python3 verify_506_x10_o4_whole_audit.py [--long]
       [--target-mutations]
"""

import re
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-whole-506.md"
GAP = HERE / "m2-gap-map-506.md"
PACKET = HERE / "verify_506_x10_o4_whole.py"

LONG = "--long" in sys.argv
TARGET_MUTATIONS = "--target-mutations" in sys.argv

CHECKS = 0
LETTERS = "ACGT"


def eq(name, got, want):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise SystemExit("FAIL %s: got %r want %r" % (name, got, want))


def ok(name, cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL %s" % name)


# --------------------------------------------------------------- own words
def cyclic(w, k):
    n = len(w)
    return ["".join(w[(i + j) % n] for j in range(k)) for i in range(n)]


def prefix_function(w):
    pi = [0] * len(w)
    for i in range(1, len(w)):
        j = pi[i - 1]
        while j and w[i] != w[j]:
            j = pi[j - 1]
        if w[i] == w[j]:
            j += 1
        pi[i] = j
    return pi


def least_period(w):
    """Least period via the KMP border, then the divisor convention."""
    n = len(w)
    p = n - prefix_function(w)[-1] if n else 0
    if n % p == 0:
        return p
    return n


def primitive(w):
    n = len(w)
    if n == 0:
        return False
    p = n - prefix_function(w)[-1]
    return p == n or n % p != 0


def divisors(n):
    out = set()
    d = 1
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            out.add(n // d)
        d += 1
    return sorted(out)


def runs(w):
    out = []
    i = 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        out.append((w[i], j - i))
        i = j
    return out


def pair_count(w, d, a, c):
    n = len(w)
    return sum(1 for i in range(n) if w[i] == a and w[(i + d) % n] == c)


def defect(w, q):
    n = len(w)
    return sum(1 for i in range(n) if w[i] != w[(i + q) % n])


# --------------------------------------------------------------- read law
DIAG = Fraction(19, 20)
OFF = Fraction(1, 60)


def kfac(a, b):
    return DIAG if a == b else OFF


def kernel():
    return [[kfac(a, b) for b in LETTERS] for a in LETTERS]


def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y)))
             for j in range(len(Y[0]))] for i in range(len(X))]


def invert(A):
    """Exact Gauss-Jordan inverse (no closed formula)."""
    n = len(A)
    aug = [list(row) + [Fraction(int(i == j)) for j in range(n)]
           for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [x / p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    return [[A[i // rb][j // cb] * B[i % rb][j % cb]
             for j in range(ca * cb)] for i in range(ra * rb)]


# --------------------------------------------------------------- block [A]
def block_channel():
    K = kernel()
    for row in K:
        eq("K row sums to 1", sum(row), Fraction(1))
    alpha, beta = Fraction(1, 60), Fraction(14, 15)
    eq("alpha + beta = diagonal", alpha + beta, DIAG)
    eq("4 alpha + beta = 1", 4 * alpha + beta, Fraction(1))
    M = invert(K)
    eq("M K = I", matmul(M, K),
       [[Fraction(int(i == j)) for j in range(4)] for i in range(4)])
    for i in range(4):
        for j in range(4):
            want = ((Fraction(1) if i == j else Fraction(0)) - alpha) / beta
            eq("inverse formula", M[i][j], want)
    eq("M is symmetric", M, [list(r) for r in zip(*M)])
    eq("M 1 = 1", matvec(M, [1, 1, 1, 1]), [Fraction(1)] * 4)
    for a in range(4):
        for b in range(a + 1, 4):
            v = [Fraction(int(i == a) - int(i == b)) for i in range(4)]
            eq("M v = 15/14 v", matvec(M, v), [Fraction(15, 14) * x for x in v])
    eq("row sum of squares of M", sum(x * x for x in M[0]), Fraction(871, 784))
    # tensor amplification: on w (x) w' with both sum-zero the eigenvalue is
    # (15/14)^2; the spectrum of M is {1, 15/14 (x3)} so the k-fold maximum
    # is (15/14)^k.
    M2 = kron(M, M)
    w = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    v = [w[i] * w[j] for i in range(4) for j in range(4)]
    eq("M2 w(x)w = (15/14)^2 w(x)w", matvec(M2, v),
       [Fraction(15, 14) ** 2 * x for x in v])
    for k in (1, 2, 3):
        eq("k-fold spectral maximum", max(Fraction(15, 14) ** j for j in range(k + 1)),
            Fraction(15, 14) ** k)


# --------------------------------------------------------------- block [B]
def make_word(L, cpos, gpos):
    slot = {p: "C" for p in cpos}
    slot.update({p: "G" for p in gpos})
    return "".join(slot.get(i, "A") for i in range(L))


def make_S():
    return make_word(2000, [0, 100, 400, 600], [50, 150, 450, 650])


def r1mult(w):
    m9 = Counter(cyclic(w, 9))
    m10 = Counter(cyclic(w, 10))
    worst, witness = 0, None
    for e in m9:
        succ = Counter()
        for U, c in m10.items():
            if U[:9] == e:
                succ[U[9]] += c
        nonloop = sum(c for x, c in succ.items() if x != e[0])
        if nonloop > worst:
            worst, witness = nonloop, e
    return worst > 1, witness, worst


def block_word():
    L = 2000
    S = make_S()
    eq("|S|", len(S), L)
    cnt = Counter(S)
    eq("counts(S)", (cnt["A"], cnt["C"], cnt["G"], cnt["T"]), (1992, 4, 4, 0))
    rr = runs(S)
    eq("number of runs", len(rr), 16)
    eq("A-run lengths", [m for ch, m in rr if ch == "A"],
       [49, 49, 49, 249, 49, 149, 49, 1349])
    eq("non-A letters are isolated", max(m for ch, m in rr if ch != "A"), 1)
    m9 = Counter(cyclic(S, 9))
    m10 = Counter(cyclic(S, 10))
    eq("sum of 9-mer multiplicities", sum(m9.values()), L)
    eq("sum of 10-mer multiplicities", sum(m10.values()), L)
    eq("distinct 9-mers", len(m9), 19)
    eq("distinct 10-mers", len(m10), 21)
    eq("9-mer multiplicity histogram", dict(Counter(m9.values())),
       {4: 18, 1928: 1})
    eq("A^9 multiplicity by windows", m9["A" * 9], 1928)
    eq("A^9 multiplicity by runs",
       sum(max(m - 8, 0) for ch, m in rr if ch == "A"), 1928)
    eq("A^10 multiplicity by runs",
       sum(max(m - 9, 0) for ch, m in rr if ch == "A"), m10["A" * 10])
    eq("successors of A^9",
       dict(Counter({U[9]: c for U, c in m10.items() if U[:9] == "A" * 9})),
       {"A": 1920, "C": 4, "G": 4})
    eq("no unique 9-mer", sum(1 for v in m9.values() if v == 1), 0)
    eq("least period", least_period(S), L)
    ok("primitive", primitive(S))
    fails, witness, mult = r1mult(S)
    ok("R1mult fails", fails)
    eq("R1mult witness", witness, "A" * 9)
    eq("R1mult non-loop out-multiplicity", mult, 8)
    for a in LETTERS:
        ok("no letter multiplicity in {1,2,3}", cnt[a] not in (1, 2, 3))
    small = [q for q in divisors(L) if q <= 18]
    eq("divisors of 2000 at most 18", small, [1, 2, 4, 5, 8, 10, 16])
    for q in small:
        eq("D_q = L - sum_a N_q(a,a)",
           defect(S, q),
           L - sum(pair_count(S, q, a, a) for a in LETTERS))
        eq("D_q value", defect(S, q), 16)
    first = None
    for d in range(1, L):
        if pair_count(S, d, "C", "G") != pair_count(S, d, "G", "C"):
            first = (d, pair_count(S, d, "C", "G"), pair_count(S, d, "G", "C"))
            break
    eq("first C-G/G-C difference", first, (50, 4, 1))
    # the L = 2000 collision partner of (I-SLICE-COLL)
    Sp = make_word(2000, [0, 200, 500, 600], [50, 250, 550, 650])
    eq("partner counts", Counter(Sp), cnt)
    ok("partner is an anagram", sorted(Sp) == sorted(S))
    ok("partner is a distinct class", Sp not in
       {S[i:] + S[:i] for i in range(L)})
    eq("partner D_9", Counter(cyclic(Sp, 9)), m9)
    eq("partner D_10", Counter(cyclic(Sp, 10)), m10)


# --------------------------------------------------------------- block [C]
def fw_direct(w, U):
    L = len(w)
    total = Fraction(0)
    for p in range(L):
        term = Fraction(1)
        for i, ch in enumerate(U):
            term *= kfac(w[(p + i) % L], ch)
        total += term
    return total


def fw_hist_A9T(w):
    """FW(w, A^9 T) from the counts of non-A letters in the 9-windows."""
    L = len(w)
    hist = Counter()
    for p in range(L):
        non_a = sum(1 for i in range(9) if w[(p + i) % L] != "A")
        hist[9 - non_a] += 1
    return sum(Fraction(h) * DIAG ** j * OFF ** (10 - j)
               for j, h in hist.items())


def brute_read_fw(w, U):
    """E[N(U)] for one read, by literal enumeration of starts and reads.

    Each channel product is (19/20)^hits (1/60)^(L-hits) = 57^hits / 60^L,
    with 57 and 60 read off the kernel, so the enumeration is exact integer
    arithmetic.
    """
    L = len(w)
    k = len(U)
    num, den = int(DIAG / OFF), int(1 / OFF)
    total = 0
    for x in range(L):
        for y in product(LETTERS, repeat=L):
            hits = sum(1 for i in range(L) if y[i] == w[(x + i) % L])
            occ = sum(1 for i in range(L)
                      if "".join(y[(i + j) % L] for j in range(k)) == U)
            total += num ** hits * occ
    return Fraction(total, L * den ** L)


def block_fw():
    S = make_S()
    U = "A" * 9 + "T"
    ok("A^9T is not a window", U not in set(cyclic(S, 10)))
    ok("T does not occur", "T" not in S)
    direct = fw_direct(S, U)
    hist = fw_hist_A9T(S)
    eq("FW direct = FW histogram", direct, hist)
    eq("FW(S, A^9T)", direct, Fraction(38909342926931, 1920000000000))
    ok("FW > 1/2", direct > Fraction(1, 2))
    ok("FW decimal bracket", Fraction(20) < direct < Fraction(21))
    mu = direct
    g = bernstein_special(mu, len(S))
    eq("Bernstein exponent g(mu)", g,
       Fraction(1440152628585807918005078761,
                395974071571773440000000000000))
    eq("floor of L g", int(len(S) * g), 7)
    ok("g between 1/300 and 1/250", Fraction(1, 300) < g < Fraction(1, 250))
    # the general audited Bernstein form specializes to g exactly:
    # b = L, sigma^2 = L mu, delta = mu - 1/2.
    b, sigma2, delta = Fraction(len(S)), Fraction(len(S)) * mu, mu - Fraction(1, 2)
    ok("mu > 1/2", delta > 0)
    spec = delta ** 2 / (2 * (sigma2 + b * delta / 3))
    eq("general Bernstein specializes to g", spec, g)
    # u range: exp(-L g) <= 2^-u via u ln 2 <= L g, ln 2 < 7/10
    ok("ln 2 < 7/10 (e^{7/10} > 2 by a positive partial sum)",
       sum(Fraction(7, 10) ** i / fact(i) for i in range(30)) > 2)
    umax = max(u for u in range(0, 60)
               if Fraction(u) * Fraction(7, 10) <= len(S) * g)
    eq("u range at n = L", umax, 10)
    ok("u = 11 is not covered", Fraction(11) * Fraction(7, 10) > len(S) * g)
    n3 = min(n for n in range(1, 5000)
             if Fraction(n) * g >= 3 * Fraction(7, 10))
    eq("u = 3 gate", n3, 578)
    # small-instance validation of FW against the literal read law
    for w, Uk in (("ACGTA", "AC"), ("ACGTA", "AA"), ("ACGTA", "GT"),
                  ("AACC", "AAA"), ("ACGTA", "ACGTA")):
        eq("FW = literal read mean %s %s" % (w, Uk),
           fw_direct(w, Uk), brute_read_fw(w, Uk))


def fact(i):
    out = 1
    for j in range(2, i + 1):
        out *= j
    return out


def bernstein_special(mu, L):
    return (mu - Fraction(1, 2)) ** 2 / (
        2 * L * mu + Fraction(2, 3) * L * (mu - Fraction(1, 2)))


# --------------------------------------------------------------- block [D]
def block_multiplicity():
    q9 = DIAG ** 9 * OFF
    ok("m = 47 is below 1/2", 47 * q9 < Fraction(1, 2))
    ok("m = 48 is above 1/2", 48 * q9 > Fraction(1, 2))
    ok("m = 63 with a quarter successor is below",
       (63 - Fraction(63, 4)) * q9 < Fraction(1, 2))
    ok("m = 64 with a quarter successor is above",
       (64 - Fraction(64, 4)) * q9 > Fraction(1, 2))
    eq("exact q9", q9, Fraction(322687697779, 30720000000000))
    words = ["".join(t) for t in product("AC", repeat=10)]
    words += ["AACCGGTTAC", "AAAACCCCGG", "ACGTACGTAC", "A" * 10,
              "C" * 10, "AACCGGTTAA", "ACGTTGCAAC"]
    for w in words:
        m9 = Counter(cyclic(w, 9))
        m10 = Counter(cyclic(w, 10))
        for e, me in m9.items():
            for c in LETTERS:
                fw = fw_direct(w, e + c)
                bound = (me - m10.get(e + c, 0)) * q9
                ok("multiplicity criterion holds", fw >= bound)
                ok("bound is nonnegative", bound >= 0)


# --------------------------------------------------------------- block [E]
def one_read_score_mean(w, g, r):
    h, L = len(w), len(g)
    num, den = int(DIAG / OFF), int(1 / OFF)
    total = 0
    for x in range(h):
        for y in product(LETTERS, repeat=L):
            hits = sum(1 for i in range(L) if y[i] == w[(x + i) % h])
            sc = sum(1 for i in range(L) if y[i] == g[(i + r) % L])
            total += num ** hits * sc
    return Fraction(total, h * den ** L)


def score_mean_formula(w, g, r, n=1):
    h, L = len(w), len(g)
    mw, cg = Counter(w), Counter(g)
    return n * (Fraction(L, 60) + Fraction(14, 15) *
                Fraction(sum(cg[a] * mw[a] for a in LETTERS), h))


def maxscore(read, w):
    L = len(w)
    return max(sum(1 for i in range(L) if read[i] == w[(i + r) % L])
               for r in range(L))


def block_score():
    for h in (3, 4):
        truths = ["".join(t) for t in product(LETTERS, repeat=h)]
        if h == 4:
            truths = truths[::7]
        for w in truths:
            for g in ("".join(t) for t in product(LETTERS, repeat=3)):
                for r in range(3):
                    eq("one-read score mean %s %s %d" % (w, g, r),
                       one_read_score_mean(w, g, r),
                       score_mean_formula(w, g, r))
    # h > L uses 1/h, not 1/L
    eq("h = 4 > L = 3", score_mean_formula("ACGT", "ACG", 0),
       one_read_score_mean("ACGT", "ACG", 0))
    # n-read factor
    eq("n-read factor", score_mean_formula("ACGT", "ACG", 1, n=3),
       3 * one_read_score_mean("ACGT", "ACG", 1))
    # anagram identity at h = L
    for w in ("AACC", "ACGT", "AAAC"):
        for g in {"".join(t) for t in product(LETTERS, repeat=4)}:
            if sorted(g) != sorted(w):
                continue
            for r in range(4):
                eq("anagram mean", score_mean_formula(w, g, r),
                   score_mean_formula(w, w, r))
    # maximum over g
    w = "AACC"
    best = None
    for g in ("".join(t) for t in product(LETTERS, repeat=4)):
        val = Fraction(sum(Counter(g)[a] * Counter(w)[a] for a in LETTERS))
        best = val if best is None or val > best else best
    eq("max over g of sum c_a(g) m_a(S)", best,
       Fraction(4) * max(Counter(w).values()))
    # the constant word on a most frequent letter attains it
    eq("constant word attains the maximum", score_mean_formula(w, "A" * 4, 0),
       Fraction(4, 60) + Fraction(14, 15) * max(Counter(w).values()))
    # Remark 4.2's per-read value
    eq("58/15", score_mean_formula("AAAACCCC", "A" * 8, 0), Fraction(58, 15))
    # exhaustive one-read max-score instance
    ge = tot = 0
    S8, g8 = "AAAACCCC", "AACCAACC"
    ok("g8 is an anagram of S8", sorted(g8) == sorted(S8))
    ok("g8 is not a rotation of S8",
       g8 not in {S8[i:] + S8[:i] for i in range(8)})
    for y in product(LETTERS, repeat=8):
        read = "".join(y)
        tot += 1
        if maxscore(read, g8) >= maxscore(read, S8):
            ge += 1
    eq("one-read instance total", tot, 65536)
    eq("Pr[max_g >= max_S]", Fraction(ge, tot), Fraction(2521, 4096))


# --------------------------------------------------------------- block [F]
def block_amplification():
    M = invert(kernel())
    for a in range(4):
        for b in range(a + 1, 4):
            v = [Fraction(int(i == a) - int(i == b)) for i in range(4)]
            eq("M v = 15/14 v", matvec(M, v),
               [Fraction(15, 14) * x for x in v])
    M2 = kron(M, M)
    w = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    v = [w[i] * w[j] for i in range(4) for j in range(4)]
    eq("two-coordinate amplification", matvec(M2, v),
       [Fraction(15, 14) ** 2 * x for x in v])
    eq("(15/14)^18 exact", Fraction(15, 14) ** 18,
       Fraction(1477891880035400390625, 426878854210636742656))
    ok("(15/14)^18 in (3, 7/2)", 3 < Fraction(15, 14) ** 18 < Fraction(7, 2))
    ok("(15/14)^20 in (39/10, 4)",
       Fraction(39, 10) < Fraction(15, 14) ** 20 < 4)
    big = Fraction(15, 14) ** 800
    ok("(15/14)^800 > 10^20", big > 10 ** 20)
    ok("4*2000*(15/14)^800 > 10^20", 4 * 2000 * big > 10 ** 20)
    ok("4*2000*(15/14)^18 < 10^5",
       4 * 2000 * Fraction(15, 14) ** 18 < 10 ** 5)


# --------------------------------------------------------------- block [G]
def block_examples():
    W = "A" * 99 + "C"
    eq("one C", Counter(W)["C"], 1)
    eq("period of A^99 C", least_period(W), 100)
    ok("A^99 C has a unique 9-mer",
       any(v == 1 for v in Counter(cyclic(W, 9)).values()))
    A20 = "A" * 20
    fails, _, mult = r1mult(A20)
    ok("A^20 passes R1mult", not fails)
    eq("A^20 non-loop multiplicity", mult, 0)
    ok("A^20 is imprimitive", not primitive(A20))


# --------------------------------------------------------------- text tools
def norm(text):
    return re.sub(r"\s+", " ", text).strip()


PINS = [
    ("status-rejection",
     "rejects every truth outside the piece, in particular every truth in `H_R1`; repair R-O4WH-2", 1),
    ("status-probability",
     "with probability at least `1 - exp(-n * 0.0036369...)` (repair R-O4WH-6)", 1),
    ("result-FW",
     "`FW(S,U) = 38909342926931/1920000000000 = 20.265282...`", 1),
    ("result-g",
     "`g(mu) = 1440152628585807918005078761/395974071571773440000000000000 = 0.003636987...`", 1),
    ("result-u-range",
     "`<= 2^-u` at `n >= L` for every `u <= 10` (using `ln 2 < 7/10`), and for `u = 3` already at `n >= 578`", 1),
    ("result-score",
     "`E[score_g(r)] = n ( L/60 + (14/15) (1/h) sum_a c_a(g) m_a(S) )`", 1),
    ("result-anagram",
     "`E[score_g(r)] = E[score_S(r)] = n ( L/60 + (14/15)(1/L) sum_a m_a(S)^2 )` at every shift", 1),
    ("result-max",
     "`n ( L/60 + (14/15) max_a m_a(S) )`, attained by the constant word on a most frequent letter", 1),
    ("result-collision-pair",
     "pair is one; repair R-O4WH-3", 1),
    ("theorem-M",
     "`M 1 = 1`, `M v = (1/beta) v = (15/14) v` on sum-zero `v`", 1),
    ("theorem-norm", "`||M^{tensor k}||_2 = (15/14)^k`", 1),
    ("theorem-variance", "`Var(X_j) <= L mu`", 1),
    ("theorem-Lg", "L g(mu) = 7.273974...", 1),
    ("work-IFE", "Step 4 is one (I-FE) run, `O(nL)`, plus `O(4^9)` expansion.", 1),
    ("registry-free", "Tag `26` is free in the registry of the merged notes", 1),
    ("registry-dispatch",
     "the shared `VERIFY_u` dispatches tags `0`-`9`", 1),
    ("registry-repair",
     "`(I-REG)` of the ho note lists only `0`-`20` plus `21`-`23` (repair R-O4WH-4)", 1),
    ("scope-O4", "O4 stays **OPEN**: the full statement", 1),
    ("scope-E22", "E22 stays **OPEN**.", 2),
    ("scope-milestone", "Milestone 2 is not complete.", 1),
    ("scope-info", "`(Info-Upper)` stays a **conjecture**.", 2),
    ("scope-eps", "Exactly `eps = 1/20` symmetric substitution; no other noise", 1),
]


def occurrences(text, pat):
    hits = []
    start = 0
    while True:
        i = text.find(pat, start)
        if i < 0:
            return hits
        hits.append(i)
        start = i + 1


def pin_text(text, pins, name):
    global CHECKS
    t = norm(text)
    for label, pat, want in pins:
        hits = occurrences(t, pat)
        CHECKS += 1
        if len(hits) != want:
            raise SystemExit("FAIL %s pin %s: %d occurrences, want %d"
                             % (name, label, len(hits), want))
        for i in hits:
            before = t[i - 1] if i else " "
            after = t[i + len(pat)] if i + len(pat) < len(t) else " "
            if before.isalnum() or after.isalnum():
                raise SystemExit("FAIL %s pin %s: not statement-delimited"
                                 % (name, label))


NOTE_MUTATIONS = [
    ("in particular every truth in `H_R1`",
     "in particular every truth outside `H_R1`"),
    ("probability at least `1 - exp(-n * 0.0036369...)`",
     "probability exactly `1 - exp(-n * 0.0036369...)`"),
    ("38909342926931/1920000000000", "38909342926932/1920000000000"),
    ("for every `u <= 10`", "for every `u <= 11`"),
    ("already at `n >= 578`", "already at `n >= 579`"),
    ("(1/h) sum_a c_a(g)", "(1/L) sum_a c_a(g)"),
    ("pair is one; repair R-O4WH-3", "pair is not one; repair R-O4WH-3"),
    ("O4 stays **OPEN**: the full statement",
     "O4 is **CLOSED**: the full statement"),
    ("`(Info-Upper)` stays a **conjecture**.",
     "`(Info-Upper)` is proved."),
    ("dispatches tags `0`-`9`", "dispatches tags `0`-`25`"),
    ("`(I-REG)` of the ho note lists only `0`-`20` plus `21`-`23`",
     "`(I-REG)` of the ho note lists only `0`-`20` plus `21`-`25`"),
    ("`Var(X_j) <= L mu`", "`Var(X_j) <= mu`"),
    ("Step 4 is one (I-FE) run, `O(nL)`",
     "Step 4 is one (I-FE) run, `O(L^2)`"),
    ("L g(mu) = 7.273974...", "L g(mu) = 7.273975..."),
    ("`M v = (1/beta) v = (15/14) v`", "`M v = (1/beta) v = (14/15) v`"),
]


def block_pins():
    text = norm(NOTE.read_text())
    pin_text(text, PINS, "note")
    caught = 0
    for old, new in NOTE_MUTATIONS:
        if old not in text:
            raise SystemExit("FAIL mutation source missing: %r" % old)
        mutated = text.replace(old, new)
        try:
            pin_text(mutated, PINS, "mutant")
        except SystemExit:
            caught += 1
    eq("statement-level mutations caught", caught, len(NOTE_MUTATIONS))


# --------------------------------------------------------------- block [I]
def block_scope():
    global CHECKS
    note = NOTE.read_text()
    packet = PACKET.read_text()
    for name, text in (("note", note), ("packet verifier", packet)):
        for bad in (r"\baxiom\b", r"\bsorry\b", r"\badmit\b"):
            CHECKS += 1
            if re.search(bad, text):
                raise SystemExit("FAIL %s: forbidden %s" % (name, bad))
    rates = re.findall(r"(?:eps|epsilon)\s*=\s*([0-9/]+)", note)
    ok("the note states the rate", len(rates) >= 5)
    for rate in rates:
        eq("every noise rate is 1/20", rate, "1/20")
    for bad in ("O4 is **CLOSED**", "E22 is **CLOSED**",
                "Milestone 2 is complete", "`(Info-Upper)` is proved"):
        ok("forbidden claim absent: " + bad, bad not in note)
    ok("O4 stays OPEN", "O4 stays **OPEN**" in note)
    ok("E22 stays OPEN", "E22 stays **OPEN**" in note)
    ok("milestone 2 not complete", "Milestone 2 is not complete." in note)
    ok("Info-Upper stays a conjecture",
       "`(Info-Upper)` stays a **conjecture**." in note)
    # registry: (I-REG) of the ho note lists 0-20 and 21-23 only.
    ho = (HERE / "x10-o4-ho-506.md").read_text()
    reg = re.search(r"\| \(I-REG\) \|([^\n]*)", ho).group(1)
    ok("(I-REG) lists 21", "`21`" in reg)
    ok("(I-REG) lists 22", "`22`" in reg)
    ok("(I-REG) lists 23", "`23`" in reg)
    ok("(I-REG) does not list 24", "`24`" not in reg)
    ok("(I-REG) does not list 25", "`25`" not in reg)
    ok("ho defines tag 24", "extension tag `24`" in ho)
    pc = (HERE / "x10-o4-pcomp-506.md").read_text()
    ok("pcomp registers tag 25", "free tag `25`" in pc)
    uses26 = {p.name for p in HERE.glob("*.md") if "tag `26`" in p.read_text()}
    ok("the target note uses tag 26", "x10-o4-whole-506.md" in uses26)
    ok("no other research note uses tag 26",
       uses26 <= {"x10-o4-whole-506.md", "m2-gap-map-506.md",
                  "x10-o4-whole-506-review.md"})


# --------------------------------------------------------------- block [J]
def gap_paragraph():
    lines = GAP.read_text().splitlines()
    for i, line in enumerate(lines):
        if line.startswith("**Progress, not a closure (2026-12-22, O4 whole-read"):
            j = i
            while j < len(lines) and lines[j].strip():
                j += 1
            block = lines[i:j]
            k = j
            while k < len(lines) and not lines[k].strip():
                k += 1
            if k < len(lines) and lines[k].startswith("AUDIT-STATUS:"):
                block.append(lines[k])
            return "\n".join(block)
    return ""


def check_gap(text):
    global CHECKS
    ok("gap paragraph found", bool(text))
    for need in ("unaudited", "`157` exact checks default and `163` with `--long`",
                 "O4 stays **OPEN**", "E22 stays **OPEN**",
                 "no leaf is upgraded", "milestone 2 is not complete",
                 "`(Info-Upper)` stays a **conjecture**",
                 "38909342926931/1920000000000",
                 "probability at least `1 - exp(-n 0.0036369...)`",
                 "repair R-O4WH-2", "repair R-O4WH-6", "repair R-O4WH-1",
                 "Overall for merge into `optimal-noisy`",
                 "O4WH-"):
        CHECKS += 1
        if need not in text:
            raise SystemExit("FAIL gap map: missing %r" % need)
    for bad in ("O4 is **CLOSED**", "O4 is **PROVED", "PROVED-AUDITED"):
        CHECKS += 1
        if bad in text:
            raise SystemExit("FAIL gap map: forbidden %r" % bad)


def block_gap():
    text = gap_paragraph()
    check_gap(text)
    # E22 stays OPEN
    m = re.search(r"^ENTRY E22\s*\n(.*?)(?=^ENTRY |\Z)", GAP.read_text(),
                  re.MULTILINE | re.DOTALL)
    ok("E22 entry exists", m is not None)
    ok("E22 LABEL is OPEN", "LABEL: OPEN" in m.group(1))
    # mutation: dropping the unaudited label or upgrading O4 must be caught
    caught = 0
    for old, new in (("unaudited", "audited"),
                     ("O4 stays **OPEN**", "O4 is **CLOSED**"),
                     ("no leaf is upgraded", "the O4 leaf is upgraded")):
        mutated = text.replace(old, new)
        try:
            check_gap(mutated)
        except SystemExit:
            caught += 1
    eq("gap-map mutations caught", caught, 3)


# --------------------------------------------------------------- block [K]
def run_packet(long_mode):
    cmd = [sys.executable, str(PACKET)] + (["--long"] if long_mode else [])
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=1200)
    eq("packet verifier exit 0", res.returncode, 0)
    want = 163 if long_mode else 157
    ok("packet verifier OK line",
       ("OK: %d exact checks" % want) in res.stdout)


PACKET_MUTATIONS = [
    ("pin('distinct 9-mers', len(m9), 19)",
     "pin('distinct 9-mers', len(m9), 18)"),
    ("pin('distinct 10-mers', len(m10), 21)",
     "pin('distinct 10-mers', len(m10), 20)"),
    ("ok('FW > 1/2', fw > Fraction(1, 2))",
     "ok('FW > 1/2', fw > Fraction(21))"),
    ("pin('u range at n = L', umax, 10)",
     "pin('u range at n = L', umax, 11)"),
    ("pin('u = 3 gate', n3, 578)", "pin('u = 3 gate', n3, 579)"),
    ("1440152628585807918005078761", "1440152628585807918005078762"),
    ("(1992, 4, 4, 0)", "(1992, 4, 4, 1)"),
    ("pin('least period', least_period(S), L)",
     "pin('least period', least_period(S), L + 1)"),
    ("pin('R1mult witness', wit, 'A' * 9)",
     "pin('R1mult witness', wit, 'A' * 8)"),
    ("Fraction(2521, 4096)", "Fraction(2521, 4095)"),
    ("Fraction(871, 784)", "Fraction(871, 785)"),
    ("U not in set(windows(S, 10))", "U in set(windows(S, 10))"),
    ("pin('one-read instance total', tot, 65536)",
     "pin('one-read instance total', tot, 65535)"),
    ("L * gexp >= 3 * Fraction(7, 10)",
     "L * gexp >= 8"),
    ("pin('amplification k=9', Fraction(15, 14) ** 18,\n        Fraction(1477891880035400390625, 426878854210636742656))",
     "pin('amplification k=9', Fraction(15, 14) ** 18,\n        Fraction(1477891880035400390624, 426878854210636742656))"),
]


def block_target_mutations():
    src = PACKET.read_text()
    with tempfile.TemporaryDirectory() as td:
        control = Path(td) / "control.py"
        control.write_text(src)
        res = subprocess.run([sys.executable, str(control)], cwd=td,
                             capture_output=True, text=True, timeout=1200)
        eq("unmutated control passes", res.returncode, 0)
        caught = 0
        for i, (old, new) in enumerate(PACKET_MUTATIONS):
            if old not in src:
                raise SystemExit("FAIL target mutation %d source missing: %r"
                                 % (i, old))
            path = Path(td) / ("mut%02d.py" % i)
            path.write_text(src.replace(old, new))
            res = subprocess.run([sys.executable, str(path)], cwd=td,
                                 capture_output=True, text=True, timeout=1200)
            if res.returncode != 0:
                caught += 1
        eq("packet verifier mutations caught", caught, len(PACKET_MUTATIONS))


# --------------------------------------------------------------- main
def main():
    block_channel()
    block_word()
    block_fw()
    block_multiplicity()
    block_score()
    block_amplification()
    block_examples()
    block_pins()
    block_scope()
    block_gap()
    run_packet(False)
    run_packet(True)
    if TARGET_MUTATIONS:
        block_target_mutations()
    if LONG:
        # heavier exhaustive checks
        for w, Uk in (("AACCGGTT", "ACGTACGT"), ("AACCGGTT", "AAAA"),
                      ("AACCGGTT", "AACCGGTT")):
            eq("long FW = literal read mean", fw_direct(w, Uk),
               brute_read_fw(w, Uk))
    expected = 100770 + (3 if LONG else 0) + (2 if TARGET_MUTATIONS else 0)
    if CHECKS != expected:
        raise SystemExit("FAIL total: %d checks, want %d" % (CHECKS, expected))
    print("OK: %d independent audit checks" % CHECKS)
    print("mode: %s%s" % ("--long" if LONG else "default",
                         " --target-mutations" if TARGET_MUTATIONS else ""))


if __name__ == "__main__":
    main()
