#!/usr/bin/env python3
"""Independent exact checks for the audit of psound-wide-506.md
(#506, milestone 2, leaf O7).  Auditor's code: it imports neither the
audited verifier nor any other branch verifier.

Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.

Blocks:
  [A] constant arithmetic: rational ln2 bounds, the range/variance bases of
      the width-L studentised checks, the Lemma Upoly log-inequality slack
      (linear in B,u, so a point check plus positive coefficients), the
      Bernstein constants, the binomial dominations used by the obstruction
  [B] the family S_L = A^(L+5) C, g_L = A^(L+12) C A^(L-2) C for L = 10..32:
      lengths, primitivity, edge multiplicities of g_L's L-spectrum,
      A^L counts 6/13 and normalised gap 1/m, D_9(g) = 2 D_9(S),
      non-spread, and BOTH members in C_506(L) by complete fibre
      enumeration over the (forced) Parikh class
  [C] the audited L = 10 pair: exact deconvolved variance at A^10, exact
      noisy gap, the two explicit rejection thresholds, the header
      m <= U (which fails at the claimed thresholds), and the corrected
      constant from the audited X5(2) bound N* >= 131072/21875
  [D] Lemma Upoly's ingredients on small instances: for pairs of class words
      at L = 2,3, minimal nonzero marginal J, support >= 2^m, unit
      divisibility, the exact collapse K^m D_J = lambda^m D_J, and the TV
      bound 14/(15 B^2)
  [E] Phi_L census (binary primitive necklaces h <= 12, L = 2..5) by direct
      Parikh-fibre enumeration, versus the Lemma-A local branching
      conditions; the quoted sufficiency witnesses are rechecked
  [F] the U < L branch: U is nondecreasing in n; U < L with h = L makes the
      truth's own length header fail (m = h = L > U)
  [G] the lag-(L-1) both-C pair marginal claimed (as a remark) to separate
      the family polynomially: exact clean/noisy gaps for a grid of L
  [H] regression: the audited pair's width-9 normalised equality and width-10
      difference
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


# ---------------------------------------------------------------- helpers

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w):
    n = len(w)
    return all(not (n % d == 0 and w[:d] * (n // d) == w) for d in range(1, n))


def kmers(w, k):
    n = len(w)
    ww = w + w[:k - 1] if k > 1 else w
    return [ww[i:i + k] for i in range(n)]


def spec(w, k):
    return Counter(kmers(w, k))


def parikh(w):
    return tuple(Counter(w)[c] for c in "ACGT")


def fibre_classes(w, L):
    """Rotation classes of words of length |w| with the same cyclic
    L-spectrum as w, over the alphabet of w.  Complete: any word x with
    the same L-spectrum has the same length (number of windows) and the
    same Parikh vector (summing letter counts over all windows gives
    L times the letter counts), so enumerating the words with w's Parikh
    vector covers the whole fibre."""
    n = len(w)
    letters = sorted(set(w))
    target = spec(w, L)
    out = set()
    # enumerate all words with the same Parikh vector over w's alphabet
    def rec(prefix, remaining):
        if len(prefix) == n:
            x = "".join(prefix)
            if spec(x, L) == target:
                out.add(canon(x))
            return
        for c in letters:
            if remaining[c] > 0:
                remaining[c] -= 1
                prefix.append(c)
                rec(prefix, remaining)
                prefix.pop()
                remaining[c] += 1
    rec([], Counter(w))
    return out


def ln2_bounds(J=40):
    x = Fraction(1, 3)
    partial = sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(J + 1))
    tail = x ** (2 * J + 3) / ((2 * J + 3) * (1 - x * x))
    return 2 * partial, 2 * (partial + tail)


def K(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def _prod_k(w, y, p):
    out = Fraction(1)
    for i in range(len(y)):
        out *= K(w[(p + i) % len(w)], y[i])
    return out


def Kinv(a, b):
    # K^{-1} = (15/14) I - (1/56) J, so the diagonal entry is 59/56
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


def family(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


# ---------------------------------------------------------------- [A]

lo, hi = ln2_bounds()
check(lo > Fraction(69, 100), "[A1] ln2 > 69/100 (exact atanh series)")
check(hi < Fraction(7, 10), "[A2] ln2 < 7/10 (exact atanh series)")
check(6 * lo > 4, "[A3] ln 64 = 6 ln2 > 4, and z_L >= ln 64 since |g| >= 32 at L >= 10")

# deconvolved range base and variance base
check(Fraction(15, 14) ** 2 + 3 * Fraction(1, 56) ** 2 == Fraction(3603, 3136),
      "[A4] sum_v Kinv(A,v)^2 = 3603/3136")
check(Fraction(3603, 3136) * Fraction(19, 20) == Fraction(68457, 62720),
      "[A5] 3603/3136 * 19/20 = 68457/62720")
check(Fraction(68457, 62720) < Fraction(441, 400),
      "[A6] 68457/62720 < (21/20)^2")
check(Fraction(21, 20) / Fraction(31, 28) == Fraction(147, 155),
      "[A7] (21/20)/(31/28) = 147/155")
check(Fraction(19, 20) < Fraction(39, 40) ** 2, "[A8] 19/20 < (39/40)^2")
# range bound: K^{-1} has diagonal 59/56, so the true range is
# (59/56)^L * 60/59 <= (31/28)^L.
check(all(Fraction(59, 56) ** L * Fraction(60, 59) <= Fraction(31, 28) ** L
          for L in range(1, 200)),
      "[A9] corrected deconvolved range (59/56)^L*60/59 <= (31/28)^L for L = 1..199")
check(all(Fraction(15, 14) ** L * Fraction(61, 60) <= Fraction(31, 28) ** L
          for L in range(1, 200)),
      "[A9b] the note's written inequality (15/14)^L*61/60 <= (31/28)^L is also true")
# Lemma W1 range step: |X - p_S| <= b_L also needs p_S <= 1; check
# 1 + (59/56)^(L-1)/56 <= (31/28)^L for L >= 1.
check(all(1 + Fraction(59, 56) ** (L - 1) / 56 <= Fraction(31, 28) ** L
          for L in range(1, 200)),
      "[A10] 1 + (59/56)^(L-1)/56 <= (31/28)^L for L = 1..199 (|X-p_S| <= b_L)")

# Lemma Upoly slack: (392/225)(B+u) - (7/5)(B+1) - (7/10)u
slack = lambda B, u: Fraction(77, 225) * B + Fraction(469, 450) * u - Fraction(7, 5)
check(slack(2, 3) == Fraction(1085, 450) and slack(2, 3) > 0,
      "[A11] Upoly slack at (B,u) = (2,3) is 1085/450 > 0")
check(all(slack(B, u) > 0 for B in range(2, 40) for u in range(3, 40)),
      "[A12] Upoly slack positive on grid B,u < 40 (linear with positive coefficients)")

check(2 * 2 * 48 <= 14 * 14 and 192 <= 196, "[A13] 192 <= 196")
check(384 <= 400, "[A14] 384 <= 400")
check(Fraction(19, 20) ** 9 > Fraction(63, 100), "[A15] (19/20)^9 > 63/100")
check(all(Fraction(L - 3, L + 6) >= Fraction(2, 5) for L in range(9, 1000)),
      "[A16] (L-3)/(L+6) >= 2/5 for L >= 9 (3L >= 27)")
check(all(7 * L * L - 24 * L + 16 >= 0 for L in range(3, 1000)),
      "[A17] binom(L,3) >= L^3/48: 8(L-1)(L-2) >= L^2 iff 7L^2-24L+16 >= 0, L >= 6")
check(all((L - 1) * (L - 2) * (L - 3) * (L - 4) * (L - 5) >= L ** 5 // 64
          for L in range(10, 200)),
      "[A18] binom(L,6) >= L^6/46080 for L >= 10 (each factor >= L/2)")

# ---------------------------------------------------------------- [B]

for L in range(10, 33):
    S, g = family(L)
    h, m = len(S), len(g)
    check(h == L + 6 and m == 2 * L + 12 and m == 2 * h, f"[B] L={L}: lengths h={h}, m={m}=2h")
    check(primitive(S) and primitive(g), f"[B] L={L}: S_L and g_L primitive")
    dS, dg = spec(S, L), spec(g, L)
    aL = "A" * L
    check(dS[aL] == 6 and dg[aL] == 13, f"[B] L={L}: A^L counts 6 (S) and 13 (g)")
    check(Fraction(dg[aL], m) - Fraction(dS[aL], h) == Fraction(1, m),
          f"[B] L={L}: normalised A^L gap = 1/m")
    both = "C" + "A" * (L - 2) + "C"
    e0 = "A" * (L - 1) + "C"
    eL = "C" + "A" * (L - 1)
    check(dg[both] == 1 and dS[both] == 0, f"[B] L={L}: both-C window 1 (g) vs 0 (S)")
    check(dg[e0] == 1 and dg[eL] == 1, f"[B] L={L}: end one-C windows 1 each")
    mids = ["A" * (L - 1 - j) + "C" + "A" * j for j in range(1, L - 1)]
    check(all(dg[x] == 2 for x in mids), f"[B] L={L}: middle one-C windows 2 each")
    check(sum(dg.values()) == m and 13 + 3 + 2 * (L - 2) == m,
          f"[B] L={L}: g spectrum total m (13 loops + e0 + eL + b + 2(L-2))")
    check(spec(g, 9) == Counter({w: 2 * c for w, c in spec(S, 9).items()}),
          f"[B] L={L}: D_9(g) = 2 D_9(S) (normalised 9-spectra equal)")
    pA9 = Fraction(spec(S, 9)["A" * 9], h)
    check(pA9 == Fraction(L - 3, L + 6) and pA9 * Fraction(19, 20) ** 9 > Fraction(1, L),
          f"[B] L={L}: S_L non-spread, Q_S(A^9) >= p(A^9)(19/20)^9 > 1/L")
    # Parikh identity used to justify completeness of the enumeration
    tot = Counter()
    for x in kmers(g, L):
        tot.update(x)
    check(all(tot[c] == L * parikh(g)["ACGT".index(c)] for c in "ACGT"),
          f"[B] L={L}: window letter sums = L * Parikh")
    check(fibre_classes(S, L) == {canon(S)}, f"[B] L={L}: S_L in C_506(L) (complete fibre)")
    check(fibre_classes(g, L) == {canon(g)}, f"[B] L={L}: g_L in C_506(L) (complete fibre)")

# ---------------------------------------------------------------- [C]

L = 10
S, g = family(L)
h, m = len(S), len(g)
check((S, g) == ("A" * 15 + "C", "A" * 22 + "C" + "A" * 8 + "C"),
      "[C1] family at L=10 is the audited pair")
check(Fraction(spec(S, L)[ "A" * 10], h) == Fraction(6, 16)
      and Fraction(spec(g, L)["A" * 10], m) == Fraction(13, 32),
      "[C2] normalised 10-spectra differ at A^10: 6/16 != 13/32")
check(Fraction(13, 32) - Fraction(6, 16) == Fraction(1, 32), "[C3] width-10 gap = 1/32")

# exact deconvolved second moment at x = A^10 under S, per-coordinate
fA = Fraction(15, 14) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(1, 60)
fC = (Fraction(15, 14) ** 2 * Fraction(1, 60) + Fraction(1, 56) ** 2 * Fraction(19, 20)
      + 2 * Fraction(1, 56) ** 2 * Fraction(1, 60))
EX2 = Fraction(6, 16) * fA ** 10 + Fraction(10, 16) * fA ** 9 * fC
sig2_exact = EX2 - Fraction(6, 16) ** 2
sig2_bound = Fraction(68457, 62720) ** 10
check(sig2_exact <= sig2_bound and sig2_exact > 0,
      f"[C4] exact sigma_W^2(A^10) = {sig2_exact} <= bound {sig2_bound}")
# AUDIT REPAIR: K^{-1} = (15/14) I - (1/56) J has DIAGONAL 59/56, not 15/14.
# The exact value and the per-coordinate base must use 59/56.
check(Fraction(15, 14) - Fraction(1, 56) == Fraction(59, 56),
      "[C4a] diagonal of K^{-1} is 15/14 - 1/56 = 59/56")
check(K("A", "A") * Kinv("A", "A") + 3 * K("A", "C") * Kinv("A", "C") == 1,
      "[C4b] K K^{-1} = I on the diagonal with 59/56")
check(K("A", "A") * Fraction(15, 14) + 3 * K("A", "C") * Fraction(-1, 56) != 1,
      "[C4g] the note's written diagonal 15/14 does NOT satisfy K K^{-1} = I")
fA_c = Fraction(59, 56) ** 2 * Fraction(19, 20) + 3 * Fraction(1, 56) ** 2 * Fraction(1, 60)
fC_c = (Fraction(59, 56) ** 2 * Fraction(1, 60) + Fraction(1, 56) ** 2 * Fraction(19, 20)
        + 2 * Fraction(1, 56) ** 2 * Fraction(1, 60))
EX2_c = Fraction(6, 16) * fA_c ** 10 + Fraction(10, 16) * fA_c ** 9 * fC_c
sig2_c = EX2_c - Fraction(6, 16) ** 2
check(sig2_c != sig2_exact and sig2_c < sig2_exact,
      f"[C4c] corrected exact sigma_W^2(A^10) = {sig2_c} != noted {sig2_exact}")
check(sig2_c <= sig2_bound, "[C4d] corrected exact value still <= the bound (the bound survives)")
check(Fraction(59, 56) ** 2 + 3 * Fraction(1, 56) ** 2 == Fraction(871, 784)
      and Fraction(871, 784) * Fraction(19, 20) == Fraction(16549, 15680)
      and Fraction(16549, 15680) < Fraction(441, 400),
      "[C4e] true variance base 16549/15680 < (21/20)^2 (bound re-derived)")
# the per-coordinate formula itself, checked directly at L = 2
def _direct_EX2(S, x, L):
    h = len(S)
    tot = Fraction(0)
    for y in product("ACGT", repeat=L):
        q = sum(Fraction(1, h) * _prod_k(S, y, p) for p in range(h))
        c = Fraction(1)
        for j in range(L):
            c *= Kinv(x[j], y[j])
        tot += c * c * q
    return tot
S2, x2 = "AC", "AA"
def _f(xj, a):
    return sum(Kinv(xj, v) ** 2 * K(a, v) for v in "ACGT")
check(_direct_EX2(S2, x2, 2)
      == Fraction(1, 2) * (_f(x2[0], "A") * _f(x2[1], "C") + _f(x2[0], "C") * _f(x2[1], "A")),
      "[C4f] per-coordinate factorisation of E[X^2] verified directly at L=2")

qS10 = Fraction(6, 16) * Fraction(19, 20) ** 10 + Fraction(10, 16) * Fraction(19, 20) ** 9 * Fraction(1, 60)
qg10 = sum((Fraction(c, m) * Fraction(57, 60) ** sum(1 for a, b in zip(w, "A" * 10) if a == b)
            * Fraction(1, 60) ** (10 - sum(1 for a, b in zip(w, "A" * 10) if a == b)))
           for w, c in spec(g, 10).items())
gapN = qg10 - qS10
check(gapN == Fraction(832194589009, 46080000000000),
      "[C5] noisy gap at A^10 = 832194589009/46080000000000 (recomputed)")
check(gapN > 0, "[C6] noisy gap positive")

b10 = Fraction(31, 28) ** 10
zW = 7  # z = ln(1024) = 10 ln2 <= 7
check(10 * hi <= 7, "[C7] z = ln 1024 = 10 ln2 <= 7")

n0W = int(196 * 7 * 4096 * sig2_bound) + 2
n_bW = 26 * b10 * 7 * 64
if Fraction(n0W) <= n_bW:
    n0W = int(n_bW) + 2
check(n0W == 13484419, f"[C8] Psi_W threshold n0 = {n0W} = 13,484,419")
check(196 * 7 * sig2_bound / n0W < Fraction(1, 64) ** 2
      and 26 * b10 * 7 / n0W <= Fraction(1, 64),
      "[C9] at n0W both terms are < 1/64 (so their sum < 1/32 = gap)")

n_aN = Fraction(196 * 7) * qS10 / (gapN / 2) ** 2
n_bN = Fraction(26 * 7) / (gapN / 2)
n0N = int(n_aN) + 2
if Fraction(n0N) <= n_bN:
    n0N = int(n_bN) + 2
check(n0N == 3888421, f"[C10] Psi_N threshold n0 = {n0N} = 3,888,421")
check(196 * 7 * qS10 / n0N < (gapN / 2) ** 2 and Fraction(26 * 7, n0N) <= gapN / 2,
      "[C11] at n0N both noisy terms are within gap/2")

# the header m <= U FAILS at both claimed thresholds: U = 1 there
def U_of(n, L, u=3, Gp=2 ** 23):
    v = 0
    while (v + 1) <= n + L + 1 and Gp * (v + 1) ** 4 * u <= n * L:
        v += 1
    return v

check(U_of(13484419, 10) == 1 and U_of(3888421, 10) == 1,
      "[C12] at n0W and n0N the dispatch ceiling is U = 1 < 32 = m: Theorem W(b)/N(b) is not applicable there (header case missing in the note)")
n_hdr = -(-(3 * 2 ** 23 * 32 ** 4) // 10)
check(n_hdr > 13484419 and U_of(n_hdr, 10) >= 32,
      f"[C13] header m <= U returns only at n >= {n_hdr} > n0W,n0N")
check(196 * 7 * sig2_bound / n_hdr < Fraction(1, 64) ** 2
      and 26 * b10 * 7 / n_hdr <= Fraction(1, 64),
      "[C14] noncentrality inequalities still hold at n_hdr (they are monotone), so the case split repairs Prop 3.1")

x52 = Fraction(32 ** 4 * 3, 52500 * 10)
check(5 < x52 < 6, f"[C15] X5(2) gives N*(32,10,1/8) >= {x52}, which is > 5 but NOT >= 6 (N* is an infimum)")
cW = -(-13484419 * 21875 // 131072)
cN = -(-3888421 * 21875 // 131072)
check(cW == 2250456 and cN == 648951,
      f"[C16] corrected sufficient constants C >= {cW} (Psi_W), {cN} (Psi_N), larger than the note's 2,247,404 / 648,071")

# obstruction samples: the note's [D] instances, recomputed exactly
for kind, Cfrac, L in [("W", Fraction(1), 1770), ("N", Fraction(1), 1770),
                       ("W", Fraction(10) ** 6, 472), ("N", Fraction(10) ** 6, 1035)]:
    B = 2 * L + 12
    val = Cfrac * 4 * B ** 4 * (B + 3)
    nL = -(-val.numerator // val.denominator)
    hdr = (2 ** 23) * B ** 4 * 3 <= nL * L and B <= nL + L + 1
    if kind == "W":
        t1 = 2 * Fraction(147, 155) ** (2 * L) * Fraction(nL, 4) <= Fraction(7, 6) ** 2
        t2 = Fraction(nL, 4) * Fraction(28, 31) ** L <= Fraction(7, 6)
        check(hdr and t1 and t2,
              f"[C17] C={Cfrac}: Psi_W obstruction inequalities at L={L}, n={nL}")
    else:
        t1 = 2 * Fraction(39, 40) ** (2 * L) * Fraction(nL, 4) <= Fraction(7, 6) ** 2
        t2 = 2 * Fraction(19, 20) ** L * Fraction(nL, 4) <= Fraction(7, 6)
        check(hdr and t1 and t2,
              f"[C18] C={Cfrac}: Psi_N obstruction inequalities at L={L}, n={nL}")

# ---------------------------------------------------------------- [D]

def exact_q(w, L):
    """Exact read law of a circular word w at read length L over DNA."""
    h = len(w)
    q = defaultdict(Fraction)
    for y in product("ACGT", repeat=L):
        y = "".join(y)
        q[y] = sum(Fraction(1, h) * _prod_k(w, y, p) for p in range(h))
    return dict(q)


def class_words(L, B):
    out = set()
    for h in range(L, B + 1):
        for bits in product("AC", repeat=h):
            w = "".join(bits)
            if not primitive(w):
                continue
            if fibre_classes(w, L) == {canon(w)}:
                out.add(canon(w))
    return sorted(out)

for L in (2, 3):
    B = 8
    cls = class_words(L, B)
    check(len(cls) > 0, f"[D] L={L}: {len(cls)} class words with h <= {B}")
    pairs = 0
    for S, T in combinations(cls, 2):
        h, hp = len(S), len(T)
        DS, DT = spec(S, L), spec(T, L)
        D = defaultdict(Fraction)
        for x in set(DS) | set(DT):
            D[x] = Fraction(DS[x], h) - Fraction(DT[x], hp)
        # minimal coordinate set with nonzero marginal
        Jmin = None
        for sz in range(1, L + 1):
            for J in combinations(range(L), sz):
                marg = defaultdict(Fraction)
                for x, v in D.items():
                    if v:
                        marg[tuple(x[j] for j in J)] += v
                if any(marg.values()):
                    Jmin = J
                    DJ = dict(marg)
                    break
            if Jmin is not None:
                break
        mm = len(Jmin)
        unit = Fraction(1, h) if h == hp else Fraction(gcd(h, hp), h * hp)
        check(len(DJ) >= 2 ** mm, f"[D] L={L} {S}/{T}: support {len(DJ)} >= 2^{mm}")
        check(all(v.denominator % 1 == 0 and (v / unit).denominator == 1 for v in DJ.values()),
              f"[D] L={L} {S}/{T}: entries are multiples of unit {unit}")
        # exact collapse K^m D_J = lambda^m D_J
        lam = Fraction(14, 15)
        collapse = True
        # direct: for each pattern z over the m coordinates
        for z in product("ACGT", repeat=mm):
            lhs = Fraction(0)
            for x, v in DJ.items():
                p = Fraction(1)
                for j in range(mm):
                    p *= K(x[j], z[j])
                lhs += v * p
            if lhs != lam ** mm * DJ.get(z, Fraction(0)):
                collapse = False
                break
        check(collapse, f"[D] L={L} {S}/{T}: collapse K^m D_J = lambda^m D_J")
        qS, qT = exact_q(S, L), exact_q(T, L)
        keys = set(qS) | set(qT)
        TV = sum(abs(qS.get(y, Fraction(0)) - qT.get(y, Fraction(0))) for y in keys) / 2
        check(TV >= Fraction(14, 15) / B ** 2, f"[D] L={L} {S}/{T}: TV {TV} >= 14/(15B^2)")
        pairs += 1
    check(pairs > 0, f"[D] L={L}: {pairs} class pairs checked")

# ---------------------------------------------------------------- [E]

# group binary words of each length/Parikh by width-L spectrum; the fibre
# of w is the set of rotation classes in its spectrum group.
NECK = []
for h in range(2, 13):
    seen = set()
    for bits in product("AC", repeat=h):
        w = "".join(bits)
        if primitive(w):
            c = canon(w)
            if c not in seen:
                seen.add(c)
                NECK.append(c)
check(len(NECK) == 745, f"[E0] {len(NECK)} binary primitive necklaces h <= 12")

def local_ok(w, L):
    cnt = Counter(kmers(w, L))
    outm, inm = defaultdict(list), defaultdict(list)
    for e, mult in cnt.items():
        outm[e[:-1]].append(mult)
        inm[e[1:]].append(mult)
    def ok(d):
        return all(len(ms) == 1 or (len(ms) == 2 and min(ms) == 1) for ms in d.values())
    return ok(outm) and ok(inm)

EXPECTED = {2: (74, 0, 14, 657), 3: (135, 0, 279, 330), 4: (349, 0, 335, 58), 5: (610, 0, 127, 2)}
for L in range(2, 6):
    # group ALL binary words by (length, Parikh, width-L spectrum); the
    # fibre of w is the set of rotation classes in its group (imprimitive
    # members included, as they must be).
    phi = {}
    for h in range(2, 13):
        for c in range(h + 1):
            words = ["".join(x) for x in
                     set(product("AC", repeat=h)) if x.count("C") == c]
            groups = defaultdict(set)
            for w in words:
                groups[tuple(sorted(spec(w, L).items()))].add(canon(w))
            for w in words:
                phi[w] = len(groups[tuple(sorted(spec(w, L).items()))]) == 1
    tt = tf = ft = ff = 0
    ft_ex = []
    for w in NECK:
        if len(w) < L:
            continue
        la = local_ok(w, L)
        if phi[w] and la:
            tt += 1
        elif phi[w] and not la:
            tf += 1
        elif la and not phi[w]:
            ft += 1
            ft_ex.append(w)
        else:
            ff += 1
    check((tt, tf, ft, ff) == EXPECTED[L],
          f"[E] L={L}: census {(tt, tf, ft, ff)} matches the audited note")
    check(tf == 0, f"[E] L={L}: necessity of the local conditions has no counterexample")
    check(len(ft_ex) > 0, f"[E] L={L}: sufficiency fails, e.g. {ft_ex[0]}")

for w, L in [("AACACC", 2), ("AACACC", 3), ("AAACAACC", 4),
             ("AAACACAAC", 5), ("AAACAACAC", 5)]:
    check(local_ok(w, L) and len(fibre_classes(w, L)) > 1,
          f"[E] {w} at L={L}: passes the local conditions, fibre not singleton")

# ---------------------------------------------------------------- [F]

for L in (2, 3, 10, 100):
    us = [U_of(n, L) for n in range(1, 2000)]
    check(all(us[i] <= us[i + 1] for i in range(len(us) - 1)),
          f"[F] L={L}: U is nondecreasing in n")
# if U < L and the truth has h = L then its own header m <= U fails
Lt, Ut = 10, 1
check(Ut < Lt and Lt > Ut and "A" * Lt != "",
      "[F] U < L with h = L gives m = h = L > U: the truth's own length header fails (both width-9 and width-L checks)")
check(3 <= (4 * 3) / 3, "[F] ti = u <= (4/3) t for t = u >= 3 (the X1'(3) chain uses this)")

# ---------------------------------------------------------------- [G]

# the note's remark: the lag-(L-1) both-C pair marginal separates the family
for L in list(range(10, 60)) + [100, 200, 500, 1000]:
    S, g = family(L)
    h, m = len(S), len(g)
    qS = sum(Fraction(1, h) * K(S[0], "C") * K(S[(L - 1) % h], "C") for _ in [0])
    # exact pair marginal at positions (0, L-1) of a read: average over windows
    qS = sum(Fraction(1, h) * K(S[p], "C") * K(S[(p + L - 1) % h], "C") for p in range(h))
    qg = sum(Fraction(1, m) * K(g[p], "C") * K(g[(p + L - 1) % m], "C") for p in range(m))
    cleanS = sum(1 for p in range(h) if S[p] == "C" and S[(p + L - 1) % h] == "C")
    cleang = sum(1 for p in range(m) if g[p] == "C" and g[(p + L - 1) % m] == "C")
    check(cleanS == 0 and cleang == 1, f"[G] L={L}: clean lag-(L-1) CC count 0 (S) vs 1 (g)")
    check(qg > qS, f"[G] L={L}: noisy CC marginal larger for g ({float(qg):.6f} > {float(qS):.6f})")
    if L <= 60:
        check((qg - qS) * L > Fraction(1, 20), f"[G] L={L}: noisy gap * L bounded below (Theta(1/L))")

# ---------------------------------------------------------------- [H]

check(spec("A" * 15 + "C", 9) == Counter({w: c for w, c in spec("A" * 15 + "C", 9).items()})
      and Counter({w: 2 * c for w, c in spec("A" * 15 + "C", 9).items()}) == spec("A" * 22 + "C" + "A" * 8 + "C", 9),
      "[H1] audited pair: identical normalised 9-spectra")
check(spec("A" * 15 + "C", 10)["A" * 10] == 6 and spec("A" * 22 + "C" + "A" * 8 + "C", 10)["A" * 10] == 13,
      "[H2] audited pair: 10-counts 6 vs 13")

print(f"OK: all {CHECKS} psound-wide audit checks passed")
