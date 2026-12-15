#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o5-vote-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L).

Standard library and fractions.Fraction only; no randomness; no floating
point in any decision.  Every decision is an exact integer/Fraction
comparison; decimal displays are truncations computed by exact integer
scaling.  The checks support:

  [A] the exact shift profile r_d of A^(L-1)C at L = 400 (r_16, R) and of
      A^(L-2)CG, the bad sets bad(0), bad(16), bad(1), and the comparisons
      that refute the displayed condition sum_{d in bad(r)} r_d <= 1/20;
  [B] the letter-multiplicity bound B_r <= (L - mult(S[p+r]))/60:
      exact bad-set sizes and the arithmetic of the corrected
      sufficient condition (the earlier Hamming-distance version is not
      a valid set-size identity);
  [C] the singleton-origin lemma P_d <= min(r_d, K(S[p-d], c*)) on a
      quaternary toy (L = 5, k = 2) by full enumeration of the literal read
      law; the rigorous vote inequalities Q_a - P/20 <= P[vote = a] <=
      Q_a + P/20 on the same toy;
  [D] the margin algebra (p_loc, the FKG-free threshold) and the
      Hoeffding-union arithmetic;
  [E] note-text checks.

Run from the repository root: python3 docs/research/verify_506_x10_o5_vote.py
"""

from fractions import Fraction
from itertools import product
import sys
from pathlib import Path

ALPHA = "ACGT"
Q = Fraction(19, 20)
SIX = Fraction(1, 60)

CHECKS = 0
FAILED = 0


def check(cond, label):
    global CHECKS, FAILED
    CHECKS += 1
    if not cond:
        FAILED += 1
        print("FAIL:", label)
    else:
        print("  ok:", label)


def K(a, b):
    return Q if a == b else SIX


def dec(x, digits=12):
    """Truncated decimal display of a nonnegative Fraction (display only)."""
    sign = "-" if x < 0 else ""
    x = abs(x)
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    return "%s%d.%0*d" % (sign, n // scale, digits, n % scale)


# ---------------------------------------------------------------- helpers
def window(S, i, k):
    L = len(S)
    return tuple(S[(i + s) % L] for s in range(k))


def prof(S, k, p):
    """r_d for S in SING with singleton c* at p (anchor-off Definition 3.1)."""
    L = len(S)
    W = [window(S, p - j, k) for j in range(k)]
    out = []
    for d in range(L):
        tot = Fraction(0)
        for j in range(k):
            wd = window(S, p - j - d, k)
            pr = Fraction(1)
            for a, b in zip(wd, W[j]):
                pr *= K(a, b)
            tot += pr
        out.append(tot)
    return out


def hamming(S, r):
    L = len(S)
    return sum(1 for x in range(L) if S[x] != S[(x + r) % L])


def bad_set(S, p, r):
    L = len(S)
    return [d for d in range(1, L) if S[(p + r - d) % L] != S[(p + r) % L]]


def read_law_toy(S, k):
    """Exact per-read law and located distribution for the literal model.

    A read is (start x uniform, then independent substitutions); the located
    shift is d = (i0 - i) mod L with i0 = (p - x) mod L and i the common hit
    origin.  Returns (p, c*, P_located[d], P_vote[a] at counter 0, Q[a], P).
    """
    L = len(S)
    p = None
    mult = {}
    for ch in S:
        mult[ch] = mult.get(ch, 0) + 1
    for ch in ALPHA:
        if mult.get(ch, 0) == 1:
            p = S.index(ch)
            break
    cstar = S[p]
    Wj = [window(S, p - j, k) for j in range(k)]
    Ploc = [Fraction(0)] * L
    Pvote = dict((a, Fraction(0)) for a in ALPHA)
    Qd = dict((a, Fraction(0)) for a in ALPHA)
    Ptot = Fraction(0)
    for y in product(ALPHA, repeat=L):
        origins = set()
        for j in range(k):
            for t in range(L):
                if window(y, t, k) == Wj[j]:
                    origins.add((t + j) % L)
        if len(origins) != 1:
            continue
        i = origins.pop()
        for x in range(L):
            pr = Fraction(1)
            for u in range(L):
                pr *= K(S[(x + u) % L], y[u])
            pr /= L
            if pr == 0:
                continue
            i0 = (p - x) % L
            d = (i0 - i) % L
            Ploc[d] += pr
            Ptot += pr
            Pvote[y[i]] += pr
            Qd[S[(p - d) % L]] += pr
    return p, cstar, Ploc, Pvote, Qd, Ptot


# ---------------------------------------------------------------- [A]
print("[A] exact shift profile and the displayed-condition refutation")
L = 400
S1 = "A" * (L - 1) + "C"
p1 = L - 1
r1 = prof(S1, 16, p1)
q16 = Q ** 16
check(r1[0] == 16 * q16, "[A] r_0 = 16 q16 on A^(L-1)C")
r16 = r1[16]
check(r16 == 16 * Q ** 15 * SIX, "[A] r_16 = 16 (19/20)^15 / 60")
check(r16 > Fraction(1, 20), "[A] r_16 > 1/20  (%s)" % dec(r16))
R1 = sum(r1[d] for d in range(1, L))
check(R1 == Fraction(5833547812900836967421, 122880000000000000000),
      "[A] R(A^(L-1)C) equals the audited value (%s)" % dec(R1))
check(R1 > Fraction(1, 20), "[A] R > 1/20")
b0 = bad_set(S1, p1, 0)
b16 = bad_set(S1, p1, 16)
check(len(b0) == L - 1, "[A] bad(0) = all nonzero shifts")
check(b16 == [16], "[A] bad(16) = {16}")
s16 = sum(r1[d] for d in b16)
check(s16 == r16 and s16 > Fraction(1, 20),
      "[A] sum_{bad(16)} r_d = r_16 > 1/20")
s0 = sum(r1[d] for d in b0)
check(s0 == R1, "[A] sum_{bad(0)} r_d = R")
m1 = sum(min(r1[d], SIX) for d in range(1, L))
check(m1 >= (L - 31) * SIX, "[A] sum_{d != 0} min(r_d,1/60) >= (L-31)/60 (%s)"
      % dec(m1))
check(m1 > Fraction(1, 20), "[A] the min-corrected sum at r=0 also exceeds 1/20")
check(all(r1[d] == r16 for d in range(16, L - 15)),
      "[A] r_d = r_16 for d in [16, L-16] on A^(L-1)C")

S2 = "A" * (L - 2) + "CG"
p2 = L - 2
r2 = prof(S2, 16, p2)
b1 = bad_set(S2, p2, 1)
check(len(b1) == L - 1, "[A] bad(1) = all nonzero shifts on A^(L-2)CG")
m2 = sum(min(r2[d], SIX) for d in b1)
check(all(r2[d] == r2[100] for d in range(17, L - 16)),
      "[A] r_d constant on d in [17, L-17] for A^(L-2)CG")
check((L - 33) * r2[100] > Fraction(1, 20),
      "[A] (L-33) r_100 > 1/20 (%s)" % dec((L - 33) * r2[100]))
check(m2 > Fraction(1, 20), "[A] min form fails at r = 1 on A^(L-2)CG (%s)" % dec(m2))
R2 = sum(r2[d] for d in range(1, L))
check(m2 == R2 and R2 > Fraction(1, 20),
      "[A] R(A^(L-2)CG) = %s > 1/20" % dec(R2))

# ---------------------------------------------------------------- [B]
print("[B] the letter-multiplicity bound B_r <= (L - mult(S[p+r]))/60")
check(len(b0) == L - 1, "[B] |bad(0)| = L - mult(c*) = L - 1")
check(len(b16) == 1 and S1.count("A") == L - 1, "[B] |bad(16)| = L - mult(A) = 1")
check(len(b1) == L - 1, "[B] |bad(1)| = L - mult(G) on A^(L-2)CG")
check(Fraction(1, 60) <= Fraction(1, 20), "[B] 1/60 <= 1/20")
# margin condition at P = 1/2: (L - mult)/60 < P/2 - 1/20 = 1/5
check(Fraction(11, 60) < Fraction(1, 5), "[B] L - mult <= 11 suffices at P = 1/2")
check(not (Fraction(12, 60) < Fraction(1, 5)), "[B] L - mult = 12 does not at P = 1/2")
# at A^(L-1)C every nonzero counter has L - mult = 1, but P is unknown
check(all(len(bad_set(S1, p1, r)) == 1 for r in range(1, L)),
      "[B] every nonzero counter of A^(L-1)C has |bad(r)| = 1")

# ---------------------------------------------------------------- [C]
print("[C] the singleton-origin lemma and the vote inequalities on a toy")
S3 = "AACGA"
k3 = 2
p3, c3, Ploc3, Pvote3, Q3, Ptot3 = read_law_toy(S3, k3)
r3 = prof(S3, k3, p3)
L3 = len(S3)
check(c3 == "C" and p3 == 2, "[C] c* = C at p = 2 on AACGA")
for d in range(L3):
    bound = min(r3[d], K(S3[(p3 - d) % L3], c3))
    check(Ploc3[d] <= bound,
          "[C] P_%d <= min(r_%d, K(S[p-d],c*))  (%s <= %s)"
          % (d, d, dec(Ploc3[d]), dec(bound)))
for d in range(1, L3):
    check(Ploc3[d] <= SIX, "[C] P_%d <= 1/60" % d)
check(sum(Ploc3) == Ptot3, "[C] located masses sum to P")
for a in ALPHA:
    lo = Q3[a] - Ptot3 / 20
    hi = Q3[a] + Ptot3 / 20
    check(lo <= Pvote3[a] <= hi,
          "[C] Q_%s - P/20 <= P[vote=%s] <= Q_%s + P/20  (%s <= %s <= %s)"
          % (a, a, a, dec(lo), dec(Pvote3[a]), dec(hi)))
naive = dict((a, Fraction(14, 15) * Q3[a] + Ptot3 / 60) for a in ALPHA)
diff = max(abs(naive[a] - Pvote3[a]) for a in ALPHA)
check(diff > 0, "[C] the naive vote identity Q_a*(14/15)+P/60 is not exact (max diff %s)"
      % dec(diff))

# ---------------------------------------------------------------- [D]
print("[D] margins and the Hoeffding union")
ploc = Fraction(2019089894973348173767, 2621440000000000000000)
check(ploc >= Fraction(3, 4), "[D] p_loc >= 3/4")
Rf = 2 * ploc - 1 - Fraction(1, 10)
check(Rf == Fraction(577297894973348173767, 1310720000000000000000),
      "[D] FKG-free threshold Rf = 0.440443...")
check(Rf > Fraction(1, 4), "[D] Rf > 1/4")
P = Fraction(1, 2)
B = Fraction(10, 60)
margin = P - 2 * B - Fraction(1, 10)
check(margin == Fraction(1, 15), "[D] margin P - 2B - 1/10 = 1/15 at P=1/2, D=10")
u = 3
n = 4 * L * (u + 2)
q16 = Q ** 16
check(15 * (L - 16) * Q ** 15 / 60 > Fraction(1, 4),
      "[D] family bound on R > 1/4")
atanh = sum(Fraction(1, 17) ** (2 * i + 1) / (2 * i + 1) for i in range(40))
check(2 * atanh >= Fraction(2, 17), "[D] ln(9/8) = 2 atanh(1/17) >= 2/17")
a_exp = Fraction(n) * margin ** 2 / 2
# need L exp(-a_exp) <= 2^-(u+3); with L <= 2^9 it suffices a_exp >= 15 ln 2,
# and ln 2 < 7/10 gives the rational bound 15*7/10
check(L <= 2 ** 9, "[D] L <= 2^9")
need = Fraction(15 * 7, 10)
check(a_exp > need, "[D] n margin^2/2 = %s > 15 ln 2 bound %s"
      % (dec(a_exp), dec(need)))

# ---------------------------------------------------------------- [E]
print("[E] note-text checks")
HERE = Path(__file__).resolve().parent
note = HERE / "x10-o5-vote-506.md"
if note.exists():
    text = note.read_text()
    for s in ["singleton-origin", "16 (19/20)^15/60", "B_r <= (L - mult(S[p+r]))/60",
              "sum_{d in bad(r)} r_d", "stays **OPEN**"]:
        check(s in text, "[E] note contains %r" % s)
else:
    check(False, "[E] note file exists")

print()
print("%d checks, %d failed" % (CHECKS, FAILED))
sys.exit(1 if FAILED else 0)
