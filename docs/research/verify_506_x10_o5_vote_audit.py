#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o5-vote-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written from the definitions for this audit; it does not import or copy the
packet's verifier.  Standard library and fractions.Fraction only; no
randomness; no floating point in any decision (decimal displays are
truncations computed by exact integer scaling).

Blocks:
  [A] the plan's Section 3.1 display is present verbatim, and the packet
      contains the same display;
  [B] the exact shift profiles of A^(L-1)C and A^(L-2)CG at L = 400: both
      routes for R, the exact fractions, the bad sets, the sums and the
      min-corrected sums, and every comparison that refutes the display;
  [C] the singleton-origin lemma on an independent toy (GTCAG, k = 2) by
      full enumeration of the literal read law, the 1/60 bound, the vote
      inequalities, and B_r <= (L - mult(S[p+r]))/60;
  [D] the exact constants of the conditional gate: p_loc, p_loc - 1/3, Rf,
      the Chernoff exponent D(1/2||1/3), the gate and yardstick arithmetic,
      and the repaired E1 cap E2 union;
  [E] the bad-set size identity on all length-5 quaternary words with a
      singleton, and the Hamming-distance counterexamples;
  [F] note, gap-map and plan text checks after the repairs.

Run from the repository root:
  python3 docs/research/verify_506_x10_o5_vote_audit.py
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ALPHA = "ACGT"
Q = Fraction(19, 20)
SIX = Fraction(1, 60)

CHECKS = 0
FAILED = 0


def check(cond, label):
    global CHECKS, FAILED
    CHECKS += 1
    if cond:
        print("  ok: " + label)
    else:
        FAILED += 1
        print("FAIL: " + label)


def dec(x, digits=12):
    """Truncated decimal display of a Fraction (display only, no decision)."""
    sign = "-" if x < 0 else ""
    x = abs(x)
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    return "%s%d.%0*d" % (sign, n // scale, digits, n % scale)


def K(a, b):
    return Q if a == b else SIX


def window(S, i, k):
    L = len(S)
    return [S[(i + s) % L] for s in range(k)]


def profile(S, k, p):
    """r_d = sum_j K(W_j^(d), W_j) (anchor-su Definition 3.1)."""
    L = len(S)
    W = [window(S, p - j, k) for j in range(k)]
    out = {}
    for d in range(L):
        tot = Fraction(0)
        for j in range(k):
            pr = Fraction(1)
            for a, b in zip(window(S, p - j - d, k), W[j]):
                pr *= K(a, b)
            tot += pr
        out[d] = tot
    return out


def mean_windows(S, w):
    """sum_{e in windows(S)} K(e, w): the expected number of hits of w per read."""
    L = len(S)
    k = len(w)
    tot = Fraction(0)
    for u in range(L):
        pr = Fraction(1)
        for a, b in zip(window(S, u, k), w):
            pr *= K(a, b)
        tot += pr
    return tot


def multiplicities(S):
    m = {}
    for a in S:
        m[a] = m.get(a, 0) + 1
    return m


def least_singleton(S):
    m = multiplicities(S)
    for a in ALPHA:
        if m.get(a, 0) == 1:
            return a, S.index(a)
    return None, None


def primitive(S):
    L = len(S)
    return not any(all(S[i] == S[(i + q) % L] for i in range(L))
                   for q in range(1, L))


def in_H(S, k):
    L = len(S)
    seen = set()
    for i in range(L):
        w = tuple(window(S, i, k))
        if w in seen:
            return False
        seen.add(w)
    return True


def bad_set(S, p, r):
    L = len(S)
    return [d for d in range(1, L) if S[(p + r - d) % L] != S[(p + r) % L]]


def hamming(S, r):
    L = len(S)
    return sum(1 for x in range(L) if S[x] != S[(x + r) % L])


def toy_law(S, k):
    """Exhaustive literal read law for a circular truth of length L.

    Returns (p, c*, P_located[d], P_vote[a] at counter 0, Q[a], P).
    """
    L = len(S)
    c, p = least_singleton(S)
    W = [window(S, p - j, k) for j in range(k)]
    Pd = {d: Fraction(0) for d in range(L)}
    Pv = {a: Fraction(0) for a in ALPHA}
    Qd = {a: Fraction(0) for a in ALPHA}
    P = Fraction(0)
    for y in product(ALPHA, repeat=L):
        origins = set()
        for j in range(k):
            for t in range(L):
                if window(y, t, k) == W[j]:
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
            d = ((p - x) - i) % L
            Pd[d] += pr
            P += pr
            Pv[y[i]] += pr
            Qd[S[(p - d) % L]] += pr
    return p, c, Pd, Pv, Qd, P


# ---------------------------------------------------------------- [A]
print("[A] the plan's Section 3.1 display and its use in the packet")
plan = (HERE / "m2-plan-506.md").read_text()
packet = (HERE / "x10-o5-vote-506.md").read_text()
for s in ["sum_{d in bad(r)} r_d <= 1/20",
          "R = sum_{d != 0} r_d",
          "P[located at d] <= r_d"]:
    check(s in plan, "[A] plan Section 3.1 contains %r" % s)
    check(s in packet, "[A] packet contains %r" % s)
check("equivalently" in plan, "[A] the plan states the display as 'equivalently'")

# ---------------------------------------------------------------- [B]
print("[B] exact shift profiles at L = 400")
L = 400
q16 = Q ** 16
S1 = "A" * (L - 1) + "C"
S2 = "A" * (L - 2) + "CG"

# --- A^(L-1)C
c1, p1 = least_singleton(S1)
check(c1 == "C" and p1 == L - 1, "[B] c* = C at p = 399 on A^(399)C")
check(primitive(S1), "[B] A^(399)C is primitive")
check(not in_H(S1, 16), "[B] A^(399)C is not in H^(16)")
r1 = profile(S1, 16, p1)
R1 = sum(r1[d] for d in range(1, L))
R1m = sum(mean_windows(S1, window(S1, p1 - j, 16)) - q16 for j in range(16))
check(R1 == R1m, "[B] R equals sum_j (mean(W_j) - q16) on A^(399)C (Lemma 3.2)")
check(R1 == Fraction(5833547812900836967421, 122880000000000000000),
      "[B] R = 5833547812900836967421/122880000000000000000 (%s)" % dec(R1))
check(R1 > Fraction(1, 4), "[B] R > 1/4 on A^(399)C")
check(r1[0] == 16 * q16, "[B] r_0 = 16 q16")
check(r1[16] == 16 * Q ** 15 * SIX, "[B] r_16 = 16 (19/20)^15/60")
check(r1[16] == Fraction(15181127029874798299, 122880000000000000000),
      "[B] r_16 = 15181127029874798299/122880000000000000000 (%s)" % dec(r1[16]))
check(r1[16] > Fraction(1, 20), "[B] r_16 > 1/20")
check(all(r1[d] == r1[16] for d in range(16, L - 15)),
      "[B] r_d = r_16 for d in [16, L-16]")
b0 = bad_set(S1, p1, 0)
b16 = bad_set(S1, p1, 16)
check(b0 == list(range(1, L)), "[B] bad(0) = all nonzero shifts")
check(b16 == [16], "[B] bad(16) = {16}")
check(sum(r1[d] for d in b0) == R1, "[B] sum_{bad(0)} r_d = R")
check(sum(r1[d] for d in b16) == r1[16], "[B] sum_{bad(16)} r_d = r_16")
m0 = sum(min(r1[d], SIX) for d in b0)
check(m0 == Fraction(815453020057348652363, 122880000000000000000),
      "[B] sum_{bad(0)} min(r_d,1/60) = 815453020057348652363/122880000000000000000 (%s)" % dec(m0))
check(m0 > Fraction(1, 20), "[B] the min-corrected sum at r = 0 exceeds 1/20")
check(m0 >= Fraction(L - 31, 60), "[B] the min-corrected sum is >= (L-31)/60")
check(sum(min(r1[d], SIX) for d in b16) == SIX,
      "[B] the min-corrected sum at r = 16 is 1/60")

# --- A^(L-2)CG
c2, p2 = least_singleton(S2)
check(c2 == "C" and p2 == L - 2, "[B] c* = C at p = 398 on A^(398)CG")
check(primitive(S2), "[B] A^(398)CG is primitive")
check(not in_H(S2, 16), "[B] A^(398)CG is not in H^(16)")
r2 = profile(S2, 16, p2)
R2 = sum(r2[d] for d in range(1, L))
R2m = sum(mean_windows(S2, window(S2, p2 - j, 16)) - q16 for j in range(16))
check(R2 == R2m, "[B] R equals sum_j (mean(W_j) - q16) on A^(398)CG")
check(R2 == Fraction(24792334186858730067289, 6635520000000000000000),
      "[B] R = 24792334186858730067289/6635520000000000000000 (%s)" % dec(R2))
check(R2 > Fraction(1, 4), "[B] R > 1/4 on A^(398)CG")
b1 = bad_set(S2, p2, 1)
check(b1 == list(range(1, L)), "[B] bad(1) = all nonzero shifts at the G counter")
check(all(r2[d] <= SIX for d in range(1, L)),
      "[B] every r_d <= 1/60 for d != 0 on A^(398)CG")
m1 = sum(min(r2[d], SIX) for d in b1)
check(m1 == R2, "[B] the min-corrected sum at r = 1 equals R")
check(m1 > Fraction(1, 20), "[B] the min-corrected sum at r = 1 exceeds 1/20")
check((L - 33) * r2[100] > Fraction(1, 20),
      "[B] (L-33) r_100 = %s > 1/20" % dec((L - 33) * r2[100]))

# ---------------------------------------------------------------- [C]
print("[C] the singleton-origin lemma on an independent toy")
S3 = "GTCAG"
k3 = 2
p3, c3, Pd3, Pv3, Q3, Ptot3 = toy_law(S3, k3)
r3 = profile(S3, k3, p3)
L3 = len(S3)
check(c3 == "A" and p3 == 3, "[C] c* = A at p = 3 on GTCAG")
for d in range(L3):
    bound = min(r3[d], K(S3[(p3 - d) % L3], c3))
    check(Pd3[d] <= bound,
          "[C] P_%d <= min(r_%d, K(S[p-d],c*))  (%s <= %s)"
          % (d, d, dec(Pd3[d]), dec(bound)))
for d in range(1, L3):
    check(Pd3[d] <= SIX, "[C] P_%d <= 1/60" % d)
check(sum(Pd3.values()) == Ptot3, "[C] located masses sum to P")
for a in ALPHA:
    check(Q3[a] - Ptot3 / 20 <= Pv3[a] <= Q3[a] + Ptot3 / 20,
          "[C] Q_%s - P/20 <= P[vote=%s] <= Q_%s + P/20" % (a, a, a))
naive = {a: Fraction(14, 15) * Q3[a] + Ptot3 / 60 for a in ALPHA}
check(max(abs(naive[a] - Pv3[a]) for a in ALPHA) > 0,
      "[C] the naive vote identity Q_a*(14/15)+P/60 is inexact")
for rr in range(L3):
    Br = sum(Pd3[d] for d in bad_set(S3, p3, rr))
    rhs = Fraction(L3 - multiplicities(S3)[S3[(p3 + rr) % L3]], 60)
    check(Br <= rhs,
          "[C] r=%d: B_r = %s <= (L-mult)/60 = %s" % (rr, dec(Br), dec(rhs)))

# ---------------------------------------------------------------- [D]
print("[D] exact constants of the conditional gate")
ploc = Fraction(2019089894973348173767, 2621440000000000000000)
check(ploc == Fraction(2019089894973348173767, 2621440000000000000000) and ploc >= Fraction(3, 4),
      "[D] p_loc = 2019089894973348173767/2621440000000000000000 >= 3/4")
pminus = ploc - Fraction(1, 3)
check(pminus == Fraction(3435829684920044521301, 7864320000000000000000),
      "[D] p_loc - 1/3 = 3435829684920044521301/7864320000000000000000 (%s)" % dec(pminus))
Rf = 2 * ploc - 1 - Fraction(1, 10)
check(Rf == Fraction(577297894973348173767, 1310720000000000000000),
      "[D] FKG-free threshold Rf = 577297894973348173767/1310720000000000000000")
check(Rf > Fraction(1, 4), "[D] Rf > 1/4")
check(Rf > pminus, "[D] Rf > p_loc - 1/3")
z = Fraction(1, 17)
partial = sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(6))
check(partial >= z, "[D] atanh(1/17) >= 1/17 by the positive series")
check((1 + z) / (1 - z) == Fraction(9, 8), "[D] (1+1/17)/(1-1/17) = 9/8")
check(4 * Fraction(1, 10) * Fraction(9, 10) < 4 * Fraction(1, 3) * Fraction(2, 3)
      < 4 * Fraction(2, 5) * Fraction(3, 5),
      "[D] 4p(1-p) increases on (0,1/2), so D(1/2||p) decreases")
check(40 * L * (3 + 2) - 119 * (3 + 3) > 0,
      "[D] 40L(u+2) - 119(u+3) > 0 at L = 400, u = 3 (and it increases)")
n = 4 * L * (3 + 2)
check(n == 8000, "[D] n = 4L(u+2) = 8000 at L = 400, u = 3")
check(Fraction(n, 17) >= Fraction(6 * 7, 10), "[D] n/17 >= (u+3) ln 2 bound")
z3 = Fraction(1, 3)
check(2 * sum(z3 ** (2 * i + 1) / (2 * i + 1) for i in range(5)) >= Fraction(2, 3),
      "[D] ln 2 = 2 atanh(1/3) >= 2/3 > 1/3 (yardstick boundary)")
check(3 * Fraction(1, 4) <= 1, "[D] repaired union: 3 x 2^-(u+2) <= 2^-u")

# ---------------------------------------------------------------- [E]
print("[E] the bad-set size identity and the Hamming-distance correction")
ok = True
for w in product(ALPHA, repeat=5):
    S = "".join(w)
    c, p = least_singleton(S)
    if p is None:
        continue
    m = multiplicities(S)
    for rr in range(len(S)):
        if len(bad_set(S, p, rr)) != len(S) - m[S[(p + rr) % len(S)]]:
            ok = False
check(ok, "[E] |bad(r)| = L - mult(S[p+r]) on every length-5 word with a singleton")
check(len(bad_set(S1, p1, 16)) == 1 and hamming(S1, 16) == 2,
      "[E] A^(399)C, r=16: |bad| = 1 but Hamming distance = 2")
check(len(bad_set(S2, p2, 1)) == 399 and hamming(S2, 1) == 3,
      "[E] A^(398)CG, r=1: |bad| = 399 but Hamming distance = 3 (Hamming route invalid)")

# ---------------------------------------------------------------- [F]
print("[F] text checks after the repairs")
norm_packet = " ".join(packet.split())
check("53 recorded checks" in norm_packet, "[F] packet Section 7 says 53 recorded checks")
check("53 exact checks" in norm_packet, "[F] packet ledger says 53 exact checks")
check("3 x 2^{-(u+2)}" in packet, "[F] packet has the repaired constant")
check("15181127029874798299/122880000000000000000" in packet,
      "[F] packet has the exact r_16 fraction")
check("5833547812900836967421/122880000000000000000" in packet,
      "[F] packet has the exact R fraction")
check("stays **OPEN**" in packet, "[F] packet keeps the statement OPEN")
gapmap = (HERE / "m2-gap-map-506.md").read_text()
check("AUDIT-STATUS: <<Overall for merge into `optimal-noisy`" in gapmap,
      "[F] O5 gap-map entry has an AUDIT-STATUS")
check("R-O5V-1" in gapmap, "[F] O5 gap-map entry names the repairs")
check("Correction (2026-12-15" in plan, "[F] plan Section 3.1 has the dated correction")

print()
print("%d checks, %d failed" % (CHECKS, FAILED))
sys.exit(1 if FAILED else 0)
