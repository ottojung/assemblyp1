#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o5-mass-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L).

Standard library and fractions.Fraction/integer arithmetic only; no
randomness; no floating point in any decision.  Decimal displays are
truncations computed by exact integer scaling.  The checks support:

  [A] the block probability p_24 (exact gap DP over one 24-block of
      A-truth positions), its B=16 closed-form cross-check, the
      position-0 activity probability (geometric gap sum, equal to the
      imported p_loc), and the binomial bounds used for P <= 1/3
      (nonvacuity) and B_0 <= 1/20 on the two named families;
  [B] the exact R values of A^399C and of the S1 instance at L=400,
      primitivity, SING membership, failure of H^(16), the good-shift
      counts behind the linear R lower bounds, and every bad-set size;
  [C] the 1/57 span lemma on an exhaustive k=2 toy by the literal read
      law, and the exact insufficiency sum at A^399C, d=16;
  [D] a truncated-enumeration sanity check of the block DP;
  [E] note-text checks.

Run from the repository root:
  python3 docs/research/verify_506_x10_o5_mass.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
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


def dec(x, digits=15):
    sign = "-" if x < 0 else ""
    x = abs(x)
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    return "%s%d.%0*d" % (sign, n // scale, digits, n % scale)


def K(a, b):
    return Q if a == b else SIX


def window(S, i, k):
    L = len(S)
    return tuple(S[(i + s) % L] for s in range(k))


# ---------------------------------------------------------------- blocks
def decide_active(lg, b, i, B):
    """Pending Q (left gap lg, right gap b, capped at 16) decided by a D
    at position i (i=B for the virtual end D): active-in-block iff
    lg+b>=17, prev D position <= B-17, and next D position >= 16.
    Caps are exact: a capped value 16 stands for >=16, which already
    forces the sum and the prev condition (see the note, Lemma 3.2)."""
    if lg != 16 and b != 16 and lg + b < 17:
        return False
    if lg == 16 or b == 16:
        prev_ok = True
    else:
        prev_ok = (i - b - lg) <= B - 17
    return prev_ok and i >= 16


def block_p(B):
    """Exact probability that a 24-block (here length B) of A-truth
    positions contains a Q active within the block.  Integer DP with
    per-position weights A=57, Q=1, B=2 (denominator 60^B)."""
    dp = {(1, 'B', 0, 0): 1}  # virtual B at position -1
    for i in range(B):
        nd = {}
        for (a, tau, lg, found), w in dp.items():
            key = (min(a + 1, 16), tau, lg, found)
            nd[key] = nd.get(key, 0) + w * 57
            nf = 1 if (tau == 'Q' and decide_active(lg, a, i, B)) else found
            key = (1, 'Q', a, nf)
            nd[key] = nd.get(key, 0) + w * 1
            key = (1, 'B', 0, nf)
            nd[key] = nd.get(key, 0) + w * 2
        dp = nd
    tot = 0
    tot_found = 0
    for (a, tau, lg, found), w in dp.items():
        nf = 1 if (tau == 'Q' and decide_active(lg, a, B, B)) else found
        tot += w
        if nf:
            tot_found += w
    assert tot == 60 ** B
    return Fraction(tot_found, 60 ** B)


def block_p_trunc(B, kmax=3):
    """Exact sum over block configurations with at most kmax D's
    (a lower bound for block_p(B); sanity check of the DP)."""
    tot = Fraction(0)
    for k in range(kmax + 1):
        for dpos in combinations(range(B), k):
            for tys in product('QB', repeat=k):
                w = Fraction(57, 60) ** (B - k)
                types = ['A'] * B
                for pos, t in zip(dpos, tys):
                    types[pos] = t
                    w *= Fraction(1, 60) if t == 'Q' else Fraction(2, 60)
                D = [i for i, t in enumerate(types) if t != 'A']
                hit = False
                for idx, q in enumerate(D):
                    if types[q] != 'Q':
                        continue
                    prev = D[idx - 1] if idx > 0 else -1
                    nxt = D[idx + 1] if idx < len(D) - 1 else B
                    if (q - prev) + (nxt - q) >= 17 and prev <= B - 17 and nxt >= 16:
                        hit = True
                        break
                if hit:
                    tot += w
    return tot


def bin_le1(m, p):
    return (1 - p) ** m + m * p * (1 - p) ** (m - 1)


# ---------------------------------------------------------------- [A]
p24 = block_p(24)
p16 = block_p(16)
check(p16 == 16 * SIX * Q ** 15, "[A] B=16 block DP equals 16*(1/60)*(19/20)^15")
check(p24 == Fraction(5647542716486874330340328240693,
                       25165824000000000000000000000000),
      "[A] p_24 exact value")
# position-0 activity by geometric gaps (neighbours are A-truth)
bad = Fraction(0)
for a in range(1, 16):
    for b in range(1, 17 - a):
        bad += Q ** (a - 1) * SIX * 3 * Q ** (b - 1) * SIX * 3
# note: P(D at an A-truth position) = 3/60 = 1/20, P(A) = 19/20 above via Q,SIX*3
p0act = Fraction(57, 60) * (1 - bad)
p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
check(p0act == p_loc, "[A] P[position 0 active] equals imported p_loc")
fb15 = bin_le1(15, p24)
fb14 = bin_le1(14, p24)
check(fb15 <= Fraction(1, 3), "[A] Bin(15,p24)<=1 bound <= 1/3")
check(fb14 <= Fraction(1, 3), "[A] Bin(14,p24)<=1 bound <= 1/3")
check(fb15 * (1 - p0act) <= Fraction(1, 20), "[A] A-family B_0 bound <= 1/20")
check(fb14 * (1 - p0act) <= Fraction(1, 20), "[A] S1-family B_0 bound <= 1/20")
check(Fraction(2, 60) <= Fraction(1, 20), "[A] multiplicity bound 2/60 <= 1/20")

# ---------------------------------------------------------------- [B]
def profile(S, k=16):
    L = len(S)
    m = Counter(S)
    c = next(a for a in ALPHA if m[a] == 1)
    p = S.index(c)
    W = [window(S, p - j, k) for j in range(k)]
    rd = {}
    for d in range(L):
        tot = Fraction(0)
        for j in range(k):
            wd = window(S, p - j - d, k)
            h = sum(1 for a, b in zip(wd, W[j]) if a != b)
            tot += Q ** (k - h) * SIX ** h
        rd[d] = tot
    R = sum(rd[d] for d in range(1, L))
    return c, p, rd, R


def primitive(S):
    L = len(S)
    return all(any(S[i] != S[(i + q) % L] for i in range(L)) for q in range(1, L))


def has_duplicate_window(S, k=16):
    seen = set()
    for i in range(len(S)):
        w = window(S, i, k)
        if w in seen:
            return True
        seen.add(w)
    return False


def good_count(S, p, k=16):
    L = len(S)
    a16 = tuple("A" * k)
    n = 0
    for d in range(L):
        if all(window(S, p - j - d, k) == a16 for j in range(k)):
            n += 1
    return n


def bad_size(S, p, r):
    L = len(S)
    return sum(1 for d in range(1, L) if S[(p + r - d) % L] != S[(p + r) % L])


L = 400
SA = "A" * (L - 1) + "C"
cA, pA, rdA, RA = profile(SA)
check(primitive(SA), "[B] A^399C primitive")
check(Counter(SA)['C'] == 1 and cA == 'C' and pA == 399, "[B] A^399C SING, c*=C at 399")
check(has_duplicate_window(SA), "[B] A^399C not in H^(16)")
check(RA == Fraction(5833547812900836967421, 122880000000000000000),
      "[B] R(A^399C) exact imported value")
check(RA > Fraction(1, 4), "[B] R(A^399C) > 1/4")
r_good = 16 * Q ** 15 * SIX
check(all(rdA[d] == r_good for d in range(16, L - 15)),
      "[B] r_d = 16*(19/20)^15/60 on [16,L-16] for A^399C")
check(good_count(SA, pA) == L - 31, "[B] good shifts for A^399C: L-31")
check((L - 31) * r_good > Fraction(1, 4), "[B] A-family linear R bound > 1/4 at L=400")
check(bad_size(SA, pA, 0) == L - 1, "[B] A^399C |bad(0)| = L-1")
check(all(bad_size(SA, pA, r) == 1 for r in range(1, L)),
      "[B] A^399C |bad(r)| = 1 for r != 0")

S1 = ['A'] * L
S1[0] = 'C'
S1[200] = 'G'
S1 = ''.join(S1)
c1, p1, rd1, R1 = profile(S1)
check(primitive(S1), "[B] S1 instance primitive")
check(Counter(S1)['C'] == 1 and Counter(S1)['G'] == 1 and c1 == 'C' and p1 == 0,
      "[B] S1 instance SING, c*=C at 0")
check(has_duplicate_window(S1), "[B] S1 instance not in H^(16)")
check(R1 > Fraction(1, 4), "[B] R(S1 instance) > 1/4")
check(all('G' not in window(S1, p1 - j, 16) for j in range(16)),
      "[B] S1 anchor windows contain no G")
check(good_count(S1, p1) == L - 62, "[B] good shifts for S1 instance: L-62")
check((L - 62) * r_good > Fraction(1, 4), "[B] S1 linear R bound > 1/4 at L=400")
check(bad_size(S1, p1, 0) == L - 1 and bad_size(S1, p1, 200) == L - 1,
      "[B] S1 singleton counters have |bad| = L-1")
check(all(bad_size(S1, p1, r) == 2 for r in range(L) if r not in (0, 200)),
      "[B] S1 A-counters have |bad| = 2")

# ---------------------------------------------------------------- [C]
# Toy k=2, L=5, S=AACGA: exhaustive literal law; for every located
# (d, hit-offset interval J) the mass is at most the span product.
Stoy = "AACGA"
ktoy = 2
Ltoy = 5
ctoy = 'C'
ptoy = Stoy.index(ctoy)
Wtoy = [window(Stoy, ptoy - j, ktoy) for j in range(ktoy)]
mass = {}
interval_ok = True
for Y in product(ALPHA, repeat=Ltoy):
    hits = []
    for j in range(ktoy):
        for t in range(Ltoy):
            if window(Y, t, ktoy) == Wtoy[j]:
                hits.append((j, (t + j) % Ltoy))
    if not hits:
        continue
    origins = {i for _, i in hits}
    if len(origins) != 1:
        continue
    Js = sorted({j for j, _ in hits})
    if Js != list(range(Js[0], Js[-1] + 1)):
        interval_ok = False
    i = origins.pop()
    for x in range(Ltoy):
        pr = Fraction(1, Ltoy)
        for u in range(Ltoy):
            pr *= K(Stoy[(x + u) % Ltoy], Y[u])
        i0 = (ptoy - x) % Ltoy
        d = (i0 - i) % Ltoy
        mass[(d, Js[0], Js[-1])] = mass.get((d, Js[0], Js[-1]), Fraction(0)) + pr
check(interval_ok, "[C] toy hit-offset sets are intervals")
lemma_ok = True
for (d, a, b), pr in mass.items():
    U = range(-b, ktoy - a)
    bound = Fraction(1)
    for u in U:
        bound *= K(Stoy[(ptoy - d + u) % Ltoy], Stoy[(ptoy + u) % Ltoy])
    if pr > bound:
        lemma_ok = False
check(lemma_ok, "[C] 1/57 span lemma on toy: mass <= span product for all (d,J)")
# insufficiency at A^399C, d=16: every interval has exactly one mismatch
tot_ins = Fraction(0)
ms = set()
for a in range(16):
    for b in range(a, 16):
        U = range(-b, 16 - a)
        mm = sum(1 for u in U if SA[(pA - 16 + u) % L] != SA[(pA + u) % L])
        ms.add(mm)
        tot_ins += Q ** len(U) * Fraction(1, 57) ** mm
check(ms == {1}, "[C] A^399C d=16: mismatch count is 1 for every interval J")
check(tot_ins > Fraction(1, 20), "[C] summed span bound at d=16 exceeds 1/20 (insufficient)")

# ---------------------------------------------------------------- [D]
check(block_p_trunc(24, 3) <= p24, "[D] truncated |D|<=3 enumeration <= DP p_24")
check(block_p_trunc(16, 3) <= p16, "[D] truncated |D|<=3 enumeration <= DP p_16")

# ---------------------------------------------------------------- [E]
note = (Path(__file__).resolve().parent / "x10-o5-mass-506.md").read_text(encoding="utf-8")
for s in [
    "5647542716486874330340328240693/25165824000000000000000000000000",
    "0.224413184980029",
    "0.118035692508666",
    "0.143942876035562",
    "0.027122044288440",
    "0.033074953650611",
    "0.229778329859410",
    "47.473533633633",
    "45.652880378268",
    "0.828118666230",
    "unaudited",
    "O5 stays **OPEN**",
]:
    check(s in note, "[E] note contains %r" % s[:40])

print("checks:", CHECKS, "failed:", FAILED)
print("[A] p24 =", dec(p24), " fb15 =", dec(fb15), " fb14 =", dec(fb14))
print("[A] B0 bounds:", dec(fb15 * (1 - p0act)), dec(fb14 * (1 - p0act)))
print("[B] R(A^399C) =", dec(RA), " R(S1) =", dec(R1))
print("[C] span insufficiency sum =", dec(tot_ins))
raise SystemExit(1 if FAILED else 0)
