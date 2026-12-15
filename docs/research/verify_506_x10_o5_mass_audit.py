#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o5-mass-506.md
(#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written for the audit x10-o5-mass-review-506.md from the definitions only:
no code is shared with the packet's verify_506_x10_o5_mass.py, and the block
automaton below is a different automaton (distances to the last and second-last
non-A observed position) from the packet's (pending-Q gaps).

Standard library and fractions.Fraction/integer arithmetic only; no
randomness; no floating point in any decision.  Decimal displays are
truncations produced by exact integer scaling.

Checks:
  [A] block probability p_B of a B-block of A-truth positions (independent
      automaton), the B=16 closed form, p_24 against the packet's fraction,
      rigorous two-sided brackets from truncated direct enumeration, and a
      scaled-down ring toy (k=2, L=12) where the whole Theorem 4.3 structure
      (block success => ring-active, S <= X, independence from 0-activity)
      is checked exhaustively;
  [B] the binomial values, their comparisons with 1/3 and 1/20, p_loc from
      the geometric gaps, and monotonicity in the block count;
  [C] the exact shift profiles of A^399C and the S1 instance at L=400, the
      good-shift counts and linear R lower bounds at several lengths,
      membership at several lengths, and the A^{L-2}CG good-shift bound;
  [D] the 1/57 span lemma on exhaustive toys by the literal read law, and
      the insufficiency sum at A^399C, d=16;
  [E] the note and gap-map text (decimals displayed rounded up, A^{L-2}CG
      undecided, universal O5 OPEN, AUDIT-STATUS present).

Run from the repository root:
  python3 docs/research/verify_506_x10_o5_mass_audit.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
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


def ceil_dec(x, digits=15):
    """Smallest displayed decimal of precision `digits` that is >= x."""
    scale = 10 ** digits
    n = -((-x.numerator * scale) // x.denominator)
    return "%d.%0*d" % (n // scale, digits, n % scale)


def K(a, b):
    return Q if a == b else SIX


def window(S, i, k=16):
    L = len(S)
    return tuple(S[(i + s) % L] for s in range(k))


# ---------------------------------------------------------------- [A] blocks
def block_prob(B, k=16):
    """Exact P[a B-block of A-truth positions has a k-window with exactly one
    Q and no B].  State: capped distances to the last D (d1, type t1) and to
    the second-last D (d2), plus a found flag.  A window [i-k+1, i] succeeds
    iff d1 <= k-1, t1 == Q, d2 > k-1."""
    cap = k
    dp = {(cap, 0, cap, 0): 1}
    for i in range(B):
        nd = {}
        for (d1, t1, d2, f), w in dp.items():
            cand = [((min(cap, d1 + 1), t1, min(cap, d2 + 1)), 57)]
            for t, wt in ((0, 1), (1, 2)):
                cand.append(((0, t, min(cap, d1 + 1)), wt))
            for (n1, nt, n2), wt in cand:
                nf = f
                if i >= k - 1 and n1 <= k - 1 and nt == 0 and n2 > k - 1:
                    nf = 1
                key = (n1, nt, n2, nf)
                nd[key] = nd.get(key, 0) + w * wt
        dp = nd
    tot = sum(w for (_, _, _, f), w in dp.items())
    found = sum(w for (_, _, _, f), w in dp.items() if f)
    assert tot == 60 ** B, (tot, 60 ** B)
    return Fraction(found, 60 ** B)


def block_prob_direct(B, k=16):
    """Exact by enumerating every type string of a B-block (small B only)."""
    tot = Fraction(0)
    for types in product("AQB", repeat=B):
        w = Fraction(1)
        for t in types:
            w *= {"A": Fraction(57, 60), "Q": Fraction(1, 60), "B": Fraction(2, 60)}[t]
        ok = any(types[s:s + k].count("Q") == 1 and "B" not in types[s:s + k]
                 for s in range(B - k + 1))
        if ok:
            tot += w
    return tot


def block_prob_trunc(B, kmax, k=16):
    """Lower bound: configurations with <= kmax non-A positions, direct window check."""
    tot = Fraction(0)
    for n in range(kmax + 1):
        for dpos in combinations(range(B), n):
            for tys in product("QB", repeat=n):
                types = ["A"] * B
                w = Fraction(57, 60) ** (B - n)
                for pos, t in zip(dpos, tys):
                    types[pos] = t
                    w *= Fraction(1, 60) if t == "Q" else Fraction(2, 60)
                if any(types[s:s + k].count("Q") == 1 and "B" not in types[s:s + k]
                       for s in range(B - k + 1)):
                    tot += w
    return tot


def bin_le1(m, p):
    return (1 - p) ** m + m * p * (1 - p) ** (m - 1)


def tail_bound(B, kmax):
    """P[#D >= kmax+1] for #D ~ Bin(B, 1/20) (D iid with p = 3/60)."""
    p = Fraction(1, 20)
    return sum(comb(B, n) * p ** n * (1 - p) ** (B - n) for n in range(kmax + 1, B + 1))


P24 = Fraction(5647542716486874330340328240693, 25165824000000000000000000000000)

# [A] block values
p16 = block_prob(16)
check(p16 == 16 * SIX * Q ** 15, "[A] B=16 automaton equals 16*(1/60)*(19/20)^15")
p24 = block_prob(24)
check(p24 == P24, "[A] p_24 equals the packet's exact fraction")
for kk in (2, 3, 4):
    check(block_prob(8, kk) == block_prob_direct(8, kk),
          "[A] automaton equals direct enumeration at B=8, k=%d" % kk)
lo3, tail3 = block_prob_trunc(24, 3), tail_bound(24, 3)
lo4, tail4 = block_prob_trunc(24, 4), tail_bound(24, 4)
check(lo3 <= p24 <= lo3 + tail3, "[A] p_24 bracketed by |D|<=3 enumeration + tail")
check(lo4 <= p24 <= lo4 + tail4, "[A] p_24 bracketed by |D|<=4 enumeration + tail")

# scaled-down ring toy: k=2, L=12, truth C at 0 and A elsewhere.  Exhaustive over
# all 3^12 type strings.  Checks block success => ring-active, S <= X, and the
# exact factorisation of {S <= 1} with {0 not active}.
LTOY, KTOY = 12, 2
PT = 0
weights_toy = [(1, 57, 2)] + [(57, 1, 2)] * (LTOY - 1)


def active_qs(types, k):
    L = len(types)
    D = [i for i, t in enumerate(types) if t]
    if not D:
        return []
    out = []
    for idx, q in enumerate(D):
        if types[q] != 1:
            continue
        prev = D[idx - 1] if idx > 0 else D[-1] - L
        nxt = D[idx + 1] if idx < len(D) - 1 else D[0] + L
        a, b = q - prev, nxt - q
        if len(D) == 1:
            a = b = L
        if a + b >= k + 1:
            out.append(q)
    return out


def block_success(types, start, B, k):
    blk = types[start:start + B]
    return any(blk[s:s + k].count(1) == 1 and 2 not in blk[s:s + k] for s in range(B - k + 1))


P_X1 = Fraction(0)
P_S1 = Fraction(0)
P_0not = Fraction(0)
P_joint = Fraction(0)
P_X1_nonzero = Fraction(0)
S_LE_X = True
blocks = [(2, 4), (6, 4)]
for types in product((0, 1, 2), repeat=LTOY):
    w = Fraction(1)
    for t, (wa, wq, wb) in zip(types, weights_toy):
        w *= (wa if t == 0 else wq if t == 1 else wb)
    w /= 60 ** LTOY
    act = active_qs(types, KTOY)
    X = len(act)
    S = sum(1 for st, B in blocks if block_success(types, st, B, KTOY))
    z0 = 0 in act
    if S > X:
        S_LE_X = False
    if X == 1:
        P_X1 += w
        if act[0] != 0:
            P_X1_nonzero += w
    if S <= 1:
        P_S1 += w
    if not z0:
        P_0not += w
    if S <= 1 and not z0:
        P_joint += w
check(S_LE_X, "[A] toy: block successes <= active Qs in every configuration")
check(P_X1 <= P_S1, "[A] toy: P[X=1] <= P[S<=1]")
check(P_joint == P_S1 * P_0not, "[A] toy: {S<=1} factorises with {0 not active}")
check(P_X1_nonzero <= P_joint, "[A] toy: {X=1, active != 0} <= {S<=1} cap {0 not active}")
p4 = block_prob(4, KTOY)
check(P_S1 == bin_le1(2, p4), "[A] toy: P[S<=1] equals Bin(2,p_4)<=1 exactly")

# ---------------------------------------------------------------- [B] binomial, p_loc
fb15, fb14 = bin_le1(15, p24), bin_le1(14, p24)
check(fb15 <= Fraction(1, 3), "[B] Bin(15,p_24)<=1 <= 1/3")
check(fb14 <= Fraction(1, 3), "[B] Bin(14,p_24)<=1 <= 1/3")
check(dec(fb15) == "0.118035692508666" and fb15 > Fraction(118035692508666, 10 ** 15),
      "[B] fb15 truncates downward (repair R-O5M-2 needed)")
check(dec(fb14) == "0.143942876035562" and fb14 > Fraction(143942876035562, 10 ** 15),
      "[B] fb14 truncates downward (repair R-O5M-2 needed)")
check(Fraction(int(ceil_dec(fb15).replace(".", "")), 10 ** 15) > fb15, "[B] rounded-up fb15 is an upper bound")
check(Fraction(int(ceil_dec(fb14).replace(".", "")), 10 ** 15) > fb14, "[B] rounded-up fb14 is an upper bound")

bad = Fraction(0)
for a in range(1, 16):
    for b in range(1, 17 - a):
        bad += Q ** (a - 1) * Fraction(1, 20) * Q ** (b - 1) * Fraction(1, 20)
p0act = Fraction(57, 60) * (1 - bad)
p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
check(p0act == p_loc, "[B] P[0 active] equals the imported p_loc")
# the anchor note's form: (19/20) * P[a+b>=17] with sentinel 16
pr = {d: Q ** (d - 1) * Fraction(1, 20) for d in range(1, 16)}
pr[16] = Q ** 15
check(Q * sum(pr[a] * pr[b] for a in pr for b in pr if a + b >= 17) == p_loc,
      "[B] p_loc equals (19/20) P[a+b>=17] (anchor note form)")
check(fb15 * (1 - p_loc) <= Fraction(1, 20), "[B] A-family singleton bound <= 1/20")
check(fb14 * (1 - p_loc) <= Fraction(1, 20), "[B] S1-family singleton bound <= 1/20")
check(dec(fb15 * (1 - p_loc)) == "0.027122044288440", "[B] A-family value display")
check(dec(fb14 * (1 - p_loc)) == "0.033074953650611", "[B] S1-family value display")
check(all(bin_le1(m + 1, p24) < bin_le1(m, p24) for m in range(1, 40)),
      "[B] P[Bin(m,p_24)<=1] is decreasing in m")
check(Fraction(2, 60) <= Fraction(1, 20), "[B] multiplicity bound 2/60 <= 1/20")

# ---------------------------------------------------------------- [C] profiles and R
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
    return c, p, rd, sum(rd[d] for d in range(1, L))


def primitive(S):
    L = len(S)
    return all(any(S[i] != S[(i + q) % L] for i in range(L)) for q in range(1, L))


def has_dup_window(S, k=16):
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
    return sum(1 for d in range(L) if all(window(S, p - j - d, k) == a16 for j in range(k)))


L = 400
SA = "A" * (L - 1) + "C"
cA, pA, rdA, RA = profile(SA)
check(primitive(SA) and has_dup_window(SA) and Counter(SA)["C"] == 1,
      "[C] A^399C primitive, SING, not H^(16)")
check(RA == Fraction(5833547812900836967421, 122880000000000000000),
      "[C] R(A^399C) equals the audited value")
check(good_count(SA, pA) == L - 31, "[C] A^399C has L-31 good shifts")
r_good = 16 * Q ** 15 * SIX
check(all(rdA[d] == r_good for d in range(16, L - 15)),
      "[C] A^399C r_d = r_good on every good shift")
check((L - 31) * r_good > Fraction(1, 4), "[C] A-family linear R bound > 1/4 at L=400")
check(all(sum(1 for d in range(1, L) if SA[(pA + r - d) % L] != SA[(pA + r) % L]) ==
          (L - 1 if r == 0 else 1) for r in range(L)),
      "[C] A^399C bad-set sizes L-1 at 0 and 1 elsewhere")

S1 = ["A"] * L
S1[0] = "C"
S1[200] = "G"
S1 = "".join(S1)
c1, p1, rd1, R1 = profile(S1)
check(primitive(S1) and has_dup_window(S1) and Counter(S1)["C"] == 1 and Counter(S1)["G"] == 1,
      "[C] S1 instance primitive, SING, not H^(16)")
check(good_count(S1, p1) == L - 62, "[C] S1 instance has L-62 good shifts")
check((L - 62) * r_good > Fraction(1, 4), "[C] S1 linear R bound > 1/4 at L=400")
check(all(sum(1 for d in range(1, L) if S1[(p1 + r - d) % L] != S1[(p1 + r) % L]) ==
          (L - 1 if r in (0, 200) else 2) for r in range(L)),
      "[C] S1 bad-set sizes L-1 at the singletons and 2 elsewhere")

# membership and linear bounds at several lengths (the bound is uniform in L >= 400)
for LL in (400, 401, 424, 425, 500, 777):
    A = "A" * (LL - 1) + "C"
    B = ["A"] * LL
    B[0] = "C"
    B[LL // 2] = "G"
    B = "".join(B)
    okA = primitive(A) and has_dup_window(A) and Counter(A)["C"] == 1
    okB = primitive(B) and has_dup_window(B)
    check(okA and okB, "[C] membership at L=%d" % LL)
    check(good_count(A, LL - 1) >= LL - 31 and good_count(B, 0) >= LL - 62,
          "[C] good-shift counts at L=%d" % LL)
    check((LL - 62) * r_good > Fraction(1, 4), "[C] linear R bound > 1/4 at L=%d" % LL)
    check((LL - 31) // 24 >= 15, "[C] at least 15 full 24-blocks in [16,L-16] at L=%d" % LL)

# A^{L-2}CG: the good-shift count with two adjacent defects
S2 = "A" * (L - 2) + "CG"
c2, p2, rd2, R2 = profile(S2)
r_good2 = 15 * Q ** 14 * SIX ** 2 + Q ** 15 * SIX
check(primitive(S2) and has_dup_window(S2), "[C] A^398CG primitive, not H^(16)")
check(good_count(S2, p2) == L - 32, "[C] A^398CG has L-32 good shifts")
check(all(rd2[d] == r_good2 for d in range(16, L - 15) if all(
        window(S2, p2 - j - d) == tuple("A" * 16) for j in range(16))),
      "[C] A^398CG r_d = r_good2 on every good shift")
check((L - 32) * r_good2 > Fraction(1, 4), "[C] A^398CG linear R bound > 1/4 at L=400")
check(R2 == Fraction(24792334186858730067289, 6635520000000000000000),
      "[C] R(A^398CG) equals the audited L=400 value")

# ---------------------------------------------------------------- [D] 1/57 span lemma
def span_toy(S, k):
    L = len(S)
    m = Counter(S)
    c = next(a for a in ALPHA if m[a] == 1)
    p = S.index(c)
    W = [window(S, p - j, k) for j in range(k)]
    mass = {}
    interval_ok = True
    span_ok = True
    for Y in product(ALPHA, repeat=L):
        hits = []
        for j in range(k):
            for t in range(L):
                if window(Y, t, k) == W[j]:
                    hits.append((j, (t + j) % L))
        if not hits:
            continue
        origins = {i for _, i in hits}
        if len(origins) != 1:
            continue
        Js = sorted({j for j, _ in hits})
        if Js != list(range(Js[0], Js[-1] + 1)):
            interval_ok = False
        i = origins.pop()
        a, b = Js[0], Js[-1]
        U = range(-b, k - a)
        for u in U:
            if Y[(i + u) % L] != S[(p + u) % L]:
                span_ok = False
        for x in range(L):
            pr = Fraction(1, L)
            for u in range(L):
                pr *= K(S[(x + u) % L], Y[u])
            i0 = (p - x) % L
            d = (i0 - i) % L
            mass[(d, a, b)] = mass.get((d, a, b), Fraction(0)) + pr
    lemma_ok = True
    for (d, a, b), pr in mass.items():
        bound = Fraction(1)
        for u in range(-b, k - a):
            bound *= K(S[(p - d + u) % L], S[(p + u) % L])
        if pr > bound:
            lemma_ok = False
    return interval_ok, span_ok, lemma_ok, len(mass)


for S, k in (("ACGTA", 2), ("ATAGA", 2), ("ACGTAA", 3)):
    io, so, lo, nm = span_toy(S, k)
    check(io, "[D] %s k=%d: hit-offset sets are intervals" % (S, k))
    check(so, "[D] %s k=%d: located read agrees with S on the span" % (S, k))
    check(lo, "[D] %s k=%d: mass <= span product for all (d,J) (%d pairs)" % (S, k, nm))

ins = Fraction(0)
mset = set()
for a in range(16):
    for b in range(a, 16):
        U = range(-b, 16 - a)
        mm = sum(1 for u in U if SA[(pA - 16 + u) % L] != SA[(pA + u) % L])
        mset.add(mm)
        ins += Q ** len(U) * Fraction(1, 57) ** mm
check(mset == {1}, "[D] A^399C d=16: every hit interval has m = 1")
check(ins > Fraction(1, 20), "[D] summed span bound at A^399C d=16 exceeds 1/20")
check(dec(ins).startswith("0.828118666230"), "[D] insufficiency sum display")

# ---------------------------------------------------------------- [E] texts
HERE = Path(__file__).resolve().parent
note = (HERE / "x10-o5-mass-506.md").read_text(encoding="utf-8")
gap = (HERE / "m2-gap-map-506.md").read_text(encoding="utf-8")
for s in ("0.118035692508666", "0.143942876035562", "0.027122044288440",
          "0.033074953650611", "0.229778329859410", "47.473533633633",
          "45.652880378268", "0.828118666230", "unaudited",
          "O5 stays **OPEN**", "A^{L-2}CG` is **not** decided"):
    check(s in note, "[E] note contains %r" % s[:40])
check("0.118035692508667" in note and "0.143942876035563" in note
      and "0.027122044288441" in note and "0.033074953650612" in note,
      "[E] note displays the rounded-up upper bounds (repair R-O5M-2)")
check("R > 1/4` holds by the" in note, "[E] A^{L-2}CG R provenance repaired (R-O5M-1)")
check("O5 stays **OPEN**" in gap and "ENTRY E23" in gap, "[E] gap map keeps O5 OPEN")
check("AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs**"
      in gap, "[E] O5 gap-map entry carries the mass AUDIT-STATUS")
check("x10-o5-mass-review-506.md" in gap, "[E] gap map points to the mass review")

print("checks:", CHECKS, "failed:", FAILED)
print("[A] p24 =", dec(p24), " p16 =", dec(p16), " p4(k=2) =", dec(p4))
print("[A] toy P[X=1] =", dec(P_X1), " P[Bin(2,p4)<=1] =", dec(bin_le1(2, p4)),
      " joint =", dec(P_joint), " product =", dec(P_S1 * P_0not))
print("[B] fb15 =", dec(fb15), " fb14 =", dec(fb14), " 1-p_loc =", dec(1 - p_loc))
print("[B] B0 bounds:", dec(fb15 * (1 - p_loc)), dec(fb14 * (1 - p_loc)))
print("[C] R(A^399C) =", dec(RA), " R(S1) =", dec(R1), " R(A^398CG) =", dec(R2))
print("[D] span insufficiency sum =", dec(ins))
raise SystemExit(1 if FAILED else 0)
