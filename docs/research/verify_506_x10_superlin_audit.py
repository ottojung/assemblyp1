#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-superlin-506.md.

#506 milestone 2, exactly eps = 1/20.  Standard library and
fractions.Fraction only; exact integer/Fraction arithmetic; no randomness;
no floating point in any decision.  Written independently of the shipped
verifier verify_506_x10_superlin.py, which is not imported.

Blocks:
  [A] the pair and the note's word notation
  [B] letter counts
  [C] homometricity at every lag (independent implementation)
  [D] different rotation classes
  [E] primitivity / C_506 / H_10
  [F] C3neq (count-3 non-equilateral) and SUPERLIN
  [G] R1mult (multiplicity reading), H_R1, H_V
  [H] H_ACAG^bal, NP1-home, COVER_anchor
  [I] A_dag (unique cyclic 9-mer with W <= 1/20)
  [J] the target set and the decoder-half decomposition identity
  [K] read law: exact reversal identity, exact toy laws, exact noisy
      single-lag counterexample at L = 402
  [L] what "lag-statistic" can mean: exact checks of the three versions
  [M] the general homometric family: every L >= 30
"""

from collections import Counter
from fractions import Fraction
from math import isqrt

CHECKS = 0


def ok(msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)
    ok(msg)


# ----------------------------------------------------------------------
# Basic circular-word tools (independent implementations).
# ----------------------------------------------------------------------
def word_from_positions(positions, L, letters="AC"):
    w = [letters[0]] * L
    for p in positions:
        w[p] = letters[1]
    return "".join(w)


def positions_of(w, ch="C"):
    return [i for i, x in enumerate(w) if x == ch]


def gaps_of(w, ch="C"):
    pos = positions_of(w, ch)
    return [pos[(i + 1) % len(pos)] - pos[i] if i + 1 < len(pos) else pos[0] + len(w) - pos[-1]
            for i in range(len(pos))]


def rotate(w, s):
    return w[s:] + w[:s]


def reflect(w):
    # reflection of the linear word = reverse; as a cyclic word this is a
    # rotation of the cyclic reflection i -> -i.
    return w[::-1]


def minimal_rotation(w):
    # Booth's algorithm, O(L), exact string comparisons.
    L = len(w)
    ww = w + w
    i, j, k = 0, 1, 0
    while i < L and j < L and k < L:
        a, b = ww[i + k], ww[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = i + k + 1
            if i <= j:
                i = j + 1
        else:
            j = j + k + 1
            if j <= i:
                j = i + 1
        k = 0
    return min(i, j)


def canonical(w):
    r = minimal_rotation(w)
    return w[r:] + w[:r]


def is_primitive(w):
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and w == w[d:] + w[:d]:
            return False
    return True


def pair_counts_circular(w):
    """pc[d][(a,b)] = #{j : w[j]=a, w[(j+d) % L]=b}; independent list of dicts."""
    L = len(w)
    out = []
    for d in range(L):
        c = Counter()
        for j in range(L):
            c[(w[j], w[(j + d) % L])] += 1
        out.append(dict(c))
    return out


def distance_multiset(w, ch="C"):
    pos = positions_of(w, ch)
    L = len(w)
    c = Counter()
    for x in pos:
        for y in pos:
            if x != y:
                c[(y - x) % L] += 1
    return c


def nine_mer_counts(w):
    L = len(w)
    c = Counter()
    for j in range(L):
        c[(w[j:] + w[:j])[:9]] += 1
    return c


def r1_nonloop_out_mult(w):
    """Non-loop out-edge multiplicity per 8-mer vertex, from the cyclic
    9-mer spectrum (multiplicity reading)."""
    L = len(w)
    out = Counter()
    for j in range(L):
        e = (w[j:] + w[:j])[:9]
        v, nxt = e[:8], e[1:]
        if v != nxt:
            out[v] += 1
    return out


def defects_to_periodic(w, p, ch="C"):
    """Exact min Hamming distance from w to any p-periodic word (p | L).
    Only the positions of ch differ from the majority letter here, so the
    minimum is sum over residue classes of min(#ch, #other)."""
    L = len(w)
    M = L // p
    cnt = Counter(x % p for x in positions_of(w, ch))
    total = 0
    for r in range(p):
        c = cnt.get(r, 0)
        total += min(c, M - c)
    return total


def equilateral_triples(L):
    """All 3-subsets {p, p+L/3, p+2L/3} when 3 | L."""
    if L % 3:
        return set()
    out = set()
    for p in range(L // 3):
        out.add(frozenset((p, p + L // 3, p + 2 * L // 3)))
    return out


# ======================================================================
# [A] The pair, and the note's word notation.
# ======================================================================
L = 402
m = 67
posS = (0, m, 4 * m)
posT = (2 * m, 3 * m, 5 * m)
S = word_from_positions(posS, L)
T = word_from_positions(posT, L)

require(L == 6 * m == 402, "[A] L = 402 = 6*67")
require(L >= 400, "[A] L >= 400 (A_dag range 400 <= L <= 4^9)")
require(positions_of(S) == [0, 67, 268] and positions_of(T) == [134, 201, 335],
        "[A] C positions {0,67,268} and {134,201,335}")

# The note writes S = C A^67 C A^201 C A^134.  Literally that string has
# length 405 and C positions {0,68,270}; the exponents are gap lengths,
# not A-run lengths.  The correct run notation is recorded here.
literal_S = "C" + "A" * 67 + "C" + "A" * 201 + "C" + "A" * 134
require(len(literal_S) == 405, "[A] literal C A^67 C A^201 C A^134 has length 405, not 402")
require(positions_of(literal_S) != [0, 67, 268],
        "[A] literal C A^67 C A^201 C A^134 has C positions {0,68,270}, not {0,67,268}")
run_S = "C" + "A" * 66 + "C" + "A" * 200 + "C" + "A" * 133
require(run_S == S, "[A] correct run notation S = C A^66 C A^200 C A^133")

# ======================================================================
# [B] Letter counts.
# ======================================================================
cS, cT = Counter(S), Counter(T)
require(cS == cT, "[B] identical letter counts")
require(cS == Counter({"A": 399, "C": 3}), "[B] counts are A=399, C=3, G=0, T=0")
ok("[B] letter counts: A=399, C=3, G=0, T=0 for both")

# ======================================================================
# [C] Homometricity at every lag, independently.
# ======================================================================
pcS = pair_counts_circular(S)
pcT = pair_counts_circular(T)
bad = [d for d in range(L) if pcS[d] != pcT[d]]
require(not bad, "[C] ordered pair counts agree at all 402 lags")
require(distance_multiset(S) == distance_multiset(T),
        "[C] C-position ordered distance multisets agree")
# T is a rotation of the reflection of S.
refS = reflect(S)
shift = [s for s in range(L) if rotate(refS, s) == T]
require(len(shift) == 1, "[C] T is a rotation of the reflection of S (unique shift)")
# structural consistency of the binary count-3 pair counts
for d in (0, 1, 67, 134, 201, 268, 335, 401):
    c = pcS[d]
    nd = c.get(("C", "C"), 0)
    require(c.get(("C", "A"), 0) == 3 - nd and c.get(("A", "C"), 0) == 3 - nd
            and c.get(("A", "A"), 0) == L - 6 + nd,
            f"[C] lag {d}: pair matrix determined by the C-C count {nd}")
n_d = [pcS[d].get(("C", "C"), 0) for d in range(L)]
require(all(n_d[d] == n_d[(L - d) % L] for d in range(L)),
        "[C] C-C counts satisfy n_d = n_(L-d)")

# ======================================================================
# [D] Different rotation classes.
# ======================================================================
require(gaps_of(S) != gaps_of(T) or sorted(gaps_of(S)) != sorted(gaps_of(T)),
        "[D] gap sequences (67,201,134) and (67,134,201) differ as cyclic sequences")
cyc = lambda g: {tuple(g[i:] + g[:i]) for i in range(len(g))}
require(tuple(gaps_of(T)) not in cyc(gaps_of(S)),
        "[D] T's gap sequence is not a cyclic shift of S's")
require(canonical(S) != canonical(T), "[D] different rotation classes (canonical forms)")

# ======================================================================
# [E] Primitivity, C_506, H_10.
# ======================================================================
require(is_primitive(S), "[E] S is primitive")
require(is_primitive(T), "[E] T is primitive")
# At h = L the own-length L-spectrum fibre is automatic: the L cyclic
# L-windows are the L rotations, so any word with the same multiset is one
# of them.  Check the statement's hypothesis on this instance: |S| = L.
require(len(S) == L and len(T) == L, "[E] |S| = |T| = L, so h = L is allowed")
require(all(rotate(S, d) != S for d in range(1, L))
        and all(rotate(T, d) != T for d in range(1, L)),
        "[E] no nontrivial rotation fixes S or T")

# ======================================================================
# [F] C3neq and SUPERLIN.
# ======================================================================
gS, gT = gaps_of(S), gaps_of(T)
require(len(positions_of(S)) == 3 and len(positions_of(T)) == 3, "[F] both have exactly 3 C's")
require(len(set(gS)) > 1 and len(set(gT)) > 1, "[F] both gap triples are non-equilateral")
require(sorted(gS) == sorted(gT), "[F] same gap multiset {67,134,201}")
require(frozenset(positions_of(S)) not in equilateral_triples(L)
        and frozenset(positions_of(T)) not in equilateral_triples(L),
        "[F] neither C-set is the equilateral triple {p,p+134,p+268}")
ok("[F] both in C3neq (count-3, non-equilateral); SUPERLIN = SING u C2odd u C3neq u REFL")

# ======================================================================
# [G] R1mult, H_R1, H_V.
# ======================================================================
omS = r1_nonloop_out_mult(S)
omT = r1_nonloop_out_mult(T)
a8 = "A" * 8
require(omS.get(a8, 0) == 3, "[G] S: vertex A^8 has non-loop out-multiplicity 3")
require(omT.get(a8, 0) == 3, "[G] T: vertex A^8 has non-loop out-multiplicity 3")
require(any(v > 1 for v in omS.values()) and any(v > 1 for v in omT.values()),
        "[G] R1mult fails for both (some vertex has non-loop out-multiplicity > 1)")
ok("[G] hence neither is in R1; since |S| = L = |T|, neither is in H_R1")
ok("[G] H_V = ((H) cap R1 cap {L>=100}) u {L<=9}; L=402 and R1 fails, so neither is in H_V")

# ======================================================================
# [H] H_ACAG^bal, NP1-home, COVER_anchor.
# ======================================================================
ceil8 = -(-L // 8)
require(ceil8 == 51, "[H] ceil(402/8) = 51")
require(cS["G"] == 0 < ceil8, "[H] G-count 0 < 51: not in H_ACAG^bal = A^s C^m2 A^t G^m4")
require(L < 2000, "[H] L = 402 < 2000: NP1-home is defined empty at this length")
ok("[H] not in COVER_anchor = (H_V u H_ACAG^bal) u NP1-home")

# ======================================================================
# [I] A_dag.
# ======================================================================
cnt9S = nine_mer_counts(S)
cnt9T = nine_mer_counts(T)
require(len(cnt9S) == len(cnt9T) == 10, "[I] exactly 10 cyclic 9-mer types")
require(min(cnt9S.values()) >= 2 and min(cnt9T.values()) >= 2,
        "[I] every 9-mer type occurs at least twice: no unique 9-mer")
require(cnt9S.get("A" * 9, 0) == L - 27, "[I] A^9 occurs L-27 = 375 times")
junc = sorted(k for k in cnt9S if "C" in k)
require(len(junc) == 9 and all(cnt9S[k] == 3 for k in junc),
        "[I] the 9 junction types A^j C A^(8-j) each occur exactly 3 times")
ok("[I] A_dag needs a unique cyclic 9-mer with W(a) <= 1/20; none is unique, so neither is in A_dag")

# ======================================================================
# [J] Target set, and the decomposition identity.
# ======================================================================
in_target = True
in_target &= canonical(S) != canonical(T)
in_target &= len(set(gS)) > 1 and len(set(gT)) > 1
in_target &= omS.get(a8, 0) > 1 and omT.get(a8, 0) > 1
in_target &= cS["G"] < ceil8 and L < 2000
in_target &= min(cnt9S.values()) >= 2
require(in_target, "[J] both in (SUPERLIN \\ COVER_anchor) \\ (A_dag u H_R1)")
# decoder-half decomposition as a Boolean identity on all 32 membership patterns
ident = True
for mask in range(32):
    c, u, a, r1, np1 = [(mask >> i) & 1 for i in range(5)]
    lhs = not (c or a or r1)            # x in H_10 \ VC, VC = COVER u A_dag u H_R1
    res = not (c or u or a)             # RES = H_10 \ (COVER u SUPERLIN u A_dag)
    rhs = (res and not r1) or ((u and not c) and not (a or r1)) or (np1 and not (c or a or r1))
    ident &= (lhs == rhs)
require(ident, "[J] H_10 \\ VC = (RES \\ H_R1) u ((SUPERLIN \\ COVER) \\ (A_dag u H_R1)) u (NP1-home \\ VC) on all 32 patterns")

# ======================================================================
# [K] The read law: reversal identity and exact counterexamples.
# ======================================================================
# Channel K: symmetric, rows sum to 1.
letters = "ACGT"
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60)) for a in letters for b in letters}
require(all(K[(a, b)] == K[(b, a)] for a in letters for b in letters),
        "[K] K is symmetric: K(a,b) = K(b,a)")
require(all(sum(K[(a, b)] for b in letters) == 1 for a in letters),
        "[K] every row of K sums to 1")
require(all(K[(a, b)] >= 0 for a in letters for b in letters), "[K] K >= 0")

# Toy exact read-law check at L = 6 with gaps (1,2,3) vs (1,3,2): every read
# of length 6 over the alphabet, exact Fractions.
Lt = 6
St = word_from_positions((0, 1, 3), Lt)
Tt = word_from_positions((0, 1, 4), Lt)


def read_law(w):
    Lt = len(w)
    law = {}
    for code in range(4 ** Lt):
        y = []
        x = code
        for _ in range(Lt):
            y.append(letters[x % 4])
            x //= 4
        y = "".join(y)
        tot = Fraction(0)
        for r in range(Lt):
            pr = Fraction(1)
            for i in range(Lt):
                pr *= K[(w[(r + i) % Lt], y[i])]
            tot += pr
        law[y] = tot / Lt
    return law


lawS, lawT = read_law(St), read_law(Tt)
require(sum(lawS.values()) == 1 and sum(lawT.values()) == 1, "[K] toy read laws normalised")
require(all(lawT[y] == lawS[y[::-1]] for y in lawS),
        "[K] toy L=6, eps=1/20: q_T(y) = q_S(reverse y) exactly for all 4096 reads")
require(any(lawS[y] != lawT[y] for y in lawS),
        "[K] toy L=6: q_S != q_T (the read laws differ)")


def unordered_profile(w):
    Lw = len(w)
    prof = []
    for d in range(Lw):
        c = Counter()
        for j in range(Lw - d):
            c[tuple(sorted((w[j], w[j + d])))] += 1
        prof.append(tuple(sorted(c.items())))
    return tuple(prof)


pS, pT = Counter(), Counter()
for y in lawS:
    pS[unordered_profile(y)] += lawS[y]
    pT[unordered_profile(y)] += lawT[y]
require(pS == pT, "[K] toy L=6: full unordered lag profile has identical distributions under S and T")

# Ordered lag counts are NOT reversal invariant: exact noiseless
# distributions over the 402 rotations differ already at lag d = 101.
def ordered_count(w, d):
    c = Counter()
    for j in range(len(w) - d):
        c[(w[j], w[j + d])] += 1
    return tuple(sorted(c.items()))


toyS, toyT = Counter(), Counter()
for y in lawS:
    toyS[ordered_count(y, 1)] += lawS[y]
    toyT[ordered_count(y, 1)] += lawT[y]
require(toyS != toyT, "[K] toy L=6: ordered lag-1 count distribution differs under S and T")

d0 = 101
distS = Counter(ordered_count(rotate(S, s), d0) for s in range(L))
distT = Counter(ordered_count(rotate(T, s), d0) for s in range(L))
require(distS != distT,
        "[K] noiseless L=402: ordered pair-count distribution at lag 101 differs, S vs T")

# Exact noisy distribution of one ordered lag count at L=402, lag 101,
# pair (C,A), as integers V[k] with P(k) = V[k] / (L * 60^L).  For a fixed
# start the read letters are independent, so the generating polynomial
# factors over the chains j, j+d, j+2d, ... of the pair graph.
def noisy_ordered_dist(w, d, X, Y):
    Lw = len(w)
    V = [0] * 4
    for s in range(Lw):
        let = [w[(s + j) % Lw] for j in range(Lw)]
        gf = [1, 0, 0, 0]
        for r in range(d):
            chain = list(range(r, Lw, d))
            if not chain:
                continue
            dp = {}
            first = chain[0]
            for l in letters:
                wt = 57 if let[first] == l else 1
                dp[(l, 0)] = dp.get((l, 0), 0) + wt
            for idx in range(1, len(chain)):
                ndp = {}
                pos, prev = chain[idx], chain[idx - 1]
                ispair = prev <= Lw - 1 - d
                for (lp, c), p in dp.items():
                    for l in letters:
                        wt = 57 if let[pos] == l else 1
                        q = p * wt
                        cc = c + 1 if (ispair and lp == X and l == Y) else c
                        ndp[(l, cc)] = ndp.get((l, cc), 0) + q
                dp = ndp
            cg = [0] * 4
            for (l, c), p in dp.items():
                cg[c] += p
            ngf = [0] * 4
            for i, a in enumerate(gf):
                if not a:
                    continue
                for j, b in enumerate(cg):
                    if b and i + j < 4:
                        ngf[i + j] += a * b
            gf = ngf
        for k in range(4):
            V[k] += gf[k]
    return V


vS = noisy_ordered_dist(S, d0, "C", "A")
vT = noisy_ordered_dist(T, d0, "C", "A")
# Entries k = 0..3 are exact probabilities P(M_101[(C,A)] = k); higher
# degrees are truncated, so a difference is a sufficient certificate.
require(vS != vT,
        "[K] exact noisy L=402, eps=1/20: P(M_101[(C,A)] = k), k <= 3, differs, S vs T")
require(all(vS[k] != vT[k] for k in range(4)),
        "[K] exact noisy L=402: all four entries k = 0..3 differ")
require(vS != noisy_ordered_dist(S, d0, "A", "C"),
        "[K] exact noisy L=402: under S, M_101[(C,A)] and M_101[(A,C)] differ at k <= 3")

# Exact likelihood separation at L=402: P_S(S) > P_T(S).
# P_S(S) >= (1/402) (19/20)^402; P_T(S) <= (19/20)^400 / 3600
# because every rotation of T is at Hamming distance >= 2 from S.
hamming = min(sum(x != y for x, y in zip(rotate(T, s), S)) for s in range(L))
require(hamming >= 2, "[K] every rotation of T is at Hamming distance >= 2 from S")
require(3600 * 19 ** 2 > 402 * 400,
        "[K] exact: P_S(S) >= (19/20)^402/402 > (19/20)^400/3600 >= P_T(S)")
ok("[K] hence the n=1 read laws differ, so the full ordered lag profile is not identically distributed")

# ======================================================================
# [L] What "lag-statistic" can mean.
# ======================================================================
# Version 1 (reversal-invariant statistics): TRUE.  law_T = reverse(law_S)
# by [C] (T is a rotation of reflect(S)) and [K] (K symmetric), so any
# statistic invariant under reversing every read has equal distributions.
require(len(shift) == 1 and all(K[(a, b)] == K[(b, a)] for a in letters for b in letters),
        "[L] V1 reversal-invariant lag statistics: exact distributional identity holds")
# Version 2 (all ordered lag counts, unbounded lags): FALSE.
# The full ordered profile determines the read by induction:
# M_(L-1) = {(w[0], w[L-1])}, M_(L-1-k) contains (w[0], w[L-1-k]) and
# (w[k], w[L-1]).  Exhaustively checked here on all words of length <= 7.
def full_profile(w):
    Lw = len(w)
    return tuple(ordered_count(w, d) for d in range(Lw))


injective = True
for n in range(1, 8):
    seen = {}
    for code in range(4 ** n):
        y = []
        x = code
        for _ in range(n):
            y.append(letters[x % 4])
            x //= 4
        y = "".join(y)
        key = full_profile(y)
        if key in seen and seen[key] != y:
            injective = False
        seen[key] = y
require(injective, "[L] V2 all ordered lag counts: the full profile determines the read (exhaustive n <= 7)")
require(not any(vS == vT for _ in [0]),
        "[L] V2 is false as a distributional claim: the exact noisy L=402 check [K] separates")
# Version 3 (O(nL) bounded number of lags): the exact noisy single-lag
# counterexample [K] shows that ordered counts at one lag are already
# outside the reversal-invariant class, so no proof is given in the note
# for this version either; reversal-invariant statistics remain covered.
require(vS != vT,
        "[L] V3 O(nL) ordered single-lag statistics are not covered by the note's proof")

# ======================================================================
# [M] The general homometric family: every L >= 30.
# ======================================================================
# Gaps (g1,g2,g3), pairwise distinct, all >= 9, sum L:
#   S = C A^(g1-1) C A^(g2-1) C A^(g3-1),  T = the same with g2, g3 swapped.
# Then T is a rotation of reflect(S), the C-distance multiset is equal,
# C3neq holds, A^8 has non-loop out-multiplicity 3, no 9-mer is unique,
# G-count is 0, and no period p | L with p <= sqrt(L/ln L) has defect <= 1.
def family_pair(L, g1=9, g2=10, g3=None):
    if g3 is None:
        g3 = L - g1 - g2
        while g3 in (g1, g2) or g3 < 9:
            g2 += 1
            g3 = L - g1 - g2
    assert g1 + g2 + g3 == L and len({g1, g2, g3}) == 3 and min(g1, g2, g3) >= 9
    PS, p = [], 0
    for g in (g1, g2, g3):
        PS.append(p)
        p += g
    PT, p = [], 0
    for g in (g1, g3, g2):
        PT.append(p)
        p += g
    return word_from_positions(PS, L), word_from_positions(PT, L)


def family_ok(L, exhaustive_small, gaps=None):
    if gaps is None:
        Sa, Ta = family_pair(L)
    else:
        Sa, Ta = family_pair(L, *gaps)
    gSa, gTa = gaps_of(Sa), gaps_of(Ta)
    assert sorted(gSa) == sorted(gTa)
    assert distance_multiset(Sa) == distance_multiset(Ta)
    if exhaustive_small:
        assert pair_counts_circular(Sa) == pair_counts_circular(Ta)
    assert canonical(Sa) != canonical(Ta)
    assert is_primitive(Sa) and is_primitive(Ta)
    assert len(set(gSa)) > 1 and frozenset(positions_of(Sa)) not in equilateral_triples(L)
    if L <= 5000:
        assert r1_nonloop_out_mult(Sa).get("A" * 8, 0) == 3
    else:
        # exact structural certificate for vertex A^8: each of the 3 C's
        # is preceded by at least 8 A's, so A^8 -> A^7 C occurs 3 times
        # (and the A^8 -> A^8 loops do not count as non-loop out-edges).
        assert all(Sa[(p - i) % L] == "A" for p in positions_of(Sa) for i in range(1, 9))
        assert len(positions_of(Sa)) == 3
    if exhaustive_small:
        assert min(nine_mer_counts(Sa).values()) >= 2
    else:
        # exact structural certificate: gaps >= 9 => no 9-window has two
        # C's; A^j C A^(8-j) occurs 3 times each and A^9 L-27 >= 3 times.
        assert min(gSa) >= 9 and L - 27 >= 3
    assert Sa.count("G") == 0
    for p in range(1, isqrt(L) + 1):
        if L % p == 0:
            assert defects_to_periodic(Sa, p) >= 2, (L, p, defects_to_periodic(Sa, p))
    return True


small = list(range(30, 301))
bad = [Lx for Lx in small if not family_ok(Lx, exhaustive_small=(Lx <= 120))]
require(not bad, "[M] family certificates hold for every L = 30..300 (pair counts checked for L <= 120)")
large = [400, 401, 402, 403, 500, 999, 1000, 1599, 1600, 1999, 2000, 2001, 4000, 262144, 262145, 10 ** 6]
bad = [Lx for Lx in large if not family_ok(Lx, exhaustive_small=False)]
require(not bad, "[M] family in the target set for all listed large L (incl. L > 4^9 and L >= 2000)")
require(family_ok(402, exhaustive_small=True, gaps=(67, 201, 134)),
        "[M] the note's own L=402 pair (gaps 67,201,134) is an instance of the general family")

print(f"OK: all {CHECKS} x10-superlin audit checks passed")
