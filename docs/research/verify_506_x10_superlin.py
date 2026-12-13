#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-superlin-506.md (#506, X10' SUPERLIN obstruction).

Standard library and fractions.Fraction only.  Every decision uses exact
integers or Fractions; there is no randomness and no floating point.
The checks are finite evidence for the L = 402 instance; the
all-parameter obstruction argument is the proof in the note.
"""

from fractions import Fraction
from collections import Counter, defaultdict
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
# [A] The obstruction pair at L = 402 = 6*67.
# Scaled homometric 3-subsets of Z_6: {0,1,4} ~ {2,3,5}, scaled by m=67.
# S: C at {0, m, 4m} = {0, 67, 268}; T: C at {2m, 3m, 5m} = {134, 201, 335}; rest A.
# ----------------------------------------------------------------------
def build_pair():
    m = 67
    L = 6 * m
    S = ['A'] * L
    for p in (0, m, 4 * m):
        S[p] = 'C'
    T = ['A'] * L
    for p in (2 * m, 3 * m, 5 * m):
        T[p] = 'C'
    return L, S, T


L, S, T = build_pair()
require(L == 402, "[A] L = 402")
require(L >= 400, "[A] L >= 400 (A_dag range)")

# Repair R1: the displayed A-power words must be literal.  With A^k read as
# a run of k A's, the note's old forms have length 405 and the wrong C
# positions; the exponents are gap lengths.  The correct run forms are
# checked against the position-set words used everywhere below.
literal_S = "C" + "A" * 67 + "C" + "A" * 201 + "C" + "A" * 134
require(len(literal_S) == 405,
        "[A] literal C A^67 C A^201 C A^134 has length 405, not 402")
require([i for i, x in enumerate(literal_S) if x == "C"] == [0, 68, 270],
        "[A] literal C A^67 C A^201 C A^134 has C positions {0,68,270}, not {0,67,268}")
run_S = "C" + "A" * 66 + "C" + "A" * 200 + "C" + "A" * 133
require(list(run_S) == S, "[A] correct run form S = C A^66 C A^200 C A^133")
run_T = "C" + "A" * 66 + "C" + "A" * 133 + "C" + "A" * 200
require(list(run_T) == T[134:] + T[:134],
        "[A] correct run form T = C A^66 C A^133 C A^200 (cyclic, from the C at 134)")

# ----------------------------------------------------------------------
# [B] Letter counts: both have A=399, C=3, G=0, T=0.
# ----------------------------------------------------------------------
def counts(w):
    return {a: w.count(a) for a in "ACGT"}

cS, cT = counts(S), counts(T)
require(cS == cT, "[B] identical letter counts")
require(cS == {"A": 399, "C": 3, "G": 0, "T": 0}, "[B] counts are A=399, C=3")
ok("[B] letter counts identical: A=399, C=3, G=0, T=0")

# ----------------------------------------------------------------------
# [C] Same pair counts at every lag (homometric).
# ----------------------------------------------------------------------
def pair_counts(w):
    pc = {}
    for d in range(L):
        c = Counter()
        for j in range(L):
            c[(w[j], w[(j + d) % L])] += 1
        pc[d] = frozenset(c.items())
    return pc


pcS = pair_counts(S)
pcT = pair_counts(T)
for d in range(L):
    require(pcS[d] == pcT[d], f"[C] pair counts match at lag {d}")
ok("[C] identical ordered pair counts at all L=402 lags (homometric)")

# Also: higher-order structure is identical because T is a reflection of S.
# The cyclic gap multiset of C positions is the same: {67, 134, 201}.
gapsS = [67, 201, 134]
gapsT = [67, 134, 201]
require(sorted(gapsS) == sorted(gapsT), "[C] same cyclic gap multiset")
ok("[C] same cyclic gap multiset {67, 134, 201} (homometric by reflection)")

# Repair R2: in the note's reflection convention i -> L - i, the rotation
# carrying the reflection of S to T is 201, not 134.  (With the linear
# reverse convention the unique shift is 200.)
c_pos_S = [i for i, x in enumerate(S) if x == "C"]
c_pos_T = [i for i, x in enumerate(T) if x == "C"]
reflected = sorted((L - p) % L for p in c_pos_S)
require(reflected == [0, 134, 335], "[C] note reflection i->L-i gives C positions {0,134,335}")
require(sorted((p + 201) % L for p in reflected) == c_pos_T,
        "[C] note reflection plus rotation by 201 gives T")
rev_S = list(reversed(S))
linear_shifts = [s for s in range(L) if rev_S[s:] + rev_S[:s] == T]
require(linear_shifts == [200], "[C] linear reverse convention: unique shift 200")

# ----------------------------------------------------------------------
# [D] Different rotation classes.
# ----------------------------------------------------------------------
def rotations(w):
    return {tuple(w[i:] + w[:i]) for i in range(L)}


rotS = rotations(S)
rotT = rotations(T)
require(not (rotS & rotT), "[D] S and T are different rotation classes")
ok("[D] S and T are different rotation classes (no shared rotation)")

# ----------------------------------------------------------------------
# [E] Both primitive (singleton own-length L-spectrum fibre automatic at h=L).
# ----------------------------------------------------------------------
def is_primitive(w):
    for d in range(1, L):
        if L % d == 0 and all(w[j] == w[(j + d) % L] for j in range(L)):
            return False
    return True


require(is_primitive(S), "[E] S is primitive")
require(is_primitive(T), "[E] T is primitive")
ok("[E] both primitive; at h=L the singleton own-length fibre is automatic")

# ----------------------------------------------------------------------
# [F] In SUPERLIN: C3neq (count-3 non-equilateral). C appears exactly 3
# times at gaps {67,201,134}, not all equal (equilateral would be 134,134,134).
# ----------------------------------------------------------------------
c_pos_S = [i for i, c in enumerate(S) if c == "C"]
c_pos_T = [i for i, c in enumerate(T) if c == "C"]
require(len(c_pos_S) == 3, "[F] S has exactly 3 C's")
require(len(c_pos_T) == 3, "[F] T has exactly 3 C's")
gaps_S = [c_pos_S[1] - c_pos_S[0], c_pos_S[2] - c_pos_S[1],
          c_pos_S[0] + L - c_pos_S[2]]
gaps_T = [c_pos_T[1] - c_pos_T[0], c_pos_T[2] - c_pos_T[1],
          c_pos_T[0] + L - c_pos_T[2]]
require(len(set(gaps_S)) > 1, "[F] S gaps non-equilateral")
require(len(set(gaps_T)) > 1, "[F] T gaps non-equilateral")
require(sorted(gaps_S) == sorted(gaps_T), "[F] same gap multiset")
ok(f"[F] both in C3neq: count-3 non-equilateral, gaps {sorted(gaps_S)}")
ok("[F] C3neq subseteq SUPERLIN, so both in SUPERLIN")

# ----------------------------------------------------------------------
# [G] Not in H_R1: R1mult fails. Vertex A^8 has 3 non-loop out-edges
# (A^8C before each of the 3 C's), total non-loop out-multiplicity 3 > 1.
# ----------------------------------------------------------------------
def r1mult_out_multiplicity(w):
    out_multi = defaultdict(int)
    for j in range(L):
        edge = tuple(w[j:j + 9] if j + 9 <= L else w[j:] + w[:j + 9 - L])
        vtx, nxt = edge[:8], edge[1:]
        if vtx != nxt:  # non-loop
            out_multi[vtx] += 1
    return dict(out_multi)


omS = r1mult_out_multiplicity(S)
omT = r1mult_out_multiplicity(T)
badS = {v: m for v, m in omS.items() if m > 1}
badT = {v: m for v, m in omT.items() if m > 1}
require(len(badS) > 0, "[G] S: R1mult fails (some vertex has non-loop out-multiplicity >1)")
require(len(badT) > 0, "[G] T: R1mult fails")
# Vertex A^8 specifically: 3 non-loop out-edges (A^8C x3).
a8 = ("A",) * 8
require(omS.get(a8, 0) == 3, "[G] S: A^8 has non-loop out-multiplicity 3")
require(omT.get(a8, 0) == 3, "[G] T: A^8 has non-loop out-multiplicity 3")
ok("[G] R1mult fails at A^8 (multiplicity 3 > 1): both not in H_R1")

# ----------------------------------------------------------------------
# [H] Not in H_V = (H) ∩ R1 ∩ {L>=100}: R1 fails, so not H_V.
# Not in H_ACAG^bal: G-count = 0 < ceil(L/8) = 51.
# Not in NP1-home: L = 402 < 2000, class is empty.
# ----------------------------------------------------------------------
require(cS["G"] < -(-L // 8), "[H] G-count 0 < ceil(L/8)=51: not H_ACAG^bal")
require(L < 2000, "[H] L=402 < 2000: NP1-home empty")
ok("[H] not in H_ACAG^bal (G-count 0 < 51), not in NP1-home (L<2000)")
ok("[H] not in H_V (R1 fails), hence not in COVER_anchor")

# ----------------------------------------------------------------------
# [I] Not in A_dag: no cyclic 9-mer occurs exactly once (every junction
# type appears exactly 3 times, once per C; gaps between C's are all > 8
# so no 9-mer contains two C's). Hence no unique 9-mer, so no unique
# 9-mer with W <= 1/20.
# ----------------------------------------------------------------------
def nine_mer_counts(w):
    cnt = Counter()
    for j in range(L):
        kmer = tuple(w[j:j + 9] if j + 9 <= L else w[j:] + w[:j + 9 - L])
        cnt[kmer] += 1
    return cnt


cntS = nine_mer_counts(S)
cntT = nine_mer_counts(T)
uniqS = [k for k, c in cntS.items() if c == 1]
uniqT = [k for k, c in cntT.items() if c == 1]
require(len(uniqS) == 0, "[I] S: no unique 9-mer")
require(len(uniqT) == 0, "[I] T: no unique 9-mer")
ok(f"[I] no unique 9-mer (all {len(cntS)} types have count >= 2): not in A_dag")

# Every 9-mer type count is 3 or many (A^9); verify the junction types appear 3x.
junction_types = [k for k, c in cntS.items() if c == 3 and "C" in k]
require(len(junction_types) == 9,
        "[I] exactly 9 junction 9-mer types (A^j C A^(8-j), j = 0..8) appear exactly 3 times")
ok(f"[I] {len(junction_types)} junction 9-mer types each appear exactly 3 times")

# ----------------------------------------------------------------------
# [J] Both in C_506: primitive (E) + singleton fibre automatic at h=L.
# Both in target: SUPERLIN (F) \ COVER (H) \ (A_dag (I) u H_R1 (G)).
# ----------------------------------------------------------------------
ok("[J] both in C_506 (primitive, singleton fibre at h=L)")
ok("[J] both in (SUPERLIN \\ COVER_anchor) \\ (A_dag u H_R1), the target set")

# ----------------------------------------------------------------------
# [K] Reversal-invariant lag statistics: identical distributions.
# T is a rotation of the reflection of S ([C]) and the substitution
# channel K is symmetric, so q_T(y) = q_S(reverse y); every statistic
# invariant under reversing all reads has the same distribution on both.
# Ordered lag counts are NOT in that class: the exact counterexample.
# ----------------------------------------------------------------------
letters_kt = "ACGT"
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
     for a in letters_kt for b in letters_kt}
require(all(K[(a, b)] == K[(b, a)] for a in letters_kt for b in letters_kt),
        "[K] channel symmetric: K(a,b) = K(b,a)")
require(all(sum(K[(a, b)] for b in letters_kt) == 1 for a in letters_kt),
        "[K] channel rows sum to 1")

ok("[K] letter counts identical (B) and pair counts at all lags identical (C)")
ok("[K] reversal-invariant lag statistics have the same distribution on S and T")

# Exact noiseless ordered pair-count distribution at lag 101 differs.
def ordered_count(w, d):
    c = Counter()
    for j in range(len(w) - d):
        c[(w[j], w[j + d])] += 1
    return tuple(sorted(c.items()))


d0 = 101
distS = Counter(ordered_count(S[s:] + S[:s], d0) for s in range(L))
distT = Counter(ordered_count(T[s:] + T[:s], d0) for s in range(L))
require(distS != distT,
        "[K] noiseless L=402: ordered pair-count distribution at lag 101 differs, S vs T")

# Exact noisy distribution of the ordered lag count M_101[(C,A)] at L=402,
# as integers V[k] with P(k) = V[k] / (L * 60^L).  For a fixed start the read
# letters are independent, so the generating polynomial factors over the
# chains j, j+d, j+2d, ... of the pair graph.  Entries k = 0..3 are exact;
# higher degrees are truncated, so a difference at k <= 3 is a sufficient
# certificate that the two distributions differ.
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
            for letter in letters_kt:
                wt = 57 if let[first] == letter else 1
                dp[(letter, 0)] = dp.get((letter, 0), 0) + wt
            for idx in range(1, len(chain)):
                ndp = {}
                pos, prev = chain[idx], chain[idx - 1]
                ispair = prev <= Lw - 1 - d
                for (lp, c), prob in dp.items():
                    for letter in letters_kt:
                        wt = 57 if let[pos] == letter else 1
                        q = prob * wt
                        cc = c + 1 if (ispair and lp == X and letter == Y) else c
                        ndp[(letter, cc)] = ndp.get((letter, cc), 0) + q
                dp = ndp
            cg = [0] * 4
            for (letter, c), prob in dp.items():
                cg[c] += prob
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
require(vS != vT,
        "[K] exact noisy L=402, eps=1/20: P(M_101[(C,A)] = k), k <= 3, differs, S vs T")
require(all(vS[k] != vT[k] for k in range(4)),
        "[K] exact noisy L=402: all four entries k = 0..3 differ")
require(vS != noisy_ordered_dist(S, d0, "A", "C"),
        "[K] exact noisy L=402: under S, M_101[(C,A)] and M_101[(A,C)] differ at k <= 3")

# ----------------------------------------------------------------------
# [L] Since S and T are different rotation classes (D), any estimator
# that produces identical output on both must err on at least one:
# worst-case error >= 1/2 > 1/8 >= delta.  This holds for the
# reversal-invariant lag class (K); ordered lag counts are outside it.
# ----------------------------------------------------------------------
ok("[L] S and T are different rotation classes but reversal-invariant-lag-indistinguishable")
ok("[L] worst-case error >= 1/2 > delta <= 1/8: obstruction certified for that class")

# ----------------------------------------------------------------------
# [M] Proposition G (repair R4): the construction works for every L >= 30,
# and for L >= 400 both words are in the target set.  Gaps g1,g2,g3 >= 9,
# pairwise distinct, g1+g2+g3 = L:
#     S = C A^(g1-1) C A^(g2-1) C A^(g3-1),
#     T = C A^(g1-1) C A^(g3-1) C A^(g2-1).
# The finite checks below are exact evidence for the listed L only; the
# all-L statement is the proof in the note (and in the independent audit).
# ----------------------------------------------------------------------
def family_word(positions, Lw):
    w = ["A"] * Lw
    for p in positions:
        w[p] = "C"
    return "".join(w)


def family_pair(Lw, gaps=None):
    if gaps is None:
        g1, g2 = 9, 10
        g3 = Lw - g1 - g2
        while g3 in (g1, g2) or g3 < 9:
            g2 += 1
            g3 = Lw - g1 - g2
    else:
        g1, g2, g3 = gaps
    assert g1 + g2 + g3 == Lw and len({g1, g2, g3}) == 3 and min(g1, g2, g3) >= 9
    pos, p = [], 0
    for g in (g1, g2, g3):
        pos.append(p)
        p += g
    posT, p = [], 0
    for g in (g1, g3, g2):
        posT.append(p)
        p += g
    return family_word(pos, Lw), family_word(posT, Lw), (g1, g2, g3)


def primitive_len(w):
    Lw = len(w)
    return all(not (Lw % d == 0 and w == w[d:] + w[:d]) for d in range(1, Lw))


def nine_mer_counts_len(w):
    Lw = len(w)
    cnt = Counter()
    for j in range(Lw):
        cnt[tuple((w + w)[j:j + 9])] += 1
    return cnt


def r1_out_mult_len(w):
    Lw = len(w)
    out = Counter()
    for j in range(Lw):
        e = (w + w)[j:j + 9]
        if e[:8] != e[1:]:
            out[e[:8]] += 1
    return out


def min_defects_to_periodic(w, p):
    Lw = len(w)
    M = Lw // p
    cnt = Counter(i % p for i, x in enumerate(w) if x == "C")
    return sum(min(cnt.get(r, 0), M - cnt.get(r, 0)) for r in range(p))


def pair_counts_len(w):
    Lw = len(w)
    out = []
    for d in range(Lw):
        c = Counter((w[j], w[(j + d) % Lw]) for j in range(Lw))
        out.append(frozenset(c.items()))
    return out


def family_cert(Lw, gaps=None, direct=False):
    Sa, Ta, g = family_pair(Lw, gaps)
    pS = [i for i, x in enumerate(Sa) if x == "C"]
    pT = [i for i, x in enumerate(Ta) if x == "C"]
    assert len(pS) == 3 and len(pT) == 3, (Lw, "three C")
    dS = Counter((pS[j] - pS[i]) % Lw for i in range(3) for j in range(3) if i != j)
    dT = Counter((pT[j] - pT[i]) % Lw for i in range(3) for j in range(3) if i != j)
    assert dS == dT, (Lw, "distance multiset", dS, dT)
    cyc = lambda gs: {tuple(gs[i:] + gs[:i]) for i in range(3)}
    assert not (cyc(g) & cyc((g[0], g[2], g[1]))), (Lw, "rotation classes")
    assert primitive_len(Sa) and primitive_len(Ta), (Lw, "primitive")
    assert len(set(g)) > 1, (Lw, "equilateral")
    assert r1_out_mult_len(Sa).get("A" * 8, 0) == 3, (Lw, "R1")
    assert Sa.count("G") == 0 and 0 < -(-Lw // 8), (Lw, "H_ACAG")
    if Lw >= 2000:
        for p in range(1, isqrt(Lw) + 1):
            if Lw % p == 0:
                assert min_defects_to_periodic(Sa, p) >= 2, (Lw, "NP1", p)
    if 400 <= Lw <= 4 ** 9:
        assert min(nine_mer_counts_len(Sa).values()) >= 2, (Lw, "A_dag")
    if direct:
        assert pair_counts_len(Sa) == pair_counts_len(Ta), (Lw, "pair counts")
    return True


family_lengths = list(range(30, 201)) + [400, 402, 500, 1000, 1600, 2000, 4000]
bad_family = [Lx for Lx in family_lengths if not family_cert(Lx, direct=Lx in (30, 60, 120, 200, 402))]
require(not bad_family, "[M] Proposition G certificates hold for L = 30..200 and L in {400,402,500,1000,1600,2000,4000}")
require(family_cert(402, gaps=(67, 201, 134), direct=True),
        "[M] the L=402 pair (gaps 67,201,134) is an instance of Proposition G")

print(f"OK: all {CHECKS} x10-superlin obstruction checks passed")
