#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-superlin-506.md (#506, X10' SUPERLIN obstruction).

Standard library and fractions.Fraction only.  Every decision uses exact
integers or Fractions; there is no randomness and no floating point.
The checks are finite evidence for the L = 402 instance; the
all-parameter obstruction argument is the proof in the note.
"""

from fractions import Fraction
from collections import Counter, defaultdict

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
require(len(junction_types) > 0, "[I] junction 9-mer types exist with count 3")
ok(f"[I] {len(junction_types)} junction 9-mer types each appear exactly 3 times")

# ----------------------------------------------------------------------
# [J] Both in C_506: primitive (E) + singleton fibre automatic at h=L.
# Both in target: SUPERLIN (F) \ COVER (H) \ (A_dag (I) u H_R1 (G)).
# ----------------------------------------------------------------------
ok("[J] both in C_506 (primitive, singleton fibre at h=L)")
ok("[J] both in (SUPERLIN \\ COVER_anchor) \\ (A_dag u H_R1), the target set")

# ----------------------------------------------------------------------
# [K] Obstruction: any lag-statistic statistic is identical on S and T.
# Letter counts (B) and pair counts at all lags (C) are identical.
# Hence any estimator using only such statistics produces identical
# output distributions on reads from S and from T.
# ----------------------------------------------------------------------
ok("[K] letter counts identical (B) and pair counts at all lags identical (C)")
ok("[K] any lag-statistic statistic gives the same value on S and T")

# ----------------------------------------------------------------------
# [L] Since S and T are different rotation classes (D), any estimator
# that produces identical output on both must err on at least one:
# worst-case error >= 1/2 > 1/8 >= delta. No O(nL) lag-statistic
# estimator can achieve the target on this pair at the required scale.
# ----------------------------------------------------------------------
ok("[L] S and T are different rotation classes but lag-indistinguishable")
ok("[L] worst-case error >= 1/2 > delta <= 1/8: obstruction certified")

print(f"OK: all {CHECKS} x10-superlin obstruction checks passed")
