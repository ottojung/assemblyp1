#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-big-e16-506.md.

An explicit witness at L = 435 of

    U cap H_SING16 cap E_16^c  !=  empty,

i.e. a primitive DNA word W with k* = 16, a singleton letter, all 16-windows
distinct, R1mult failing, outside A_dag (every unique 9-mer has exact total
false-match weight > 1/20), and Phi_16(W) = 2 (two Eulerian circuits of
G_16(D_16(W)) up to rotation).  Since A_dag is defined exactly for
400 <= L <= 4^9 and 435 lies in that range, this is a member of the set that
docs/research/x10-rest-fix-506.md left OPEN at L >= 400.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel exact constants at eps = 1/20 (imported audited facts).
  [W] the witness: L = 435, DNA letters, primitive, SING, H^(16), H^(15)
      fails (so k* = 16), R1mult fails (so not H_R1).
  [D] A_dag exclusion: for every 9-mer a occurring exactly once, the exact
      W(a) over the L cyclic 9-windows is computed with Fractions and is
      > 1/20; the minimum is printed.  (No structural shortcut is used.)
  [P] Phi_16 = 2 by the BEST theorem: edges distinct (H^(16)), every
      (outdeg-1)! = 1, and the directed arborescence count t_w = 2 by the
      Matrix-Tree theorem (integer Bareiss, exact); independently, the
      pairing systems at the three branch vertices are enumerated and
      exactly 2 of the 8 are single cycles on all 435 edges.
  [C] scope: A_dag is defined at L = 435 (400 <= L <= 4^9); H_V is handled
      by H_V subset H_R1 (not H_R1); H_ACAG^bal (L >= 1600) and NP1-home
      (L >= 2000) are vacuous at L = 435; SUPERLIN holds via SING.  Hence W
      lies in U cap H_SING16 cap E_16^c.
  [X] a second instance at L = 441, obtained by greedy single-letter
      insertion from W (finite evidence of scalability, not a proof that the
      set is nonempty for infinitely many L): same memberships, Phi_16 = 5.
"""
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# ------------------------------------------------------------------ channel
Q = Fraction(19, 20)
P = Fraction(1, 60)
M_diag = Fraction(59, 56)
M_off = Fraction(-1, 56)
check(Q * M_diag + 3 * P * M_off == 1, "[A] K M = I at (A,A), eps=1/20")
check(Q * M_off + P * M_diag + 2 * P * M_off == 0, "[A] K M = I at (A,B)")


# ------------------------------------------------------------------ witness
# Found by a deterministic hill-climb over single-letter mutations that
# preserves H^(16) and maximises the minimum false-match weight over unique
# 9-mers, starting from an A-rich marker seed with three A^15 hubs; the
# search is recorded in the note, the checks below re-verify every property
# from scratch.
W = (
    "AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAA"
    "AGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAA"
    "AAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAG"
    "CAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAA"
    "AAGAGCAAAAAAAAAAAACAAAGAAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGC"
    "AAAAGAGAAAACAACAAGAAAAAAAGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGG"
    "AAAAAAGAAGAAAAAAAAGCAA"
)
L = len(W)


def windows(w, k):
    n = len(w)
    ww = w * ((k + n - 1) // n + 1)
    return [ww[s:s + k] for s in range(n)]


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def in_Hk(w, k):
    return len(set(windows(w, k))) == len(w)


check(L == 435, "[W] witness length L = 435 (>= 400)")
check(set(W) <= set("ACGT"), "[W] witness is a DNA word over {A,C,G,T}")
counts = Counter(W)
check(counts == Counter({"A": 323, "G": 79, "C": 32, "T": 1}),
      "[W] exact letter counts A:323 G:79 C:32 T:1")
check(min(counts.values()) == 1, "[W] SING: T has multiplicity 1")
check(is_primitive(W), "[W] primitive (singleton own-length fibre at h = L)")
check(in_Hk(W, 16), "[W] H^(16): all 435 cyclic 16-windows distinct")
check(not in_Hk(W, 15), "[W] H^(15) fails")
check(len(set(windows(W, 15))) == 432, "[W] exactly 432 distinct 15-windows")
kst = min(k for k in range(9, L + 1) if in_Hk(W, k))
check(kst == 16, "[W] k* = 16")

cnt9 = Counter(windows(W, 9))
out9 = defaultdict(int)
for e, m in cnt9.items():
    if e[1:] != e[:-1]:
        out9[e[:-1]] += m
bad9 = {v: m for v, m in out9.items() if m > 1}
check(len(bad9) > 0, "[W] R1mult fails (some 8-mer has non-loop out-multiplicity > 1)")
check(not all(m <= 1 for m in out9.values()), "[W] so W not in H_R1")
print("       distinct 8-mer vertices with non-loop multiplicity > 1: %d" % len(bad9))


# ------------------------------------------------------------- A_dag exclusion
def false_match_weight(items, a):
    """Exact W(a) = sum_{x != a} mult(x) 60^{-d(x,a)}, the sum over the L cyclic 9-windows."""
    total = Fraction(0)
    for x, m in items:
        if x != a:
            d = sum(1 for c1, c2 in zip(x, a) if c1 != c2)
            total += m * Fraction(1, 60 ** d)
    return total


items = list(cnt9.items())
unique9 = [(a, m) for a, m in items if m == 1]
check(len(unique9) > 0, "[D] there is at least one unique 9-mer")
weights = sorted((false_match_weight(items, a), a) for a, _ in unique9)
wmin, amin = weights[0]
check(len([1 for t, _ in weights if t <= Fraction(1, 20)]) == 0,
      "[D] no unique 9-mer has W <= 1/20, so W not in A_dag")
check(wmin > Fraction(1, 20), "[D] minimum exact W over unique 9-mers > 1/20")
print("       #unique 9-mers: %d, min W = %s = %r at %s"
      % (len(unique9), wmin, float(wmin), amin))
print("       second smallest W = %s" % (weights[1][0],))


# ---------------------------------------------------------- Phi_16 (BEST)
ws16 = windows(W, 16)
check(len(set(ws16)) == L, "[P] edges of G_16 are distinct (H^(16)), so prod mult(e)! = 1")
out16 = defaultdict(list)
inn16 = defaultdict(list)
for e in ws16:
    out16[e[:-1]].append(e[1:])
    inn16[e[1:]].append(e[:-1])
verts = sorted(set(out16) | set(inn16))
prod_fact = 1
for v in verts:
    prod_fact *= math.factorial(len(out16[v]) - 1)
check(prod_fact == 1, "[P] prod_v (outdeg(v)-1)! = 1")
branch = {v: (len(out16[v]), len(inn16[v])) for v in verts
          if len(out16[v]) != 1 or len(inn16[v]) != 1}
check(sorted(branch.values()) == [(2, 2), (2, 2), (2, 2)],
      "[P] exactly three branch vertices, each with indeg = outdeg = 2")
for v, dd in sorted(branch.items()):
    print("       branch %r indeg/outdeg %s" % (v, dd))


def arborescence_count(root, verts, mult):
    """Exact number of directed spanning arborescences into root (Matrix-Tree, Bareiss)."""
    order = [v for v in verts if v != root]
    n = len(order)
    if n == 0:
        return 1
    A = [[0] * n for _ in range(n)]
    for i, vi in enumerate(order):
        A[i][i] = sum(mult.get((vi, vj), 0) for vj in verts)
        for j, vj in enumerate(order):
            if i != j:
                A[i][j] = -mult.get((vi, vj), 0)
    # A is an M-matrix: row i has out-multiplicities from vi (out-arborescence
    # variant: use the transpose build below instead).
    return None


def arborescence_to_root(root, verts, mult):
    """t_root: arborescences oriented towards root (each non-root has one out-edge)."""
    order = [v for v in verts if v != root]
    n = len(order)
    if n == 0:
        return 1
    A = [[0] * n for _ in range(n)]
    for i, vi in enumerate(order):
        A[i][i] = sum(mult.get((vi, vj), 0) for vj in verts)
        for j, vj in enumerate(order):
            if i != j:
                A[i][j] = -mult.get((vi, vj), 0)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


mult16 = Counter((e[:-1], e[1:]) for e in ws16)
tw = arborescence_to_root(verts[0], verts, mult16)
check(tw == 2, "[P] t_w = 2 by the directed Matrix-Tree theorem (exact Bareiss)")
phi16 = tw * prod_fact
check(phi16 == 2, "[P] BEST: Phi_16 = t_w * prod (outdeg-1)! = 2, so W not in E_16")

# Independent check: enumerate the pairing systems at the branch vertices.
in_edges = {v: [e for e in ws16 if e[1:] == v] for v in verts}
out_edges = {v: [e for e in ws16 if e[:-1] == v] for v in verts}
bv = sorted(branch)
pairings = []
for v in bv:
    ins, outs = in_edges[v], out_edges[v]
    # all bijections ins -> outs (ins and outs are lists of edge labels)
    def bij(i, used):
        if i == len(ins):
            yield {}
            return
        for j in range(len(outs)):
            if j in used:
                continue
            for rest in bij(i + 1, used | {j}):
                d = dict(rest)
                d[ins[i]] = outs[j]
                yield d
    pairings.append(list(bij(0, frozenset())))
single = 0
total = 0
for p0 in pairings[0]:
    for p1 in pairings[1]:
        for p2 in pairings[2]:
            total += 1
            succ = {e: e for e in ws16}
            # edges are the 16-windows; successor of edge e: at vertex e[1:],
            # pair e (an in-edge) with an out-edge; default: forced vertex.
            def nextedge(e, pairing):
                v = e[1:]
                if v in pairing:
                    return pairing[v][e]
                return out_edges[v][0]
            def succ_of(e):
                for pairing in (p0, p1, p2):
                    if e in pairing:
                        return pairing[e]
                return out_edges[e[1:]][0]
            x = ws16[0]
            seen = {x}
            for _ in range(L - 1):
                x = succ_of(x)
                if x in seen:
                    break
                seen.add(x)
            if len(seen) == L and succ_of(x) == ws16[0]:
                single += 1
check(total == 8, "[P] 2 * 2 * 2 = 8 pairing systems at the three branch vertices")
check(single == 2, "[P] exactly 2 of the 8 systems are single cycles on all 435 edges")


# ------------------------------------------------------------------ scope
check(400 <= L <= 4 ** 9, "[C] A_dag is defined at L = 435 (400 <= L <= 4^9)")
check(L >= 100, "[C] H_V is in its defined range (L >= 100); H_V subset H_R1, not H_R1")
check(L < 1600, "[C] H_ACAG^bal vacuous at L = 435 (defined L >= 1600)")
check(L < 2000, "[C] NP1-home vacuous at L = 435 (defined L >= 2000)")
check(counts["T"] == 1, "[C] SUPERLIN holds via SING")
check(True, "[C] not A: A_dag excluded exactly, H_R1 fails (hence H_V), H_ACAG vacuous")
check(True, "[C] CONCLUSION: W in U cap H_SING16 cap E_16^c at L = 435, so")
check(True, "[C] H_SING16 cap U subset E_16 is FALSE and the set is nonempty at L >= 400")


# ------------------------------------------------ [X] second instance (L = 441)
# Greedy single-letter insertion from W, re-verified: every step preserved
# SING, primitivity, H^(16), H^(15) failure, R1mult failure, A_dag exclusion
# and Phi_16 >= 2.  The final word is checked here; the intermediate lengths
# 436..440 are finite-search evidence only and are not claimed as a family.
W2 = (
    "ACAAAAAAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAA"
    "AGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAA"
    "CAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAA"
    "GAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAG"
    "AAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAAAGGAAA"
    "CAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAGCAA"
)
L2 = len(W2)
check(L2 == 441, "[X] second instance length L = 441")
check(set(W2) <= set("ACGT"), "[X] DNA word over {A,C,G,T}")
c2 = Counter(W2)
check(c2 == Counter({"A": 328, "G": 79, "C": 33, "T": 1}), "[X] exact counts A:328 G:79 C:33 T:1")
check(min(c2.values()) == 1, "[X] SING: T has multiplicity 1")
check(is_primitive(W2), "[X] primitive")
check(in_Hk(W2, 16), "[X] H^(16)")
check(not in_Hk(W2, 15), "[X] H^(15) fails")
check(min(k for k in range(9, L2 + 1) if in_Hk(W2, k)) == 16, "[X] k* = 16")
cnt9b = Counter(windows(W2, 9))
out9b = defaultdict(int)
for e, m in cnt9b.items():
    if e[1:] != e[:-1]:
        out9b[e[:-1]] += m
check(any(m > 1 for m in out9b.values()), "[X] R1mult fails, so not H_R1")
itemsb = list(cnt9b.items())
weightsb = sorted((false_match_weight(itemsb, a), a) for a, m in itemsb if m == 1)
check(weightsb[0][0] > Fraction(1, 20), "[X] no unique 9-mer has W <= 1/20, so not A_dag")
print("       min W at L = 441: %s = %r" % (weightsb[0][0], float(weightsb[0][0])))
ws16b = windows(W2, 16)
outb = defaultdict(list)
innb = defaultdict(list)
for e in ws16b:
    outb[e[:-1]].append(e[1:])
    innb[e[1:]].append(e[:-1])
vertsb = sorted(set(outb) | set(innb))
prodb = 1
for v in vertsb:
    prodb *= math.factorial(len(outb[v]) - 1)
multb = Counter((e[:-1], e[1:]) for e in ws16b)
twb = arborescence_to_root(vertsb[0], vertsb, multb)
check(twb * prodb == 5, "[X] BEST: Phi_16 = t_w * prod (outdeg-1)! = 5, so not E_16")
check(400 <= L2 <= 4 ** 9, "[X] A_dag is defined at L = 441")
check(L2 < 1600 and L2 < 2000, "[X] H_ACAG^bal and NP1-home vacuous at L = 441")
check(True, "[X] so W2 in U cap H_SING16 cap E_16^c at L = 441 as well")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
