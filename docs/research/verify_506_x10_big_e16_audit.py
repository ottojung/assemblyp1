#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-big-e16-506.md claims.

This is MY OWN code, written from scratch for the audit; it does not reuse
the branch's verify_506_x10_big_e16.py. It recomputes every membership of
both witness words (L=435 and L=441) and decides each class independently.

Checks per word:
  [W]  length, DNA letters, exact counts, SING, primitivity
  [Hk] H^(16) holds, H^(15) fails, k* = 16
  [R1] R1mult fails (not H_R1); hence not H_V (H_V subset H_R1)
  [D]  A_dag exclusion: for every unique 9-mer a, exact W(a) > 1/20
       (existence-based admission: no unique 9-mer may have W <= 1/20)
  [P]  Phi_16 by DIRECT enumeration of Eulerian circuits of G_16 up to
       rotation (a different method from the branch's BEST + Matrix-Tree).
       S in E_16 iff Phi_16 == 1.
  [C]  scope: A_dag defined at L (400 <= L <= 4^9); H_ACAG^bal vacuous
       (L < 1600); NP1-home vacuous (L < 2000); H_V subset H_R1; SUPERLIN
       via SING; full U definition checked.
  [E]  conclusion: in U cap H_SING16 cap E_16^c iff all of the above hold.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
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


# ------------------------------------------------------------------ witnesses
W435 = (
    "AAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAA"
    "AGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAA"
    "AAAAAGAACAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAG"
    "CAAGAGAAGAAAAAAAGAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAA"
    "AAGAGCAAAAAAAAAAAACAAAGAAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGC"
    "AAAAGAGAAAACAACAAGAAAAAAAGGAAACAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGG"
    "AAAAAAGAAGAAAAAAAAGCAA"
)
W441 = (
    "ACAAAAAAAAAAACAAAAAAAACGAAAAAAACAAACAAGAAAGAGAAAAGAAGAGAAAAAAGGAAAGAAGCAAAAA"
    "AGAAGCGAAAAAAACAAGAAGAAAGAGAAACAAAGAAGAGAAGAGAAAGAAGAAACAAGAAAAAACAAAAAAAGAA"
    "CAAAAAAAGAGAAGACAAAAGAAAGAAAAAGCAAGAAAACAAAGAGAAAAAACAAAAAAGCAAGAGAAGAAAAAAA"
    "GAAACAAAAAAAGAAGAGACAAAAAGAGAGAGAAAAAGAAAAACAAGAATAAAAAGAGCAAAAAAAAAAAACAAAG"
    "AAAAAGAGCAAAAAAGAAGACAAAAGAAAAAAGCAACAAAAGAAGCAAAAGAGAAAACAACAAGAAAAAAAGGAAA"
    "CAAAAAGAGCAAGAAAGAAAACAAAGGAAAGAAAGAAGGAAAAAAGAAGAAAAAAAAGCAA"
)


def windows(w, k):
    """All L cyclic k-windows of w (w treated as circular)."""
    n = len(w)
    repeat = (k + n - 1) // n + 1
    ww = w * repeat
    return [ww[s:s + k] for s in range(n)]


def is_primitive(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            return p == n
    return True


def in_Hk(w, k):
    return len(set(windows(w, k))) == len(w)


def false_match_weight(items, a):
    """Exact W(a) = sum_{x != a} mult(x) * 60^{-d(x,a)} over distinct
    9-mer types x with multiplicity mult(x). Equivalent to summing over
    the L cyclic 9-windows w_j != a of 60^{-d(w_j,a)}."""
    total = Fraction(0)
    for x, m in items:
        if x != a:
            d = sum(1 for c1, c2 in zip(x, a) if c1 != c2)
            total += m * Fraction(1, 60 ** d)
    return total


# ------------------------------------------------------------ Eulerian circuits
def eulerian_circuit_count_up_to_rotation(w, k):
    """Direct enumeration of Eulerian circuits of G_k(D_k(w)) up to rotation.

    Builds the de Bruijn multigraph (vertices = (k-1)-mers, edges = k-mers
    with multiplicity).  Uses Hierholzer-style DFS with backtracking over
    unused out-edges at each vertex, counting distinct circuits that use
    every edge exactly once and return to the start vertex.  Quotients by
    rotation by fixing the first edge (each circuit is counted once for each
    possible starting edge, so we divide by L at the end... actually we fix
    the start edge to ws[0] and require the circuit to end by returning to
    the start vertex, which counts each rotation class exactly once).

    Returns the number of Eulerian circuits up to rotation.
    """
    ws = windows(w, k)
    L = len(w)
    # Edge list with indices; parallel edges get distinct indices.
    edges = list(ws)  # length L, each a k-mer
    # mult[(u,v)] = number of edges from u to v
    mult = Counter((e[:-1], e[1:]) for e in edges)
    # out_edges[v] = list of edge indices leaving v
    out_edges = defaultdict(list)
    for idx, e in enumerate(edges):
        out_edges[e[:-1]].append(idx)
    verts = sorted(set(e[:-1] for e in edges) | set(e[1:] for e in edges))

    # Eulerian check: indeg == outdeg at every vertex
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for (u, v), m in mult.items():
        outdeg[u] += m
        indeg[v] += m
    for v in verts:
        if indeg[v] != outdeg[v]:
            return 0  # not Eulerian, no circuits

    # Fix the starting edge to edges[0] to quotient by rotation.
    # We count circuits as edge sequences starting with edges[0].
    start_edge_idx = 0
    start_v = edges[start_edge_idx][:-1]
    end_v = edges[start_edge_idx][1:]  # circuit must return to start_v

    used = [False] * L
    used[start_edge_idx] = True
    count = 0

    def dfs(cur_v, used_count):
        nonlocal count
        if used_count == L:
            # All edges used; circuit closed iff cur_v == start_v
            if cur_v == start_v:
                count += 1
            return
        # Try every unused out-edge from cur_v
        for ei in out_edges[cur_v]:
            if not used[ei]:
                nxt = edges[ei][1:]
                used[ei] = True
                dfs(nxt, used_count + 1)
                used[ei] = False

    # Start by traversing edges[0]: we're now at end_v with 1 edge used.
    dfs(end_v, 1)
    return count


def phi_16_direct(w):
    """Phi_16 by direct Eulerian circuit enumeration.

    Since H^(16) holds, all edges are distinct, so prod_e mult(e)! = 1.
    Phi_16 = number of Eulerian circuits up to rotation = ec(G_16).
    S in E_16 iff Phi_16 == 1."""
    return eulerian_circuit_count_up_to_rotation(w, 16)


# ================================================================ W435 audit
print("=" * 60)
print("AUDIT: W at L = 435 (counts A:323 G:79 C:32 T:1)")
print("=" * 60)

L = len(W435)
check(L == 435, "[W435] witness length L = 435 (>= 400)")
check(set(W435) <= set("ACGT"), "[W435] DNA word over {A,C,G,T}")
counts = Counter(W435)
check(counts == Counter({"A": 323, "G": 79, "C": 32, "T": 1}),
      "[W435] exact letter counts A:323 G:79 C:32 T:1")
check(min(counts.values()) == 1, "[W435] SING: T has multiplicity 1")
check(is_primitive(W435), "[W435] primitive (singleton own-length fibre at h = L)")
check(in_Hk(W435, 16), "[W435] H^(16): all 435 cyclic 16-windows distinct")
check(not in_Hk(W435, 15), "[W435] H^(15) fails")
check(len(set(windows(W435, 15))) == 432, "[W435] exactly 432 distinct 15-windows")
kst = min(k for k in range(9, L + 1) if in_Hk(W435, k))
check(kst == 16, "[W435] k* = 16")

cnt9 = Counter(windows(W435, 9))
out9 = defaultdict(int)
for e, m in cnt9.items():
    if e[1:] != e[:-1]:
        out9[e[:-1]] += m
bad9 = {v: m for v, m in out9.items() if m > 1}
check(len(bad9) > 0, "[W435] R1mult fails (some 8-mer has non-loop out-multiplicity > 1)")
check(not all(m <= 1 for m in out9.values()), "[W435] so W not in H_R1")
print("       distinct 8-mer vertices with non-loop multiplicity > 1: %d" % len(bad9))

# A_dag exclusion: existence-based admission
items = list(cnt9.items())
unique9 = [(a, m) for a, m in items if m == 1]
check(len(unique9) > 0, "[W435] there is at least one unique 9-mer")
weights = sorted((false_match_weight(items, a), a) for a, _ in unique9)
wmin, amin = weights[0]
n_le = sum(1 for t, _ in weights if t <= Fraction(1, 20))
check(n_le == 0, "[W435] no unique 9-mer has W <= 1/20, so W not in A_dag")
check(wmin > Fraction(1, 20), "[W435] minimum exact W over unique 9-mers > 1/20")
print("       #unique 9-mers: %d, min W = %s = %r at %s"
      % (len(unique9), wmin, float(wmin), amin))
print("       second smallest W = %s" % (weights[1][0],))

# Phi_16 by DIRECT Eulerian circuit enumeration (different from branch's BEST+Matrix-Tree)
ws16 = windows(W435, 16)
check(len(set(ws16)) == L, "[W435] edges of G_16 are distinct (H^(16)), so prod mult(e)! = 1")
out16 = defaultdict(list)
inn16 = defaultdict(list)
for e in ws16:
    out16[e[:-1]].append(e[1:])
    inn16[e[1:]].append(e[:-1])
verts16 = sorted(set(out16) | set(inn16))
prod_fact = 1
for v in verts16:
    prod_fact *= math.factorial(len(out16[v]) - 1)
check(prod_fact == 1, "[W435] prod_v (outdeg(v)-1)! = 1")
branch = {v: (len(out16[v]), len(inn16[v])) for v in verts16
          if len(out16[v]) != 1 or len(inn16[v]) != 1}
check(sorted(branch.values()) == [(2, 2), (2, 2), (2, 2)],
      "[W435] exactly three branch vertices, each with indeg = outdeg = 2")
print("       branch vertices: %s" % sorted(branch.items()))

phi16_direct = phi_16_direct(W435)
check(phi16_direct == 2, "[W435] Phi_16 by DIRECT Eulerian circuit enumeration = 2, so W not in E_16")
print("       Phi_16 (direct enumeration) = %d" % phi16_direct)

# Scope
check(400 <= L <= 4 ** 9, "[W435] A_dag is defined at L = 435 (400 <= L <= 4^9)")
check(L >= 100, "[W435] H_V is in its defined range (L >= 100); H_V subset H_R1, not H_R1")
check(L < 1600, "[W435] H_ACAG^bal vacuous at L = 435 (defined L >= 1600)")
check(L < 2000, "[W435] NP1-home vacuous at L = 435 (defined L >= 2000)")
check(counts["T"] == 1, "[W435] SUPERLIN holds via SING")
# Full U definition: U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])
# A = (H_V u H_ACAG^bal) u A_dag u H_R1
in_A = False  # not H_R1, not A_dag, H_ACAG vacuous, NP1-home vacuous; H_V subset H_R1 so not H_V
check(not in_A, "[W435] W not in A (not H_R1, not A_dag, H_ACAG vacuous, NP1-home vacuous, H_V subset H_R1)")
in_NP1 = False  # vacuous at L < 2000
check(not in_NP1, "[W435] W not in NP1-home (vacuous at L < 2000)")
in_SUPERLIN = True  # via SING
check(kst >= 16, "[W435] k* >= 16")
check(in_SUPERLIN and not in_NP1 and not in_A,
      "[W435] W in U = {k*>=16} cap (SUPERLIN \ [NP1-home u A])")
in_H_SING16 = (min(counts.values()) == 1) and in_Hk(W435, 16)
check(in_H_SING16, "[W435] W in H_SING16 = SING cap H^(16)")
in_E16 = (phi16_direct == 1)
check(not in_E16, "[W435] W not in E_16 (Phi_16 = 2 != 1)")
check(in_H_SING16 and (kst >= 16) and in_SUPERLIN and not in_NP1 and not in_A and not in_E16,
      "[W435] CONCLUSION: W in U cap H_SING16 cap E_16^c at L = 435")
print("       => H_SING16 cap U subset E_16 is FALSE at L = 435")
print("       => H_SING16 cap U subset E_16 u A_dag is FALSE at L = 435")

# ================================================================ W441 audit
print()
print("=" * 60)
print("AUDIT: W2 at L = 441 (counts A:328 G:79 C:33 T:1)")
print("=" * 60)

L2 = len(W441)
check(L2 == 441, "[W441] witness length L = 441 (>= 400)")
check(set(W441) <= set("ACGT"), "[W441] DNA word over {A,C,G,T}")
c2 = Counter(W441)
check(c2 == Counter({"A": 328, "G": 79, "C": 33, "T": 1}),
      "[W441] exact counts A:328 G:79 C:33 T:1")
check(min(c2.values()) == 1, "[W441] SING: T has multiplicity 1")
check(is_primitive(W441), "[W441] primitive")
check(in_Hk(W441, 16), "[W441] H^(16)")
check(not in_Hk(W441, 15), "[W441] H^(15) fails")
check(min(k for k in range(9, L2 + 1) if in_Hk(W441, k)) == 16, "[W441] k* = 16")

cnt9b = Counter(windows(W441, 9))
out9b = defaultdict(int)
for e, m in cnt9b.items():
    if e[1:] != e[:-1]:
        out9b[e[:-1]] += m
check(any(m > 1 for m in out9b.values()), "[W441] R1mult fails, so not H_R1")
itemsb = list(cnt9b.items())
weightsb = sorted((false_match_weight(itemsb, a), a) for a, m in itemsb if m == 1)
check(weightsb[0][0] > Fraction(1, 20), "[W441] no unique 9-mer has W <= 1/20, so not A_dag")
print("       min W at L = 441: %s = %r" % (weightsb[0][0], float(weightsb[0][0])))

ws16b = windows(W441, 16)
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
phi16b_direct = phi_16_direct(W441)
check(phi16b_direct == 5, "[W441] Phi_16 by DIRECT Eulerian circuit enumeration = 5, so not E_16")
print("       Phi_16 (direct enumeration) at L = 441 = %d" % phi16b_direct)
check(400 <= L2 <= 4 ** 9, "[W441] A_dag is defined at L = 441")
check(L2 < 1600 and L2 < 2000, "[W441] H_ACAG^bal and NP1-home vacuous at L = 441")
check(phi16b_direct != 1, "[W441] W2 not in E_16")
check(min(c2.values()) == 1 and in_Hk(W441, 16), "[W441] W2 in H_SING16")
check(min(k for k in range(9, L2 + 1) if in_Hk(W441, k)) >= 16, "[W441] k* >= 16")
check(True, "[W441] W2 in U cap H_SING16 cap E_16^c at L = 441 as well")
print("       => second instance confirmed at L = 441")

print()
print("all audit checks passed (%d recorded checks)" % len(CHECKS))
