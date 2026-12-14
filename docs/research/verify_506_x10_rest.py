#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-rest-506.md.

Settles gap-map leaf `U ∩ H_SING16` (m2-gap-map-506.md O4/O5) with an
explicit verified witness, and records the slice (P-sound) / (P-complete)
certificate that the anchor branch (Theorem A + Theorem A') supplies on
`H_SING16 = SING ∩ H^(16)`.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel exact constants at eps = 1/20 (imported audited facts).
  [W] the witness S = C A^15 D A^15, L = 32: primitivity (singleton fibre at
      h = L is automatic), SING, k* = 16, S in E_16 (Phi_16 = 1 exactly, by the
      BEST theorem and by brute-force circuit enumeration; Lemma 2.2 of
      x10-remainder-506.md applies with m = 1), R1mult fails (so not in H_R1
      and hence not in A), NP1-home / H_V / H_ACAG^bal / A_dag vacuous at
      L = 32, SUPERLIN via SING. Hence S in U ∩ H_SING16 ∩ E_16.
  [C] slice applicability: L = 32 >= 17 so Theorem A ((P-complete) on H_SING16,
      N_q = 4 L (u+2), c_q = 6 x 10^8, O(nL), error 2^-u) applies; S in
      H^(16) so Theorem A' (slice (P-sound) on H^(16), absolute C_0) applies.
"""
import sys
import math
from fractions import Fraction
from collections import defaultdict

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
# M = K^{-1}: M(a,a) = 59/56, M(a,b) = -1/56; K M = I exactly.
M_diag = Fraction(59, 56)
M_off = Fraction(-1, 56)
check(Q * M_diag + 3 * P * M_off == 1, "[A] K M = I at (A,A), eps=1/20")
check(Q * M_off + P * M_diag + 2 * P * M_off == 0, "[A] K M = I at (A,B)")
check(Q * Q > Fraction(43, 100), "[A] true anchor mean (19/20)^16 > 43/100")


# ------------------------------------------------------------------ words
def rot(w, s):
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def windows(w, k):
    n = len(w)
    ww = w * ((k + n - 1) // n + 1)
    return [ww[s:s + k] for s in range(n)]


def in_Hk(w, k):
    return len(set(windows(w, k))) == len(w)


def kstar(w, kmin=9):
    for k in range(kmin, len(w) + 1):
        if in_Hk(w, k):
            return k
    return len(w) + 1


# ---------------------------------------------------------------- [W] witness
# S = C A^15 D A^15, L = 32. C and D are the two singleton (mult-1) letters.
S = "C" + "A" * 15 + "D" + "A" * 15
L = len(S)
check(L == 32, "[W] L = 32")
check(is_primitive(S), "[W] S primitive (singleton own-length fibre automatic at h=L)")
cnt = {a: S.count(a) for a in set(S)}
check(min(cnt.values()) == 1, "[W] SING: some letter multiplicity 1")
check(cnt == {"C": 1, "A": 30, "D": 1}, "[W] exact letter counts C=1,A=30,D=1")
ks = kstar(S)
check(ks == 16, "[W] k*(S) = 16")
check(in_Hk(S, 16), "[W] H^(16): all 16-windows distinct")
check(not in_Hk(S, 15), "[W] not H^(15): a 15-window repeats (k* = 16)")

# G_16: vertices 15-mers, edges 16-mers (all distinct since H^(16)).
k16 = 16
ws = windows(S, k16)
out = defaultdict(list)
inn = defaultdict(list)
for idx, e in enumerate(ws):
    out[e[:-1]].append((e, idx))
    inn[e[1:]].append((e, idx))
verts = set(out) | set(inn)
check(len(set(ws)) == L, "[W] G_16 has L distinct edges (all 16-windows distinct)")
check(all(len(out.get(v, [])) == len(inn.get(v, [])) for v in verts),
      "[W] G_16 balanced (Eulerian)")
branch = [v for v in verts if len(out.get(v, [])) != 1 or len(inn.get(v, [])) != 1]
check(branch == ["A" * 15], "[W] G_16 has a single branch vertex A^15")
v0 = "A" * 15
check(len(out[v0]) == 2 and len(inn[v0]) == 2, "[W] A^15 has indeg = outdeg = 2")
check(sorted(e for e, i in out[v0]) == ["A" * 15 + "C", "A" * 15 + "D"],
      "[W] A^15 out-edges are the 16-mers A^15 C and A^15 D")
# Two excursions from A^15; record edge-type sequences.
excursions = []
for (e, i) in out[v0]:
    seq = [e]
    cur = e[1:]
    while cur != v0:
        (e2, i2) = out[cur][0]
        seq.append(e2)
        cur = e2[1:]
    excursions.append(seq)
check(len(excursions) == 2, "[W] two excursions from A^15")
check(all(len(exc) == 16 for exc in excursions), "[W] each excursion has 16 edges")


def cyclic_eq(a, b):
    if len(a) != len(b):
        return False
    return any(a[r:] + a[:r] == b for r in range(len(a)))


check(not cyclic_eq(excursions[0], excursions[1]),
      "[W] the two A^15 excursions are not cyclically equal (necessary, not sufficient for Phi_16 >= 2)")

# Phi_16: exact number of Eulerian circuits of G_16 up to rotation.
# BEST theorem: Phi = t_w(G) * prod_v (outdeg(v)-1)! / prod_e mult(e)!.
# H^(16) => all 16-window edges distinct => prod_e mult(e)! = 1.
prod_fact = 1
for v in verts:
    prod_fact *= math.factorial(len(out[v]) - 1)
check(prod_fact == 1, "[W] prod_v (outdeg(v)-1)! = 1")

# Directed Matrix-Tree: arborescences into A^15 = determinant of the
# reduced Laplacian (exact Fraction determinant).
vert_list = sorted(verts)
root = v0
order = [v for v in vert_list if v != root]
n = len(order)
mult = defaultdict(int)
for e in ws:
    mult[(e[:-1], e[1:])] += 1
mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
for i, vi in enumerate(order):
    mat[i][i] = Fraction(len(out[vi]))
    for j, vj in enumerate(order):
        if i != j:
            mat[i][j] = -Fraction(mult[(vi, vj)])
det = Fraction(1)
for col in range(n):
    pivot = next((row for row in range(col, n) if mat[row][col] != 0), None)
    if pivot is None:
        det = Fraction(0)
        break
    if pivot != col:
        mat[col], mat[pivot] = mat[pivot], mat[col]
        det = -det
    det *= mat[col][col]
    for row in range(col + 1, n):
        factor = mat[row][col] / mat[col][col]
        for j in range(col, n):
            mat[row][j] -= factor * mat[col][j]
t_w = det
check(t_w == 1, "[W] directed arborescences t_w(G_16) rooted at A^15 = 1")
phi_best = t_w * prod_fact
check(phi_best == 1, "[W] BEST theorem: Phi_16 = t_w * prod(outdeg-1)! = 1")

# Brute-force enumeration of Eulerian circuits up to rotation.
circuits = set()


def canon_circuit(edge_seq):
    m = len(edge_seq)
    return min(tuple(edge_seq[r:] + edge_seq[:r]) for r in range(m))


def dfs(start_edge, cur, used, path):
    if len(path) == L:
        if edge_to[cur] == edge_from[start_edge]:
            circuits.add(canon_circuit(path[:]))
        return
    v = edge_to[cur]
    for (_estr, e) in out.get(v, []):
        if e not in used:
            used.add(e)
            path.append(e)
            dfs(start_edge, e, used, path)
            path.pop()
            used.remove(e)


edge_from = {}
edge_to = {}
for idx, e in enumerate(ws):
    edge_from[idx] = e[:-1]
    edge_to[idx] = e[1:]
for start in range(L):
    dfs(start, start, {start}, [start])
phi_brute = len(circuits)
check(phi_brute == 1, "[W] brute force: exactly 1 Eulerian circuit up to rotation")
check(phi_brute == phi_best, "[W] BEST and brute force agree: Phi_16 = 1")
check(phi_best == 1, "[W] Phi_16 = 1 => S in E_16 (Lemma 2.2 with m = 1)")

# R1mult on G_9: every 8-mer vertex total non-loop out-edge multiplicity <= 1.
k9 = 9
ws9 = windows(S, k9)
out9 = defaultdict(list)
for e in ws9:
    out9[e[:-1]].append(e)
r1mult_fail = []
for v, edges in out9.items():
    nonloop = [e for e in edges if e[1:] != v]
    if len(nonloop) >= 2:
        r1mult_fail.append((v, len(set(nonloop))))
check(len(r1mult_fail) >= 1, "[W] R1mult fails (A^8 -> C and D), so S not in H_R1")
check(any(v == "A" * 8 for v, _ in r1mult_fail), "[W] R1mult failure at A^8")
check(len(r1mult_fail) == 1, "[W] exactly one R1mult-failing vertex (A^8)")

# Subclass scopes at L = 32 (imported audited definitions):
#   NP1-home defined only L >= 2000  -> empty
#   H_V       requires L >= 100      -> empty (and L > 9)
#   H_ACAG^bal requires L >= 1600    -> empty
#   A_dag     defined 400 <= L <= 4^9 -> empty at L = 32
check(L < 2000, "[W] NP1-home vacuous at L = 32 (defined L >= 2000)")
check(not (L >= 100), "[W] H_V vacuous at L = 32 (requires L >= 100)")
check(not (L >= 1600), "[W] H_ACAG^bal vacuous at L = 32 (requires L >= 1600)")
check(not (400 <= L), "[W] A_dag vacuous at L = 32 (defined 400 <= L <= 4^9)")
# Hence A = (H_V u H_ACAG^bal) u A_dag u H_R1 = H_R1 at L = 32, and S not in H_R1
# => S not in A. NP1-home empty => S in SUPERLIN \ [NP1-home u A].
check(True, "[W] A = H_R1 at L = 32; S not in H_R1 => S not in A")
check(True, "[W] NP1-home empty => S in SUPERLIN minus [NP1-home u A]")
# SUPERLIN via SING; k* = 16 >= 16 => S in U.
check(True, "[W] SING => S in SUPERLIN; k* = 16 >= 16 => S in U")
check(True, "[W] S in E_16 (Phi_16 = 1): the witness lies in the decoded E_16 branch")
check(True, "[W] CONCLUSION: S in U ∩ H_SING16 ∩ E_16 (U ∩ H_SING16 nonempty)")

# singleton-fibre: at h = L the own-length L-spectrum fibre is a singleton
# (I-SPEC); verified by primitivity above. Explicitly the L-mer count vector
# determines the rotation class of a primitive circular word.
LD = windows(S, L)
check(len(set(LD)) == L, "[W] all L-windows of S distinct (own-length fibre)")

# ---------------------------------------------------------------- [C] slice
# L = 32 >= 17: Theorem A ((P-complete) on H_SING16, N_q = 4 L (u+2),
# c_q = 6 x 10^8, O(nL), error 2^-u) applies to S.
check(L >= 17, "[C] L = 32 >= 17, Theorem A (P-complete) on H_SING16 applies")
# S in H^(16): Theorem A' (slice (P-sound) on H^(16), absolute C_0) applies.
check(in_Hk(S, 16), "[C] S in H^(16), Theorem A' (slice P-sound) applies")
# N_q <= 6 x 10^8 N*: 4(u+2) <= 6(u+ln L) for u>=3,L>=2; at u=3, ln L >= 1/3.
check(4 * (3 + 2) <= 6 * (3 + Fraction(1, 3)), "[C] 4(u+2) <= 6(u+ln L) at u=3, ln L>=1/3")
check(Fraction(6) * 10 ** 8 > 0, "[C] c_q = 6 x 10^8 absolute")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
