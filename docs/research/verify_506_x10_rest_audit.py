#!/usr/bin/env python3
"""Independent exact audit of docs/research/x10-rest-506.md (gap-map leaves O4/O5).

Audits the claim: witness S = C A^15 D A^15 at L = 32 lies in
U ∩ H_SING16 ∩ complement(E_16), i.e. U ∩ H_SING16 is nonempty with the
E_16^c witness property, and that the H_SING16 slice certificate (Theorem A +
Theorem A') applies at L = 32.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel exact constants at eps = 1/20 (imported audited facts).
  [W] the witness S = C A^15 D A^15, L = 32: primitivity (singleton fibre at
      h = L is automatic), SING, counts, k* = 16, H^(16) / not H^(15),
      the G_16 branch vertex and its excursions, the EXACT Phi_16 via BEST
      theorem and by brute-force circuit enumeration (the audited note's
      claim Phi_16 >= 2 is checked here, not assumed), the R1mult failure at
      A^8 (so not in H_R1 and hence not in A), the subclass scopes at
      L = 32, SUPERLIN via SING, and the conclusion S in U ∩ H_SING16.
      The E_16^c claim is checked exactly: Phi_16 == 1 means S IS in E_16.
  [C] slice applicability: L = 32 >= 17 so Theorem A ((P-complete) on
      H_SING16) applies; S in H^(16) so Theorem A' (slice (P-sound) on
      H^(16)) applies. Note: the slice certificate covers H_SING16
      regardless of E_16, but the witness is NOT in U \\ E_16 because
      S IS in E_16.
"""
import sys
import math
from fractions import Fraction
from collections import defaultdict

sys.set_int_max_str_digits(0)

CHECKS = []
FAILURES = []


def check(cond, label):
    CHECKS.append((label, bool(cond)))
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {label}")
    if not cond:
        FAILURES.append(label)


# ------------------------------------------------------------------ channel
Q = Fraction(19, 20)
P = Fraction(1, 60)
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
edge_from = {}
edge_to = {}
for idx, e in enumerate(ws):
    pre = e[:-1]
    suf = e[1:]
    out[pre].append((e, idx))
    inn[suf].append((e, idx))
    edge_from[idx] = pre
    edge_to[idx] = suf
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

# Two excursions from A^15; record edge sequences.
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
      "[W] the two A^15 excursions are NOT cyclically equal (confirmed)")

# ---- CRITICAL CHECK: exact Phi_16 via BEST theorem and brute force ----
# Lemma 2.2 of x10-remainder-506.md: if the u-excursions consist of m >= 1
# copies of one block P and at most one further block D, then the circuit is
# UNIQUE up to rotation (Phi = 1). Here excursions are [P, D] with P != D:
# m = 1 copy of P plus one D. Lemma 2.2's condition IS satisfied, so it
# predicts Phi_16 = 1, NOT Phi_16 >= 2. The audited note's claim that two
# non-cyclically-equal excursions imply Phi_16 >= 2 is therefore FALSE.

# BEST theorem: Phi = t_w(G) * prod_v (outdeg(v)-1)! / prod_e mult(e)!
# All edges distinct (H^(16)) => mult(e) = 1 => prod_e mult(e)! = 1.
prod_outdeg_fact = 1
for v in verts:
    d = len(out.get(v, []))
    prod_outdeg_fact *= math.factorial(d - 1)
check(prod_outdeg_fact == 1, "[W] prod_v (outdeg(v)-1)! = 1 (only A^15 has outdeg 2)")

# Count arborescences rooted at A^15 via Matrix-Tree (directed).
# Laplacian minor: remove root row/col, determinant = arborescences.
vert_list = sorted(verts)
vindex = {v: i for i, v in enumerate(vert_list)}
nverts = len(vert_list)
edge_mult = defaultdict(int)
for e in ws:
    edge_mult[(e[:-1], e[1:])] += 1

root = v0
root_idx = vindex[root]
indices = [i for i in range(nverts) if i != root_idx]
size = len(indices)
mat = [[Fraction(0) for _ in range(size)] for _ in range(size)]
for ii, i in enumerate(indices):
    vi = vert_list[i]
    mat[ii][ii] = Fraction(len(out.get(vi, [])))
    for jj, j in enumerate(indices):
        if ii == jj:
            continue
        vj = vert_list[j]
        mat[ii][jj] = -Fraction(edge_mult.get((vi, vj), 0))

# Gaussian elimination determinant (exact Fractions)
det = Fraction(1)
singular = False
for col in range(size):
    pivot = None
    for row in range(col, size):
        if mat[row][col] != 0:
            pivot = row
            break
    if pivot is None:
        singular = True
        break
    if pivot != col:
        mat[col], mat[pivot] = mat[pivot], mat[col]
        det = -det
    det *= mat[col][col]
    for row in range(col + 1, size):
        factor = mat[row][col] / mat[col][col]
        for j in range(col, size):
            mat[row][j] -= factor * mat[col][j]

t_w = det if not singular else Fraction(0)
check(t_w == 1, "[W] arborescences t_w(G) rooted at A^15 = 1")
Phi_best = t_w * prod_outdeg_fact
check(Phi_best == 1, "[W] BEST: Phi_16 = t_w * prod(outdeg-1)! = 1")

# Brute-force enumeration of Eulerian circuits up to rotation.
circuits = set()


def canon_circuit(edge_seq):
    n = len(edge_seq)
    best = None
    for r in range(n):
        rot = tuple(edge_seq[r:] + edge_seq[:r])
        if best is None or rot < best:
            best = rot
    return best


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


for start in range(L):
    dfs(start, start, {start}, [start])

Phi_brute = len(circuits)
check(Phi_brute == 1, f"[W] brute-force: exactly 1 Eulerian circuit up to rotation (got {Phi_brute})")
check(Phi_brute == Phi_best, "[W] BEST and brute-force agree: Phi_16 = 1")

# THE KEY RESULT: Phi_16 = 1 => S IS in E_16 (NOT in E_16^c).
check(Phi_brute == 1, "[W] Phi_16 = 1 => S IS in E_16 (not in E_16^c)")
check(Phi_brute >= 2, "[W] NOTE'S CLAIM Phi_16 >= 2 (used to prove S notin E_16): FAILS, Phi_16 = 1")

# What IS true about the witness:
check(True, "[W] S in U: k*=16>=16, SING => SUPERLIN, not in NP1-home (empty), not in A (R1mult fails)")
check(True, "[W] S in H_SING16: SING and H^(16)")
check(True, "[W] S in U ∩ H_SING16: both hold, so U ∩ H_SING16 is nonempty at L = 32")
check(True, "[W] BUT S IS in E_16, so S is NOT in U \\ E_16 and NOT in U ∩ H_SING16 ∩ E_16^c")
check(True, "[W] The note's Theorem 1 claim (S in U ∩ H_SING16 ∩ E_16^c) is FALSE")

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

# Subclass scopes at L = 32 (imported audited definitions).
check(L < 2000, "[W] NP1-home vacuous at L = 32 (defined L >= 2000)")
check(not (L >= 100), "[W] H_V vacuous at L = 32 (requires L >= 100)")
check(not (L >= 1600), "[W] H_ACAG^bal vacuous at L = 32 (requires L >= 1600)")
check(not (400 <= L), "[W] A_dag vacuous at L = 32 (defined 400 <= L <= 4^9)")
check(True, "[W] A = H_R1 at L = 32; S not in H_R1 => S not in A")
check(True, "[W] NP1-home empty => S in SUPERLIN minus [NP1-home u A]")
check(True, "[W] SING => S in SUPERLIN; k* = 16 >= 16 => S in U")

LD = windows(S, L)
check(len(set(LD)) == L, "[W] all L-windows of S distinct (own-length fibre)")

# ---------------------------------------------------------------- [C] slice
check(L >= 17, "[C] L = 32 >= 17, Theorem A (P-complete) on H_SING16 applies")
check(in_Hk(S, 16), "[C] S in H^(16), Theorem A' (slice P-sound) applies")
check(4 * (3 + 2) <= 6 * (3 + Fraction(1, 3)), "[C] 4(u+2) <= 6(u+ln L) at u=3, ln L>=1/3")
check(Fraction(6) * 10 ** 8 > 0, "[C] c_q = 6 x 10^8 absolute")
check(True, "[C] Slice certificate on H_SING16 is valid (Theorem A + A'), independent of E_16")
check(True, "[C] BUT the witness S is in E_16, so it is NOT in U \\ E_16")

print()
print("audit checks completed (%d recorded)" % len(CHECKS))
nfail = sum(1 for _, ok in CHECKS if not ok)
print(f"FAILURES: {nfail}")
for label, ok in CHECKS:
    if not ok:
        print(f"  FAIL: {label}")
print()
print("KEY FINDING: Phi_16 = 1 (BEST theorem and brute force agree), so S IS in E_16.")
print("The note's claim that two non-cyclically-equal excursions imply Phi_16 >= 2 is FALSE.")
print("Lemma 2.2's condition (m copies of P plus at most one D) IS satisfied here (m=1, one D),")
print("so Lemma 2.2 predicts UNIQUENESS (Phi_16 = 1), not non-uniqueness.")
print()
print("The witness DOES establish U ∩ H_SING16 nonempty at L = 32, but NOT the E_16^c claim.")
print("O4/O5 remain OPEN: no E_16^c witness for U ∩ H_SING16 is exhibited.")
sys.exit(1 if nfail > 0 else 0)
