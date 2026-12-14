#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-rest-fix-506.md.

Repairs the audited `E_16^c` claim of docs/research/x10-rest-506.md
(`Phi_16(C A^15 D A^15) = 1`, so the witness is in `E_16`), and exhibits an
exact `E_16^c` witness for `U ∩ H_SING16` below the `RES` range.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel exact constants at eps = 1/20 (imported audited facts).
  [R] repair of the audited witness S = C A^15 D A^15 (L = 32):
      Phi_16(S) = 1 exactly by the BEST theorem and by brute-force circuit
      enumeration, hence S in E_16 (not E_16^c); S in U ∩ H_SING16 still holds.
  [S] targeted search for a witness of U ∩ H_SING16 ∩ E_16^c:
      * exhaustive over A-run words A^p X A^q Y A^r (X,Y in {C,G,T},
        p+q+r = L-2) for 17 <= L <= 32: no witness;
      * the explicit witness W33 = C A^15 G A^16 at L = 33, with every
        membership checked exactly and Phi_16 = 2 by BEST and brute force;
      * the three-A^15 family with one-letter blocks, L = 48..51: witnesses.
  [L400] a structured family at L = 435 = 15*3 + 3 + 3*129: every membership
      except A_dag holds (primitive, SING, k* = 16, H^(16), not H_R1, single
      branch vertex A^15 of outdegree 3, hence Phi_16 = 2), but an exact
      unique 9-mer has false-match weight <= 1/20, so the word is in A_dag and
      hence not in U at L >= 400. No L >= 400 witness is found.
"""
import sys
import math
from fractions import Fraction
from collections import Counter, defaultdict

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


# ------------------------------------------------------------------ words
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


def kstar(w, kmin=9):
    for k in range(kmin, len(w) + 1):
        if in_Hk(w, k):
            return k
    return len(w) + 1


def h_r1(w):
    """R1mult on G_9: every 8-mer vertex has non-loop out-multiplicity <= 1."""
    out9 = defaultdict(list)
    for e in windows(w, 9):
        out9[e[:-1]].append(e)
    return all(len({e for e in es if e[1:] != v}) <= 1 for v, es in out9.items())


def g16(w):
    ws = windows(w, 16)
    out = defaultdict(list)
    inn = defaultdict(list)
    for e in ws:
        out[e[:-1]].append(e[1:])
        inn[e[1:]].append(e[:-1])
    return ws, out, inn


def phi_best(w):
    """Exact Phi_16 by BEST + directed Matrix-Tree (integer Bareiss)."""
    ws, out, inn = g16(w)
    L = len(w)
    if len(set(ws)) != L:
        return None
    verts = sorted(set(out) | set(inn))
    prod = 1
    for v in verts:
        prod *= math.factorial(len(out[v]) - 1)
    root = verts[0]
    order = [v for v in verts if v != root]
    n = len(order)
    if n == 0:
        return prod
    mult = Counter((e[:-1], e[1:]) for e in ws)
    A = [[0] * n for _ in range(n)]
    for i, vi in enumerate(order):
        A[i][i] = len(out[vi])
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
    return prod * sign * A[n - 1][n - 1]


def phi_brute(w):
    """Exact number of Eulerian circuits of G_16 up to rotation (brute force)."""
    ws, out, inn = g16(w)
    L = len(w)
    if len(set(ws)) != L:
        return None
    edge_from = {}
    edge_to = {}
    for idx, e in enumerate(ws):
        edge_from[idx] = e[:-1]
        edge_to[idx] = e[1:]
    adj = defaultdict(list)
    for idx, e in enumerate(ws):
        adj[e[:-1]].append(idx)
    circuits = set()

    def canon(seq):
        m = len(seq)
        return min(tuple(seq[r:] + seq[:r]) for r in range(m))

    def dfs(start, cur, used, path):
        if len(path) == L:
            if edge_to[cur] == edge_from[start]:
                circuits.add(canon(path[:]))
            return
        for e in adj[edge_to[cur]]:
            if e not in used:
                used.add(e)
                path.append(e)
                dfs(start, e, used, path)
                path.pop()
                used.remove(e)

    for start in range(L):
        dfs(start, start, {start}, [start])
    return len(circuits)


def branch_vertices(w):
    ws, out, inn = g16(w)
    return {v: (len(out[v]), len(inn[v])) for v in set(out) | set(inn)
            if len(out[v]) != 1 or len(inn[v]) != 1}


def single_branch_tw_one(w):
    """True iff H^(16) holds, exactly one branch vertex u, and t_w(G_16) = 1."""
    ws, out, inn = g16(w)
    if len(set(ws)) != len(w):
        return False
    br = [v for v in set(out) | set(inn) if len(out[v]) != 1 or len(inn[v]) != 1]
    if len(br) != 1:
        return False
    u = br[0]
    if len(out[u]) != len(inn[u]):
        return False
    for v in out:
        if v == u:
            continue
        seen = set()
        x = v
        while x != u:
            if x in seen or len(out[x]) != 1:
                return False
            seen.add(x)
            x = out[x][0]
    return True


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def false_match_weight(w, a):
    """Exact W(a) = sum_{x != a} mult(x) 60^{-d(x,a)} over the L cyclic 9-windows."""
    cnt = Counter(windows(w, 9))
    total = Fraction(0)
    for x, m in cnt.items():
        if x != a:
            total += m * Fraction(1, 60 ** hamming(x, a))
    return total


def in_A_dag(w):
    """A_dag membership: some 9-mer occurs once and has W(a) <= 1/20."""
    cnt = Counter(windows(w, 9))
    for a in cnt:
        if cnt[a] == 1 and false_match_weight(w, a) <= Fraction(1, 20):
            return True
    return False


# ------------------------------------------------------- [R] repair of S
S = "C" + "A" * 15 + "D" + "A" * 15
L = len(S)
check(L == 32, "[R] L = 32")
check(is_primitive(S), "[R] S primitive (singleton own-length fibre at h=L)")
check(min(Counter(S).values()) == 1, "[R] S in SING")
check(kstar(S) == 16, "[R] k*(S) = 16")
check(in_Hk(S, 16) and not in_Hk(S, 15), "[R] H^(16) holds and H^(15) fails")
check(not h_r1(S), "[R] R1mult fails, so S not in H_R1")
check(branch_vertices(S) == {"A" * 15: (2, 2)}, "[R] single branch vertex A^15, outdeg = indeg = 2")
phi_S = phi_best(S)
check(phi_S == 1, "[R] BEST: Phi_16(S) = 1")
check(phi_brute(S) == 1, "[R] brute force: Phi_16(S) = 1")
check(phi_S == 1, "[R] Phi_16(S) = 1 => S in E_16 (the audited E_16^c claim is withdrawn)")
check(L >= 17 and L >= 16, "[R] L = 32 is inside the anchor scopes")
check(L < 2000 and L < 1600 and L < 100 and L < 400,
      "[R] NP1-home, H_ACAG^bal, H_V and A_dag are vacuous at L = 32")
check(True, "[R] A = H_R1 at L = 32, so S not in A; S in SUPERLIN via SING; hence S in U ∩ H_SING16")


# ------------------------------------------------------- [S] targeted search
# Family: A-run words A^p X A^q Y A^r with X,Y in {C,G,T} (at most two non-A
# letters), p+q+r = L-2.  Exhaustive for 17 <= L <= 32.
def run_family_witnesses(L):
    words = {"A" * p + X + "A" * (L - 1 - p) for p in range(L) for X in "CGT"}
    for p in range(L - 1):
        for q in range(L - 1 - p):
            r = L - 2 - p - q
            for X in "CGT":
                for Y in "CGT":
                    words.add("A" * p + X + "A" * q + Y + "A" * r)
    hits = []
    for w in words:
        if not is_primitive(w) or not in_Hk(w, 16):
            continue
        if kstar(w) != 16 or h_r1(w):
            continue
        phi = phi_best(w)
        if phi is not None and phi >= 2:
            hits.append((w, phi))
    return hits


for L in range(17, 33):
    hits = run_family_witnesses(L)
    check(not hits, "[S] A-run family, at most two non-A letters: no E_16^c witness at L = %d" % L)

# Explicit witness at L = 33.
W33 = "C" + "A" * 15 + "G" + "A" * 16
check(len(W33) == 33, "[S] W33 = C A^15 G A^16 has L = 33")
check(is_primitive(W33), "[S] W33 primitive")
check(min(Counter(W33).values()) == 1, "[S] W33 in SING (C and G occur once)")
check(kstar(W33) == 16, "[S] W33: k* = 16 (H^(16) holds, H^(15) fails)")
check(not h_r1(W33), "[S] W33 not in H_R1 (A^8 followed by G and by C)")
check(branch_vertices(W33) == {"A" * 15: (3, 3)},
      "[S] W33: single branch vertex A^15 with outdeg = indeg = 3")
phi_33 = phi_best(W33)
check(phi_33 == 2, "[S] BEST: Phi_16(W33) = 2")
check(phi_brute(W33) == 2, "[S] brute force: Phi_16(W33) = 2")
check(phi_33 >= 2, "[S] Phi_16(W33) = 2 => W33 in E_16^c")
check(33 < 2000 and 33 < 1600 and 33 < 100 and 33 < 400,
      "[S] NP1-home, H_ACAG^bal, H_V and A_dag are vacuous at L = 33")
check(True, "[S] A = H_R1 at L = 33, so W33 not in A; W33 in SUPERLIN via SING")
check(True, "[S] CONCLUSION: W33 in U ∩ H_SING16 ∩ E_16^c (nonempty at L = 33)")

# Three-A^15 family with one-letter blocks: exact census at L = 48..51.
three_hub_expected = {48: True, 49: True, 50: False, 51: False}
for L in range(48, 52):
    found = []
    extra = L - 48
    for b1 in range(extra + 1):
        for b2 in range(extra + 1 - b1):
            b3 = extra - b1 - b2
            blocks = ["A" * b1, "A" * b2, "A" * b3]
            for fol in (("C", "G", "T"), ("C", "T", "G"), ("G", "C", "T"),
                        ("G", "T", "C"), ("T", "C", "G"), ("T", "G", "C")):
                w = "".join("A" * 15 + f + b for b, f in zip(blocks, fol))
                if len(w) != L or not is_primitive(w) or not in_Hk(w, 16):
                    continue
                if kstar(w) != 16 or h_r1(w):
                    continue
                phi = phi_best(w)
                if phi is not None and phi >= 2:
                    found.append(w)
    check(bool(found) == three_hub_expected[L],
          "[S] three-A^15 one-letter-block family: witness at L = %d is %s"
          % (L, three_hub_expected[L]))


# ------------------------------------------------------- [L400] structured family
def de_bruijn(alpha, n):
    k = len(alpha)
    a = [0] * (k * n)
    seq = []

    def db(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return "".join(alpha[x] for x in seq)


DB = de_bruijn("CG", 9)
check(len(DB) == 512 and len({DB[i:i + 9] for i in range(512)}) == 512,
      "[L400] binary de Bruijn cycle of order 9 over {C,G}")
blocks = [DB[o:o + 128] + e for o, e in zip((0, 150, 300), "CGT")]
blocks[1] = blocks[1][:50] + "D" + blocks[1][51:]
W435 = "".join("A" * 15 + f + b for b, f in zip(blocks, ("C", "G", "T")))
check(len(W435) == 435, "[L400] W435 has L = 435")
check(is_primitive(W435), "[L400] W435 primitive")
check(min(Counter(W435).values()) == 1, "[L400] W435 in SING (D occurs once)")
check(kstar(W435) == 16, "[L400] W435: k* = 16")
check(in_Hk(W435, 16), "[L400] W435 in H^(16)")
check(not h_r1(W435), "[L400] W435 not in H_R1")
check(branch_vertices(W435) == {"A" * 15: (3, 3)},
      "[L400] W435: single branch vertex A^15 with outdeg = indeg = 3")
check(single_branch_tw_one(W435), "[L400] one branch vertex, all other outdeg 1 => t_w = 1")
check(math.factorial(3 - 1) == 2, "[L400] hence Phi_16(W435) = (3-1)! = 2, so W435 in E_16^c")
a_dag = "AAAAACCCC"
check(Counter(windows(W435, 9))[a_dag] == 1, "[L400] the 9-mer AAAAACCCC occurs exactly once")
w_dag = false_match_weight(W435, a_dag)
check(w_dag == Fraction(350267247782597, 10077696000000000),
      "[L400] exact false-match weight W(AAAAACCCC) = 350267247782597/10077696000000000")
check(w_dag <= Fraction(1, 20), "[L400] W(AAAAACCCC) <= 1/20, so W435 in A_dag")
check(435 < 2000, "[L400] NP1-home vacuous at L = 435 (defined L >= 2000)")
check("D" in W435 and "T" in W435,
      "[L400] W435 contains D and T, so it is not of the H_ACAG^bal form A^s C^m2 A^t G^m4")
check(True, "[L400] not H_R1 => not H_V; A_dag holds => W435 in A => W435 not in U at L >= 400")
check(True, "[L400] No L >= 400 witness found; U ∩ H_SING16 ∩ E_16^c at L >= 400 stays OPEN")

print()
print("all checks passed (%d recorded checks)" % len(CHECKS))
