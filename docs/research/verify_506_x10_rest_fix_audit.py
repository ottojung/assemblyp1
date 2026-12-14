#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-rest-fix-audit-506.md.

This is an independent re-audit of the #506 milestone-2 repair note
docs/research/x10-rest-fix-506.md (branch
research/506-s50-x10restfix-20261214 at 5e56388f). No code is imported,
executed or copied from the branch's verifiers
(verify_506_x10_rest.py, verify_506_x10_rest_fix.py,
verify_506_x10_rest_audit.py, verify_506_m2_gap_map.py); the definitions
are read from the merged notes and re-implemented here.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed
value.

Methods for Phi_16 (all three independent of the branch's BEST/Bareiss and
canonicalised brute force):
  [X] excursion decomposition: with a single branch vertex u and all other
      vertices of outdegree = indegree = 1, the Eulerian circuits of G_16
      are exactly the cyclic orders of the forced u-excursions, so
      Phi_16 = (m-1)! when the m excursions are pairwise distinct.
  [D] fixed-edge depth-first enumeration: count the linear Eulerian
      circuits that start with one fixed edge; each circuit up to rotation
      has exactly one such representative.
  [B] BEST theorem with the directed Matrix-Tree determinant of the
      reduced out-degree Laplacian, computed over Fraction by Gaussian
      elimination.

W(.) is summed directly over the L cyclic 9-windows as an exact Fraction;
both the multiplicity reading (literally over the L windows, the reading
of the merged definition) and the support-only reading are reported.
"""

import math
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = []


def check(cond, label):
    CHECKS.append((label, bool(cond)))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


# --------------------------------------------------------------- word tools
def cyclic_windows(w, k):
    n = len(w)
    ext = w * ((k + n - 1) // n + 1)
    return [ext[i:i + k] for i in range(n)]


def minimal_period(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            return p
    return n


def is_primitive(w):
    return minimal_period(w) == len(w)


def in_Hk(w, k):
    return len(set(cyclic_windows(w, k))) == len(w)


def k_star(w, kmin=9):
    for k in range(kmin, len(w) + 1):
        if in_Hk(w, k):
            return k
    return None


def r1mult_report(w):
    """R1mult on G9: per 8-mer vertex, total non-loop out-multiplicity <= 1."""
    edges = Counter(cyclic_windows(w, 9))
    nonloop = defaultdict(int)
    for e, m in edges.items():
        v = e[:-1]
        if e[1:] != v:
            nonloop[v] += m
    bad = {v: m for v, m in nonloop.items() if m > 1}
    return (not bad), bad


def g16(w):
    edges = cyclic_windows(w, 16)
    out = defaultdict(list)
    inn = defaultdict(list)
    for e in edges:
        out[e[:-1]].append(e)
        inn[e[1:]].append(e)
    return edges, out, inn


def branch_vertices(w):
    edges, out, inn = g16(w)
    verts = set(out) | set(inn)
    return {v: (len(out[v]), len(inn[v])) for v in verts
            if len(out[v]) != 1 or len(inn[v]) != 1}


def phi_excursions(w):
    """[X] (m-1)! from the forced excursions at the unique branch vertex."""
    edges, out, inn = g16(w)
    if len(set(edges)) != len(w):
        return None
    verts = set(out) | set(inn)
    if any(len(out[v]) != len(inn[v]) for v in verts):
        return None
    branch = [v for v in verts if len(out[v]) != 1 or len(inn[v]) != 1]
    if len(branch) != 1:
        return None
    u = branch[0]
    for v in verts:
        if v != u and (len(out[v]) != 1 or len(inn[v]) != 1):
            return None
    excursions = []
    for e0 in out[u]:
        path = [e0]
        cur = e0[1:]
        while cur != u:
            if len(out[cur]) != 1:
                return None
            e = out[cur][0]
            path.append(e)
            cur = e[1:]
        excursions.append(tuple(path))
    if Counter(e for p in excursions for e in p) != Counter(edges):
        return None
    if len(set(excursions)) != len(excursions):
        return None
    m = len(excursions)
    return math.factorial(m - 1), m


def phi_fixed_edge_dfs(w):
    """[D] Eulerian circuits up to rotation = circuits starting at edge 0."""
    edges, out, inn = g16(w)
    if len(set(edges)) != len(w):
        return None
    L = len(w)
    adj = defaultdict(list)
    for idx, e in enumerate(edges):
        adj[e[:-1]].append(idx)
    tail = [e[:-1] for e in edges]
    head = [e[1:] for e in edges]
    start = 0
    used = {start}
    count = 0

    def dfs(cur, depth):
        nonlocal count
        if depth == L:
            if head[cur] == tail[start]:
                count += 1
            return
        for idx in adj[head[cur]]:
            if idx not in used:
                used.add(idx)
                dfs(idx, depth + 1)
                used.remove(idx)

    dfs(start, 1)
    return count


def phi_best(w):
    """[B] BEST theorem with an exact Fraction Gaussian determinant."""
    edges, out, inn = g16(w)
    if len(set(edges)) != len(w):
        return None
    verts = sorted(set(out) | set(inn))
    factorial_part = 1
    for v in verts:
        factorial_part *= math.factorial(len(out[v]) - 1)
    mult = Counter((e[:-1], e[1:]) for e in edges)
    edge_part = 1
    for m in mult.values():
        edge_part *= math.factorial(m)
    root = verts[0]
    rest = [v for v in verts if v != root]
    n = len(rest)
    if n == 0:
        return Fraction(factorial_part, edge_part)
    M = [[Fraction(0)] * n for _ in range(n)]
    for i, vi in enumerate(rest):
        M[i][i] = Fraction(len(out[vi]))
        for j, vj in enumerate(rest):
            if i != j:
                M[i][j] -= Fraction(mult.get((vi, vj), 0))
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
            det = -det
        det *= M[col][col]
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / M[col][col]
                for c in range(col, n):
                    M[r][c] -= f * M[col][c]
    return Fraction(factorial_part) * det / Fraction(edge_part)


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def false_match_weight(w, a, multiplicity=True):
    """Exact W(a) over the L cyclic 9-windows (multiplicity or support)."""
    cnt = Counter(cyclic_windows(w, 9))
    total = Fraction(0)
    for x, m in cnt.items():
        if x == a:
            continue
        total += (m if multiplicity else 1) * Fraction(1, 60 ** hamming(x, a))
    return total


def a_dag_report(w):
    L = len(w)
    if not (400 <= L <= 4 ** 9):
        return {"applicable": False, "in": False, "hits": []}
    cnt = Counter(cyclic_windows(w, 9))
    hits = []
    for a, m in cnt.items():
        if m == 1:
            wm = false_match_weight(w, a, True)
            if wm <= Fraction(1, 20):
                hits.append((a, wm))
    return {"applicable": True, "in": bool(hits), "hits": hits}


def in_h_acag_bal(w):
    """H_ACAG^bal = {A^s C^m2 A^t G^m4 : all blocks >= ceil(L/8)}, L >= 1600."""
    L = len(w)
    if L < 1600:
        return False
    # cyclic runs
    runs = []
    for i, ch in enumerate(w):
        if i == 0 or ch != w[i - 1]:
            runs.append([ch, 1])
        else:
            runs[-1][1] += 1
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        runs[0][1] += runs[-1][1]
        runs.pop()
    letters = [r[0] for r in runs]
    if len(runs) != 4:
        return False
    # cyclic pattern must be A, C, A, G up to rotation
    for shift in range(4):
        if [letters[(shift + i) % 4] for i in range(4)] == ["A", "C", "A", "G"]:
            need = (L + 7) // 8
            if all(r[1] >= need for r in runs):
                return True
    return False


def classify(w):
    """Memberships from the merged definitions, at B = L, h = L."""
    L = len(w)
    out = {}
    out["L"] = L
    out["primitive"] = is_primitive(w)
    out["H10"] = out["primitive"]  # H_10 = primitive length-L words at h = L
    counts = Counter(w)
    out["counts"] = dict(counts)
    out["SING"] = min(counts.values()) == 1
    out["SUPERLIN"] = out["SING"]  # sufficient; C2odd/C3neq/REFL not needed
    out["H16"] = in_Hk(w, 16) if L >= 16 else False
    out["kstar"] = k_star(w)
    r1, bad = r1mult_report(w)
    out["H_R1"] = r1
    out["r1_bad"] = bad
    # subclass scopes (I-DEF): H_V needs L >= 100 (or L <= 9),
    # H_ACAG^bal needs L >= 1600, A_dag 400 <= L <= 4^9, NP1-home L >= 2000.
    # H_V = ((H) cap R1 cap {L >= 100}) u {L <= 9}; under the named
    # multiplicity reading H_R1 = R1 cap H_10, so not H_R1 => not H_V.
    out["H_V"] = (L <= 9) or (L >= 100 and out["H_R1"])
    out["H_ACAG_bal"] = in_h_acag_bal(w)
    ad = a_dag_report(w)
    out["A_dag_applicable"] = ad["applicable"]
    out["A_dag"] = ad["in"]
    out["A_dag_hits"] = ad["hits"]
    out["NP1_home"] = False
    out["A"] = out["H_V"] or out["H_ACAG_bal"] or out["A_dag"] or out["H_R1"]
    out["U"] = (out["kstar"] is not None and out["kstar"] >= 16
                and out["SUPERLIN"] and not out["NP1_home"] and not out["A"])
    out["H_SING16"] = out["SING"] and out["H16"]
    phi = phi_best(w)
    out["phi16"] = phi
    out["E16"] = (L >= 16 and phi == 1)
    out["E16c"] = (L >= 16 and phi is not None and phi != 1)
    return out


# ---------------------------------------------------------------- block [S]
S = "C" + "A" * 15 + "D" + "A" * 15
check(len(S) == 32, "[S] S = C A^15 D A^15 has L = 32")
cs = classify(S)
check(cs["primitive"], "[S] S primitive")
check(cs["SING"] and cs["counts"] == {"C": 1, "A": 30, "D": 1},
      "[S] S in SING, counts C=1, A=30, D=1")
check(cs["H16"] and cs["kstar"] == 16, "[S] H^(16) holds and k*(S) = 16")
check(not cs["H_R1"] and set(cs["r1_bad"]) == {"A" * 8},
      "[S] R1mult fails, exactly at A^8 (non-loop multiplicity 2)")
check(not cs["A_dag_applicable"] and not cs["NP1_home"] and not cs["A"],
      "[S] L = 32: A_dag/NP1-home vacuous, A = H_R1, so S not in A")
check(cs["U"], "[S] S in U")
check(cs["H_SING16"], "[S] S in H_SING16")
check(branch_vertices(S) == {"A" * 15: (2, 2)},
      "[S] G_16: single branch vertex A^15, outdeg = indeg = 2")
x = phi_excursions(S)
check(x is not None and x[0] == 1 and x[1] == 2,
      "[S] [X] excursions: 2 distinct excursions => Phi_16 = (2-1)! = 1")
check(phi_fixed_edge_dfs(S) == 1, "[S] [D] fixed-edge DFS: Phi_16 = 1")
check(phi_best(S) == 1, "[S] [B] BEST/Fraction determinant: Phi_16 = 1")
check(cs["E16"] and not cs["E16c"], "[S] Phi_16 = 1 => S in E_16 (not E_16^c)")

# --------------------------------------------------------------- block [W33]
W33 = "C" + "A" * 15 + "G" + "A" * 16
check(len(W33) == 33, "[W33] W33 = C A^15 G A^16 has L = 33")
cw = classify(W33)
check(cw["primitive"], "[W33] W33 primitive (33 = 3*11; periods 3, 11 fail)")
check(cw["SING"] and cw["counts"] == {"C": 1, "A": 31, "G": 1},
      "[W33] W33 in SING, counts C=1, A=31, G=1")
check(cw["H16"] and cw["kstar"] == 16, "[W33] H^(16) holds and k*(W33) = 16")
check(not cw["H_R1"] and set(cw["r1_bad"]) == {"A" * 8},
      "[W33] R1mult fails, exactly at A^8 (non-loop multiplicity 2)")
check(not cw["A_dag_applicable"] and not cw["NP1_home"] and not cw["A"],
      "[W33] L = 33: A_dag/NP1-home vacuous, A = H_R1, so W33 not in A")
check(cw["U"], "[W33] W33 in U")
check(cw["H_SING16"], "[W33] W33 in H_SING16")
check(branch_vertices(W33) == {"A" * 15: (3, 3)},
      "[W33] G_16: single branch vertex A^15, outdeg = indeg = 3")
x = phi_excursions(W33)
check(x is not None and x[0] == 2 and x[1] == 3,
      "[W33] [X] excursions: 3 distinct excursions => Phi_16 = (3-1)! = 2")
check(phi_fixed_edge_dfs(W33) == 2, "[W33] [D] fixed-edge DFS: Phi_16 = 2")
check(phi_best(W33) == 2, "[W33] [B] BEST/Fraction determinant: Phi_16 = 2")
check(cw["E16c"] and not cw["E16"], "[W33] Phi_16 = 2 => W33 in E_16^c")
check(cw["U"] and cw["H_SING16"] and cw["E16c"],
      "[W33] W33 in U ∩ H_SING16 ∩ E_16^c")

# ---------------------------------------------------------------- block [T]
# Targeted A-run family A^p X A^q Y A^r (X, Y in {C,G,T}), 17 <= L <= 32.
def arun_family(L):
    for p in range(L):
        for X in "CGT":
            yield "A" * p + X + "A" * (L - 1 - p)
    for p in range(L - 1):
        for q in range(L - 1 - p):
            r = L - 2 - p - q
            for X in "CGT":
                for Y in "CGT":
                    yield "A" * p + X + "A" * q + Y + "A" * r


def witness(w):
    """The branch's filter: primitive, H^(16), k* = 16, not H_R1, Phi_16 >= 2."""
    if not is_primitive(w) or not in_Hk(w, 16):
        return None
    if k_star(w) != 16:
        return None
    r1, _ = r1mult_report(w)
    if r1:
        return None
    phi = phi_best(w)
    if phi is None or phi < 2:
        return None
    return phi


for L in range(17, 33):
    hits = [(w, phi) for w in arun_family(L) for phi in [witness(w)] if phi]
    check(not hits, "[T] A-run family, L = %d: no E_16^c witness" % L)
check(any(w == W33 for w in arun_family(33)), "[T] W33 is in the A-run family at L = 33")

# Three-A^15 family with one-letter blocks, L = 48..51.
three_hub_expected = {48: True, 49: True, 50: False, 51: False}
for L in range(48, 52):
    extra = L - 48
    found = []
    for b1 in range(extra + 1):
        for b2 in range(extra + 1 - b1):
            b3 = extra - b1 - b2
            for fol in (("C", "G", "T"), ("C", "T", "G"), ("G", "C", "T"),
                        ("G", "T", "C"), ("T", "C", "G"), ("T", "G", "C")):
                w = "".join("A" * 15 + f + "A" * b
                            for b, f in zip((b1, b2, b3), fol))
                if len(w) != L:
                    continue
                if witness(w):
                    found.append(w)
    check(bool(found) == three_hub_expected[L],
          "[T] three-A^15 one-letter-block family at L = %d: witness = %s"
          % (L, three_hub_expected[L]))

# ------------------------------------------------------------- block [L400]
# The lexicographically least binary de Bruijn cycle of order 9 over {C,G},
# by the standard FKM recursion (my own implementation).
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
c4 = classify(W435)
check(c4["primitive"], "[L400] W435 primitive")
check(c4["SING"] and c4["counts"].get("D") == 1,
      "[L400] W435 in SING (D occurs once)")
check(c4["H16"] and c4["kstar"] == 16, "[L400] W435: H^(16) and k* = 16")
check(not c4["H_R1"], "[L400] W435 not in H_R1")
check(branch_vertices(W435) == {"A" * 15: (3, 3)},
      "[L400] W435: single branch vertex A^15, outdeg = indeg = 3")
x = phi_excursions(W435)
check(x is not None and x[0] == 2 and x[1] == 3,
      "[L400] [X] 3 distinct excursions => Phi_16(W435) = 2")
check(phi_fixed_edge_dfs(W435) == 2, "[L400] [D] fixed-edge DFS: Phi_16(W435) = 2")
check(phi_best(W435) == 2, "[L400] [B] BEST/Fraction: Phi_16(W435) = 2")
a_dag = "AAAAACCCC"
cnt = Counter(cyclic_windows(W435, 9))
check(cnt[a_dag] == 1, "[L400] the 9-mer AAAAACCCC occurs exactly once")
w_mult = false_match_weight(W435, a_dag, True)
w_supp = false_match_weight(W435, a_dag, False)
stated = Fraction(350267247782597, 10077696000000000)
check(stated.denominator == 60 ** 9, "[L400] 10077696000000000 = 60^9")
check(w_mult == stated,
      "[L400] exact W(AAAAACCCC) = 350267247782597/10077696000000000 "
      "(multiplicity reading)")
check(w_supp <= Fraction(1, 20),
      "[L400] support-only W(AAAAACCCC) = %s <= 1/20 (robust to the reading)"
      % w_supp)
check(w_mult <= Fraction(1, 20), "[L400] W(AAAAACCCC) <= 1/20")
check(c4["A_dag_applicable"] and c4["A_dag"],
      "[L400] W435 in A_dag (L = 435 in [400, 4^9])")
check(c4["A"] and not c4["U"],
      "[L400] A_dag subset A => W435 in A => W435 not in U")
check(not c4["NP1_home"], "[L400] NP1-home vacuous at L = 435")
check("D" in W435 and "T" in W435,
      "[L400] W435 is not of the H_ACAG^bal form (contains D and T)")

print()
nfail = sum(1 for _, ok in CHECKS if not ok)
print("audit checks completed (%d recorded)" % len(CHECKS))
print("FAILURES: %d" % nfail)
raise SystemExit(1 if nfail else 0)
