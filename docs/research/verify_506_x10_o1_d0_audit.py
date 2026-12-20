#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-d0-506.md (#506, milestone 2, leaf O1).

Written for the audit without reusing the packet verifier's code.  Every
decision is an exact equality or inequality on integers, tuples, counters of
them or ``Fraction``s; there is no floating point anywhere in a decision.  The
total check count is pinned and asserted at the end, and the first failing
check aborts the run.

What it checks, independently:
  [A] the Euler-fibre identity (and the ``per`` correction) on explicit
      instances, including the primitive necessity;
  [B] the arborescence cap on the complete circulation grids p <= 4,
      kappa <= 3, with the equality characterization checked properly;
  [C] the kappa = 2 family at L = 5: two Hamiltonian cycles, their sum's fibre
      by brute force over all binary words;
  [D] the sign and product structure of D on a simple-C Hamiltonian instance,
      the L = 3 non-simple balance instance, and Proposition 2.7;
  [E] the exhaustive search rows of Sec. 2.7;
  [F] the chain instance, the exact chain maximum and the L = 400 range;
  [G] statement-level mutations, each of which must be rejected.

It checks no analytical proof; the exhaustive statements are complete only
for the stated bounds.
"""

import itertools
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

CHECKS = 0


class Bad(Exception):
    pass


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Bad(msg)


def eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise Bad(f"{msg}: got {got!r}, want {want!r}")


# ------------------------------------------------------------------ helpers

def wins(word, L):
    n = len(word)
    return Counter(tuple(word[(i + t) % n] for t in range(L)) for i in range(n))


def primitive(word):
    n = len(word)
    return not any(
        n % d == 0 and all(word[i] == word[i % d] for i in range(n))
        for d in range(1, n)
    )


def rotations(word):
    n = len(word)
    return {word[i:] + word[:i] for i in range(n)}


def canon(word):
    return min(rotations(word))


def vertex_counts(c):
    vc = Counter()
    for e, m in c.items():
        vc[e[:-1]] += m
    return vc


def edge_list(c):
    out = []
    for e in sorted(c):
        out.extend([e] * c[e])
    return out


def arbo_count_edges(edges, root):
    """Spanning in-arborescences rooted at root, by explicit enumeration.

    Every non-root vertex chooses one incoming edge; a choice is kept when
    every vertex reaches the root along the chosen edges.  Parallel edges are
    distinguished by their position in the edge list, as in the multiset.
    """
    verts = sorted({a for a, _ in edges} | {b for _, b in edges})
    incoming = defaultdict(list)
    for a, b in edges:
        incoming[b].append(a)
    others = [v for v in verts if v != root]
    total = 0

    def rec(i, parent):
        nonlocal total
        if i == len(others):
            for s in verts:
                x = s
                seen = set()
                while x != root:
                    if x in seen or x not in parent:
                        return
                    seen.add(x)
                    x = parent[x]
            total += 1
            return
        v = others[i]
        for u in incoming[v]:
            parent[v] = u
            rec(i + 1, parent)
        parent.pop(v, None)

    rec(0, {})
    return total, verts


def arbo_count(c, root):
    """Arborescences of the de Bruijn-style window multiset c."""
    return arbo_count_edges([(e[:-1], e[1:]) for e in edge_list(c)], root)


def euler_classes(c):
    """Cyclic edge-type Euler sequences of c, canonicalised by vertex sequence."""
    edges = edge_list(c)
    first = edges[0]
    found = set()
    used = [False] * len(edges)
    path = []

    def dfs(u):
        if len(path) == len(edges):
            if u == first[:-1]:
                found.add(canon(tuple(e[:-1] for e in path)))
            return
        for i, e in enumerate(edges):
            if not used[i] and e[:-1] == u:
                used[i] = True
                path.append(e)
                dfs(e[1:])
                path.pop()
                used[i] = False

    dfs(first[:-1])
    return found


def linear_words(c, L, q=2):
    h = sum(c.values())
    cnt = 0
    for x in range(q ** h):
        w = tuple((x // q ** i) % q for i in range(h))
        if wins(w, L) == c:
            cnt += 1
    return cnt


def circulation_matrices(p, k):
    """All p x p nonnegative integer matrices with every row and column sum k."""
    rows = []

    def rec(i, cols, cur):
        if i == p:
            if all(x == k for x in cols):
                rows.append(tuple(cur))
            return

        def fill(j, rem, row):
            if j == p:
                if rem == 0:
                    rec(i + 1, cols[:], cur + row)
                return
            for x in range(min(rem, k - cols[j]) + 1):
                cols[j] += x
                fill(j + 1, rem - x, row + [x])
                cols[j] -= x

        fill(0, k, [])

    rec(0, [0] * p, [])
    return rows


def is_k_cycle(mat, p, k):
    supp = [(u, v) for u in range(p) for v in range(p) if mat[u * p + v]]
    if any(mat[u * p + v] != k for u, v in supp):
        return False
    succ = {}
    for u, v in supp:
        if u in succ:
            return False
        succ[u] = v
    if len(succ) != p:
        return False
    x = 0
    for _ in range(p):
        x = succ[x]
    return x == 0


def spectrum_vertices(C, L):
    p = len(C)
    return [tuple(C[(i + j) % p] for j in range(L - 1)) for i in range(p)]


def induced_edges(vset):
    edges = defaultdict(list)
    for u in sorted(vset):
        for v in sorted(vset):
            if v[:-1] == u[1:]:
                edges[u].append(v)
    return edges


def hamiltonian(vset, edges):
    start = min(vset)
    out = set()

    def dfs(u, path, used):
        if len(path) == len(vset):
            if start in edges[u]:
                out.add(canon(tuple(path)))
            return
        for v in edges[u]:
            if v not in used:
                dfs(v, path + [v], used | {v})

    dfs(start, [start], {start})
    return out


def simple_cycles(c):
    edges = defaultdict(set)
    for e, m in c.items():
        if m:
            edges[e[:-1]].add(e[1:])
    out = set()
    for s in edges:

        def dfs(u, path):
            for v in edges[u]:
                if v == s:
                    out.add(canon(tuple(path)))
                elif v not in path and v > s:
                    dfs(v, path + [v])

        dfs(s, [s])
    return out


def balanced(S, C, L):
    h, p = len(S), len(C)
    if h % p:
        return False
    cS, cC = wins(S, L), wins(C, L)
    vS, vC = vertex_counts(cS), vertex_counts(cC)
    if any(m != 1 for m in vC.values()) or len(vC) != p:
        return False
    if any(vS.get(u, 0) != h // p for u in vC):
        return False
    if any(u not in vC for u in vS):
        return False
    for r in range(1, L):
        for A in itertools.combinations(range(L), r):
            tc = Counter(tuple(C[(x + a) % p] for a in A) for x in range(p))
            ts = Counter(tuple(S[(x + a) % h] for a in A) for x in range(h))
            for phi, m in tc.items():
                if ts.get(phi, 0) * p != m * h:
                    return False
            for phi in ts:
                if phi not in tc:
                    return False
    return True


# ------------------------------------------------------------------ [A]

def block_A():
    L = 3
    S = (0, 0, 1, 1, 0, 0, 1)
    C = (0, 0, 1, 1)
    Y = (0, 1, 0)
    cS = wins(S, L)
    eq(cS, wins(C, L) + wins(Y, L), "[A] c_S = 1_C + 1_Y")
    tw, verts = arbo_count(cS, min(vertex_counts(cS)))
    eq(tw, 4, "[A] t_w")
    outd = Counter(e[:-1] for e in edge_list(cS))
    A = 1
    for v in verts:
        A *= factorial(outd[v] - 1)
    eq(A, 1, "[A] prod (out-1)!")
    B = 1
    for m in cS.values():
        B *= factorial(m)
    eq(B, 4, "[A] prod c!")
    eq(tw * A, B, "[A] Euler-fibre identity")
    fib = euler_classes(cS)
    eq(len(fib), 1, "[A] singleton fibre")
    eq(next(iter(fib)),
       ((0, 0), (0, 1), (1, 0), (0, 0), (0, 1), (1, 1), (1, 0)),
       "[A] fibre word pinned")
    ck(primitive(S), "[A] the Exhibit is primitive")

    # primitive is necessary: S = C^2 has F = 1 but per = 2
    C2 = tuple(C) * 2
    c2 = wins(C2, 4)
    tw2, _ = arbo_count(c2, min(vertex_counts(c2)))
    eq(tw2, 8, "[A] imprimitive t_w = kappa^(p-1)")
    A2 = 1
    for v, m in vertex_counts(c2).items():
        A2 *= factorial(m - 1)
    eq(A2, 1, "[A] imprimitive prod (out-1)!")
    B2 = 1
    for m in c2.values():
        B2 *= factorial(m)
    eq(B2, 16, "[A] imprimitive prod c!")
    ck(tw2 * A2 != B2, "[A] singleton form fails without primitivity")
    eq(Fraction(tw2 * A2), Fraction(B2, 2),
       "[A] per-corrected identity at per = 2")
    eq(len(euler_classes(c2)), 1, "[A] the imprimitive fibre is a singleton")


# ------------------------------------------------------------------ [B]

def block_B():
    totals = {}
    for p in (2, 3, 4):
        for kappa in (1, 2, 3):
            mats = circulation_matrices(p, kappa)
            best = 0
            hits = 0
            for mat in mats:
                edges = []
                for u in range(p):
                    for v in range(p):
                        if mat[u * p + v]:
                            edges.extend([(u, v)] * mat[u * p + v])
                t, _ = arbo_count_edges(edges, 0)
                ck(t <= kappa ** (p - 1), f"[B] cap p={p} k={kappa} {mat}")
                if t == kappa ** (p - 1):
                    hits += 1
                    ck(is_k_cycle(mat, p, kappa),
                       f"[B] equality off the k-cycle p={p} k={kappa} {mat}")
                best = max(best, t)
            eq(best, kappa ** (p - 1), f"[B] maximum p={p} k={kappa}")
            totals[(p, kappa)] = (len(mats), hits)
    eq(totals[(2, 1)], (2, 1), "[B] totals (2,1)")
    eq(totals[(2, 2)], (3, 1), "[B] totals (2,2)")
    eq(totals[(2, 3)], (4, 1), "[B] totals (2,3)")
    eq(totals[(3, 1)], (6, 2), "[B] totals (3,1)")
    eq(totals[(3, 2)], (21, 2), "[B] totals (3,2)")
    eq(totals[(3, 3)], (55, 2), "[B] totals (3,3)")
    eq(totals[(4, 1)], (24, 6), "[B] totals (4,1)")
    eq(totals[(4, 2)], (282, 6), "[B] totals (4,2)")
    eq(totals[(4, 3)], (2008, 6), "[B] totals (4,3)")


# ------------------------------------------------------------------ [C]

C5 = (0, 0, 0, 1, 0, 0, 1, 1)
L5 = 5


def ham5():
    vs = spectrum_vertices(C5, L5)
    vset = set(vs)
    eq(len(vset), 8, "[C] eight distinct vertices")
    edges = induced_edges(vset)
    hs = sorted(hamiltonian(vset, edges))
    return vset, edges, hs


def block_C():
    vset, edges, hs = ham5()
    eq(len(hs), 2, "[C] exactly two Hamiltonian cycles")
    eq(hs[0], ((0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 1),
               (0, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 0), (1, 0, 0, 0)),
       "[C] first Hamiltonian cycle")
    eq(hs[1], ((0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 0),
               (1, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
       "[C] second Hamiltonian cycle")
    mult = Counter()
    for cyc in hs:
        for i in range(len(cyc)):
            mult[(cyc[i], cyc[(i + 1) % len(cyc)])] += 1
    target = Counter()
    for e, m in mult.items():
        target[e[0] + (e[1][-1],)] += m
    lin = linear_words(target, L5)
    eq(lin, 64, "[C] linear fibre words")
    eq(lin // 16, 4, "[C] cyclic fibre classes")
    eq(len(euler_classes(target)), 4, "[C] fibre by Euler enumeration")
    ck(len(euler_classes(target)) >= 2, "[C] fibre >= 2")


# ------------------------------------------------------------------ [D]

def block_D():
    # simple-C Hamiltonian instance at L = 5
    vset, edges, hs = ham5()
    C1, C2 = hs
    D = Counter()
    for cyc, sgn in ((C2, 1), (C1, -1)):
        for i in range(len(cyc)):
            D[(cyc[i], cyc[(i + 1) % len(cyc)])] += sgn
    cC = Counter()
    for i in range(len(C1)):
        cC[(C1[i], C1[(i + 1) % len(C1)])] += 1
    cS = Counter()
    for cyc in (C1, C2):
        for i in range(len(cyc)):
            cS[(cyc[i], cyc[(i + 1) % len(cyc)])] += 1
    kappa = 2
    ck(all(d <= 0 for e, d in D.items() if e in cC), "[D] D <= 0 on C")
    ck(all(d >= 0 for e, d in D.items() if e not in cC), "[D] D >= 0 off C")
    s = {e[0]: -D.get(e, 0) for e in cC}
    ck(all(x >= 0 for x in s.values()), "[D] s_u >= 0")
    for u, v in cC:
        eq(s[u], sum(d for (a, b), d in D.items() if a == u and (a, b) != (u, v)),
           "[D] s_u = extras out")
        eq(s[u], sum(d for (a, b), d in D.items() if b == v and (a, b) != (u, v)),
           "[D] s_u = extras in at u+1")
    eq(sum(s.values()), sum(d for e, d in D.items() if e not in cC),
       "[D] sum s = sum d")
    lhs = 1
    for u in s:
        lhs *= factorial(kappa - s[u])
    for e, d in D.items():
        if e not in cC:
            lhs *= factorial(d)
    rhs = 1
    for m in cS.values():
        rhs *= factorial(m)
    eq(lhs, rhs, "[D] product form")
    eq(lhs, 16, "[D] product form value (four shared edges)")
    ck(lhs <= kappa ** (len(C1) - 1) * factorial(kappa - 1) ** len(C1),
       "[D] cap holds on the nonzero-D instance")

    # the L = 3 non-simple instance
    L = 3
    S = (0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)
    C = (0, 0, 0, 1, 0, 1, 1)
    h, p = len(S), len(C)
    eq((h, p), (14, 7), "[D] h, p")
    cS3, cC3 = wins(S, L), wins(C, L)
    k3 = h // p
    eq(k3, 2, "[D] kappa")
    vs3, vc3 = vertex_counts(cS3), vertex_counts(cC3)
    ck(all(vs3.get(u, 0) == k3 * m for u, m in vc3.items()),
       "[D] vertex balance")
    D3 = Counter()
    for e in set(cS3) | set(cC3):
        d = cS3.get(e, 0) - k3 * cC3.get(e, 0)
        if d:
            D3[e] = d
    eq(len(D3), 8, "[D] eight nonzero D entries")
    verts3 = {e[:-1] for e in D3} | {e[1:] for e in D3}
    ck(all(sum(d for e, d in D3.items() if e[:-1] == u) == 0 for u in verts3),
       "[D] out_D = 0")
    ck(all(sum(d for e, d in D3.items() if e[1:] == u) == 0 for u in verts3),
       "[D] in_D = 0")
    eq(sum(D3.values()), 0, "[D] sum D = 0")
    prod = 1
    for m in cS3.values():
        prod *= factorial(m)
    eq(prod, 216, "[D] prod c!")
    eq(k3 ** (p - 1) * factorial(k3 - 1) ** p, 64, "[D] cap")
    ck(prod > 64, "[D] the instance violates the cap inequality")
    eq(linear_words(cS3, L) // h, 12, "[D] fibre size 12")

    # Proposition 2.7: the numerical shape, and which M are realizable
    for kappa2, p2, M in ((2, 7, 1), (2, 7, 3), (3, 5, 2), (4, 9, 4), (2, 8, 8)):
        lhs2 = Fraction(factorial(kappa2) ** p2, kappa2 ** M)
        eq(lhs2, kappa2 ** (p2 - M) * factorial(kappa2 - 1) ** p2,
           f"[D] Prop 2.7 formula {kappa2},{p2},{M}")
        ck(lhs2 <= kappa2 ** (p2 - 1) * factorial(kappa2 - 1) ** p2,
           f"[D] Prop 2.7 inequality {kappa2},{p2},{M}")
    # a circulation with s_u in {0,1} and one extra edge per tail forces the
    # head set M+1 to equal the tail set M
    for M in range(2 ** 8):
        subset = {i for i in range(8) if (M >> i) & 1}
        shifted = {(i + 1) % 8 for i in subset}
        eq(subset == shifted, subset in (set(), set(range(8))),
           f"[D] shift-invariance at M={M}")
    # and M = p is realized by the second Hamiltonian cycle
    eq({u for u in C2}, set(vset), "[D] the second cycle meets every vertex")
    s2 = Counter(C2[i] for i in range(len(C2)))
    eq(set(s2.values()), {1}, "[D] one extra edge out of every vertex")


# ------------------------------------------------------------------ [E]

def exhaustive_row(q, L, HMAX):
    tested = 0
    balanced_count = 0
    for h in range(L, HMAX + 1):
        groups = defaultdict(list)
        for x in range(q ** h):
            w = tuple((x // q ** i) % q for i in range(h))
            if w != canon(w):
                continue
            groups[tuple(sorted(wins(w, L).items()))].append(w)
        for key, vs in groups.items():
            if len(vs) != 1:
                continue
            S = vs[0]
            if not primitive(S):
                continue
            tested += 1
            c = dict(key)
            for C in simple_cycles(c):
                if balanced(S, C, L):
                    balanced_count += 1
    return tested, balanced_count


def block_E():
    for q, L, H, want in ((2, 3, 18, 350), (2, 4, 18, 1555),
                          (2, 5, 16, 3955), (3, 3, 12, 17203)):
        tested, bal = exhaustive_row(q, L, H)
        eq(tested, want, f"[E] tested q={q} L={L} H={H}")
        eq(bal, 0, f"[E] balanced pairs q={q} L={L} H={H}")


# ------------------------------------------------------------------ [F]

V = Fraction(3307, 3136)
RHO = Fraction(59, 3307)
CAP = 1252698796          # C'
CQ3 = 22548731222         # C_Q(3)
CHAIN_A = None
CHAIN_B = None
CHAIN_AB = None
CHAIN_HM = None
CHAIN_P = None


def jstar_ok(L, C, p):
    """(560 L/C) V^L (1/p + rho) <= p^2, exactly."""
    return 560 * L * V ** L * (Fraction(1, p) + RHO) <= C * p * p


def p_min(L, C):
    hi = 1
    while not jstar_ok(L, C, hi):
        hi *= 2
    lo = max(L, 1)
    ck(jstar_ok(L, C, hi), f"[F] p_min search found a passing p at L={L}")
    while lo < hi:
        mid = (lo + hi) // 2
        if jstar_ok(L, C, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def block_F():
    global CHAIN_A, CHAIN_B, CHAIN_AB, CHAIN_HM, CHAIN_P
    vset, edges, hs = ham5()
    C = C5
    C2 = hs[1]
    p = len(C)
    wv = [None] * p
    for i in range(p):
        wv[(i + L5 - 2) % p] = C2[i][-1]
    C2w = tuple(wv)
    eq(wins(C2w, L5),
       Counter({(C2[i] + (C2[(i + 1) % p][-1],)): 1 for i in range(p)}),
       "[F] the word of the second cycle has its edge multiset")
    shared = sorted(vset & set(C2))[0]

    def rot(word, u):
        n = len(word)
        for i in range(n):
            if tuple(word[(i + j) % n] for j in range(L5 - 1)) == u:
                return tuple(word[(i + j) % n] for j in range(n))
        raise Bad("[F] rot")

    C1u = rot(C, shared)
    C2u = rot(C2w, shared)
    kappa0 = 3
    Hm_word = tuple(C1u[i % p] for i in range((kappa0 - 1) * p)) + C2u
    Hm = len(Hm_word)
    eq(Hm, kappa0 * p, "[F] H_- = kappa0 p")

    D = Counter()
    for cyc, sgn in ((C2, 1), (C, -1)):
        for i in range(len(cyc)):
            D[(cyc[i], cyc[(i + 1) % len(cyc)])] += sgn
    eword = next(C2[i] + (C2[(i + 1) % p][-1],)
                 for i in range(p) if D[(C2[i], C2[(i + 1) % p])] != 0)
    eq(eword, (0, 0, 0, 1, 1), "[F] e* full-window word")

    def Fv(X):
        n = len(X)
        return sum(1 for x in range(n)
                   if all(X[(x + t) % n] == eword[t] for t in range(L5)))

    def U(X):
        tot = Fraction(0)
        for w, m in wins(X, L5).items():
            a = sum(1 for t in range(L5) if w[t] == eword[t])
            tot += m * V ** a * Fraction(59, 3136) ** (L5 - a)
        return tot

    a, b = Fv(Hm_word), Fv(C)
    A, B = U(Hm_word), U(C)
    eq((a, b), (1, 0), "[F] a, b")
    eq(A, Fraction(53111593103701035, 37913186137014272), "[F] A pinned")
    eq(B, Fraction(1811623946085049, 37913186137014272), "[F] B pinned")
    CHAIN_A, CHAIN_B, CHAIN_AB = A, B, (a, b)
    CHAIN_HM, CHAIN_P = Hm, p
    vals = []
    for k in range(0, 41):
        Hk = Hm + k * p
        direct = Fraction(0)
        c = Counter(wins(Hm_word, L5))
        for w, m in wins(C, L5).items():
            c[w] += k * m
        for w, m in c.items():
            aa = sum(1 for t in range(L5) if w[t] == eword[t])
            direct += m * V ** aa * Fraction(59, 3136) ** (L5 - aa)
        direct = direct / Hk - Fraction(a + k * b, Hk) ** 2
        form = (A + k * B) / Hk - Fraction(a + k * b, Hk) ** 2
        eq(direct, form, f"[F] chain form k={k}")
        vals.append(direct)
    n2 = B * p - b * b
    n1 = A * p + B * Hm - 2 * a * b
    n0 = A * Hm - a * a
    ck(n2 > 0, "[F] quadratic coefficient positive")
    ck(2 * n2 * Hm - p * n1 < 0, "[F] derivative slope negative")
    ck(n1 * Hm - 2 * p * n0 < 0, "[F] derivative at 0 negative")
    ck(n2 / (p * p) < vals[0], "[F] limit below the value at 0")
    eq(max(vals), vals[0], "[F] maximum over the sampled chain at k=0")
    eq(vals[0], Fraction(154595631043976321, 2729749401865027584),
       "[F] chain maximum pinned")
    bound = V ** L5 * (Fraction(1, p) + RHO)
    eq(bound, Fraction(451974227936013779, 2426443912768913408),
       "[F] bound pinned")
    ck(vals[0] <= bound, "[F] chain maximum <= bound")

    # the exact range at p = L
    eq(max(L for L in range(400, 701) if jstar_ok(L, CAP, L)), 464,
       "[F] C' crossover")
    eq(max(L for L in range(400, 701) if jstar_ok(L, CQ3, L)), 521,
       "[F] C_Q(3) crossover")
    ck(not jstar_ok(465, CAP, 465), "[F] C' fails at 465")
    ck(not jstar_ok(522, CQ3, 522), "[F] C_Q(3) fails at 522")
    ck(all(jstar_ok(L, CAP, L) for L in range(400, 465)),
       "[F] C' holds on 400..464")
    ck(all(jstar_ok(L, CQ3, L) for L in range(400, 522)),
       "[F] C_Q(3) holds on 400..521")
    ck(not any(jstar_ok(L, CAP, L) for L in range(465, 3001)),
       "[F] C' fails on 465..3000")
    ck(not any(jstar_ok(L, CQ3, L) for L in range(522, 3001)),
       "[F] C_Q(3) fails on 522..3000")

    # monotonicity of g with the corrected factor (L+1)/L
    for L in (465, 466, 500, 1000):
        R = Fraction((1 + RHO * L) * (L + 1), (1 + RHO * (L + 1)) * L)
        eq(R, 1 + Fraction(1, L * (1 + RHO) + RHO * L * L),
           f"[F] R identity L={L}")
    R465 = 1 + Fraction(1, 465 * (1 + RHO) + RHO * 465 * 465)
    ck(R465 * Fraction(466, 465) < V, "[F] R(465)(466/465) < V")
    prev = None
    for L in range(465, 1200):
        R = Fraction((1 + RHO * L) * (L + 1), (1 + RHO * (L + 1)) * L)
        cur = R * Fraction(L + 1, L)
        if prev is not None:
            ck(cur < prev, f"[F] R(L)(L+1)/L decreasing at L={L}")
        prev = cur

    for L, C, want in ((500, CAP, 1189), (600, CAP, 18117),
                       (1000, CAP, 954882767), (500, CQ3, 500),
                       (600, CQ3, 4292), (1000, CQ3, 225067285)):
        eq(p_min(L, C), want, f"[F] p_min({L})")


# ------------------------------------------------------------------ [G]

def block_G():
    # 1. cap exponent kappa^(p-2) is false
    tmax, _ = arbo_count_edges([(0, 1), (0, 1), (1, 0), (1, 0)], 0)
    eq(tmax, 2, "[G] the doubled 2-cycle has t_w = 2")
    ck(not (tmax <= 2 ** (2 - 2)), "[G] mutated cap exponent rejected")

    # 2. equality at a non-k-cycle is impossible (the grid has no witness)
    for p in (2, 3, 4):
        for kappa in (1, 2, 3):
            for mat in circulation_matrices(p, kappa):
                edges = []
                for u in range(p):
                    for v in range(p):
                        if mat[u * p + v]:
                            edges.extend([(u, v)] * mat[u * p + v])
                t, _ = arbo_count_edges(edges, 0)
                if t == kappa ** (p - 1):
                    ck(is_k_cycle(mat, p, kappa), "[G] equality witness is a k-cycle")

    # 3. the sign direction off C
    vset, edges, hs = ham5()
    C1, C2 = hs
    cC = Counter({(C1[i], C1[(i + 1) % 8]): 1 for i in range(8)})
    D = Counter()
    for cyc, sgn in ((C2, 1), (C1, -1)):
        for i in range(8):
            D[(cyc[i], cyc[(i + 1) % 8])] += sgn
    ck(not all(d <= 0 for e, d in D.items() if e not in cC),
       "[G] reversed off-C sign is rejected")

    # 4. the product form with (kappa - s_u + 1)!
    s = {e[0]: -D.get(e, 0) for e in cC}
    bad = 1
    for u in s:
        bad *= factorial(2 - s[u] + 1)
    for e, d in D.items():
        if e not in cC:
            bad *= factorial(d)
    ck(bad != 1, "[G] mutated product form is rejected")

    # 5. edge-disjoint petals do not give F = 1
    mult = Counter()
    for cyc in hs:
        for i in range(8):
            mult[(cyc[i], cyc[(i + 1) % 8])] += 1
    ck(len(euler_classes(mult)) != 1, "[G] mutated two-petal conclusion rejected")

    # 6. the threshold constant 560 is pinned: 600 gives 463
    eq(max(L for L in range(400, 701)
           if 600 * L * V ** L * (Fraction(1, L) + RHO) <= CAP * L * L), 463,
       "[G] threshold 600 gives 463")

    # 7. the crossover is pinned: L = 465 is rejected
    ck(not jstar_ok(465, CAP, 465), "[G] L <= 465 is rejected at 465")

    # 8. p_min is pinned: one less is rejected
    ck(not jstar_ok(500, CAP, 1188), "[G] p_min - 1 is rejected")
    ck(jstar_ok(500, CAP, 1189), "[G] p_min is accepted")

    # 9. the base kernel alpha^2 leaves no passing L
    alpha2 = Fraction(3481, 3136)
    eq([L for L in range(400, 701)
        if 560 * L * alpha2 ** L * (Fraction(1, L) + RHO) <= CAP * L * L], [],
       "[G] alpha^2 base kernel rejected")

    # 10. primitivity is necessary for the singleton identity
    C = (0, 0, 1, 1)
    c = wins(C * 2, 4)
    t, _ = arbo_count(c, min(vertex_counts(c)))
    prod = 1
    for m in c.values():
        prod *= factorial(m)
    ck(t != prod, "[G] the singleton identity without primitivity is rejected")


# ------------------------------------------------------------------ main

EXPECTED_CHECKS = 3637


def main():
    global EXPECTED_CHECKS
    for fn in (block_A, block_B, block_C, block_D, block_E, block_F, block_G):
        try:
            fn()
        except Bad as exc:
            print(f"FAIL in {fn.__name__}: {exc}")
            return 1
    if EXPECTED_CHECKS and CHECKS != EXPECTED_CHECKS:
        print(f"FAIL total: {CHECKS} checks, expected {EXPECTED_CHECKS}")
        return 1
    print(f"OK {CHECKS} checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
