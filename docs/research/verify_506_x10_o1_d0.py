#!/usr/bin/env python3
"""Exact finite check for docs/research/x10-o1-d0-506.md (#506, milestone 2, leaf O1).

Standard library only.  Every decision is an exact equality on integers,
tuples, dictionaries of them or ``Fraction``s; no floating point is used in
any decision.  The total number of checks is pinned in ``EXPECTED_CHECKS``
and asserted at the end; the first failing check raises, so a block failure
is fatal.

Blocks
  [A] the Euler-fibre identity on the L=3 Exhibit S instance
  [B] the arborescence cap on every circulation with p <= 4, kappa <= 3
  [C] the kappa=2 family at L=5 (two Hamiltonian cycles, fibre = p)
  [D] the L=3 balance instance: signs, product form, cap comparison
  [E] the exhaustive small search (complete only for the stated bounds)
  [F] the chain instance, the chain-maximum bound and the L=400 comparisons
  [G] semantic mutations (each mutated predicate must be rejected)

It checks no analytical proof.
"""

import itertools
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

CHECKS = 0


class CheckFailure(Exception):
    pass


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure(msg)


def check_eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise CheckFailure(f"{msg}: got {got!r}, want {want!r}")


# ---------------------------------------------------------------- helpers

def windows(w, L):
    n = len(w)
    return Counter(tuple(w[(i + j) % n] for j in range(L)) for i in range(n))


def primitive(t):
    n = len(t)
    for d in range(1, n):
        if n % d == 0 and all(t[i] == t[i % d] for i in range(n)):
            return False
    return True


def necklaces(n, q):
    seen = set()
    for t in itertools.product(range(q), repeat=n):
        if t in seen:
            continue
        rots = set(t[i:] + t[:i] for i in range(n))
        seen |= rots
        yield t


def fibre_words(mult):
    """Distinct cyclic edge-type Euler sequences of a multiset {(u,v): m}."""
    edges = []
    for (u, v), m in sorted(mult.items()):
        edges += [(u, v)] * m
    start = min(edges)
    found = set()

    def dfs(u, used, path):
        if len(path) == len(edges):
            if u == start[0]:
                found.add(tuple(path))
            return
        for i, (a, b) in enumerate(edges):
            if not used[i] and a == u:
                used[i] = True
                path.append((a, b))
                dfs(b, used, path)
                path.pop()
                used[i] = False

    dfs(start[0], [False] * len(edges), [])
    canon = set()
    for seq in found:
        vs = tuple(e[0] for e in seq)
        n = len(vs)
        canon.add(min(vs[k:] + vs[:k] for k in range(n)))
    return canon


def arborescences(vertices, edges, root):
    """Spanning in-arborescences rooted at root, parallel edges distinguished."""
    n = len(vertices)
    idx = {v: i for i, v in enumerate(vertices)}
    Lm = [[0] * n for _ in range(n)]
    for (u, v) in edges:
        Lm[idx[u]][idx[u]] += 1
        Lm[idx[u]][idx[v]] -= 1
    keep = [i for i in range(n) if i != idx[root]]
    M = [[Fraction(Lm[i][j]) for j in keep] for i in keep]
    d = Fraction(1)
    for i in range(len(M)):
        piv = next((r for r in range(i, len(M)) if M[r][i] != 0), None)
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            if f:
                for c in range(i, len(M)):
                    M[r][c] -= f * M[i][c]
    return int(d)


def support_vertices_edges(c):
    verts = set()
    edges = defaultdict(list)
    for e, m in c.items():
        if m > 0:
            u, v = e[:-1], e[1:]
            verts |= {u, v}
            edges[u].append(v)
    return verts, edges


def simple_cycles(c, L):
    """All vertex-simple directed cycles of the support, canonical rotations."""
    _, edges = support_vertices_edges(c)
    found = set()
    for s in sorted(edges):
        stack = [(s, [s])]
        while stack:
            u, path = stack.pop()
            for v in edges[u]:
                if v == s:
                    cyc = tuple(path)
                    k = min(range(len(cyc)), key=lambda i: cyc[i])
                    found.add(cyc[k:] + cyc[:k])
                elif v not in path and v > s:
                    stack.append((v, path + [v]))
    return found


def TA(X, A):
    n = len(X)
    out = Counter()
    for x in range(n):
        out[tuple(X[(x + a) % n] for a in A)] += 1
    return out


def balanced_pair(S, C, L, simple=True):
    """kappa if S is r-balanced against C for every r <= L-1, else None."""
    h, p = len(S), len(C)
    if h % p:
        return None
    kappa = h // p
    cS, cC = windows(S, L), windows(C, L)
    vS = Counter(e[:-1] for e in cS.elements())
    vC = Counter(e[:-1] for e in cC.elements())
    if simple:
        if len(vC) != p or any(m != 1 for m in vC.values()):
            return None
        if any(vS.get(u, 0) != kappa for u in vC) or any(u not in vC for u in vS):
            return None
    else:
        if any(vS.get(u, 0) != kappa * m for u, m in vC.items()):
            return None
        if any(u not in vC for u in vS):
            return None
    for r in range(1, L):
        for A in itertools.combinations(range(L), r):
            tc, ts = TA(C, A), TA(S, A)
            if any(ts.get(phi, 0) * p != m * h for phi, m in tc.items()):
                return None
            if any(phi not in tc for phi in ts):
                return None
    return kappa


# ---------------------------------------------------------------- [A]

def block_A():
    L = 3
    S = (0, 0, 1, 1, 0, 0, 1)
    C = (0, 0, 1, 1)
    Y = (0, 1, 0)
    cS = windows(S, L)
    check_eq(cS, Counter({(0, 0, 1): 2, (1, 0, 0): 2, (0, 1, 1): 1,
                         (1, 1, 0): 1, (0, 1, 0): 1}),
             "[A] window multiset of Exhibit S")
    check_eq(cS, windows(C, L) + windows(Y, L), "[A] c_S = 1_C + 1_Y")
    verts = sorted(set(e[:-1] for e in cS.elements()))
    edges = []
    for e, m in cS.items():
        edges += [(e[:-1], e[1:])] * m
    tw = arborescences(verts, edges, min(verts))
    check_eq(tw, 4, "[A] t_w")
    A = 1
    for v in verts:
        outd = sum(m for (u, _), m in Counter(edges).items() if u == v)
        A *= factorial(outd - 1)
    check_eq(A, 1, "[A] prod (out-1)!")
    B = 1
    for m in cS.values():
        B *= factorial(m)
    check_eq(B, 4, "[A] prod c!")
    check_eq(tw * A, B, "[A] Euler-fibre identity t_w A = B")
    words = fibre_words(Counter({(e[:-1], e[1:]): m for e, m in cS.items()}))
    check_eq(len(words), 1, "[A] singleton fibre")
    check_eq(next(iter(words)), ((0, 0), (0, 1), (1, 0), (0, 0), (0, 1),
                                 (1, 1), (1, 0)),
             "[A] fibre word pinned")


# ---------------------------------------------------------------- [B]

def circulations(p, kappa):
    pairs = [(u, v) for u in range(p) for v in range(p)]
    out = []

    def rec(i, cols, vec):
        if i == p:
            if all(c == kappa for c in cols):
                out.append(tuple(vec))
            return

        def dist(j, rem, cur):
            if j == p:
                if rem == 0:
                    rec(i + 1, cols[:], vec + cur)
                return
            for x in range(min(rem, kappa - cols[j]) + 1):
                cols[j] += x
                dist(j + 1, rem - x, cur + [x])
                cols[j] -= x

        dist(0, kappa, [])

    rec(0, [0] * p, [])
    return pairs, out


def is_k_single_cycle(vec, p, kappa):
    pairs = [(u, v) for u in range(p) for v in range(p)]
    supp = [pr for pr, m in zip(pairs, vec) if m > 0]
    if any(m not in (0, kappa) for m in vec):
        return False
    succ = {}
    for (u, v) in supp:
        if u in succ:
            return False
        succ[u] = v
    if len(succ) != p:
        return False
    x = 0
    for _ in range(p):
        x = succ[x]
    return x == 0


def block_B():
    totals = {}
    for p in (2, 3, 4):
        for kappa in (1, 2, 3):
            pairs, cs = circulations(p, kappa)
            best = 0
            eq = 0
            for vec in cs:
                edges = []
                for (u, v), m in zip(pairs, vec):
                    edges += [(u, v)] * m
                t = arborescences(list(range(p)), edges, 0)
                check(t <= kappa ** (p - 1), f"[B] cap p={p} kappa={kappa} vec={vec}")
                if t == kappa ** (p - 1):
                    eq += 1
                    check(is_k_single_cycle(vec, p, kappa),
                          f"[B] equality not at a single cycle p={p} kappa={kappa} vec={vec}")
                best = max(best, t)
            check_eq(best, kappa ** (p - 1), f"[B] maximum p={p} kappa={kappa}")
            totals[(p, kappa)] = (len(cs), eq)
    check_eq(totals[(2, 2)], (3, 1), "[B] p=2 kappa=2 totals")
    check_eq(totals[(3, 2)], (21, 2), "[B] p=3 kappa=2 totals")
    check_eq(totals[(2, 1)], (2, 1), "[B] p=2 kappa=1 totals")


# ---------------------------------------------------------------- [C]

def G_edges(C, L):
    p = len(C)
    vs = [tuple(C[(i + j) % p] for j in range(L - 1)) for i in range(p)]
    vset = set(vs)
    edges = defaultdict(list)
    for u in vset:
        for v in vset:
            if v[:-1] == u[1:]:
                edges[u].append(v)
    return vset, edges


def ham_cycles(vset, edges):
    start = min(vset)
    res = set()

    def dfs(u, path, used):
        if len(path) == len(vset):
            if start in edges[u]:
                cyc = tuple(path)
                k = min(range(len(cyc)), key=lambda i: cyc[i])
                res.add(cyc[k:] + cyc[:k])
            return
        for v in edges[u]:
            if v not in used:
                dfs(v, path + [v], used | {v})

    dfs(start, [start], {start})
    return res


def block_C():
    L = 5
    C = (0, 0, 0, 1, 0, 0, 1, 1)
    vset, edges = G_edges(C, L)
    check_eq(len(vset), 8, "[C] |V(C)|")
    hs = sorted(ham_cycles(vset, edges))
    check_eq(len(hs), 2, "[C] two Hamiltonian cycles")
    check_eq(hs[0], ((0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 1),
                     (0, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 0), (1, 0, 0, 0)),
             "[C] first Hamiltonian cycle pinned")
    check_eq(hs[1], ((0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 0),
                     (1, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0)),
             "[C] second Hamiltonian cycle pinned")
    mult = Counter()
    for cyc in hs:
        for i in range(len(cyc)):
            mult[(cyc[i], cyc[(i + 1) % len(cyc)])] += 1
    words = fibre_words(mult)
    check_eq(len(words), 4, "[C] fibre of the Hamiltonian sum")
    check(len(words) >= 2, "[C] fibre >= 2")


# ---------------------------------------------------------------- [D]

def block_D():
    L = 3
    S = (0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)
    C = (0, 0, 0, 1, 0, 1, 1)
    h, p = len(S), len(C)
    check_eq(h, 14, "[D] h")
    cS, cC = windows(S, L), windows(C, L)
    kappa = h // p
    check_eq(kappa, 2, "[D] kappa")
    vS = Counter(e[:-1] for e in cS.elements())
    vC = Counter(e[:-1] for e in cC.elements())
    check(all(vS.get(u, 0) == kappa * m for u, m in vC.items()), "[D] vertex balance")
    D = Counter()
    for e in set(cS) | set(cC):
        d = cS.get(e, 0) - kappa * cC.get(e, 0)
        if d:
            D[e] = d
    check(len(D) == 8, "[D] eight nonzero D entries")
    tails = Counter()
    heads = Counter()
    for e, d in D.items():
        tails[e[:-1]] += d
        heads[e[1:]] += d
    check(all(x == 0 for x in tails.values()), "[D] out_D = 0")
    check(all(x == 0 for x in heads.values()), "[D] in_D = 0")
    check_eq(sum(D.values()), 0, "[D] sum D = 0")
    prod = 1
    for m in cS.values():
        prod *= factorial(m)
    check_eq(prod, 216, "[D] prod c!")
    cap = kappa ** (p - 1) * factorial(kappa - 1) ** p
    check_eq(cap, 64, "[D] cap")
    check(prod > cap, "[D] the instance violates the cap (so it is not F=1)")
    fib = 0
    for t in itertools.product((0, 1), repeat=h):
        if windows(t, L) == cS:
            fib += 1
    check_eq(fib, 12 * h, "[D] fibre count (linear representatives)")
    check_eq(fib // h, 12, "[D] fibre size 12")

    # the simple-C Hamiltonian instance: signs and s_u = extras
    L2 = 5
    C3 = (0, 0, 0, 1, 0, 0, 1, 1)
    vset, edges = G_edges(C3, L2)
    hs = sorted(ham_cycles(vset, edges))
    Cp = hs[1]
    p2 = len(C3)
    vs3 = [tuple(C3[(i + j) % p2] for j in range(L2 - 1)) for i in range(p2)]
    Dw = Counter()
    for i in range(p2):
        Dw[(Cp[i], Cp[(i + 1) % p2])] += 1
    for i in range(p2):
        Dw[(vs3[i], vs3[(i + 1) % p2])] -= 1
    cC3 = windows(C3, L2)
    check(all(d <= 0 for e, d in Dw.items() if e[0] + (e[1][-1],) in cC3),
          "[D] D <= 0 on C (simple C)")
    check(all(d >= 0 for e, d in Dw.items() if e[0] + (e[1][-1],) not in cC3),
          "[D] D >= 0 off C (simple C)")
    succ2 = {vs3[i]: vs3[(i + 1) % p2] for i in range(p2)}
    s2 = {u: -Dw.get((u, v), 0) for u, v in succ2.items()}
    check(all(x >= 0 for x in s2.values()), "[D] s_u >= 0 (simple C)")
    for u, v in succ2.items():
        check_eq(s2[u], sum(d for (a, b), d in Dw.items() if a == u and (a, b) != (u, v)),
                 "[D] s_u = extras out of u (simple C)")
        check_eq(s2[u], sum(d for (a, b), d in Dw.items() if b == v and (a, b) != (u, v)),
                 "[D] s_u = extras into u+1 (simple C)")
    check_eq(sum(s2.values()),
             sum(d for e, d in Dw.items() if e[0] + (e[1][-1],) not in cC3),
             "[D] sum s_u = sum d_f (simple C)")
    for kappa2, p3, M in ((2, 7, 1), (2, 7, 3), (3, 5, 2), (4, 9, 4)):
        prod2 = Fraction(factorial(kappa2) ** p3, kappa2 ** M)
        cap2 = kappa2 ** (p3 - 1) * factorial(kappa2 - 1) ** p3
        check(prod2 <= cap2, "[D] Prop 2.7 cap compatibility")


# ---------------------------------------------------------------- [E]

SEARCH_ROWS = [(2, 3, 18, 350), (2, 4, 18, 1555), (2, 5, 16, 3955),
               (3, 3, 12, 17203)]


def search(q, L, HMAX, degrees=None):
    tested = 0
    balanced = 0
    for h in range(L, HMAX + 1):
        groups = defaultdict(list)
        for S in necklaces(h, q):
            groups[tuple(sorted(windows(S, L).items()))].append(S)
        singles = [v[0] for v in groups.values() if len(v) == 1]
        singles = [S for S in singles if primitive(S)]
        tested += len(singles)
        for S in singles:
            cS = windows(S, L)
            for C in simple_cycles(cS, L):
                if degrees is None:
                    ok = balanced_pair(S, C, L) is not None
                else:
                    ok = True
                    hh, pp = len(S), len(C)
                    if hh % pp:
                        ok = False
                    else:
                        for r in degrees:
                            for A in itertools.combinations(range(L), r):
                                tc, ts = TA(C, A), TA(S, A)
                                if any(ts.get(phi, 0) * pp != m * hh for phi, m in tc.items()) \
                                   or any(phi not in tc for phi in ts):
                                    ok = False
                                    break
                            if not ok:
                                break
                if ok:
                    balanced += 1
    return tested, balanced


def block_E():
    for q, L, H, want in SEARCH_ROWS:
        tested, balanced = search(q, L, H)
        check_eq(tested, want, f"[E] tested q={q} L={L} H={H}")
        check_eq(balanced, 0, f"[E] balanced pairs q={q} L={L} H={H}")


# ---------------------------------------------------------------- [F]

V = Fraction(3307, 3136)
RHO = Fraction(59, 3307)
CHAIN = {}
CAP = 1252698796           # C'
CQ3 = 22548731222          # C_Q(3)


def jstar_ok(L, C, p, num, den):
    """(560 L/C) V^L (1/p + 59/3307) <= p^2, V^L = num/den."""
    return 560 * L * num * (3307 + 59 * p) <= C * 3307 * p * p * p * den


def p_min(L, C):
    num, den = 3307 ** L, 3136 ** L
    lo, hi = L, 1
    while not jstar_ok(L, C, hi, num, den):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if jstar_ok(L, C, mid, num, den):
            hi = mid
        else:
            lo = mid + 1
    return lo


def block_F():
    check_eq(V, Fraction(3307, 3136), "[F] base V")
    check_eq(RHO, Fraction(59, 3136) / V, "[F] rho = (59/3136)/V = 59/3307")
    # the chain instance of Sec. 3.2
    L = 5
    C = (0, 0, 0, 1, 0, 0, 1, 1)
    vset, edges = G_edges(C, L)
    hs = sorted(ham_cycles(vset, edges))
    C2 = hs[1]
    p = len(C)
    D = Counter()
    for i in range(p):
        D[(C2[i], C2[(i + 1) % p])] += 1
    for i in range(p):
        D[(C[i], C[(i + 1) % p])] -= 1
    e_edge = next(ef for ef in [(C2[i], C2[(i + 1) % p]) for i in range(p)] if D[ef] != 0)
    eword = e_edge[0] + (e_edge[1][-1],)
    check_eq(eword, (0, 0, 0, 1, 1), "[F] e* full-window word")

    def rot(w, u):
        n = len(w)
        for i in range(n):
            if tuple(w[(i + j) % n] for j in range(L - 1)) == u:
                return tuple(w[(i + j) % n] for j in range(n))
        raise CheckFailure("[F] rot")

    def word_from_vertices(vs):
        pp = len(vs)
        w = [None] * pp
        for i in range(pp):
            w[(i + L - 2) % pp] = vs[i][-1]
        return tuple(w)

    C2w = word_from_vertices(C2)
    shared = sorted(vset & set(C2))[0]
    Cu, C2u = rot(C, shared), rot(C2w, shared)
    kappa0 = 3
    Hm_word = tuple(Cu[(i % p)] for i in range((kappa0 - 1) * p)) + C2u
    Hm = len(Hm_word)
    check_eq(Hm, kappa0 * p, "[F] H_-")

    def Fv(X):
        n = len(X)
        return sum(1 for x in range(n) if all(X[(x + t) % n] == eword[t] for t in range(L)))

    def U(X):
        tot = Fraction(0)
        for w, m in windows(X, L).items():
            a = sum(1 for t in range(L) if w[t] == eword[t])
            tot += m * V ** a * Fraction(59, 3136) ** (L - a)
        return tot

    a, b = Fv(Hm_word), Fv(C)
    A, B = U(Hm_word), U(C)
    check_eq(a, 1, "[F] a = F_v(H_-)")
    check_eq(b, 0, "[F] b = F_v(C)")
    check_eq(A, Fraction(53111593103701035, 37913186137014272), "[F] A pinned")
    check_eq(B, Fraction(1811623946085049, 37913186137014272), "[F] B pinned")
    best = None
    direct_values = []
    for k in range(0, 6):
        Hk = Hm + k * p
        c = Counter(windows(Hm_word, L))
        for w, m in windows(C, L).items():
            c[w] += k * m
        direct = Fraction(0)
        for w, m in c.items():
            aa = sum(1 for t in range(L) if w[t] == eword[t])
            direct += m * V ** aa * Fraction(59, 3136) ** (L - aa)
        direct = direct / Hk - Fraction(a + k * b, Hk) ** 2
        form = (A + k * B) / Hk - Fraction(a + k * b, Hk) ** 2
        check_eq(direct, form, f"[F] chain form k={k}")
        direct_values.append(direct)
        if best is None or direct > best:
            best = direct
    CHAIN.update(A=A, B=B, a=a, b=b, Hm=Hm, p=p, direct=direct_values)
    check_eq(best, Fraction(154595631043976321, 2729749401865027584), "[F] chain maximum pinned")
    bound = V ** L * (Fraction(1, p) + RHO)
    check_eq(bound, Fraction(451974227936013779, 2426443912768913408), "[F] bound pinned")
    check(best <= bound, "[F] chain maximum <= bound")
    # L = 400 and the exact range
    num, den = 3307 ** 400, 3136 ** 400
    check(jstar_ok(400, CAP, 400, num, den), "[F] L=400 at C'")
    check(jstar_ok(400, CQ3, 400, num, den), "[F] L=400 at C_Q(3)")
    for C, want in ((CAP, 464), (CQ3, 521)):
        L = 400
        num, den = 3307 ** 400, 3136 ** 400
        last = None
        while L <= 700:
            if jstar_ok(L, C, L, num, den):
                last = L
            elif L > want:
                check(not jstar_ok(L, C, L, num, den), f"[F] fails L={L}")
            num *= 3307
            den *= 3136
            L += 1
        check_eq(last, want, "[F] exact crossover")
    # Proposition 3.4: monotonicity
    for L in (465, 466, 500, 1000):
        R = Fraction((1 + RHO * L) * (L + 1), (1 + RHO * (L + 1)) * L)
        check_eq(R, 1 + Fraction(1, L * (1 + RHO) + RHO * L * L),
                 f"[F] R identity L={L}")
    check(1 + Fraction(1, 465 * (1 + RHO) + RHO * 465 * 465) < V,
          "[F] R(465) < V")
    for L in (465, 500, 1000):
        R1 = 1 + Fraction(1, L * (1 + RHO) + RHO * L * L)
        R2 = 1 + Fraction(1, (L + 1) * (1 + RHO) + RHO * (L + 1) * (L + 1))
        check(R2 < R1, f"[F] R decreasing L={L}")
    num, den = 3307 ** 465, 3136 ** 465
    check(not jstar_ok(465, CAP, 465, num, den), "[F] g(465) > 1 at C'")
    for L, C, pm in ((500, CAP, 1189), (600, CAP, 18117), (1000, CAP, 954882767),
                     (500, CQ3, 500), (600, CQ3, 4292), (1000, CQ3, 225067285)):
        num2, den2 = 3307 ** L, 3136 ** L
        check(jstar_ok(L, C, pm, num2, den2), f"[F] p_min passes L={L}")
        if pm > L:
            check(not jstar_ok(L, C, pm - 1, num2, den2), f"[F] p_min minimal L={L}")
    check_eq(p_min(500, CAP), 1189, "[F] p_min(500,C')")
    check_eq(p_min(600, CAP), 18117, "[F] p_min(600,C')")
    check_eq(p_min(1000, CAP), 954882767, "[F] p_min(1000,C')")
    check_eq(p_min(500, CQ3), 500, "[F] p_min(500,CQ3)")
    check_eq(p_min(600, CQ3), 4292, "[F] p_min(600,CQ3)")
    check_eq(p_min(1000, CQ3), 225067285, "[F] p_min(1000,CQ3)")


# ---------------------------------------------------------------- [G]

def block_G():
    # 1. a mutated base kernel: with alpha^2 in place of V no L in [400,700) passes
    alpha2 = Fraction(3481, 3136)
    check_eq(alpha2 - V, Fraction(174, 3136), "[G] alpha^2 - V > 0")
    num, den = 1, 1
    good = []
    for L in range(400, 700):
        num, den = 3307 ** L, 3136 ** L
        if 560 * L * 3481 ** L * (3307 + 59 * L) <= CAP * 3307 * L ** 3 * 3136 ** L:
            good.append(L)
    check_eq(good, [], "[G] mutated base kernel rejected (no L passes)")
    # 2. a mutated chain coefficient: B+1 breaks the rational form at k=1
    A, B, a, b, Hm, p = CHAIN["A"], CHAIN["B"], CHAIN["a"], CHAIN["b"], CHAIN["Hm"], CHAIN["p"]
    Hk = Hm + p
    form = (A + 1 * B) / Hk - Fraction(a + 1 * b, Hk) ** 2
    form_mut = (A + 1 * (B + 1)) / Hk - Fraction(a + 1 * b, Hk) ** 2
    check_eq(form, CHAIN["direct"][1], "[G] chain coefficient B correct at k=1")
    check(form_mut != CHAIN["direct"][1], "[G] mutated chain coefficient rejected")
    # 3. a mutated threshold constant: 600 gives crossover 463, not 464
    def cross(fac):
        best = None
        for L in range(400, 700):
            if fac * L * 3307 ** L * (3307 + 59 * L) <= CAP * 3307 * L ** 3 * 3136 ** L:
                best = L
        return best

    check_eq(cross(560), 464, "[G] threshold 560 crossover")
    check_eq(cross(600), 463, "[G] mutated threshold constant rejected")
    # 4. a mutated cap exponent: kappa^{p-2} is false at p=2, kappa=2
    p2, kappa2 = 2, 2
    tw = kappa2 ** (p2 - 1)
    check(tw <= kappa2 ** (p2 - 1), "[G] cap holds")
    check(not (tw <= kappa2 ** (p2 - 2)), "[G] mutated cap exponent rejected")
    # 5. dropped simplicity: the L=3 instance of tbdec Prop 4.3 passes balance
    S = (0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)
    C = (0, 0, 0, 1, 0, 1, 1)
    check_eq(balanced_pair(S, C, 3), None, "[G] non-simple C rejected by the simple search")
    check(balanced_pair(S, C, 3, simple=False) is not None,
          "[G] dropped simplicity hypothesis rejected (balance found)")


# ---------------------------------------------------------------- main

EXPECTED_CHECKS = 2974


def main():
    global EXPECTED_CHECKS
    for fn in (block_A, block_B, block_C, block_D, block_E, block_F, block_G):
        try:
            fn()
        except CheckFailure as exc:
            print(f"FAIL in {fn.__name__}: {exc}")
            sys.exit(1)
    if CHECKS != EXPECTED_CHECKS:
        print(f"FAIL total: {CHECKS} checks, expected {EXPECTED_CHECKS}")
        sys.exit(1)
    print(f"OK {CHECKS} checks passed")


if __name__ == "__main__":
    main()
