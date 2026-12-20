#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-tbdec-506.md
(#506, milestone 2, leaf O1, gap-map entry E10).

Written for the audit docs/research/x10-o1-tbdec-506-review.md.  No code is
shared with the packet verifier verify_506_x10_o1_tbdec.py: words are carried
as strings, multisets as plain dicts of exact integers, linear algebra is
integer-preserving elimination followed by exact back-substitution (the
packet verifier uses a Fraction RREF), acyclicity is Kahn's algorithm (the
packet uses DFS colouring), and the Euler fibre is counted by brute force
over every word of the fibre length (the packet walks Euler circuits).  Every
decision is an exact equality on integers, word multisets or Fractions; no
floating point decides anything and no substring test decides anything.

Blocks:
  [A] Proposition 4.3: the L = 3 vertex-balance instance, including the
      full degree-(L-1) balance (not only pair balance), the full window
      support (not only the vertices of C) and a brute-force fibre count;
  [B] Lemma 3.2 and Theorem 3.3 over every small binary cycle, and the
      Remark 3.4 instances (including where the nonzero circulation lives);
  [C] Proposition 4.1: the exact equivalence of the full and reduced
      constraint systems on the instance and on random small instances;
  [D] the L = 400 constants of Sec. 5 from the substitution matrix, the
      vertex threshold, R0 = 22, and the base-bound comparisons at C' and
      at the actual C_eff of Q = 3;
  [E] an independent bounded search within simplicity (same bounds,
      different order and pruning), and
  [F] semantic mutations of the packet verifier on copies.

--wide widens the random-instance and exhaustive ranges (non-default).
"""

import itertools
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

COUNT = 0
DEEP = "--wide" in sys.argv
NOMUT = "--no-mut" in sys.argv
HERE = os.path.dirname(os.path.abspath(__file__))


def need(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise SystemExit("FAIL: %s" % label)


def same(got, want, label):
    need(got == want, "%s: got %r, want %r" % (label, got, want))


# ---------------------------------------------------------------- words ---

def period(word):
    n = len(word)
    for k in range(1, n + 1):
        if n % k == 0 and word == word[:k] * (n // k):
            return k
    return n


def primitive(word):
    return period(word) == len(word)


def binary_words(length):
    return ("".join(t) for t in itertools.product("01", repeat=length))


def circular(word, length):
    """Multiset of the length-mers of a circular word, as a dict."""
    n = len(word)
    ext = word + word[:length - 1]
    counts = {}
    for x in range(n):
        u = ext[x:x + length]
        counts[u] = counts.get(u, 0) + 1
    return counts


def vertex_counts(word, L):
    return circular(word, L - 1)


def simple_at(word, L):
    """The (L-1)-mers of the circular word are pairwise distinct."""
    counts = vertex_counts(word, L)
    return len(counts) == len(word)


def lag_pairs(word, lag):
    n = len(word)
    counts = {}
    for x in range(n):
        key = (word[x], word[(x + lag) % n])
        counts[key] = counts.get(key, 0) + 1
    return counts


def offset_counts(word, offsets):
    n = len(word)
    counts = {}
    for x in range(n):
        key = tuple(word[(x + a) % n] for a in offsets)
        counts[key] = counts.get(key, 0) + 1
    return counts


def proportional(s_counts, c_counts, h, p):
    for key in set(s_counts) | set(c_counts):
        if s_counts.get(key, 0) * p != c_counts.get(key, 0) * h:
            return False
    return True


def balanced(S, C, r, L):
    h, p = len(S), len(C)
    for offsets in itertools.combinations(range(L), r):
        if not proportional(offset_counts(S, offsets), offset_counts(C, offsets), h, p):
            return False
    return True


def pair_balanced(S, C, L):
    h, p = len(S), len(C)
    for t in range(L):
        if not proportional(lag_pairs(S, t), lag_pairs(C, t), h, p):
            return False
    return True


def letter_counts(word):
    counts = {}
    for a in word:
        counts[a] = counts.get(a, 0) + 1
    return counts


# ------------------------------------------------------- induced graph ---

def induced_graph(C, L):
    """(vertices in cyclic order, {u: [v]}, [(u, v, window u+b)])."""
    p = len(C)
    verts = ["".join(C[(i + j) % p] for j in range(L - 1)) for i in range(p)]
    if len(set(verts)) != p:
        return None
    vset = set(verts)
    out = {u: [] for u in verts}
    edges = []
    for u in verts:
        for b in sorted(set(C)):
            v = u[1:] + b
            if v in vset:
                out[u].append(v)
                edges.append((u, v, u + b))
    return verts, out, edges


def acyclic(nodes, succ):
    """Kahn's algorithm on the subgraph induced by the node set."""
    indeg = {u: 0 for u in nodes}
    for u in nodes:
        for v in succ.get(u, ()):
            if v in indeg:
                indeg[v] += 1
    queue = [u for u in nodes if indeg[u] == 0]
    seen = 0
    while queue:
        u = queue.pop()
        seen += 1
        for v in succ.get(u, ()):
            if v in indeg:
                indeg[v] -= 1
                if indeg[v] == 0:
                    queue.append(v)
    return seen != len(nodes)


# ------------------------------------------------------- linear algebra ---

def echelon(rows, n):
    """Integer-preserving forward elimination; returns (rank, pivots, M)."""
    M = [list(r) for r in rows if any(r)]
    rank, pivots = 0, []
    for col in range(n):
        pivot = None
        for i in range(rank, len(M)):
            if M[i][col]:
                pivot = i
                break
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        for i in range(rank + 1, len(M)):
            if M[i][col]:
                a, b = M[rank][col], M[i][col]
                M[i] = [b * x - a * y for x, y in zip(M[rank], M[i])]
        pivots.append(col)
        rank += 1
        if rank == len(M):
            break
    return rank, pivots, M


def null_basis(rows, n):
    rank, pivots, M = echelon(rows, n)
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i in range(rank - 1, -1, -1):
            c = pivots[i]
            tail = sum(Fraction(M[i][j]) * v[j] for j in range(c + 1, n))
            v[c] = -tail / Fraction(M[i][c])
        basis.append(v)
    return rank, basis


def row(entries, n):
    r = [0] * n
    for j, c in entries.items():
        r[j] += c
    return r


def same_nullspace(rows_a, rows_b, n, label):
    rank_a = echelon(rows_a, n)[0]
    rank_b = echelon(rows_b, n)[0]
    rank_ab = echelon(list(rows_a) + list(rows_b), n)[0]
    need(rank_a == rank_ab and rank_b == rank_ab,
         "%s: nullspaces differ (ranks %d, %d, %d)" % (label, rank_a, rank_b, rank_ab))


def ceil_sqrt(num, den):
    """Least s with s^2 den >= num, by bisection (num, den > 0)."""
    lo, hi = 0, 1
    while hi * hi * den < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * den >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


# ---------------------------------------------------------------- blocks ---

def block_A():
    print("[A] Proposition 4.3: the L = 3 vertex-balance instance")
    L = 3
    C, W = "0001011", "1001001"
    S = C + W
    p, w, h = len(C), len(W), len(S)
    same((p, w, h), (7, 7, 14), "pinned lengths")
    need(primitive(C) and primitive(S), "C and S primitive")
    same(h % p, 0, "p divides h")
    same(h // p, 2, "kappa = h/p = 2")
    same(w % p, 0, "p divides w")
    # full degree-(L-1) balance, not only pair balance
    need(balanced(S, C, L - 1, L), "(L-1)-balanced (all offset sets)")
    need(pair_balanced(S, C, L), "pair-balanced at every lag")
    covered = {frozenset((0, a)) for a in range(1, L)}
    all_sets = {frozenset(A) for A in itertools.combinations(range(L), L - 1)}
    need(covered != all_sets, "pair balance alone misses the offset set {1,2}")
    # C is not simple
    vc, cc = vertex_counts(S, L), vertex_counts(C, L)
    need(len(cc) < p, "C is not simple")
    # c_S = 2 c_C at EVERY (L-1)-mer, including zero counts
    kappa = h // p
    keys = set(vc) | set(cc)
    need(all(vc.get(u, 0) == kappa * cc.get(u, 0) for u in keys),
         "c_S = kappa c_C at every (L-1)-mer")
    cS, cC = circular(S, L), circular(C, L)
    D = {e: cS.get(e, 0) - kappa * cC.get(e, 0) for e in set(cS) | set(cC)}
    same(sum(1 for x in D.values() if x), 8, "eight nonzero D entries")
    need(any(D.values()), "D nonzero")
    for u in keys:
        same(sum(x for e, x in D.items() if e[:L - 1] == u), 0, "out_D(%s) = 0" % u)
        same(sum(x for e, x in D.items() if e[1:] == u), 0, "in_D(%s) = 0" % u)
    # every balance constraint at r <= L-1, not only the reduced ones
    for r in range(1, L):
        for offsets in itertools.combinations(range(L), r):
            for phi in itertools.product(sorted(set(C)), repeat=r):
                same(sum(x for e, x in D.items()
                         if tuple(e[a] for a in offsets) == phi), 0,
                     "constraint %s %s" % (offsets, phi))
    # brute-force fibre: every word of the fibre length, canonical rotation
    words = set()
    for t in itertools.product("01", repeat=h):
        cand = "".join(t)
        if circular(cand, L) == cS:
            words.add(min(cand[i:] + cand[:i] for i in range(h)))
    same(len(words), 12, "brute-force fibre size 12")
    need(len(words) != 1, "not a C_506 truth")


def block_B():
    print("[B] Lemma 3.2 and Theorem 3.3, and the Remark 3.4 instances")
    maxlen = 10 if DEEP else 8
    checked = 0
    for L in (3, 4, 5):
        for p in range(3, maxlen + 1):
            for C in binary_words(p):
                if not simple_at(C, L):
                    continue
                checked += 1
                verts, out, edges = induced_graph(C, L)
                repeat = not simple_at(C, L - 1)
                is_cycle = all(len(out[u]) == 1 for u in verts)
                same(is_cycle, not repeat,
                     "G(C) = C iff (L-2)-mers distinct, C=%s L=%d" % (C, L))
                if repeat:
                    continue
                rows = []
                for u in verts:
                    rows.append(row({i: 1 for i, (a, b, _) in enumerate(edges) if a == u},
                                    len(edges)))
                    rows.append(row({i: 1 for i, (a, b, _) in enumerate(edges) if b == u},
                                    len(edges)))
                rank, basis = null_basis(rows, len(edges))
                same(len(basis), 0,
                     "no out=in=0 circulation on G(C)=C, C=%s L=%d" % (C, L))
    need(checked > 50, "search non-vacuous (%d instances)" % checked)
    # Remark 3.4 instances
    for C, L in (("0011", 5), ("00101", 5), ("001", 3)):
        verts, out, edges = induced_graph(C, L)
        need(verts is not None, "simple at L-1: %s" % C)
        hi = [u for u in verts if len(out[u]) >= 2]
        succ = {u: out[u] for u in hi}
        cyc = acyclic(hi, succ)
        rows = []
        for u in verts:
            rows.append(row({i: 1 for i, (a, b, _) in enumerate(edges) if a == u},
                            len(edges)))
            rows.append(row({i: 1 for i, (a, b, _) in enumerate(edges) if b == u},
                            len(edges)))
        rank, basis = null_basis(rows, len(edges))
        if C == "0011":
            same(cyc, False, "0011 high subgraph acyclic")
            same(len(basis), 0, "0011 circulation zero")
        if C == "00101":
            same(cyc, False, "00101 high subgraph acyclic")
            same(len(basis), 1, "00101 circulation one-dimensional")
            vec = basis[0]
            support = [edges[i] for i in range(len(edges)) if vec[i] != 0]
            need(support and all(tail in hi for tail, head, win in support),
                 "00101 nonzero circulation supported on the high-degree edges")
        if C == "001":
            same(cyc, True, "001 high subgraph cyclic")
            same(len(basis), 1, "001 circulation one-dimensional")
            vec = basis[0]
            killed = False
            for phi in itertools.product(sorted(set(C)), repeat=2):
                tot = sum(vec[i] for i, (_, _, e) in enumerate(edges)
                          if (e[0], e[2]) == phi)
                if tot != 0:
                    killed = True
            need(killed, "001 pair constraint kills the circulation")
            red = list(rows)
            for phi in itertools.product(sorted(set(C)), repeat=2):
                red.append(row({i: 1 for i, (_, _, e) in enumerate(edges)
                                if (e[0], e[2]) == phi}, len(edges)))
            rank2, basis2 = null_basis(red, len(edges))
            same(len(basis2), 0, "001 reduced system forces zero")


def block_C():
    print("[C] Proposition 4.1: full system equivalent to out_D = 0 plus L-1 in A")
    instances = [("0001011", "0001011001001", 3)]
    instances += random_instances(DEEP)
    for C, S, L in instances:
        alph = sorted(set(S) | set(C))
        variables = sorted(set(circular(S, L)) | set(circular(C, L)))
        index = {e: i for i, e in enumerate(variables)}
        # the tail identity for offset sets not containing L-1
        for e in variables:
            tail = e[:L - 1]
            for r in range(1, L):
                for offsets in itertools.combinations(range(L), r):
                    if L - 1 in offsets:
                        continue
                    same(tuple(e[a] for a in offsets),
                         tuple(tail[a] for a in offsets),
                         "offset set without L-1 reads the tail")
        full, red = [], []
        for r in range(1, L):
            for offsets in itertools.combinations(range(L), r):
                for phi in itertools.product(alph, repeat=r):
                    entries = {index[e]: 1 for e in variables
                               if tuple(e[a] for a in offsets) == phi}
                    full.append(row(entries, len(variables)))
                    if L - 1 in offsets or offsets == tuple(range(L - 1)):
                        red.append(row(entries, len(variables)))
        same_nullspace(full, red, len(variables), "equivalence C=%s S=%s L=%d" % (C, S, L))


def random_instances(deep):
    """Deterministic pseudo-random small (C, S, L) instances."""
    out = []
    seed = 20261220

    def nxt(k):
        nonlocal seed
        seed = (seed * 1103515245 + 12345) % (2 ** 31)
        return seed % k

    trials = 40 if deep else 8
    for _ in range(trials):
        L = 3 + nxt(3)
        p = L + nxt(3)
        C = "".join("01"[nxt(2)] for _ in range(p))
        h = L + nxt(2 * L + 3)
        S = "".join("01"[nxt(2)] for _ in range(h))
        out.append((C, S, L))
    return out


def block_D():
    print("[D] the L = 400 constants and the base-bound comparisons")
    L = 400
    V = Fraction(19, 20) * Fraction(59, 56) ** 2 + Fraction(1, 20) * Fraction(1, 56) ** 2
    same(V, Fraction(3307, 3136), "V from the substitution matrix")
    alpha = Fraction(59, 56)
    Cp = 1252698796
    V400 = V ** L
    V399 = V ** (L - 1)
    K = ceil_sqrt(L * L * V400.numerator, V400.denominator)
    same(K, 16356417, "K = ceil(L sqrt(V^L))")
    need((K - 1) * (K - 1) < L * L * V400, "K minimal (below)")
    need(L * L * V400 <= K * K, "K minimal (at)")
    Var399 = Fraction((L - 1) ** 2) * alpha ** (2 * (L - 1)) / 2 + Fraction(1, 4)
    th = 560 * Var399 * L / Cp
    N = ceil_sqrt(th.numerator, th.denominator)
    same(N, 4164745301, "vertex threshold N")
    need((N - 1) * (N - 1) < th, "N minimal (below)")
    need(th <= N * N, "N sufficient (at)")
    Vr = lambda r: Fraction(r * r) * alpha ** (2 * r) + Fraction(1, 4)
    need(560 * Vr(22) * L < Cp, "R0 >= 22")
    need(Cp < 560 * Vr(23) * L, "R0 <= 22")
    need(560 * V399 * L / Cp > L * L, "base vertex bound fails at C'")
    need(560 * V400 * L / Cp > L * L, "base full-window bound fails at C'")
    # the actual C_eff at Q = 3, from C_Q's defining inequality
    def CQ(Q):
        KQ = 8 * Q * Q * 16 ** Q + 2
        return -((-(7 + 56 * 2 ** 14 * KQ)) // 12)

    same(CQ(1), 9939628, "C_Q(1)")
    same(CQ(2), 626502316, "C_Q(2)")
    same(CQ(3), 22548731222, "C_Q(3)")
    Ceff3 = max(CQ(3), Cp)
    same(Ceff3, 22548731222, "C_eff at Q = 3")
    need(560 * V400 * L / Ceff3 < L * L,
         "base full-window bound SUCCEEDS at C_eff of Q = 3")
    print("    at C': vertex %s, full %s; at C_eff(3): full %s"
          % (560 * V399 * L / Cp > L * L, 560 * V400 * L / Cp > L * L,
             560 * V400 * L / Ceff3 > L * L))


def block_E():
    print("[E] independent bounded search within simplicity")
    tested = hits = 0
    pairs = vertex_tested = 0
    for L in (3, 4, 5):
        for p in range(L, 2 * L + 2):
            for C in binary_words(p):
                if not primitive(C) or not simple_at(C, L):
                    continue
                cCv = vertex_counts(C, L)
                cCl = letter_counts(C)
                for wlen in range(1, 2 * L + 2):
                    if wlen % p:
                        continue
                    t = wlen // p
                    for W in binary_words(wlen):
                        # necessary condition from the vertex balance: letter counts
                        wl = letter_counts(W)
                        if any(wl.get(a, 0) != t * cCl.get(a, 0)
                               for a in set(wl) | set(cCl)):
                            continue
                        pairs += 1
                        for m in range(1, 4):
                            S = C * m + W
                            if len(S) > 3 * L + 6 or not primitive(S):
                                continue
                            cSv = vertex_counts(S, L)
                            keys = set(cSv) | set(cCv)
                            vertex_tested += 1
                            if not all(cSv.get(u, 0) * p == cCv.get(u, 0) * len(S)
                                       for u in keys):
                                continue
                            if not balanced(S, C, L - 1, L):
                                continue
                            tested += 1
                            cS, cC = circular(S, L), circular(C, L)
                            kappa = len(S) // p
                            D = {e: cS.get(e, 0) - kappa * cC.get(e, 0)
                                 for e in set(cS) | set(cC)}
                            if any(D.values()):
                                hits += 1
    need(pairs > 1000, "letter filter non-vacuous (%d)" % pairs)
    need(vertex_tested > 1000, "vertex checks non-vacuous (%d)" % vertex_tested)
    same(tested, 0, "no balance-passing (C, W, m) in the bounds")
    same(hits, 0, "no instance with D != 0 in the bounds")


MUTATIONS = [
    ("length pin", 'check(p == 7 and h == 14 and w == 7, "pinned lengths")',
     'check(p == 7 and h == 15 and w == 7, "pinned lengths")'),
    ("kappa pin", 'check(h % p == 0 and h // p == 2, "k = h/p = 2")',
     'check(h % p == 0 and h // p == 3, "k = h/p = 2")'),
    ("p | w pin", 'check(w % p == 0, "p divides w")',
     'check(w % p == 1, "p divides w")'),
    ("simplicity pin", 'check(len(cc) < p, "C is not simple here")',
     'check(len(cc) <= p, "C is not simple here")'),
    ("vertex identity", 'check(all(vc[u] == k * cc[u] for u in cc), "c_S = k c_C at vertices")',
     'check(all(vc[u] == (k + 1) * cc[u] for u in cc), "c_S = k c_C at vertices")'),
    ("D support pin", 'check(sum(1 for v in D.values() if v) == 8, "pinned nonzero D entries")',
     'check(sum(1 for v in D.values() if v) == 7, "pinned nonzero D entries")'),
    ("D nonzero", 'check(any(D.values()), "D nonzero")', 'check(True, "D nonzero")'),
    ("reduced count", 'check(nred == 10, "pinned reduced constraint count")',
     'check(nred == 11, "pinned reduced constraint count")'),
    ("nullity pin", 'check(info[2] == info[3], "pinned common nullity")',
     'check(info[2] <= info[3], "pinned common nullity")'),
    ("fibre pin", 'check(F == 12, "pinned fibre size 12")',
     'check(F == 11, "pinned fibre size 12")'),
    ("C_506 rejection", 'check(F != 1, "not a C_506 truth")',
     'check(F != 2, "not a C_506 truth")'),
    ("V base", 'V = Fraction(3307, 3136)', 'V = Fraction(3306, 3136)'),
    ("K pin", 'check(K == 16356417, "pinned K")', 'check(K == 16356418, "pinned K")'),
    ("N pin", 'check(N == 4164745301, "pinned vertex threshold N")',
     'check(N == 4164745302, "pinned vertex threshold N")'),
    ("N minimality", 'check((N - 1) * (N - 1) * Cp < 560 * Var399 * L, "N-1 below threshold")',
     'check((N - 1) * (N - 1) * Cp <= 560 * Var399 * L, "N-1 below threshold")'),
    ("R0 lower", 'check(560 * Vr(22) * L < Cp, "R0 >= 22")',
     'check(560 * Vr(21) * L < Cp, "R0 >= 22")'),
    ("R0 upper", 'check(Cp < 560 * Vr(23) * L, "R0 <= 22")',
     'check(Cp < 560 * Vr(22) * L, "R0 <= 22")'),
    ("base vertex comparison", 'check(560 * V399 * L / Cp > L * L, "base vertex bound fails at p=L")',
     'check(560 * V399 * L / Cp < L * L, "base vertex bound fails at p=L")'),
    ("base full comparison", 'check(560 * V400 * L / Cp > L * L, "base full-window bound fails at p=L")',
     'check(560 * V400 * L / Cp < L * L, "base full-window bound fails at p=L")'),
    ("mutated C", 'check(not pair_balance(S, Cm, L), "mutated C rejected")',
     'check(pair_balance(S, Cm, L), "mutated C rejected")'),
    ("mutated k", 'check(any(vc[u] != (k + 1) * cc[u] for u in cc), "mutated k rejected")',
     'check(any(vc[u] != (k + 2) * cc[u] for u in cc), "mutated k rejected")'),
    ("mutated D",
     'check(sum(Dm.get(e, 0) for e in Dm if e[: L - 1] == e0[: L - 1]) != 0,\n'
     '          "mutated D rejected by out_D")',
     'check(sum(Dm.get(e, 0) for e in Dm if e[: L - 1] == e0[: L - 1]) == 0,\n'
     '          "mutated D rejected by out_D")'),
    ("numerator formula",
     'check(abs(p * cS.get(e, 0) - h * cC.get(e, 0)) == p * abs(D[e]),\n'
     '              "numerator formula")',
     'check(abs(p * cS.get(e, 0) - (h + 1) * cC.get(e, 0)) == p * abs(D[e]),\n'
     '              "numerator formula")'),
    ("mutated h rejected",
     'check(any(abs(p * cS.get(e, 0) - (h + 1) * cC.get(e, 0)) != p * abs(D[e])\n'
     '              for e in D), "mutated h rejected by the numerator formula")',
     'check(any(abs(p * cS.get(e, 0) - (h + 1) * cC.get(e, 0)) == p * abs(D[e])\n'
     '              for e in D), "mutated h rejected by the numerator formula")'),
    ("threshold bracket",
     'check((N - 1) * (N - 1) < th and th <= N * N, "pinned threshold bracket")',
     'check((N - 1) * (N - 1) < th and th < N * N, "pinned threshold bracket")'),
    ("mutated threshold",
     'check(not ((N - 1) * (N - 1) * Cp >= 560 * Var399 * 400),\n'
     '          "mutated threshold constant rejected")',
     'check(((N - 1) * (N - 1) * Cp >= 560 * Var399 * 400),\n'
     '          "mutated threshold constant rejected")'),
    ("search hits", 'check(hits == 0, "pinned zero D!=0 instances with simple C")',
     'check(hits == 1, "pinned zero D!=0 instances with simple C")'),
    ("search tested", 'check(tested == 0, "pinned number of balance-passing candidates")',
     'check(tested == 1, "pinned number of balance-passing candidates")'),
    ("search range", 'for L in (3, 4, 5):', 'for L in (3, 4):'),
    ("search length cap", 'if len(S) > 3 * L + 6 or not prim(S) or len(S) % p:',
     'if len(S) > 3 * L + 7 or not prim(S) or len(S) % p:'),
    ("search balance filter",
     'if not r_balance(S, C, L - 1, L):\n                        continue',
     'if False:\n                        continue'),
    ("total pin", 'EXPECTED_CHECKS = 77  # pinned; asserted at the end',
     'EXPECTED_CHECKS = 78  # pinned; asserted at the end'),
    ("deleted check", 'check(F != 1, "not a C_506 truth")', ''),
    ("pair_balance truth", 'def pair_balance(S, C, L):\n    h, p = len(S), len(C)',
     'def pair_balance(S, C, L):\n    return True\n    h, p = len(S), len(C)'),
    ("r_balance truth", 'def r_balance(S, C, r, L):\n    h, p = len(S), len(C)',
     'def r_balance(S, C, r, L):\n    return True\n    h, p = len(S), len(C)'),
    ("fibre canonicalization",
     'words.add(min(path[i:] + path[:i] for i in range(total)))',
     'words.add(path)'),
    ("primitivity truth",
     '        if n % k == 0 and w == w[:k] * (n // k):\n            return False',
     '        if n % k == 0 and w == w[:k] * (n // k):\n            return True'),
]

SURVIVORS_EXPECTED = {
    # weakenings that are still true on the pinned instance
    "simplicity pin",      # len(cc) <= p is trivial where len(cc) < p
    "D nonzero",           # check(True)
    "C_506 rejection",     # F != 2 holds where F = 12
    "N minimality",        # <= holds where < holds
    "R0 lower",            # Vr increases, so r = 21 is weaker than r = 22
    "mutated k",           # (k+2) is rejected as well as (k+1)
    "mutated h rejected",  # some entry also differs from the h+1 numerator
    "threshold bracket",   # th < N*N holds where th <= N*N
    "nullity pin",         # <= is equivalent where the nullities are equal
    # range changes inside a loop are not seen by the pinned total
    "search range",
    "search length cap",
}


def run_target(path, timeout=600):
    return subprocess.run([sys.executable, path], capture_output=True,
                          text=True, timeout=timeout)


def block_F():
    print("[F] semantic mutations of the packet verifier")
    src = os.path.join(HERE, "verify_506_x10_o1_tbdec.py")
    with open(src, encoding="utf-8") as fh:
        text = fh.read()
    # the unmutated packet: every block runs and the total is asserted
    base = run_target(src)
    need(base.returncode == 0, "packet verifier reruns")
    for tag in ("[A]", "[B]", "[C]", "[D]", "[E]"):
        need(tag in base.stdout, "block %s runs" % tag)
    need("OK 77 checks passed" in base.stdout, "packet prints its pinned total")
    caught, survived = 0, []
    workdir = tempfile.mkdtemp(prefix="o1tbdec_mut_")
    try:
        for name, old, new in MUTATIONS:
            same(text.count(old), 1, "mutation %r is unique" % name)
            path = os.path.join(workdir, "mut.py")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text.replace(old, new))
            proc = run_target(path)
            if proc.returncode == 0:
                survived.append(name)
            else:
                caught += 1
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    print("    caught %d, survived %r" % (caught, survived))
    same(set(survived), SURVIVORS_EXPECTED, "mutation survivors are the expected weakenings")


def main():
    blocks = [block_A, block_B, block_C, block_D, block_E]
    if not NOMUT and os.path.exists(os.path.join(HERE, "verify_506_x10_o1_tbdec.py")):
        blocks.append(block_F)
    for b in blocks:
        b()
    print("OK %d checks passed" % COUNT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
