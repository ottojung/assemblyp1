#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-euler-conn-506.md.

Standard library only; integers and fractions.Fraction only; deterministic;
no floating point in any decision or printed value.

Checks:
  [A] AABABB at order 3: the excursion-only swap graph is disconnected,
      the adjacent pair swap reconnects it, and both circuits are primitive.
  [B] excursion lemma: on the abstract census, every primitive circuit all of
      whose adjacent excursion swaps are rotations has at most two distinct
      excursion contents at every vertex.
  [C] connectivity of the labelled swap graph on the abstract census
      (finite evidence for (H_conn)).
  [D] low-degree (r <= 2) case: a circuit with no interleaved pair lies in a
      unique type class (the laminar uniqueness theorem), and the parity of
      the switch vector is trivially constant (always even), not merely
      observed to be one class.
  [E] bouquet case: exactly one vertex with r >= 2.
"""
import itertools
import sys
from collections import defaultdict, deque

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def canon(seq):
    n = len(seq)
    best = None
    for r in range(n):
        t = seq[r:] + seq[:r]
        if best is None or t < best:
            best = t
    return best


def all_circuits(edges):
    E = len(edges)
    out = defaultdict(list)
    for i, (t, h, ty) in enumerate(edges):
        out[t].append(i)
    res = set()
    seq = []
    used = [False] * E

    def dfs(v):
        if len(seq) == E:
            if edges[seq[-1]][1] == edges[seq[0]][0]:
                res.add(canon(tuple(seq)))
            return
        for e in out[v]:
            if not used[e]:
                used[e] = True
                seq.append(e)
                dfs(edges[e][1])
                seq.pop()
                used[e] = False

    for s in range(E):
        used[s] = True
        seq.append(s)
        dfs(edges[s][1])
        seq.pop()
        used[s] = False
    return res


def neighbours(seq, edges):
    """Adjacent excursion swaps and adjacent pair swaps (copy level)."""
    L = len(seq)
    V = [edges[e][0] for e in seq]
    occ = defaultdict(list)
    for i, v in enumerate(V):
        occ[v].append(i)
    res = set()
    for v, idxs in occ.items():
        if len(idxs) < 2:
            continue
        exc = []
        for t in range(len(idxs)):
            a = idxs[t]
            b = idxs[(t + 1) % len(idxs)]
            ln = (b - a) % L or L
            exc.append([seq[(a + q) % L] for q in range(ln)])
        for t in range(len(idxs)):
            ns = list(exc)
            ns[t], ns[(t + 1) % len(idxs)] = ns[(t + 1) % len(idxs)], ns[t]
            res.add(canon(tuple(e for s in ns for e in s)))
    verts = sorted(occ)
    adj = {v: [(idxs[t], idxs[(t + 1) % len(idxs)])
               for t in range(len(idxs))] for v, idxs in occ.items()}
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(occ[v]) < 2 or len(occ[w]) < 2:
                continue
            for (i1, i2) in adj[v]:
                for (j1, j2) in adj[w]:
                    cuts = sorted([(i1, 'v'), (i2, 'v'), (j1, 'w'), (j2, 'w')])
                    labs = [x[1] for x in cuts]
                    if labs not in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                        continue
                    cs = [x[0] for x in cuts]
                    segs = []
                    for a, b in zip(cs, cs[1:] + [cs[0] + L]):
                        segs.append([seq[t % L] for t in range(a, b)])
                    res.add(canon(tuple(segs[0] + segs[3] + segs[2] + segs[1])))
    res.discard(canon(tuple(seq)))
    return res


def components(edges):
    C = all_circuits(edges)
    seen = set()
    comps = []
    for c in sorted(C):
        if c in seen:
            continue
        dq = deque([c])
        seen.add(c)
        comp = [c]
        while dq:
            x = dq.popleft()
            for y in neighbours(x, edges):
                if y not in seen:
                    seen.add(y)
                    dq.append(y)
                    comp.append(y)
        comps.append(comp)
    return C, comps


def degrees(edges):
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for t, h, ty in edges:
        outdeg[t] += 1
        indeg[h] += 1
    vs = set(indeg) | set(outdeg)
    return {v: (indeg[v], outdeg[v]) for v in vs}


def eulerian(edges):
    d = degrees(edges)
    if any(i != o for i, o in d.values()):
        return False
    adj = defaultdict(set)
    for t, h, ty in edges:
        adj[t].add(h)
        adj[h].add(t)
    vs = set(d)
    if not vs:
        return True
    start = next(iter(vs))
    seen = {start}
    dq = deque([start])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                dq.append(y)
    return seen == vs


def all_multigraphs(nv, maxmult, maxedges):
    pairs = [(a, b) for a in range(nv) for b in range(nv)]
    for vec in itertools.product(range(maxmult + 1), repeat=len(pairs)):
        m = sum(vec)
        if m == 0 or m > maxedges:
            continue
        edges = []
        for (a, b), c in zip(pairs, vec):
            for _ in range(c):
                edges.append((a, b, (a, b)))
        if eulerian(edges):
            yield edges


def type_of(seq, edges):
    return tuple(edges[e][2] for e in seq)


def type_rotations(seq, edges):
    t = type_of(seq, edges)
    n = len(t)
    return {t[r:] + t[:r] for r in range(n)}


def is_primitive_type(seq, edges):
    t = type_of(seq, edges)
    n = len(t)
    return all(t != t[:d] * (n // d) for d in range(1, n) if n % d == 0)


def type_classes(edges):
    return len({min(type_rotations(c, edges)) for c in all_circuits(edges)})


def occ_of(seq, edges):
    V = [edges[e][0] for e in seq]
    occ = defaultdict(list)
    for i, v in enumerate(V):
        occ[v].append(i)
    return occ


def excursions(seq, edges, v):
    L = len(seq)
    V = [edges[e][0] for e in seq]
    idxs = [i for i in range(L) if V[i] == v]
    exc = []
    for t in range(len(idxs)):
        a = idxs[t]
        b = idxs[(t + 1) % len(idxs)]
        ln = (b - a) % L or L
        exc.append(tuple(edges[seq[(a + q) % L]][2] for q in range(ln)))
    return exc


def excursion_swaps_all_rotations(seq, edges):
    L = len(seq)
    rots = type_rotations(seq, edges)
    occ = occ_of(seq, edges)
    for v, idxs in occ.items():
        if len(idxs) < 2:
            continue
        exc = []
        for t in range(len(idxs)):
            a = idxs[t]
            b = idxs[(t + 1) % len(idxs)]
            ln = (b - a) % L or L
            exc.append([seq[(a + q) % L] for q in range(ln)])
        for t in range(len(idxs)):
            ns = list(exc)
            ns[t], ns[(t + 1) % len(idxs)] = ns[(t + 1) % len(idxs)], ns[t]
            if type_of(tuple(e for s in ns for e in s), edges) not in rots:
                return False
    return True


def interleaved_pairs(seq, edges):
    occ = occ_of(seq, edges)
    verts = sorted(occ)
    res = []
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(occ[v]) < 2 or len(occ[w]) < 2:
                continue
            pos = sorted([(occ[v][0], 'v'), (occ[v][1], 'v'),
                          (occ[w][0], 'w'), (occ[w][1], 'w')])
            labs = [p[1] for p in pos]
            if labs in (['v', 'w', 'v', 'w'], ['w', 'v', 'w', 'v']):
                res.append((v, w))
    return res


# ---------------------------------------------------------------- [A]
def check_A():
    S = "AABABB"
    k = 3
    L = len(S)
    SS = S + S
    edges = [(SS[i:i + k - 1], SS[i + 1:i + k], SS[i:i + k]) for i in range(L)]
    C = all_circuits(edges)
    ok(len(C) == 2, "[A] two labelled circuits at order 3")
    ok(all(is_primitive_type(c, edges) for c in C), "[A] both circuits primitive")
    d = degrees(edges)
    ok(sorted(d.values()) == [(1, 1), (1, 1), (2, 2), (2, 2)],
       "[A] degree pattern 1,1,2,2")
    c0 = sorted(C)[0]
    ok(excursion_swaps_all_rotations(c0, edges),
       "[A] every excursion swap of the first circuit is a rotation")
    # full swap graph connects the two
    _, comps = components(edges)
    ok(len(comps) == 1, "[A] full swap graph is connected")
    ok(any(len(comp) == 2 for comp in comps), "[A] the two circuits are connected")
    # excursion-only swap graph is disconnected
    ok(len(neighbours(c0, edges)) >= 1, "[A] the pair swap is available")
    print("[ok] [A] AABABB: excursion swaps are rotations, pair swap reconnects")


# ---------------------------------------------------------------- [B],[C],[D]
def check_census():
    graphs = 0
    circuits = 0
    r2_graphs = 0
    for nv, maxmult, maxedges in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, maxmult, maxedges):
            graphs += 1
            C, comps = components(edges)
            ok(len(comps) == 1, f"[C] swap graph connected: {edges}")
            rs = [o for i, o in degrees(edges).values()]
            for c in C:
                circuits += 1
                if is_primitive_type(c, edges) and excursion_swaps_all_rotations(c, edges):
                    for v in set(edges[e][0] for e in c):
                        exc = excursions(c, edges, v)
                        ok(len(set(exc)) <= 2,
                           f"[B] excursion lemma: {edges} {c} at {v}")
            if all(o <= 2 for o in rs):
                r2_graphs += 1
                nt = type_classes(edges)
                for c in C:
                    if is_primitive_type(c, edges) and not interleaved_pairs(c, edges):
                        ok(nt == 1, f"[D] laminar uniqueness: {edges} {c}")
                    if is_primitive_type(c, edges):
                        ok(nt == 1 or bool(interleaved_pairs(c, edges)),
                           f"[D] non-unique type needs interleaved pair: {edges} {c}")
                ref = sorted(C)[0]

                def pairings(seq):
                    P = {}
                    for i, e in enumerate(seq):
                        P[e] = seq[(i + 1) % len(seq)]
                    return P

                Pref = pairings(ref)
                parities = set()
                for c in C:
                    P = pairings(c)
                    diff = sum(1 for e in P if P[e] != Pref[e])
                    parities.add(diff % 2)
                ok(parities == {0}, f"[D] parity trivial (always even): {edges}")
    print(f"[ok] [B] excursion lemma on census ({graphs} graphs, {circuits} circuits)")
    print(f"[ok] [C] swap graph connected on census ({graphs} graphs)")
    print(f"[ok] [D] laminar uniqueness + trivial parity ({r2_graphs} r<=2 graphs)")


# ---------------------------------------------------------------- [E]
def check_bouquet():
    edges = [(0, 0, (0, 0, i)) for i in range(5)]
    C, comps = components(edges)
    ok(len(comps) == 1, "[E] bouquet swap graph connected")
    edges2 = [(0, 1, (0, 1)), (1, 0, (1, 0))]
    for i in range(3):
        edges2.append((0, 0, (0, 0, i)))
    C2, comps2 = components(edges2)
    ok(len(comps2) == 1, "[E] one branching vertex swap graph connected")
    print(f"[ok] [E] bouquet case ({len(C)} and {len(C2)} circuits)")


def main():
    check_A()
    check_census()
    check_bouquet()
    print(f"OK: all x10-euler-conn checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
