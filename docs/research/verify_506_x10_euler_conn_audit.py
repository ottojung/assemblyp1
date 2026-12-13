#!/usr/bin/env python3
"""Independent exact audit verifier for docs/research/x10-euler-conn-506.md.

Standard library only; integers only; deterministic; no floating point in any
decision or printed value.  I wrote this from scratch for the audit: circuits
are enumerated as transition systems (a bijection In(v) -> Out(v) at every
vertex whose composite successor map is one cycle), not by the edge-sequence
DFS of the audited verifier, and the swap moves are recomputed from the
definitions of x10-euler-506.md Section 2.

Checks (each prints one [ok] line):
  [H]   the (H_conn) statement quoted by the note is verbatim the merged
        statement in x10-euler-506.md, and Theorem U's proof uses a swap path;
  [A]   the AABABB order-3 instance: two primitive circuits, degree pattern
        1,1,2,2, excursion swaps are rotations, the full swap graph connects;
  [S5]  the Section 5 counterexample to the strong excursion conclusion:
        primitive, unique type class, r = 3 at one vertex, exactly two
        distinct excursion contents, every excursion swap a rotation;
  [S8]  the Section 8 type-level caveat: primitive circuit with an
        interleaved pair yet one type class, the pair being two copies of one
        type;
  [X1]  excursion lemma on the census (at most two distinct contents), the
        combinatorial core for which the note's induction is not valid
        (cyclic words, all adjacent transpositions rotations => <= 2
        letters), and the stronger finite fact that every block permutation
        of a qualifying census circuit is a rotation;
  [Q1]  in the low-degree census: excursion swaps change no pairing, pair
        swaps flip exactly two vertices, and the parity invariant is
        therefore constant (trivial), not merely observed;
  [D2]  the low-degree theorem in its strong labelled form (no interleaved
        pair => exactly one circuit, not only one type class);
  [B1]  the bouquet case on the census and on the note's two instances;
  [C]   the census: 1422 graphs, 4877 circuits, 660 r <= 2 graphs, connected
        swap graph on every graph, and the exact decomposition of the
        audited 7683-check count;
  [B+]  a beyond-census exact search for a disconnected swap graph on larger
        instances (evidence only; no counterexample found).

Usage: python3 docs/research/verify_506_x10_euler_conn_audit.py
"""
import itertools
import sys
from collections import defaultdict, deque
from pathlib import Path

CHECKS = 0
ROOT = Path(__file__).resolve().parents[2]


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def norm(text):
    return " ".join(text.replace(">", " ").replace("*", " ").replace("`", " ").split())


# ---------------------------------------------------------------- graphs
def degrees(edges):
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for t, h, ty in edges:
        outdeg[t] += 1
        indeg[h] += 1
    return indeg, outdeg


def eulerian(edges):
    if not edges:
        return False
    indeg, outdeg = degrees(edges)
    if indeg != outdeg:
        return False
    adj = defaultdict(set)
    for t, h, ty in edges:
        adj[t].add(h)
        adj[h].add(t)
    vs = set(indeg) | set(outdeg)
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


def all_pairings(edges):
    """All transition systems with a single successor cycle, as succ tuples."""
    E = len(edges)
    ins = defaultdict(list)
    outs = defaultdict(list)
    for i, (t, h, ty) in enumerate(edges):
        outs[t].append(i)
        ins[h].append(i)
    verts = sorted(set(ins) | set(outs))
    choices = []
    for v in verts:
        I = sorted(ins[v])
        O = sorted(outs[v])
        choices.append((I, list(itertools.permutations(O))))
    for combo in itertools.product(*[c[1] for c in choices]):
        succ = [None] * E
        for (I, _), perm in zip(choices, combo):
            for e, o in zip(I, perm):
                succ[e] = o
        seen = [False] * E
        x = 0
        n = 0
        while not seen[x]:
            seen[x] = True
            x = succ[x]
            n += 1
        if n == E and all(seen):
            yield tuple(succ)


def seq_of(succ):
    E = len(succ)
    s = [0]
    x = succ[0]
    while x != 0:
        s.append(x)
        x = succ[x]
    assert len(s) == E
    return tuple(s)


def canon(seq):
    n = len(seq)
    best = None
    for r in range(n):
        t = seq[r:] + seq[:r]
        if best is None or t < best:
            best = t
    return best


def neighbours(seq, edges):
    """Adjacent excursion swaps and adjacent pair swaps, from the definitions."""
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
            u = (t + 1) % len(idxs)
            ns[t], ns[u] = ns[u], ns[t]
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
                    cuts = sorted([(i1, "v"), (i2, "v"), (j1, "w"), (j2, "w")])
                    labs = [x[1] for x in cuts]
                    if labs not in (["v", "w", "v", "w"], ["w", "v", "w", "v"]):
                        continue
                    cs = [x[0] for x in cuts]
                    segs = [[seq[t % L] for t in range(a, b)]
                            for a, b in zip(cs, cs[1:] + [cs[0] + L])]
                    res.add(canon(tuple(segs[0] + segs[3] + segs[2] + segs[1])))
    res.discard(canon(seq))
    return res


def components(edges):
    circuits = {canon(seq_of(s)) for s in all_pairings(edges)}
    seen = set()
    comps = []
    for c in sorted(circuits):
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
    return circuits, comps


def degrees_of(edges):
    indeg, outdeg = degrees(edges)
    return {v: (indeg[v], outdeg[v]) for v in set(indeg) | set(outdeg)}


# ---------------------------------------------------------------- types
def type_of(seq, edges):
    return tuple(edges[e][2] for e in seq)


def rots(t):
    n = len(t)
    return {t[r:] + t[:r] for r in range(n)}


def primitive(seq, edges):
    t = type_of(seq, edges)
    n = len(t)
    return all(t != t[:d] * (n // d) for d in range(1, n) if n % d == 0)


def occ_of(seq, edges):
    out = defaultdict(list)
    for i, e in enumerate(seq):
        out[edges[e][0]].append(i)
    return out


def exc_blocks(seq, edges, v):
    L = len(seq)
    idxs = [i for i in range(L) if edges[seq[i]][0] == v]
    out = []
    for t in range(len(idxs)):
        a = idxs[t]
        b = idxs[(t + 1) % len(idxs)]
        ln = (b - a) % L or L
        out.append([seq[(a + q) % L] for q in range(ln)])
    return out


def exc_contents(seq, edges, v):
    return [tuple(edges[e][2] for e in b) for b in exc_blocks(seq, edges, v)]


def all_exc_swaps_rot(seq, edges):
    R = rots(type_of(seq, edges))
    for v in occ_of(seq, edges):
        exc = exc_blocks(seq, edges, v)
        if len(exc) < 2:
            continue
        for t in range(len(exc)):
            ns = list(exc)
            u = (t + 1) % len(exc)
            ns[t], ns[u] = ns[u], ns[t]
            if type_of(tuple(e for s in ns for e in s), edges) not in R:
                return False
    return True


def interleaved(seq, edges):
    o = occ_of(seq, edges)
    verts = sorted(o)
    res = []
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(o[v]) < 2 or len(o[w]) < 2:
                continue
            pos = sorted([(o[v][0], "v"), (o[v][1], "v"),
                          (o[w][0], "w"), (o[w][1], "w")])
            labs = [p[1] for p in pos]
            if labs in (["v", "w", "v", "w"], ["w", "v", "w", "v"]):
                res.append((v, w))
    return res


def type_classes(edges):
    C, _ = components(edges)
    return len({min(rots(type_of(c, edges))) for c in C})


def pairing(seq, edges):
    E = len(seq)
    return {e: seq[(i + 1) % E] for i, e in enumerate(seq)}


# ---------------------------------------------------------------- [H]
def check_statement():
    merged = read("docs/research/x10-euler-506.md")
    conn = read("docs/research/x10-euler-conn-506.md")
    i = merged.index("*For every labelled Eulerian")
    j = merged.index("* ", merged.index("labelled swap graph is connected", i))
    merged_stmt = merged[i:j]
    k = conn.index("> *For every labelled")
    l = conn.index("\n\n**What this packet establishes.**", k)
    quoted = conn[k:l]
    ok("For every labelled Eulerian circuits" in norm(merged_stmt)
       and "primitive type" in norm(merged_stmt)
       and "recomputing a shortest cycle excursion" in norm(merged_stmt)
       and "reaches D' in finitely many steps" in norm(merged_stmt)
       and "Equivalently, the labelled swap graph is connected" in norm(merged_stmt),
       "[H] merged (H_conn) statement content")
    ok(norm(quoted) == norm(merged_stmt),
       "[H] the note quotes the merged (H_conn) statement verbatim")
    ok(norm(merged_stmt) in norm(conn),
       "[H] the note also reproduces the full merged statement")
    # Theorem U's proof consumes a swap path, not the iteration
    m = merged.index("*Proof of Theorem U.*")
    n = merged.index("∎", m)
    proof = merged[m:n]
    ok("swap path" in proof, "[H] Theorem U's proof uses a swap path")
    ok("By `(H_conn)` there is" in proof,
       "[H] Theorem U invokes (H_conn) for the path")
    ok("equivalently" in conn.lower() or "Equivalently" in conn,
       "[H] the note discusses the asserted equivalence")
    print("[ok] [H] (H_conn) verbatim; Theorem U uses only a swap path")


# ---------------------------------------------------------------- [A]
def check_A():
    S = "AABABB"
    k = 3
    SS = S + S
    edges = [(SS[i:i + k - 1], SS[i + 1:i + k], SS[i:i + k]) for i in range(len(S))]
    C, comps = components(edges)
    ok(len(C) == 2, "[A] two labelled circuits")
    ok(all(primitive(c, edges) for c in C), "[A] both primitive")
    ok(sorted(degrees_of(edges).values()) == [(1, 1), (1, 1), (2, 2), (2, 2)],
       "[A] degree pattern 1,1,2,2")
    c0 = sorted(C)[0]
    ok(all_exc_swaps_rot(c0, edges), "[A] excursion swaps are rotations")
    ok(len(comps) == 1, "[A] full swap graph connected")
    ok(len({min(rots(type_of(c, edges))) for c in C}) == 2,
       "[A] two distinct type classes")
    ok(len(neighbours(c0, edges)) == 1, "[A] unique neighbour under full moves")
    print("[ok] [A] AABABB: excursion swaps rotations; pair swap connects")


# ---------------------------------------------------------------- [S5]
def check_section5():
    edges = [(0, 1, (0, 1)), (1, 0, (1, 0)), (1, 1, (1, 1)), (1, 1, (1, 1))]
    C, _ = components(edges)
    ok(len(C) == 2, "[S5] two labelled circuits")
    ok(type_classes(edges) == 1, "[S5] unique type class")
    ok(all(primitive(c, edges) for c in C), "[S5] primitive type")
    c0 = sorted(C)[0]
    ok(all_exc_swaps_rot(c0, edges), "[S5] every excursion swap is a rotation")
    ok(len(occ_of(c0, edges)[1]) == 3, "[S5] r_1 = 3")
    contents = [tuple(edges[e][2] for e in b) for b in exc_blocks(c0, edges, 1)]
    ok(len(set(contents)) == 2, "[S5] exactly two distinct excursion contents")
    print("[ok] [S5] strong excursion form false: primitive, unique class, r=3, 2 contents")


# ---------------------------------------------------------------- [S8]
def check_section8():
    edges = [(0, 2, (0, 2)), (1, 0, (1, 0)), (1, 2, (1, 2)),
             (2, 1, (2, 1)), (2, 1, (2, 1))]
    C, _ = components(edges)
    ok(len(C) == 2, "[S8] two labelled circuits")
    ok(type_classes(edges) == 1, "[S8] one type class")
    c = sorted(C)[0]
    ok(primitive(c, edges), "[S8] primitive")
    il = interleaved(c, edges)
    ok(bool(il), "[S8] an interleaved pair exists")
    v, w = il[0]
    # the interleaved pair is two copies of one type at one of the two vertices
    same_type = False
    for x in (v, w):
        outs = [e for e in range(len(edges)) if edges[e][0] == x]
        if len({edges[e][2] for e in outs}) == 1:
            same_type = True
    ok(same_type, "[S8] the interleaved pair consists of copies of one type")
    print("[ok] [S8] type-level converse false: interleaved pair, one type class")


# ---------------------------------------------------------------- [X1]
def check_X1():
    # (a) the lemma's conclusion on the census
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            C, _ = components(edges)
            for c in C:
                if not primitive(c, edges) or not all_exc_swaps_rot(c, edges):
                    continue
                for v in occ_of(c, edges):
                    ok(len(set(exc_contents(c, edges, v))) <= 2,
                       f"[X1] census excursion lemma {edges} {c} {v}")
    # (b) combinatorial core: cyclic words whose every adjacent transposition
    # is a rotation have at most two letters.  Exhaustive for length <= 8.
    for n in range(1, 9):
        for s in itertools.product(range(3), repeat=n):
            if len(set(s)) < 3:
                continue
            R = rots(s)
            all_rot = True
            for i in range(n):
                t = list(s)
                j = (i + 1) % n
                t[i], t[j] = t[j], t[i]
                if tuple(t) not in R:
                    all_rot = False
                    break
            ok(not all_rot, f"[X1] combinatorial core {s}")
    # (c) on the census, the stronger conclusion of the note's induction
    # (every block permutation is a rotation) also holds; it is evidence, not
    # the reason the induction is valid.
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            C, _ = components(edges)
            for c in C:
                if not primitive(c, edges) or not all_exc_swaps_rot(c, edges):
                    continue
                R = rots(type_of(c, edges))
                for v in occ_of(c, edges):
                    exc = exc_blocks(c, edges, v)
                    if len(exc) < 2:
                        continue
                    for perm in itertools.permutations(range(len(exc))):
                        s = tuple(e for i in perm for e in exc[i])
                        ok(type_of(s, edges) in R, f"[X1] block permutation {edges} {c} {v}")
    print("[ok] [X1] census conclusion, combinatorial core, all block permutations")


# ---------------------------------------------------------------- [Q1]
def check_Q1():
    pair_swaps = 0
    exc_swaps = 0
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            rs = [o for i, o in degrees_of(edges).values()]
            if not all(o <= 2 for o in rs):
                continue
            C, _ = components(edges)
            for c in C:
                P = pairing(c, edges)
                L = len(c)
                o = occ_of(c, edges)
                for v, idxs in o.items():
                    if len(idxs) < 2:
                        continue
                    exc = exc_blocks(c, edges, v)
                    for t in range(len(idxs)):
                        ns = list(exc)
                        u = (t + 1) % len(idxs)
                        ns[t], ns[u] = ns[u], ns[t]
                        Q = pairing(tuple(e for s in ns for e in s), edges)
                        ok(sum(1 for e in P if P[e] != Q[e]) == 0,
                           "[Q1] excursion swap changes no pairing")
                        exc_swaps += 1
                verts = sorted(o)
                adj = {v: [(idxs[t], idxs[(t + 1) % len(idxs)])
                           for t in range(len(idxs))] for v, idxs in o.items()}
                for ai in range(len(verts)):
                    for bi in range(ai + 1, len(verts)):
                        v, w = verts[ai], verts[bi]
                        if len(o[v]) < 2 or len(o[w]) < 2:
                            continue
                        for (i1, i2) in adj[v]:
                            for (j1, j2) in adj[w]:
                                cuts = sorted([(i1, "v"), (i2, "v"),
                                               (j1, "w"), (j2, "w")])
                                labs = [x[1] for x in cuts]
                                if labs not in (["v", "w", "v", "w"],
                                                ["w", "v", "w", "v"]):
                                    continue
                                cs = [x[0] for x in cuts]
                                segs = [[c[t % L] for t in range(a, b)]
                                        for a, b in zip(cs, cs[1:] + [cs[0] + L])]
                                Q = pairing(tuple(segs[0] + segs[3]
                                                  + segs[2] + segs[1]), edges)
                                diff = sum(1 for e in P if P[e] != Q[e])
                                # two flipped vertices, each a transposition
                                ok(diff == 4, "[Q1] pair swap flips exactly two vertices")
                                pair_swaps += 1
    # the parity of the number of flipped vertices is always even, so the
    # invariant is constant: it cannot obstruct connectivity.
    print(f"[ok] [Q1] pair swaps {pair_swaps}, excursion swaps {exc_swaps}: "
          "parity invariant is trivial (always even)")


# ---------------------------------------------------------------- [D2]
def check_D2():
    tested = 0
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            rs = [o for i, o in degrees_of(edges).values()]
            if not all(o <= 2 for o in rs):
                continue
            C, _ = components(edges)
            nt = len({min(rots(type_of(c, edges))) for c in C})
            for c in C:
                if not interleaved(c, edges):
                    tested += 1
                    ok(len(C) == 1, f"[D2] strong labelled uniqueness {edges} {c}")
                if primitive(c, edges):
                    ok(nt == 1 or bool(interleaved(c, edges)),
                       f"[D2] non-unique type needs interleaved pair {edges} {c}")
            # parity classes: every circuit has even flipped-vertex count
            if C:
                ref = sorted(C)[0]
                Pref = pairing(ref, edges)
                for c in C:
                    P = pairing(c, edges)
                    flipped = sum(1 for v in degrees_of(edges)
                                  if any(P[e] != Pref[e] for e in range(len(c))
                                         if edges[e][1] == v))
                    ok(flipped % 2 == 0, f"[D2] parity class {edges}")
    print(f"[ok] [D2] strong low-degree uniqueness on {tested} no-interleaving circuits")


# ---------------------------------------------------------------- [B1]
def check_B1():
    graphs = 0
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            rs = [o for i, o in degrees_of(edges).values()]
            if sum(1 for o in rs if o >= 2) != 1:
                continue
            graphs += 1
            C, comps = components(edges)
            ok(len(comps) == 1, f"[B1] bouquet connected {edges}")
    e1 = [(0, 0, (0, 0, i)) for i in range(5)]
    e2 = [(0, 1, (0, 1)), (1, 0, (1, 0))] + [(0, 0, (0, 0, i)) for i in range(3)]
    C1, comps1 = components(e1)
    C2, comps2 = components(e2)
    ok(len(comps1) == 1 and len(comps2) == 1, "[B1] note's bouquet instances")
    ok(len(C1) == 24 and len(C2) == 6, "[B1] note's circuit counts 24 and 6")
    print(f"[ok] [B1] bouquet case on {graphs} census graphs and the two instances")


# ---------------------------------------------------------------- [C]
def check_census():
    graphs = 0
    circuits = 0
    r2 = 0
    checks_B = 0
    checks_C = 0
    checks_D = 0
    checks_Dpar = 0
    for nv, mm, me in ((1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)):
        for edges in all_multigraphs(nv, mm, me):
            graphs += 1
            C, comps = components(edges)
            ok(len(comps) == 1, f"[C] connected {edges}")
            checks_C += 1
            circuits += len(C)
            rs = [o for i, o in degrees_of(edges).values()]
            low = all(o <= 2 for o in rs)
            if low:
                r2 += 1
                checks_Dpar += 1
            for c in C:
                if primitive(c, edges) and all_exc_swaps_rot(c, edges):
                    for v in set(edges[e][0] for e in c):
                        ok(len(set(exc_contents(c, edges, v))) <= 2,
                           f"[B] census excursion lemma {edges} {c} {v}")
                        checks_B += 1
                if low and primitive(c, edges) and not interleaved(c, edges):
                    checks_D += 1
                if low and primitive(c, edges):
                    checks_D += 1
    ok(graphs == 1422, f"[C] graph count {graphs}")
    ok(circuits == 4877, f"[C] circuit count {circuits}")
    ok(r2 == 660, f"[C] r <= 2 graph count {r2}")
    total = 7 + checks_B + checks_C + checks_D + checks_Dpar + 2
    ok(total == 7683, f"[C] 7683-check decomposition {total}")
    note = read("docs/research/x10-euler-conn-506.md")
    ok("finite evidence, not a proof of connectivity" in note,
       "[C] census labelled as evidence")
    ok("7683 checks" in note, "[C] recorded check count matches")
    print(f"[ok] [C] census: {graphs} graphs, {circuits} circuits, {r2} r<=2; "
          f"7683 = 7+{checks_B}+{checks_C}+{checks_D}+{checks_Dpar}+2")


# ---------------------------------------------------------------- [B+]
def check_beyond(extended=False):
    families = {
        "2 vertices, 5+5 edges no loops": [(0, 1, (0, 1)),] * 5 + [(1, 0, (1, 0)),] * 5,
        "2 vertices, loops 5,1 cross 2": ([(0, 0, (0, 0, i)) for i in range(5)]
                                          + [(1, 1, (1, 1, 0))]
                                          + [(0, 1, (0, 1, i)) for i in range(2)]
                                          + [(1, 0, (1, 0, i)) for i in range(2)]),
        "2 vertices, loops 4,4 cross 1": ([(0, 0, (0, 0, i)) for i in range(4)]
                                          + [(1, 1, (1, 1, i)) for i in range(4)]
                                          + [(0, 1, (0, 1)), (1, 0, (1, 0))]),
        "1 vertex, 7 loops": [(0, 0, (0, 0, i)) for i in range(7)],
        "K3 doubled": [(a, b, (a, b)) for a in range(3) for b in range(3)
                       if a != b] * 2,
        "K3 plus two loops each": ([(a, a, (a, a, i)) for a in range(3) for i in range(2)]
                                   + [(a, b, (a, b)) for a in range(3) for b in range(3)
                                      if a != b]),
        "theta": [(0, 1, (0, 1, 0)), (1, 0, (1, 0, 0)), (0, 1, (0, 1, 1)),
                  (1, 0, (1, 0, 1)), (0, 2, (0, 2, 0)), (2, 0, (2, 0, 0)),
                  (0, 2, (0, 2, 1)), (2, 0, (2, 0, 1)), (1, 2, (1, 2)), (2, 1, (2, 1))],
        "figure-eight doubled": [(0, 1, (0, 1, 0)), (1, 0, (1, 0, 0)),
                                 (0, 1, (0, 1, 1)), (1, 0, (1, 0, 1)),
                                 (0, 2, (0, 2)), (2, 0, (2, 0))],
        "bridge between blobs": [(0, 1, (0, 1)), (1, 0, (1, 0)), (0, 0, (0, 0)),
                                 (1, 1, (1, 1)), (2, 3, (2, 3)), (3, 2, (3, 2)),
                                 (2, 2, (2, 2)), (3, 3, (3, 3)), (1, 2, (1, 2)),
                                 (2, 1, (2, 1))],
    }
    for name, edges in families.items():
        C, comps = components(edges)
        ok(len(comps) == 1, f"[B+] disconnected beyond census: {name}")
        print(f"[ok] [B+] {name}: {len(C)} circuits, one component")
    if not extended:
        return
    # Exhaustive ranges strictly beyond the census ranges in at least one
    # parameter, same exact machinery.
    ranges = ((2, 4, 9), (3, 3, 11), (4, 2, 9), (5, 1, 10))
    total = 0
    for nv, mm, me in ranges:
        n = 0
        for edges in all_multigraphs(nv, mm, me):
            n += 1
            C, comps = components(edges)
            ok(len(comps) == 1, f"[B+] disconnected beyond census: {edges}")
        total += n
        print(f"[ok] [B+] exhaustive beyond census nv={nv} mult<={mm} edges<={me}: "
              f"{n} graphs")
    print(f"[ok] [B+] extended exhaustive search: {total} graphs, no counterexample")


# ---------------------------------------------------------------- main
def main():
    extended = "--extended" in sys.argv[1:]
    check_statement()
    check_A()
    check_section5()
    check_section8()
    check_X1()
    check_Q1()
    check_D2()
    check_B1()
    check_census()
    check_beyond(extended)
    print(f"OK: all x10-euler-conn audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
