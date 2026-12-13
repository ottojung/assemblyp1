#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-euler-conn2-506.md.

Standard library only; integers only; deterministic; no floating point in any
decision or printed value.

It checks, on the census of balanced weakly connected directed multigraphs
in the ranges of x10-euler-conn-506.md Section 7 (1 vertex mult<=4 edges<=6;
2 vertices mult<=3 edges<=8; 3 vertices mult<=2 edges<=7; 4 vertices mult<=1
edges<=8) plus targeted families (loops/bouquets, the AABABB instance, K3
variants, theta, figure-eight, bridge):

  [M]  the pi-form of Lemma Move (x10-euler-506.md Section 2) on all circuit
       pairs of census graphs with <= 120 circuits, plus the AABABB instance:
       for a shortest cycle excursion E, the note's construction (clean
       bubble, unclean bubble, or pair swap when g = wprev) reaches a circuit
       agreeing with the target on pi at last(E) resp. pin, with strictly
       larger agreement from first(E);
  [B]  connectivity of the labelled swap graph on every census graph;
  [C]  the contraction lift of x10-euler-conn2-506.md Section 4, constructively:
       for every occurring pair e->f at a vertex v, the circuits of G with
       pi(e)=f biject with the circuits of the contracted graph G' (e,f merged
       to one edge), and every swap move of G' lifts to a sequence of swaps of
       G built exactly as in the proof (same move, the two-swap rotation for a
       merged-arc excursion swap at v, or the pair swap through f
       followed by bubbling v-arcs).  Case counters show which proof cases the
       census exercises (E in S0, E in S1, merged-arc rotation, degenerate
       loops); the branch E in S1 with u=v is asserted impossible, as proved
       in the note.

Usage: python3 docs/research/verify_506_x10_euler_conn2.py [--quick]
"""
import itertools
import sys
from collections import defaultdict, deque
from pathlib import Path

CHECKS = 0
QUICK = "--quick" in sys.argv


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# ------------------------------------------------------------------ basic graph
def balanced_connected(edges):
    if not edges:
        return False
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for t, h in edges:
        outdeg[t] += 1
        indeg[h] += 1
    vs = set(indeg) | set(outdeg)
    if any(indeg[v] != outdeg[v] for v in vs):
        return False
    adj = defaultdict(set)
    for t, h in edges:
        adj[t].add(h)
        adj[h].add(t)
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
                edges.append((a, b))
        if balanced_connected(edges):
            yield edges


def canon(seq):
    n = len(seq)
    best = None
    for r in range(n):
        t = seq[r:] + seq[:r]
        if best is None or t < best:
            best = t
    return best


def all_circuits(edges):
    """Labelled Eulerian circuits (cyclic sequences), via transition systems."""
    E = len(edges)
    ins = defaultdict(list)
    outs = defaultdict(list)
    for i, (t, h) in enumerate(edges):
        outs[t].append(i)
        ins[h].append(i)
    verts = sorted(set(ins) | set(outs))
    choices = []
    for v in verts:
        I = sorted(ins[v])
        O = sorted(outs[v])
        choices.append((I, list(itertools.permutations(O))))
    res = set()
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
        if n == E:
            seq = [0]
            x = succ[0]
            while x != 0:
                seq.append(x)
                x = succ[x]
            res.add(canon(tuple(seq)))
    return res


def pi_map(seq):
    L = len(seq)
    return {seq[i]: seq[(i + 1) % L] for i in range(L)}


def arcs_of(seq, edges, v):
    """v-arcs of cyclic seq, in cyclic order starting at the first v-tail."""
    L = len(seq)
    occ = [i for i in range(L) if edges[seq[i]][0] == v]
    out = []
    for t in range(len(occ)):
        a = occ[t]
        b = occ[(t + 1) % len(occ)]
        ln = (b - a) % L or L
        out.append([seq[(a + q) % L] for q in range(ln)])
    return out


def positions(seq):
    return {e: i for i, e in enumerate(seq)}


def agr(seq, target, s):
    """Longest common prefix of seq and target linearized at edge s."""
    L = len(seq)
    ps = positions(seq)[s]
    pt = positions(target)[s]
    n = 0
    while n < L and seq[(ps + n) % L] == target[(pt + n) % L]:
        n += 1
    return n


# ------------------------------------------------------------------ moves
def apply_excursion_swap(seq, edges, v, fa, fb):
    """Swap the v-arcs starting with fa, fb (must be cyclically adjacent)."""
    arcs = arcs_of(seq, edges, v)
    firsts = [a[0] for a in arcs]
    ia = firsts.index(fa)
    ib = firsts.index(fb)
    r = len(arcs)
    ok((ib - ia) % r == 1 or (ia - ib) % r == 1,
       f"excursion swap arcs not adjacent at {v}: {seq} {fa} {fb}")
    arcs[ia], arcs[ib] = arcs[ib], arcs[ia]
    return canon(tuple(e for a in arcs for e in a))


def _forward_interval(seq, p, q):
    """Positions strictly between p and q cyclically forward (linear seq)."""
    L = len(seq)
    out = []
    i = (p + 1) % L
    while i != q:
        out.append(i)
        i = (i + 1) % L
    return out


def apply_pair_swap(seq, edges, vpair, ypair):
    """Adjacent pair swap with forward-consecutive occurrence pairs.

    vpair=(v1,v2), ypair=(y1,y2) are edge labels whose tails are the two
    vertices; asserts consecutiveness and interleaving from the definitions,
    then recombines S0 S1 S2 S3 as S0 S3 S2 S1 (cuts in cyclic order).
    """
    v1, v2 = vpair
    y1, y2 = ypair
    vv = edges[v1][0]
    ww = edges[y1][0]
    ok(edges[v2][0] == vv and edges[y2][0] == ww and vv != ww,
       f"pair swap vertex mismatch {seq} {vpair} {ypair}")
    pos = positions(seq)
    L = len(seq)
    for (a, b, x) in ((v1, v2, vv), (y1, y2, ww)):
        for i in _forward_interval(seq, pos[a], pos[b]):
            ok(edges[seq[i]][0] != x,
               f"pair swap not consecutive {seq} {vpair} {ypair}")
    cuts = sorted([(pos[v1], 0), (pos[v2], 0), (pos[y1], 1), (pos[y2], 1)])
    labs = [c[1] for c in cuts]
    ok(labs in ([0, 1, 0, 1], [1, 0, 1, 0]),
       f"pair swap not interleaved {seq} {vpair} {ypair}")
    cs = [c[0] for c in cuts]
    segs = [[seq[t % L] for t in range(a, b)]
            for a, b in zip(cs, cs[1:] + [cs[0] + L])]
    return canon(tuple(segs[0] + segs[3] + segs[2] + segs[1]))


def neighbours_typed(seq, edges):
    """All adjacent excursion swaps and pair swaps, with metadata.

    Excursion move: ('exc', v, fa, fb) with fa,fb the first edges of the two
    swapped arcs (fb cyclically after fa).  Pair move: ('pair', (v1,v2),
    (y1,y2)) with forward-consecutive occurrence pairs.  Self-results
    (rotations) are discarded.
    """
    L = len(seq)
    base = canon(seq)
    res = []
    tails = [edges[e][0] for e in seq]
    occ = defaultdict(list)
    for i, v in enumerate(tails):
        occ[v].append(i)
    for v, idxs in occ.items():
        if len(idxs) < 2:
            continue
        arcs = arcs_of(seq, edges, v)
        r = len(arcs)
        for t in range(r):
            fa = arcs[t][0]
            fb = arcs[(t + 1) % r][0]
            ns = list(arcs)
            ns[t], ns[(t + 1) % r] = ns[(t + 1) % r], ns[t]
            out = canon(tuple(e for a in ns for e in a))
            if out != base:
                res.append((('exc', v, fa, fb), out))
    verts = sorted(occ)
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(occ[v]) < 2 or len(occ[w]) < 2:
                continue
            ov, ow = occ[v], occ[w]
            adjv = [(seq[ov[t]], seq[ov[(t + 1) % len(ov)]]) for t in range(len(ov))]
            adjw = [(seq[ow[t]], seq[ow[(t + 1) % len(ow)]]) for t in range(len(ow))]
            for vp in adjv:
                for yp in adjw:
                    pos = positions(seq)
                    cuts = sorted([(pos[vp[0]], 0), (pos[vp[1]], 0),
                                   (pos[yp[0]], 1), (pos[yp[1]], 1)])
                    labs = [c[1] for c in cuts]
                    if labs not in ([0, 1, 0, 1], [1, 0, 1, 0]):
                        continue
                    out = apply_pair_swap(seq, edges, vp, yp)
                    if out != base:
                        res.append((('pair', vp, yp), out))
    return res


def neighbours(seq, edges):
    return {out for _, out in neighbours_typed(seq, edges)}


def reorder_arcs(seq, edges, v, target_firsts):
    """Reorder v-arcs to the given cyclic order by adjacent excursion swaps.

    target_firsts is a cyclic order (list of arc first-edges); it is rotated
    to start with the first arc of seq.  Returns the resulting circuit.
    """
    arcs = arcs_of(seq, edges, v)
    cur = [a[0] for a in arcs]
    k = target_firsts.index(cur[0])
    target = target_firsts[k:] + target_firsts[:k]
    ok(sorted(target) == sorted(cur), f"reorder target mismatch {seq} {v}")
    curseq = tuple(seq)
    for i in range(len(target)):
        j = cur.index(target[i], i)
        while j > i:
            curseq = apply_excursion_swap(curseq, edges, v,
                                          cur[j - 1], cur[j])
            cur[j - 1], cur[j] = cur[j], cur[j - 1]
            j -= 1
    return canon(curseq)


def arc_order_after(seq, edges, v, moved_first, after_first):
    """Cyclic v-arc order of seq with arc moved_first placed after after_first."""
    arcs = arcs_of(seq, edges, v)
    firsts = [a[0] for a in arcs]
    firsts.remove(moved_first)
    firsts.insert(firsts.index(after_first) + 1, moved_first)
    return firsts


# ------------------------------------------------------------------ Lemma Move
def cycle_excursions(seq, edges, target):
    pi = pi_map(seq)
    pit = pi_map(target)
    out = []
    verts = sorted({edges[e][0] for e in seq})
    for v in verts:
        for arc in arcs_of(seq, edges, v):
            if pit[arc[-1]] != pi[arc[-1]]:
                out.append((v, arc))
    return out


def lemma_move_construct(seq, edges, target, counters):
    """Apply the Lemma Move construction for every shortest cycle excursion.

    Asserts the pi-agreement conclusion and the agreement increase.
    """
    pi = pi_map(seq)
    pit = pi_map(target)
    cyc = cycle_excursions(seq, edges, target)
    ok(bool(cyc), f"no cycle excursion for distinct circuits {seq}")
    mn = min(len(a) for _, a in cyc)
    L = len(seq)
    pos = positions(seq)
    for v, E in cyc:
        if len(E) != mn:
            continue
        s = E[0]
        agree0 = agr(seq, target, s)
        clean = all(pit[x] == pi[x] for x in E[:-1])
        if clean:
            e_star = E[-1]
            a_star = pit[e_star]
            arcs = arcs_of(seq, edges, v)
            bstar = None
            for a in arcs:
                if a[0] == a_star:
                    bstar = a_star
            ok(bstar is not None, f"clean: B* not found {seq} {E}")
            order = arc_order_after(seq, edges, v, bstar, E[0])
            # place B* immediately after E: move bstar to follow arc E[0]
            seq1 = reorder_arcs(seq, edges, v, order)
            ok(pi_map(seq1)[e_star] == a_star,
               f"clean pi agreement failed {seq} {target} {E}")
            ok(agr(seq1, target, s) > agree0,
               f"clean agr increase failed {seq} {target} {E}")
            counters['clean'] += 1
        else:
            pin = None
            for x in E:
                if pit[x] != pi[x]:
                    pin = x
                    break
            ok(pin is not None and pin != E[-1],
               f"unclean pin invalid {seq} {E}")
            w = edges[pin][1]
            f = pi[pin]
            g = pit[pin]
            # previous w-tail before f in seq (cyclically)
            i = pos[f]
            wprev = None
            for q in range(1, L + 1):
                cand = seq[(i - q) % L]
                if edges[cand][0] == w:
                    wprev = cand
                    break
            ok(wprev is not None, f"wprev not found {seq} {pin}")
            if g != wprev:
                arcs_w = arcs_of(seq, edges, w)
                fw_last_arc = None
                eg_first = None
                for a in arcs_w:
                    if a[-1] == pin:
                        fw_last_arc = a[0]
                    if a[0] == g:
                        eg_first = a[0]
                ok(fw_last_arc is not None and eg_first is not None,
                   f"unclean Fw/Eg not found {seq} {E}")
                order = arc_order_after(seq, edges, w, eg_first, fw_last_arc)
                seq1 = reorder_arcs(seq, edges, w, order)
                ok(pi_map(seq1)[pin] == g,
                   f"unclean pi agreement failed {seq} {target} {E}")
                ok(agr(seq1, target, s) > agree0,
                   f"unclean agr increase failed {seq} {target} {E}")
                counters['unclean-bubble'] += 1
            else:
                vend = pi[E[-1]]
                seq1 = apply_pair_swap(seq, edges, (s, vend), (wprev, f))
                ok(pi_map(seq1)[pin] == g,
                   f"pair pi agreement failed {seq} {target} {E}")
                ok(agr(seq1, target, s) > agree0,
                   f"pair agr increase failed {seq} {target} {E}")
                counters['unclean-pair'] += 1


# ------------------------------------------------------------------ contraction
def contract(edges, e, f):
    old = [i for i in range(len(edges)) if i not in (e, f)]
    ne = [edges[i] for i in old] + [(edges[e][0], edges[f][1])]
    return ne, len(ne) - 1, old


def lift_seq(c2, e, f, Eidx, old):
    seq = []
    for x in c2:
        if x == Eidx:
            seq.extend([e, f])
        else:
            seq.append(old[x])
    return canon(tuple(seq))


def proj_seq(c, e, f, Eidx, old):
    rev = {o: i for i, o in enumerate(old)}
    pos = positions(c)[e]
    rot = [c[(pos + q) % len(c)] for q in range(len(c))]
    out = []
    j = 0
    while j < len(rot):
        if rot[j] == e:
            out.append(Eidx)
            j += 2
        else:
            out.append(rev[rot[j]])
            j += 1
    return canon(tuple(out))


def segments_of_pair(c2, ne, vp, yp):
    """Segments S0..S3 in cyclic order starting at vp[0]; returns (segs, cuts)."""
    pos = positions(c2)
    L = len(c2)
    order = [(pos[vp[0]], 'v'), (pos[yp[0]], 'y'),
             (pos[vp[1]], 'v'), (pos[yp[1]], 'y')]
    # cyclic order starting at vp[0], with positions unwrapped from there
    start = pos[vp[0]]
    cyc = sorted((p, t) for p, t in order)
    cutpos = [p for p, _ in cyc]
    k = cutpos.index(start)
    cyc = cyc[k:] + cyc[:k]
    ok([t for _, t in cyc] == ['v', 'y', 'v', 'y'],
       f"segments_of_pair tags not interleaved {c2} {vp} {yp}")
    cs = [p if p >= start else p + L for p, _ in cyc]
    segs = [[c2[t % L] for t in range(a, b)]
            for a, b in zip(cs, cs[1:] + [cs[0] + L])]
    return segs, cyc


def lift_move(cl, c2, move, target, edges, ne, e, f, Eidx, old, counters):
    """Construct the lift of one G' move, following the proof. Returns seq."""
    u = edges[e][0]
    v = edges[e][1]
    w = edges[f][1]
    rev = {o: i for i, o in enumerate(old)}

    def map_first(first_g2, x):
        # first edge of an x-arc in G' -> first edge of corresponding x-arc in G
        if first_g2 == Eidx:
            ok(x == u, f"arc first Eidx at unexpected vertex {x}")
            return e
        return old[first_g2]

    if move[0] == 'exc':
        _, x, fa, fb = move
        if x != v:
            counters['exc-other'] += 1
            return apply_excursion_swap(cl, edges, x,
                                        map_first(fa, x), map_first(fb, x))
        # x == v in G'
        arcs2 = arcs_of(c2, ne, v)
        merged_idx = None
        for i, a in enumerate(arcs2):
            if Eidx in a:
                merged_idx = i
        ok(merged_idx is not None, "merged arc not found")
        merged_first = arcs2[merged_idx][0]
        arcsC = arcs_of(cl, edges, v)
        # P = arc of C ending with e; F = arc starting with f
        Pfirst = None
        for a in arcsC:
            if a[-1] == e:
                Pfirst = a[0]
        Ffirst = f
        if fa != merged_first and fb != merged_first:
            counters['exc-v-nonmerged'] += 1
            return apply_excursion_swap(cl, edges, v, old[fa], old[fb])
        counters['exc-v-merged'] += 1
        other = fb if fa == merged_first else fa
        # other is an old edge label in G' (first of X); in G same label
        Xfirst = old[other]
        r2 = len(arcs2)
        mx = None
        for i, a in enumerate(arcs2):
            if a[0] == other:
                mx = i
        ok(mx is not None, "X arc not found")
        if mx == (merged_idx + 1) % r2:
            # order in G: P, F, X -> swap F,X then P,X
            s1 = apply_excursion_swap(cl, edges, v, Ffirst, Xfirst)
            return apply_excursion_swap(s1, edges, v, Pfirst, Xfirst)
        else:
            ok(mx == (merged_idx - 1) % r2, "PF/X not adjacent in G'")
            # order in G: X, P, F -> swap X,P then X,F
            s1 = apply_excursion_swap(cl, edges, v, Xfirst, Pfirst)
            return apply_excursion_swap(s1, edges, v, Xfirst, Ffirst)

    # pair move
    _, vp, yp = move
    x = edges[vp[0]][0] if False else ne[vp[0]][0]
    yv = ne[yp[0]][0]

    def map_cut(edge_g2):
        if edge_g2 == Eidx:
            return e
        return old[edge_g2]

    if v not in (x, yv):
        counters['pair-other'] += 1
        vp_g = (map_cut(vp[0]), map_cut(vp[1]))
        yp_g = (map_cut(yp[0]), map_cut(yp[1]))
        return apply_pair_swap(cl, edges, vp_g, yp_g)

    # pair at (v, y)
    y = yv if x == v else x
    if x != v:
        vp, yp = yp, vp
    # now vp is the v-pair (in G' labels), yp the y-pair
    segs, cyc = segments_of_pair(c2, ne, vp, yp)
    seg_of_E = None
    for i, sg in enumerate(segs):
        if Eidx in sg:
            seg_of_E = i
    yp_g = (map_cut(yp[0]), map_cut(yp[1]))
    if seg_of_E in (2, 3):
        counters['pair-v-outside'] += 1
        vp_g = (map_cut(vp[0]), map_cut(vp[1]))
        return apply_pair_swap(cl, edges, vp_g, yp_g)
    # Step A: pair swap in G through f (resp. e), then bubble at v (Step B)
    if seg_of_E == 0:
        counters['pair-v-S0'] += 1
        chosen = (f, map_cut(vp[1]))
    else:
        # E in S1 forces u != v: if u == v then Eidx is a v-tail lying in
        # the interior of the v-forward arc v1->v2 (S0+S1), contradicting
        # consecutiveness of vp in G'.
        ok(u != v, f"E in S1 with u=v impossible {edges} e={e} f={f}")
        counters['pair-v-S1'] += 1
        chosen = (map_cut(vp[0]), f)
    R = apply_pair_swap(cl, edges, chosen, yp_g)
    # Step B preconditions: same pairings outside v, same v-arcs
    piR = pi_map(R)
    piT = pi_map(target)
    for edge in range(len(edges)):
        if edges[edge][1] != v:
            ok(piR[edge] == piT[edge],
               f"Step B pairing mismatch outside v {edges} e={e} f={f}")
    arcsR = {tuple(a) for a in arcs_of(R, edges, v)}
    arcsT = {tuple(a) for a in arcs_of(target, edges, v)}
    ok(arcsR == arcsT, f"Step B arc sets differ {edges} e={e} f={f}")
    target_order = [a[0] for a in arcs_of(target, edges, v)]
    return reorder_arcs(R, edges, v, target_order)


def check_lift_for_graph(edges, circuits, counters):
    L = len(edges)
    if L < 3:
        return
    by_pair = defaultdict(set)
    for c in circuits:
        sm = pi_map(c)
        for e in range(L):
            f = sm[e]
            if e != f and edges[e][1] == edges[f][0]:
                by_pair[(e, f)].add(c)
    for (e, f), good in sorted(by_pair.items()):
        ne, Eidx, old = contract(edges, e, f)
        C2 = all_circuits(ne)
        img = {lift_seq(c2, e, f, Eidx, old) for c2 in C2}
        ok(img == good, f"contraction bijection fails {edges} e={e} f={f}")
        proj_img = {proj_seq(c, e, f, Eidx, old) for c in good}
        ok(proj_img == C2, f"projection not onto {edges} e={e} f={f}")
        counters['pairs'] += 1
        # adjacency in G' via typed neighbours, cached
        for c2 in C2:
            cl = lift_seq(c2, e, f, Eidx, old)
            for move, out2 in neighbours_typed(c2, ne):
                target = lift_seq(out2, e, f, Eidx, old)
                got = lift_move(cl, c2, move, target, edges, ne, e, f,
                                Eidx, old, counters)
                ok(got == target,
                   f"lift lands wrong {edges} e={e} f={f} move={move}")
                counters['moves'] += 1


def check_connected(edges, circuits):
    if not circuits:
        return
    start = next(iter(circuits))
    seen = {start}
    dq = deque([start])
    while dq:
        x = dq.popleft()
        for y in neighbours(x, edges):
            if y not in seen:
                seen.add(y)
                dq.append(y)
    ok(seen == circuits, f"swap graph disconnected {edges}")


# ------------------------------------------------------------------ targeted
def targeted_graphs():
    graphs = []
    # AABABB instance built from the word (vertices = 2-mers AA,AB,BA,BB)
    word = "AABABB"
    code = {'A': 0, 'B': 1}
    def mer2(s):
        return code[s[0]] * 2 + code[s[1]]
    edges = []
    for i in range(6):
        a = word[i % 6] + word[(i + 1) % 6]
        b = word[(i + 1) % 6] + word[(i + 2) % 6]
        edges.append((mer2(a), mer2(b)))
    graphs.append(('AABABB', edges))
    graphs.append(('bouquet5', [(0, 0)] * 5))
    graphs.append(('two-vertex-loops',
                   [(0, 0)] * 2 + [(0, 1)] * 2 + [(1, 0)] * 2 + [(1, 1)] * 2))
    graphs.append(('degenerate-lift-example',
                   [(0, 1), (0, 1), (1, 0), (1, 0), (1, 1), (1, 1)]))
    # K3 doubled and K3 with two loops at each vertex
    k3 = []
    for a in range(3):
        for b in range(3):
            if a != b:
                k3.extend([(a, b)] * 2)
    graphs.append(('K3-doubled', k3))
    k3l = []
    for a in range(3):
        for b in range(3):
            if a != b:
                k3l.append((a, b))
        k3l.extend([(a, a)] * 2)
    graphs.append(('K3-loops', k3l))
    # theta: three internally disjoint 0->1 paths and three 1->0 edges
    theta = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1),
             (1, 0), (1, 0), (1, 0)]
    graphs.append(('theta', theta))
    # doubled figure-eight: bouquets at 0 of two doubled digons
    graphs.append(('figure-eight-doubled',
                   [(0, 1), (1, 0), (0, 1), (1, 0),
                    (0, 2), (2, 0), (0, 2), (2, 0)]))
    # bridge between two blobs
    graphs.append(('bridge', [(0, 1), (1, 0), (2, 3), (3, 2),
                              (1, 2), (2, 1)]))
    return graphs


def check_AABABB():
    name, edges = targeted_graphs()[0]
    circuits = all_circuits(edges)
    ok(len(circuits) == 2, f"AABABB circuit count {len(circuits)}")
    # D = word order labels 0..5; D' = AABBAB lift by matching 3-mers
    word = "AABABB"
    word2 = "AABBAB"
    def mers(w):
        return [w[i % 6] + w[(i + 1) % 6] + w[(i + 2) % 6] for i in range(6)]
    m1 = mers(word)
    lab = {m: i for i, m in enumerate(m1)}
    D = canon(tuple(range(6)))
    Dp = canon(tuple(lab[m] for m in mers(word2)))
    counters = defaultdict(int)
    lemma_move_construct(D, edges, Dp, counters)
    ok(counters['unclean-pair'] >= 1,
       "AABABB pair subcase not exercised")
    check_connected(edges, circuits)
    return counters


# ------------------------------------------------------------------ main
def main():
    counters = defaultdict(int)
    move_counters = defaultdict(int)

    # [A] AABABB instance
    c = check_AABABB()
    print("[ok] [A] AABABB: Lemma Move pair subcase, pi agreement, connected")

    # [M] Lemma Move on census graphs with <= 120 circuits (+ targeted small)
    ranges = [(1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)]
    if QUICK:
        ranges = [(1, 4, 6), (2, 3, 8)]
    census = []
    for (nv, mm, me) in ranges:
        for edges in all_multigraphs(nv, mm, me):
            census.append(edges)
    npairs = 0
    for edges in census:
        circuits = sorted(all_circuits(edges))
        if len(circuits) > 120:
            continue
        for D in circuits:
            for Dp in circuits:
                if D != Dp:
                    lemma_move_construct(D, edges, Dp, counters)
                    npairs += 1
    print(f"[ok] [M] Lemma Move pi-form on {npairs} ordered pairs "
          f"(clean={counters['clean']}, unclean-bubble={counters['unclean-bubble']}, "
          f"unclean-pair={counters['unclean-pair']})")

    # targeted graphs (small ones also get Lemma Move all-pairs)
    for name, edges in targeted_graphs():
        circuits = sorted(all_circuits(edges))
        check_connected(edges, set(circuits))
        if len(circuits) <= 120:
            for D in circuits:
                for Dp in circuits:
                    if D != Dp:
                        lemma_move_construct(D, edges, Dp, counters)
                        npairs += 1

    # [B] connectivity on census
    ncirc = 0
    for edges in census:
        circuits = all_circuits(edges)
        ncirc += len(circuits)
        check_connected(edges, circuits)
    print(f"[ok] [B] swap graph connected on census ({len(census)} graphs, "
          f"{ncirc} circuits), and on targeted families")

    # [C] constructive contraction lift on census + targeted
    lift_counters = defaultdict(int)
    for edges in census:
        circuits = all_circuits(edges)
        check_lift_for_graph(edges, circuits, lift_counters)
    for name, edges in targeted_graphs():
        circuits = all_circuits(edges)
        check_lift_for_graph(edges, circuits, lift_counters)
    print(f"[ok] [C] contraction lift constructive on census+targeted: "
          f"pairs={lift_counters['pairs']}, moves={lift_counters['moves']}, "
          f"exc-other={lift_counters['exc-other']}, "
          f"exc-v-nonmerged={lift_counters['exc-v-nonmerged']}, "
          f"exc-v-merged={lift_counters['exc-v-merged']}, "
          f"pair-other={lift_counters['pair-other']}, "
          f"pair-v-outside={lift_counters['pair-v-outside']}, "
          f"pair-v-S0={lift_counters['pair-v-S0']}, "
          f"pair-v-S1={lift_counters['pair-v-S1']}")

    print(f"OK: all x10-euler-conn2 checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
