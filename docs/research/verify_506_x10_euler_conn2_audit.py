#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-euler-conn2-audit-506.md.

Standard library only; integers only; deterministic; no floating point in any
decision or printed value.

It is an independent re-check (different circuit enumeration: depth-first
edge sequences from a fixed edge, instead of the audited verifier's
transition-system enumeration) of:

  [T]  the statement match: Theorem C of x10-euler-conn2-506.md against
       (H_conn) as printed in x10-euler-506.md and as Theorem U consumes it
       (a swap *path*), plus the exact anchors of the six Section 5 edits;
  [B]  connectivity of the labelled swap graph on the census and (with
       --extended) on the exhaustive ranges used by the earlier (H_conn)
       audit: 2 vertices mult<=4 edges<=9, 3 vertices mult<=3 edges<=11,
       4 vertices mult<=2 edges<=9, 5 vertices mult<=1 edges<=10;
  [L]  Lemma Move in pi-form: for every ordered pair of circuits and every
       shortest cycle excursion, the proof's construction (clean bubble,
       unclean bubble, or pair swap when g = wprev) reaches pi-agreement at
       last(E) resp. pin and strictly increases the agreement from first(E);
  [C]  the contraction bijection of Lemma 2.1 and the Lift Lemma
       constructively: every typed move of G' is lifted exactly as in
       Section 3 (one step, the two-step merged-arc rotation at v, or
       Step A pair swap through f followed by Step B bubbling at v), with
       the Step A/Step B checks (pairings outside v, equal v-arc sets) and
       the asserted vacuity E in S1 => u != v;
  [K]  base cases and the small degenerate graph named in Section 7 of the
       note.

Finite checks are evidence only; the proof is the note's Sections 1--4.
"""
import itertools
import sys
from collections import defaultdict, deque
from pathlib import Path

CHECKS = 0
QUICK = "--quick" in sys.argv
EXTENDED = "--extended" in sys.argv


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# --------------------------------------------------------------- basic graph
def balanced_connected(edges):
    """Balanced at every vertex and weakly connected on the support."""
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
            edges.extend([(a, b)] * c)
        if balanced_connected(edges):
            yield edges


# ------------------------------------------------------------- circuits
def canon(seq):
    n = len(seq)
    best = None
    for r in range(n):
        t = seq[r:] + seq[:r]
        if best is None or t < best:
            best = t
    return best


class Cap(Exception):
    pass


def circuits_dfs(edges, cap=None):
    """Labelled Eulerian circuits (rotation classes) by DFS from edge 0.

    A circuit is a cyclic sequence of all labelled copies; every class has
    exactly one linear representative starting with edge 0, so the DFS
    enumerates each class once.  Raises Cap if more than `cap` classes occur.
    """
    n = len(edges)
    if n == 0:
        return set()
    heads = [h for _, h in edges]
    outs = defaultdict(list)
    for i, (t, _) in enumerate(edges):
        outs[t].append(i)
    res = set()
    used = [False] * n
    seq = [0]
    used[0] = True

    def dfs(last, depth):
        if cap is not None and len(res) > cap:
            raise Cap
        if depth == n:
            if heads[last] == edges[0][0]:
                res.add(canon(tuple(seq)))
            return
        for j in outs[heads[last]]:
            if not used[j]:
                used[j] = True
                seq.append(j)
                dfs(j, depth + 1)
                seq.pop()
                used[j] = False

    dfs(0, 1)
    return res


def pi_map(seq):
    L = len(seq)
    return {seq[i]: seq[(i + 1) % L] for i in range(L)}


def arcs_of(seq, edges, v):
    """v-arcs of the cyclic sequence, in cyclic order from the first v-tail."""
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


def apply_excursion_swap(seq, edges, v, fa, fb):
    """Swap the two v-arcs whose first edges are fa, fb (must be adjacent)."""
    arcs = arcs_of(seq, edges, v)
    firsts = [a[0] for a in arcs]
    ia, ib = firsts.index(fa), firsts.index(fb)
    r = len(arcs)
    ok((ib - ia) % r == 1 or (ia - ib) % r == 1,
       f"excursion swap not adjacent: {seq} {v} {fa} {fb}")
    arcs[ia], arcs[ib] = arcs[ib], arcs[ia]
    return canon(tuple(e for a in arcs for e in a))


def forward_between(seq, p, q):
    L = len(seq)
    out = []
    i = (p + 1) % L
    while i != q:
        out.append(i)
        i = (i + 1) % L
    return out


def apply_pair_swap(seq, edges, vpair, ypair):
    """Adjacent pair swap, cuts (v1,y1,v2,y2) in cyclic order: S0 S3 S2 S1."""
    v1, v2 = vpair
    y1, y2 = ypair
    vv, ww = edges[v1][0], edges[y1][0]
    ok(edges[v2][0] == vv and edges[y2][0] == ww and vv != ww,
       f"pair swap vertex mismatch {seq} {vpair} {ypair}")
    pos = positions(seq)
    L = len(seq)
    for a, b, x in ((v1, v2, vv), (y1, y2, ww)):
        for i in forward_between(seq, pos[a], pos[b]):
            ok(edges[seq[i]][0] != x,
               f"pair swap pair not forward-consecutive {seq} {vpair} {ypair}")
    cuts = sorted([(pos[v1], 0), (pos[v2], 0),
                   (pos[y1], 1), (pos[y2], 1)])
    labs = [c[1] for c in cuts]
    ok(labs in ([0, 1, 0, 1], [1, 0, 1, 0]),
       f"pair swap not interleaved {seq} {vpair} {ypair}")
    cs = [c[0] for c in cuts]
    segs = [[seq[t % L] for t in range(a, b)]
            for a, b in zip(cs, cs[1:] + [cs[0] + L])]
    return canon(tuple(segs[0] + segs[3] + segs[2] + segs[1]))


def neighbours_typed(seq, edges):
    """All non-trivial adjacent excursion / pair swaps, typed."""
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
            fa, fb = arcs[t][0], arcs[(t + 1) % r][0]
            lst = list(arcs)
            lst[t], lst[(t + 1) % r] = lst[(t + 1) % r], lst[t]
            out = canon(tuple(e for a in lst for e in a))
            if out != base:
                res.append((('exc', v, fa, fb), out))
    verts = sorted(occ)
    for ai in range(len(verts)):
        for bi in range(ai + 1, len(verts)):
            v, w = verts[ai], verts[bi]
            if len(occ[v]) < 2 or len(occ[w]) < 2:
                continue
            ov, ow = occ[v], occ[w]
            adjv = [(seq[ov[t]], seq[ov[(t + 1) % len(ov)]])
                    for t in range(len(ov))]
            adjw = [(seq[ow[t]], seq[ow[(t + 1) % len(ow)]])
                    for t in range(len(ow))]
            for vp in adjv:
                for yp in adjw:
                    pos = positions(seq)
                    cuts = sorted([(pos[vp[0]], 0), (pos[vp[1]], 0),
                                   (pos[yp[0]], 1), (pos[yp[1]], 1)])
                    if [c[1] for c in cuts] not in ([0, 1, 0, 1],
                                                   [1, 0, 1, 0]):
                        continue
                    out = apply_pair_swap(seq, edges, vp, yp)
                    if out != base:
                        res.append((('pair', vp, yp), out))
    return res


def neighbours(seq, edges):
    return {out for _, out in neighbours_typed(seq, edges)}


def connected(edges, circuits):
    if not circuits:
        return True
    start = next(iter(circuits))
    seen = {start}
    dq = deque([start])
    while dq:
        x = dq.popleft()
        for y in neighbours(x, edges):
            if y not in seen:
                seen.add(y)
                dq.append(y)
    return seen == circuits


# ------------------------------------------------------------- list helpers
def agr(seq, target, s):
    L = len(seq)
    ps, pt = positions(seq)[s], positions(target)[s]
    n = 0
    while n < L and seq[(ps + n) % L] == target[(pt + n) % L]:
        n += 1
    return n


def reorder_arcs(seq, edges, v, target_firsts):
    """Reorder v-arcs to target cyclic order by adjacent excursion swaps."""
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
    firsts = [a[0] for a in arcs_of(seq, edges, v)]
    firsts.remove(moved_first)
    firsts.insert(firsts.index(after_first) + 1, moved_first)
    return firsts


# ------------------------------------------------------------- Lemma Move
def cycle_excursions(seq, edges, target):
    pi, pit = pi_map(seq), pi_map(target)
    out = []
    for v in sorted({edges[e][0] for e in seq}):
        for arc in arcs_of(seq, edges, v):
            if pit[arc[-1]] != pi[arc[-1]]:
                out.append((v, arc))
    return out


def lemma_move_check(seq, edges, target, counters):
    pi, pit = pi_map(seq), pi_map(target)
    cyc = cycle_excursions(seq, edges, target)
    ok(bool(cyc), f"no cycle excursion {seq} {target}")
    mn = min(len(a) for _, a in cyc)
    L = len(seq)
    pos = positions(seq)
    for v, E in cyc:
        if len(E) != mn:
            continue
        s = E[0]
        a0 = agr(seq, target, s)
        clean = all(pit[x] == pi[x] for x in E[:-1])
        if clean:
            e_star = E[-1]
            a_star = pit[e_star]
            firsts = [a[0] for a in arcs_of(seq, edges, v)]
            ok(a_star in firsts, f"clean B* missing {seq} {E}")
            seq1 = reorder_arcs(seq, edges, v,
                                arc_order_after(seq, edges, v, a_star, s))
            ok(pi_map(seq1)[e_star] == a_star,
               f"clean pi agreement {seq} {target} {E}")
            ok(agr(seq1, target, s) > a0, f"clean agr {seq} {target} {E}")
            counters['clean'] += 1
        else:
            pin = next(x for x in E if pit[x] != pi[x])
            ok(pin != E[-1], f"unclean pin is last {seq} {E}")
            w, f, g = edges[pin][1], pi[pin], pit[pin]
            ok(w != v, f"unclean w = v {seq} {E}")
            i = pos[f]
            wprev = None
            for q in range(1, L + 1):
                cand = seq[(i - q) % L]
                if edges[cand][0] == w:
                    wprev = cand
                    break
            ok(wprev is not None, f"wprev missing {seq} {E}")
            ok(wprev not in E, f"wprev inside E {seq} {E}")
            if g != wprev:
                arcs_w = arcs_of(seq, edges, w)
                fw = next(a[0] for a in arcs_w if a[-1] == pin)
                eg = next(a[0] for a in arcs_w if a[0] == g)
                ok(eg != fw, f"Eg = Fw {seq} {E}")
                seq1 = reorder_arcs(seq, edges, w,
                                    arc_order_after(seq, edges, w, eg, fw))
                ok(pi_map(seq1)[pin] == g,
                   f"unclean pi agreement {seq} {target} {E}")
                ok(agr(seq1, target, s) > a0,
                   f"unclean agr {seq} {target} {E}")
                counters['unclean-bubble'] += 1
            else:
                vend = pi[E[-1]]
                seq1 = apply_pair_swap(seq, edges, (s, vend), (wprev, f))
                ok(pi_map(seq1)[pin] == g,
                   f"pair pi agreement {seq} {target} {E}")
                ok(agr(seq1, target, s) > a0,
                   f"pair agr {seq} {target} {E}")
                counters['unclean-pair'] += 1


# ------------------------------------------------------------- contraction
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


def pair_segments(c2, ne, vp, yp):
    """Segments S0..S3 (half-open, cyclic from vp[0]) and the cuts."""
    pos = positions(c2)
    L = len(c2)
    start = pos[vp[0]]
    order = sorted([(pos[vp[0]], 0), (pos[yp[0]], 1),
                    (pos[vp[1]], 0), (pos[yp[1]], 1)])
    cutpos = [p for p, _ in order]
    k = cutpos.index(start)
    order = order[k:] + order[:k]
    ok([t for _, t in order] == [0, 1, 0, 1],
       f"segments not interleaved {c2} {vp} {yp}")
    cs = [p if p >= start else p + L for p, _ in order]
    segs = [[c2[t % L] for t in range(a, b)]
            for a, b in zip(cs, cs[1:] + [cs[0] + L])]
    return segs


def lift_move_check(cl, c2, move, target, edges, ne, e, f, Eidx, old,
                    counters):
    u, v, w = edges[e][0], edges[e][1], edges[f][1]

    def map_first(first_g2, x):
        if first_g2 == Eidx:
            ok(x == u, f"arc first Eidx at unexpected vertex {x}")
            return e
        return old[first_g2]

    def map_cut(edge_g2):
        return e if edge_g2 == Eidx else old[edge_g2]

    if move[0] == 'exc':
        _, x, fa, fb = move
        if x != v:
            counters['exc-other'] += 1
            return apply_excursion_swap(cl, edges, x, map_first(fa, x),
                                        map_first(fb, x))
        arcs2 = arcs_of(c2, ne, v)
        merged = next(i for i, a in enumerate(arcs2) if Eidx in a)
        merged_first = arcs2[merged][0]
        arcsC = arcs_of(cl, edges, v)
        pfirst = next(a[0] for a in arcsC if a[-1] == e)
        ffirst = f
        if fa != merged_first and fb != merged_first:
            counters['exc-v-nonmerged'] += 1
            return apply_excursion_swap(cl, edges, v, old[fa], old[fb])
        counters['exc-v-merged'] += 1
        other = fb if fa == merged_first else fa
        xfirst = old[other]
        r2 = len(arcs2)
        mx = next(i for i, a in enumerate(arcs2) if a[0] == other)
        if mx == (merged + 1) % r2:
            s1 = apply_excursion_swap(cl, edges, v, ffirst, xfirst)
            return apply_excursion_swap(s1, edges, v, pfirst, xfirst)
        ok(mx == (merged - 1) % r2, "merged/X not adjacent")
        s1 = apply_excursion_swap(cl, edges, v, xfirst, pfirst)
        return apply_excursion_swap(s1, edges, v, xfirst, ffirst)

    # pair move
    _, vp, yp = move
    x = ne[vp[0]][0]
    yv = ne[yp[0]][0]
    if v not in (x, yv):
        counters['pair-other'] += 1
        return apply_pair_swap(cl, edges,
                               (map_cut(vp[0]), map_cut(vp[1])),
                               (map_cut(yp[0]), map_cut(yp[1])))
    y = yv if x == v else x
    if x != v:
        vp, yp = yp, vp
    segs = pair_segments(c2, ne, vp, yp)
    segE = next(i for i, sg in enumerate(segs) if Eidx in sg)
    yp_g = (map_cut(yp[0]), map_cut(yp[1]))
    if segE in (2, 3):
        counters['pair-v-outside'] += 1
        return apply_pair_swap(cl, edges,
                               (map_cut(vp[0]), map_cut(vp[1])), yp_g)
    if segE == 0:
        counters['pair-v-S0'] += 1
        chosen = (f, map_cut(vp[1]))
    else:
        ok(u != v, f"vacuity: E in S1 with u = v {edges} {e} {f}")
        counters['pair-v-S1'] += 1
        chosen = (map_cut(vp[0]), f)
    R = apply_pair_swap(cl, edges, chosen, yp_g)
    # Step B preconditions and the claim outside v.
    piR, piT = pi_map(R), pi_map(target)
    for edge in range(len(edges)):
        if edges[edge][1] != v:
            ok(piR[edge] == piT[edge],
               f"Step B pairing outside v {edges} {e} {f}")
    arcsR = {tuple(a) for a in arcs_of(R, edges, v)}
    arcsT = {tuple(a) for a in arcs_of(target, edges, v)}
    ok(arcsR == arcsT, f"Step B v-arc sets differ {edges} {e} {f}")
    # Step B: Lemma B in action (bubble to the target order).
    final = reorder_arcs(R, edges, v, [a[0] for a in arcs_of(target, edges, v)])
    return final


def lift_all_for_graph(edges, circuits, counters, cap=60):
    L = len(edges)
    if L < 3:
        return
    by_pair = defaultdict(set)
    for c in circuits:
        sm = pi_map(c)
        for e in range(L):
            fp = sm[e]
            if e != fp and edges[e][1] == edges[fp][0]:
                by_pair[(e, fp)].add(c)
    for (e, f), good in sorted(by_pair.items()):
        ne, Eidx, old = contract(edges, e, f)
        # the contracted instance is of the same kind: balanced and weakly
        # connected on its support (Lemma 2.1), with one fewer edge.
        ok(len(ne) == L - 1, "contraction edge count")
        try:
            C2 = circuits_dfs(ne, cap=cap)
        except Cap:
            counters['skipped'] += 1
            continue
        ok({lift_seq(c2, e, f, Eidx, old) for c2 in C2} == good,
           f"contraction bijection {edges} {e} {f}")
        ok({proj_seq(c, e, f, Eidx, old) for c in good} == C2,
           f"contraction projection onto {edges} {e} {f}")
        counters['pairs'] += 1
        for c2 in C2:
            cl = lift_seq(c2, e, f, Eidx, old)
            for move, out2 in neighbours_typed(c2, ne):
                target = lift_seq(out2, e, f, Eidx, old)
                got = lift_move_check(cl, c2, move, target, edges, ne,
                                      e, f, Eidx, old, counters)
                ok(got == target,
                   f"lift lands wrong {edges} e={e} f={f} move={move}")
                counters['moves'] += 1


# ------------------------------------------------------------- text checks
def norm(s):
    return " ".join(s.split())


def text_check():
    here = Path(__file__).resolve().parent
    euler = norm((here / "x10-euler-506.md").read_text())
    conn2 = norm((here / "x10-euler-conn2-506.md").read_text())
    # (H_conn) path form as now recorded in the euler note and as Theorem U
    # uses it.
    ok("The labelled swap graph of every directed Eulerian multigraph "
       "(loops and parallel edges allowed) is connected" in euler,
       "connectivity statement missing in euler note")
    ok("there is a swap path from `C` to that lift" in euler,
       "Theorem U does not invoke a swap path")
    ok("for every labelled circuits `C` and `D'`" in euler,
       "connectivity quantifier missing")
    # Theorem C statement content.
    for phrase in ("labelled swap graph", "adjacent excursion swaps",
                   "adjacent pair swaps", "loops and parallel edges allowed",
                   "is connected"):
        ok(phrase in conn2, f"Theorem C phrase missing: {phrase}")
    # Post-edit anchors for the six Section 5 edits in x10-euler-506.md.
    anchors = [
        "Theorem U (primitive form) and Theorem E are proved here modulo the recorded imports of Section 1 and the recorded `REFL` reading",
        "**Theorem E (Eulerian enlargement; proved here modulo",
        "**Coverage of `T_16` (proved here, modulo the same reading).**",
        "The branch of Theorem E decodes `E_15 ∩ T_16`",
        "**Theorem U (adjacent-swap criterion, primitive form).**",
        "**Connectivity (proved in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C; audited in [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)).**",
        "By Theorem E, the branch decodes",
        "**Theorem U is unconditional (primitive form).**",
        "**Proved modulo the recorded imports and the `REFL` reading** (Theorem E)",
        "and connectivity of the labelled swap graph (Theorem C of [x10-euler-conn2-506.md](x10-euler-conn2-506.md), Section 2) for Theorems U/E.",
    ]
    for a in anchors:
        ok(euler.count(norm(a)) == 1, f"edit anchor not exactly once: {a}")


# ------------------------------------------------------------- main
def main():
    counters = defaultdict(int)
    lm = defaultdict(int)

    # [T] statement and edit anchors
    text_check()
    print("[ok] [T] (H_conn) path form/use, Theorem C content, six edit anchors")

    # [K] base cases and the degenerate instance
    for edges in ([(0, 0)], [(0, 0), (0, 0)], [(0, 1), (1, 0)]):
        cs = circuits_dfs(edges)
        ok(len(cs) == 1, f"base case circuit count {edges} {cs}")
        ok(connected(edges, cs), f"base case connected {edges}")
    deg = [(0, 1), (0, 1), (1, 0), (1, 0), (1, 1), (1, 1)]
    ok(connected(deg, circuits_dfs(deg)), "degenerate graph disconnected")

    # [B] connectivity on the census
    ranges = [(1, 4, 6), (2, 3, 8), (3, 2, 7), (4, 1, 8)]
    census = []
    for rng in ranges:
        census.extend(all_multigraphs(*rng))
    ncirc = 0
    for edges in census:
        cs = circuits_dfs(edges)
        ncirc += len(cs)
        ok(connected(edges, cs), f"census disconnected {edges}")
    print(f"[ok] [B] connected on census ({len(census)} graphs, {ncirc} circuits)")

    # [L] Lemma Move pi-form, [C] contraction/lift on small census graphs
    for edges in census:
        try:
            cs = circuits_dfs(edges, cap=40)
        except Cap:
            continue
        for D in cs:
            for Dp in cs:
                if D != Dp:
                    lemma_move_check(D, edges, Dp, lm)
        lift_all_for_graph(edges, cs, counters)
    print(f"[ok] [L] Lemma Move pi-form: {sum(lm.values())} instances "
          f"(clean={lm['clean']}, unclean-bubble={lm['unclean-bubble']}, "
          f"unclean-pair={lm['unclean-pair']})")
    print(f"[ok] [C] contraction/lift constructive: pairs={counters['pairs']}, "
          f"moves={counters['moves']}, exc-other={counters['exc-other']}, "
          f"exc-v-nonmerged={counters['exc-v-nonmerged']}, "
          f"exc-v-merged={counters['exc-v-merged']}, "
          f"pair-other={counters['pair-other']}, "
          f"pair-v-outside={counters['pair-v-outside']}, "
          f"pair-v-S0={counters['pair-v-S0']}, "
          f"pair-v-S1={counters['pair-v-S1']}")

    # [B+] exhaustive ranges beyond the census (the earlier audit's ranges)
    if EXTENDED:
        ext = [(2, 4, 9), (3, 3, 11), (4, 2, 9), (5, 1, 10)]
        ng = nc = 0
        for rng in ext:
            for edges in all_multigraphs(*rng):
                cs = circuits_dfs(edges)
                ok(connected(edges, cs),
                   f"extended range disconnected {edges}")
                ng += 1
                nc += len(cs)
        print(f"[ok] [B+] exhaustive beyond census: {ng} graphs, {nc} circuits")

    print(f"OK: all conn2-audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
