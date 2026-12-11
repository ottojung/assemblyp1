#!/usr/bin/env python3
"""Finite exact checks for the middle-band certified-branch note (#506).

Standard library only.  All combinatorial and probabilistic quantities
below are computed with exact integers / Fractions; no floating point is
used.

The script checks:

1. the obstruction family M_k = k M_g - e_v + E (g a truth with a
   simple-cycle spectrum, v a support vertex, e_v its outgoing cycle
   edge, E a short path from v to the head of e_v whose internal
   vertices are outside the support of g) is a balanced connected
   spectrum with a *single* rotation class of Euler spellings, for
   small exact instances, and that every spelling is primitive;
2. the exact total-variation distance between the read laws q_{S_k}
   and q_g is at most 2 |E| / h_k and tends to zero;
3. the coupling arithmetic: h_k >= 4 |E| n 2^t makes the error term
   n * TV at most 2^-t / 2, so a branch complete on g must return a
   verified wrong word on S_k with probability at least 1/4 > 2^-t;
4. under the competitive promise n >= C N* >= c B^4 t / L, a truth of
   length <= B has h^3 <= n/(c t), so the obstruction's h_k >> n
   cannot satisfy the promise;
5. the promise-regime histogram test: if
   TV(q_S, q_g) >= 1 - 2^(1-t), then a 1/4-ball around q_g and a
   1/4-ball around q_S are disjoint.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

MATCH = Fraction(19, 20)
MISMATCH = Fraction(1, 60)


def windows(word, L):
    h = len(word)
    return Counter(
        tuple(word[(x + i) % h] for i in range(L)) for x in range(h)
    )


def canonical(word):
    h = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(h))


def is_primitive(word):
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and all(word[i] == word[i % p] for i in range(h)):
            return False
    return True


def euler_spellings(spectrum, cap=200000):
    """All rotation classes of words with this integer L-spectrum.

    Enumerates Euler circuits at the level of edge *types* (parallel
    edges are indistinguishable), which is exactly the word fibre.
    """
    types = sorted(spectrum)
    out = defaultdict(list)
    for w in types:
        out[w[:-1]].append(w)
    remaining = dict(spectrum)
    total = sum(spectrum.values())
    classes = set()
    steps = 0

    def dfs(vertex, trail):
        nonlocal steps
        steps += 1
        if steps > cap:
            raise AssertionError("Euler enumeration cap exceeded")
        if len(trail) == total:
            word = (tuple(trail[0])
                    + tuple(w[-1] for w in trail[1:]))[:total]
            classes.add(canonical(word))
            return
        for w in out[vertex]:
            if remaining[w] > 0:
                remaining[w] -= 1
                dfs(w[1:], trail + [w])
                remaining[w] += 1

    first = types[0]
    remaining[first] -= 1
    dfs(first[1:], [first])
    remaining[first] += 1
    return classes


def read_law(word, L, alphabet_size=4):
    """Exact q_S as a dict over all (alphabet_size)^L read words."""
    h = len(word)
    q = {}
    for y in product(range(alphabet_size), repeat=L):
        total = Fraction(0)
        for x in range(h):
            term = Fraction(1)
            for i in range(L):
                term *= MATCH if y[i] == word[(x + i) % h] else MISMATCH
            total += term
        q[y] = total / h
    return q


def tv(p, q):
    keys = set(p) | set(q)
    return sum(abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0)))
               for k in keys) / 2


def find_simple_cycle(L, h, alphabet_size, start_after=0):
    """A simple directed cycle of length h in the de Bruijn graph."""
    vertices = list(product(range(alphabet_size), repeat=L - 1))
    adj = {v: [v[1:] + (a,) for a in range(alphabet_size)] for v in vertices}
    counter = 0
    for s in vertices:
        stack = [(s, [s], {s})]
        while stack:
            v, path, visited = stack.pop()
            if len(path) == h:
                if v == s:
                    counter += 1
                    if counter > start_after:
                        return path
                continue
            for u in adj[v]:
                if u == s and len(path) == h - 1:
                    stack.append((u, path + [u], visited))
                elif u not in visited:
                    stack.append((u, path + [u], visited | {u}))
    return None


def path_off_support(L, alphabet_size, support, source, target, max_len=12,
                     forbidden_edges=frozenset()):
    """Shortest path source -> target avoiding support at internal vertices."""
    vertices = list(product(range(alphabet_size), repeat=L - 1))
    adj = {v: [v[1:] + (a,) for a in range(alphabet_size)] for v in vertices}
    queue = [(source, [])]
    seen = {source} if target != source else set()
    while queue:
        v, edges = queue.pop(0)
        if v == target and edges:
            return edges
        if len(edges) >= max_len:
            continue
        for u in adj[v]:
            if u in seen:
                continue
            if u != target and u in support:
                continue
            edge = v + (u[-1],)
            if edge in forbidden_edges:
                continue
            seen.add(u)
            queue.append((u, edges + [edge]))
    return None


def check_family(Mg, hg, v, L, ks):
    """Balanced, connected, singleton, primitive for M_k = k M_g - e_v + E."""
    support = {w[:-1] for w in Mg} | {w[1:] for w in Mg}
    found = None
    for vv in sorted(support):
        evv = next(w for w in Mg if w[:-1] == vv)
        if evv[1:] == vv:
            continue  # the cycle edge is already the loop at vv
        EE = path_off_support(L, 4, support, vv, evv[1:],
                              forbidden_edges=frozenset(Mg))
        if EE is not None and len(EE) >= 2:
            found = (vv, evv, EE)
            break
    assert found is not None
    v, ev, E = found
    classes_seen = []
    for k in ks:
        Mk = Counter({w: k * m for w, m in Mg.items()})
        Mk[ev] -= 1
        if Mk[ev] == 0:
            del Mk[ev]
        for w in E:
            Mk[w] += 1
        hk = sum(Mk.values())
        assert hk == k * hg - 1 + len(E)
        bal = Counter()
        for w, m in Mk.items():
            bal[w[:-1]] += m
            bal[w[1:]] -= m
        assert all(x == 0 for x in bal.values()), (k, bal)
        verts = {w[:-1] for w in Mk} | {w[1:] for w in Mk}
        seen = {next(iter(Mk))[:-1]}
        frontier = list(seen)
        while frontier:
            x = frontier.pop()
            for w in Mk:
                if w[:-1] == x and w[1:] not in seen:
                    seen.add(w[1:])
                    frontier.append(w[1:])
        assert seen == verts
        classes = euler_spellings(Mk)
        assert len(classes) == 1, (k, len(classes))
        assert is_primitive(next(iter(classes)))
        classes_seen.append(Mk)
    return v, ev, E, classes_seen


def main():
    checked = 0

    # ---------- block 1: the obstruction family ----------
    L = 3
    g = None
    for h in range(L + 1, L + 6):
        for word in product(range(4), repeat=h):
            if not is_primitive(word):
                continue
            M = windows(word, L)
            if len(M) != h or len({w[:-1] for w in M}) != h:
                continue
            support = {w[:-1] for w in M} | {w[1:] for w in M}
            ok = False
            for vv in sorted(support):
                evv = next(w for w in M if w[:-1] == vv)
                if evv[1:] == vv:
                    continue
                EE = path_off_support(L, 4, support, vv, evv[1:],
                                      forbidden_edges=frozenset(M))
                if EE is not None and len(EE) >= 2:
                    ok = True
                    break
            if ok:
                g = word
                break
        if g is not None:
            break
    assert g is not None
    Mg = windows(g, L)
    hg = len(g)
    v, ev, E, _ = check_family(Mg, hg, None, L, range(1, 8))
    checked += 1

    # ---------- block 1b: a band instance at L = 9 ----------
    # g is an explicit WinSep truth of length 11 in the middle band
    # [ceil(6L/5), K-1] = [11, 11]; K is computed exactly.
    Lb = 9
    gb = (3, 0, 3, 2, 1, 2, 1, 1, 1, 0, 2)
    Kb = Lb
    while Kb * Kb * 3136 ** Lb < Lb * Lb * 3307 ** Lb:
        Kb += 1
    assert Kb == 12
    hb = len(gb)
    assert (6 * Lb + 4) // 5 <= hb < Kb
    Mb = windows(gb, Lb)
    assert len(Mb) == hb and len({w[:-1] for w in Mb}) == hb
    winb = [w for w in Mb]
    assert all(sum(x != y for x, y in zip(winb[i], winb[j])) >= 3
               for i in range(hb) for j in range(i))
    vb, evb, Eb, _ = check_family(Mb, hb, None, Lb, range(1, 4))
    assert len(Eb) <= 3 * Lb
    checked += 1

    # ---------- block 1c: E with a support segment at the end ----------
    # A: off-support path 00 -> p, then the support segment p -> head(001).
    support = {w[:-1] for w in Mg} | {w[1:] for w in Mg}
    ev = next(w for w in Mg if w[:-1] == (0, 0))
    pvert = (1, 1)
    A = path_off_support(L, 4, support, (0, 0), pvert,
                         forbidden_edges=frozenset(Mg))
    assert A is not None and len(A) >= 1
    # follow the cycle from pvert to the head of ev
    cycle_edges = []
    cur = pvert
    for _ in range(hg):
        w = next(x for x in Mg if x[:-1] == cur)
        cycle_edges.append(w)
        cur = w[1:]
        if cur == ev[1:]:
            break
    assert cur == ev[1:]
    Emix = A + cycle_edges
    for k in range(1, 4):
        Mk = Counter({w: k * m for w, m in Mg.items()})
        Mk[ev] -= 1
        if Mk[ev] == 0:
            del Mk[ev]
        for w in Emix:
            Mk[w] += 1
        assert sum(Mk.values()) == k * hg - 1 + len(Emix)
        assert len(euler_spellings(Mk)) == 1, k
    checked += 1

    # ---------- block 2: exact read-law distance ----------
    qg = read_law(g, L)
    distances = []
    for k in range(1, 6):
        Mk = Counter({w: k * m for w, m in Mg.items()})
        Mk[ev] -= 1
        if Mk[ev] == 0:
            del Mk[ev]
        for w in E:
            Mk[w] += 1
        hk = sum(Mk.values())
        Sk = next(iter(euler_spellings(Mk)))
        qS = read_law(Sk, L)
        d = tv(qS, qg)
        assert d <= Fraction(2 * len(E), hk), (k, d, Fraction(2 * len(E), hk))
        distances.append(d)
        checked += 1
    assert all(distances[i + 1] <= distances[i]
               for i in range(len(distances) - 1))
    assert distances[-1] < distances[0]
    print("TV distances q_Sk vs q_g, k=1..5:",
          ", ".join(str(d) for d in distances))

    # ---------- block 3: coupling arithmetic ----------
    for t in (3, 4, 10):
        for n in (8, 64, 4096):
            ell = len(E)
            hk = 4 * ell * n * 2 ** t
            assert Fraction(n * 2 * ell, hk) <= Fraction(1, 2 ** (t + 1))
            wrong = 1 - Fraction(2, 2 ** t) - Fraction(1, 2 ** (t + 1))
            assert wrong >= Fraction(1, 4)
            assert wrong > Fraction(1, 2 ** t)
            checked += 1

    # ---------- block 4: the promise excludes h >> n ----------
    # n >= C N* >= c B^4 t/L and h <= B give h^4 <= n L/(c t), so
    # h^3 <= (nL/(ct))^{3/4} <= n/(ct) whenever nL/(ct) >= 1 and L <= n/(ct).
    c = Fraction(1, 10)  # any positive constant; only the shape matters
    for Lp in (2, 5, 30):
        for t in (3, 10):
            for n in (10 ** 6, 10 ** 12):
                H = 0
                while Fraction((H + 1) ** 4) <= Fraction(n * Lp, c * t):
                    H += 1
                assert Fraction(H ** 4) <= Fraction(n * Lp, c * t)
                assert (Fraction(H ** 3) <= Fraction(n, c * t)
                        or Lp > Fraction(n, c * t))
                # at the top of the range the coupling error is not small
                assert Fraction(2 * n, max(H, 1)) >= 1  # not small versus 2^-t
                checked += 1

    # ---------- block 5: the promise-regime histogram test ----------
    # If TV(q_S,q_g) >= 1 - 2^(1-t), then a 1/4-ball around q_g and a
    # 1/4-ball around q_S are disjoint: the two radii sum to 1/2.
    for t in range(3, 40):
        gap = 1 - Fraction(2, 2 ** t)
        assert Fraction(1, 4) + Fraction(1, 4) < gap
        checked += 1

    print(f"OK: middle-band certified-branch checks passed ({checked} blocks)")


if __name__ == "__main__":
    main()
