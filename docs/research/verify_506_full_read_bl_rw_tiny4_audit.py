#!/usr/bin/env python3
"""Independent exact audit verifier for the tiny4 all-zero-gap note (#506).

Standard library and fractions.Fraction only; no randomness; no floats in
any decision.  Written independently of the shipped tiny4 verifier: Eulerian
words here are enumerated by excursion sequences at the unique branching
vertex (with an edge-partition check), not by the shipped edge DFS, and the
d=10 / d=11 pair checks are direct all-zero-Delta checks over all
representative pairs, not only the shipped g-alone filter.

Sections:
[MG]  Lemma MG finite ingredients: min-gap counting identity on a word
      census, all-zero <=> same-lag and the MG conclusions on an exhaustive
      small binary pair census, and the coprime divisibility arithmetic.
[FG]  Theorem FG finite ingredients: excursion decompositions (edge
      partition) of a^{d-1}b (d=10..25), a^{d-2}b^2 (d=11..25), a^9bc and
      the d=10 types; the isolation identity C(T)=#{x_i=t}+mult*N_T on
      enumerated words; the gap-subsequence form of C(T;b,b); direct
      all-zero pairs for two FG templates at (3,5).
[D10] d=10 classification: shift graphs for every i and s (gcd cases,
      exact s=3 / s=7 component sets, rotation+renaming canonical forms),
      a ternary word census, the type-B gap/block arithmetic census, and
      finite no-branching period instances.
[D9]  Repaired-tiny2 ingredients tiny4 depends on: window connectivity for
      d<=9, the Eulerian B-word correspondence including d<9 wrapping
      (own Hierholzer), and the L1=1 edge pair outside scope.
[C]   d=10 types at (3,5) and (4,7): excursion-enumerated word counts,
      g-alone survivors, and direct all-zero+E9 representative pairs.
[F]   d=11 patterns: the 28 generated classes (set-equal to the shipped
      recorded list), per-pattern word counts, g-alone survivors and
      direct all-zero representative pairs at (3,5).  Evidence only.
[FEAT] Zero-gap Phi arithmetic and the gamma interval arithmetic.
The all-parameter statements are the proofs in the audited note; finite
checks here are evidence for the listed instances and identities.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd

# ---------------------------------------------------------------- helpers

def windows(w, k):
    n = len(w)
    if n == 0:
        return []
    w2 = tuple(w) * (k // n + 2)
    return [w2[i:i + k] for i in range(n)]

def lag_flat(w, t, A):
    n = len(w)
    out = [0] * (A * A)
    for i in range(n):
        out[w[i] * A + w[(i + t) % n]] += 1
    return tuple(out)

def lag_matrix(w, t, A):
    f = lag_flat(w, t, A)
    return [[f[a * A + b] for b in range(A)] for a in range(A)]

def precompute_lags(w, A, tmax):
    return [None] + [lag_flat(w, t, A) for t in range(1, tmax + 1)]

def shift_inv(w, p):
    n = len(w)
    return all(w[i] == w[(i + p) % n] for i in range(n))

def is_primitive_shift(w):
    return all(not shift_inv(w, p) for p in range(1, len(w)))

def canon_rot(w):
    w = tuple(w)
    return min(w[i:] + w[:i] for i in range(len(w)))

def canon_rot_rename(w, A):
    """Canonical form under rotation and permutation of letters 0..A-1."""
    best = None
    for perm in permutations(range(A)):
        rw = tuple(perm[x] for x in w)
        c = canon_rot(rw)
        if best is None or c < best:
            best = c
    return best

def gaps_cyclic(w, a):
    n = len(w)
    pos = [i for i, ch in enumerate(w) if ch == a]
    if not pos:
        return []
    out = []
    for i in range(len(pos)):
        d = (pos[(i + 1) % len(pos)] - pos[i]) % n
        out.append(d if d else n)
    return out

def e9_pair(g, S):
    L, h = len(g), len(S)
    cg, cs = Counter(windows(g, 9)), Counter(windows(S, 9))
    return all(Fraction(cg.get(x, 0), L) == Fraction(cs.get(x, 0), h)
               for x in set(cg) | set(cs))

def allzero_direct(g, S, A):
    L, h = len(g), len(S)
    g0 = h - L
    gm = precompute_lags(g, A, L - 1)
    sm = precompute_lags(S, A, h - 1)
    return allzero_with(gm, sm, L, h, g0, A)

def allzero_with(gm, sm, L, h, g0, A):
    for s in range(1, L):
        mg, ms = gm[s], sm[g0 + s]
        for x in range(A * A):
            if L * ms[x] != h * mg[x]:
                return False
    return True

def same_lag(g, S, A):
    L, h = len(g), len(S)
    gm = precompute_lags(g, A, L - 1)
    sm = precompute_lags(S, A, L - 1)
    for t in range(1, L):
        for x in range(A * A):
            if Fraction(gm[t][x], L) != Fraction(sm[t][x], h):
                return False
    return True

def pair_matches(gwords, swords, L1, h1, d, A):
    """Direct all-zero representative pairs (lag matrices precomputed)."""
    L, h, g0 = d * L1, d * h1, d * (h1 - L1)
    gm = [(w, precompute_lags(w, A, L - 1)) for w in gwords]
    sm = [(w, precompute_lags(w, A, h - 1)) for w in swords]
    out = []
    for g, gmat in gm:
        for S, smat in sm:
            if allzero_with(gmat, smat, L, h, g0, A) and e9_pair(g, S):
                out.append((g, S))
    return out

# ------------------------------------------------------- template / excursions

def template_edges(B):
    return Counter(windows(B, 9))

def branch_vertices(B):
    cnt = template_edges(B)
    out = defaultdict(set)
    verts = set()
    for e in cnt:
        out[e[:8]].add(e)
        verts.add(e[:8])
        verts.add(e[1:])
    return [v for v in verts if len(out.get(v, ())) > 1], cnt, out

def excursions2(B):
    """Excursions at the unique out-branching vertex.  Asserts exactly two
    excursion types and the edge-partition identity
    sum_i mu_i * (edges of excursion i) == template 9-mer counts."""
    branch, cnt, out = branch_vertices(B)
    assert len(branch) == 1, (B, branch)
    v = branch[0]
    assert len(out[v]) == 2
    succ = {}
    for vert, es in out.items():
        if len(es) == 1:
            succ[vert] = next(iter(es))
    result = []
    tot = Counter()
    for e0 in sorted(out[v]):
        path = [e0]
        cur = e0[1:]
        while cur != v:
            assert cur in succ, (B, cur)
            e = succ[cur]
            path.append(e)
            cur = e[1:]
            assert len(path) <= len(B) + 1, (B, path)
        verts = [v] + [e[1:] for e in path[:-1]]
        seg = tuple(x[0] for x in verts)
        assert len(seg) == len(path)
        mu = cnt[e0]
        result.append((seg, len(path), mu, tuple(path)))
        for e in path:
            tot[e] += mu
    assert tot == cnt, (B, tot, cnt)
    assert sum(mu * ln for (_, ln, mu, _) in result) == len(B)
    assert len(result) == 2
    return v, result

def eulerian_words_exc(B, mult):
    """Eulerian words (up to rotation) of mult*H enumerated as excursion
    sequences at the unique branching vertex.  Completeness follows from
    the edge-partition identity checked in excursions2; each returned word
    is rechecked against the scaled 9-mer counts."""
    v, exc = excursions2(B)
    (seg0, _, mu0, _), (seg1, _, mu1, _) = exc
    assert seg0 != seg1
    c0, c1 = mult * mu0, mult * mu1
    total = c0 + c1
    cntB = template_edges(B)
    want = Counter({e: mult * c for e, c in cntB.items()})
    seen_seq = set()
    words = {}
    for pos0 in combinations(range(total), c0):
        pos0set = set(pos0)
        seq = tuple(0 if i in pos0set else 1 for i in range(total))
        cyc = min(seq[i:] + seq[:i] for i in range(total)) if total else seq
        if cyc in seen_seq:
            continue
        seen_seq.add(cyc)
        word = tuple(x for t in seq for x in (seg0 if t == 0 else seg1))
        assert Counter(windows(word, 9)) == want, (B, mult, word)
        words.setdefault(canon_rot(word), word)
    return sorted(words.values())

def g_alone_ok(w, L1, h1, d, A):
    L = len(w)
    assert L == d * L1
    e, g0 = h1 - L1, d * (h1 - L1)
    cnt = [w.count(a) for a in range(A)]
    if any(c % L1 for c in cnt):
        return False
    k = [c // L1 for c in cnt]
    if sum(k) != d:
        return False
    K = {}
    for t in range(1, L):
        m = lag_matrix(w, t, A)
        for a in range(A):
            for b in range(A):
                if m[a][b] % L1:
                    return False
        Kt = tuple(tuple(m[a][b] // L1 for b in range(A)) for a in range(A))
        r = ((t - 1) % g0) + 1
        if r in K and K[r] != Kt:
            return False
        K[r] = Kt
    if len(K) < g0:
        return False
    for a in range(A):
        for b in range(A):
            if sum(K[r][a][b] for r in range(1, g0 + 1)) != e * k[a] * k[b]:
                return False
    return True

def segments_of_word(word, v):
    n = len(word)
    w2 = tuple(word) + tuple(word)
    occ = [i for i in range(n) if w2[i:i + 8] == tuple(v)]
    assert occ, (word, v)
    start = occ[0]
    rot = w2[start:start + n]
    occ = [i for i in range(n) if (rot + rot)[i:i + 8] == tuple(v)]
    segs = []
    for idx, i in enumerate(occ):
        j = occ[(idx + 1) % len(occ)]
        ln = (j - i) % n or n
        segs.append(tuple(rot[(i + t) % n] for t in range(ln)))
    return segs

# ---------------------------------------------------------------- [MG]

# Word-alone min-gap identity census (binary n<=10, ternary n<=7).
checked_words = checked_letters = 0
for A, nmax in [(2, 10), (3, 7)]:
    for n in range(2, nmax + 1):
        for w in product(range(A), repeat=n):
            checked_words += 1
            for a in range(A):
                gaps = gaps_cyclic(w, a)
                if len(gaps) < 2:
                    continue
                m = min(gaps)
                c = sum(1 for i in range(n) if w[i] == a and w[(i + m) % n] == a)
                assert c == gaps.count(m), (w, a, m, c, gaps)
                assert Fraction(m) <= Fraction(n, len(gaps))
                checked_letters += 1
print(f"    NUMERIC-INT MG word census: {checked_words} words, {checked_letters} "
      f"(word,letter) instances with count>=2; C(m;a,a)=#{{gaps=m}} and m<=average (exact)")
assert checked_words == sum(2 ** n for n in range(2, 11)) + sum(3 ** n for n in range(2, 8))

# Coprime divisibility arithmetic (finite instances of the counting step).
arith = 0
for L1 in range(2, 21):
    for h1 in range(L1 + 1, 2 * L1):
        if gcd(L1, h1) != 1:
            continue
        for k in range(1, 7):
            for cg in range(1, L1 * k + 1):
                for cs in range(1, h1 * k + 1):
                    if cg * h1 == cs * L1:
                        assert cg % L1 == 0 and cs % h1 == 0
                        t = cg // L1
                        assert cs // h1 == t and 1 <= t <= k
                        arith += 1
print(f"    NUMERIC-INT MG arithmetic census: {arith} coprime instances; "
      f"equality forces common t in 1..k (exact)")

# Exhaustive small binary pair census: all-zero <=> same-lag, and the
# Lemma MG conclusions (equal minima, L1*t / h1*t counts, k=1 => gaps d).
mg_summary = []
for (L1, h1, d) in [(2, 3, 2), (2, 3, 3), (3, 5, 2)]:
    L, h, A = d * L1, d * h1, 2
    s_by_k1 = defaultdict(list)
    for S in product(range(2), repeat=h):
        s_by_k1[S.count(1)].append(S)
    npairs = nzero = 0
    for g in product(range(2), repeat=L):
        if g.count(1) % L1:
            continue
        k1 = g.count(1) // L1
        targets = s_by_k1.get(h1 * k1, [])
        gm = precompute_lags(g, A, h - 1)
        for S in targets:
            npairs += 1
            az = allzero_with(gm, precompute_lags(S, A, h - 1), L, h, h - L, A)
            sl = same_lag(g, S, A)
            assert az == sl, (g, S, az, sl)
            if not az:
                continue
            nzero += 1
            for a in range(2):
                ka = (g.count(a) // L1) if a == 1 else d - k1
                assert (S.count(a) // h1) == ka
                if ka == 0:
                    continue
                gg, gs = gaps_cyclic(g, a), gaps_cyclic(S, a)
                assert min(gg) == min(gs), (g, S, a, gg, gs)
                cg = gg.count(min(gg))
                cs = gs.count(min(gs))
                assert cg % L1 == 0 and cs % h1 == 0 and cg // L1 == cs // h1
                assert 1 <= cg // L1 <= ka
                if ka == 1:
                    assert all(x == d for x in gg) and all(x == d for x in gs)
    assert nzero >= 1
    mg_summary.append(f"(L1,h1,d)=({L1},{h1},{d}): pairs={npairs} all-zero={nzero}")
print("    NUMERIC-INT MG pair census: " + "; ".join(mg_summary) +
      "; all-zero<=>same-lag and MG conclusions hold on every all-zero pair (exact exhaustive)")

# ---------------------------------------------------------------- [FG]

def check_excursion_template(B, expect_segs):
    v, exc = excursions2(B)
    got = sorted((seg, ln, mu) for (seg, ln, mu, _) in exc)
    assert got == sorted(expect_segs), (B, got, expect_segs)
    # letter-count partition k_x = sum mu_i c_x(W_i) equals counts in B
    for x in set(B):
        assert B.count(x) == sum(mu * seg.count(x) for (seg, _, mu, _) in exc)
    return v, exc

TYPE_A = tuple([0] * 9 + [1])
TYPE_B = tuple([0, 0, 1, 0, 0, 1, 0, 0, 1, 0])
check_excursion_template(TYPE_A, [((0,), 1, 1), ((0,) * 8 + (1,), 9, 1)])
check_excursion_template(TYPE_B, [((0, 0, 1), 3, 1), ((0, 0, 1, 0, 0, 1, 0), 7, 1)])
print("    NUMERIC-INT FG/D10 excursions: type A segs ['0','000000001'] mult [1,1]; "
      "type B segs ['001','0010010'] mult [1,1]; edge partitions exact (exact)")

for d in range(10, 26):
    check_excursion_template(tuple([0] * (d - 1) + [1]),
                             [((0,), 1, d - 9), ((0,) * 8 + (1,), 9, 1)])
for d in range(11, 26):
    check_excursion_template(tuple([0] * (d - 2) + [1, 1]),
                             [((0,), 1, d - 10), ((0,) * 8 + (1, 1), 10, 1)])
check_excursion_template(tuple([0] * 9 + [1, 2]),
                         [((0,), 1, 1), ((0,) * 8 + (1, 2), 10, 1)])
print("    NUMERIC-INT FG templates: a^{d-1}b d=10..25 segs ['0','0^8 1'] mult [d-9,1]; "
      "a^{d-2}b^2 d=11..25 segs ['0','0^8 11'] mult [d-10,1]; a^9bc segs ['0','0^8 12']; "
      "unique branch, private letter 1, edge partitions exact (exact finite range)")

def n_subarrays(gamma, T):
    c = 0
    for i in range(len(gamma)):
        s = 0
        for j in range(i, len(gamma)):
            s += gamma[j]
            if s == T:
                c += 1
    return c

def fg_claim_word(B, word, mult):
    v, exc = excursions2(B)
    priv = [(seg, ln, mu) for (seg, ln, mu, _) in exc if 1 in seg]
    assert len(priv) == 1 and priv[0][2] == 1
    Lseg, q, _ = priv[0]
    others = [(seg, ln, mu) for (seg, ln, mu, _) in exc if 1 not in seg]
    assert len(others) == 1
    Sseg, p, u = others[0]
    offs = [i for i, ch in enumerate(Lseg) if ch == 1]
    assert offs
    gamma = [offs[i + 1] - offs[i] for i in range(len(offs) - 1)]
    C0 = (q - offs[-1]) + offs[0]
    segs = segments_of_word(word, v)
    assert set(segs) <= {Lseg, Sseg}, (word, segs)
    assert segs.count(Lseg) == mult and segs.count(Sseg) == mult * u
    xs = []
    m = len(segs)
    for i, s in enumerate(segs):
        if s != Lseg:
            continue
        c = 0
        j = (i + 1) % m
        while segs[j] != Lseg:
            c += 1
            j = (j + 1) % m
        xs.append(c)
    assert sum(xs) == mult * u
    # gap-subsequence identity for C(T;1,1) at every lag, and the FG
    # isolation identity at every induction step t <= min x_i.
    gaps = gaps_cyclic(word, 1)
    sub = Counter()
    gm_ = len(gaps)
    for st in range(gm_):
        s = 0
        for ln in range(1, gm_ + 1):
            s += gaps[(st + ln - 1) % gm_]
            if s >= len(word):
                break
            sub[s] += 1
    for T in range(1, len(word)):
        cT = sum(1 for i in range(len(word)) if word[i] == 1 and word[(i + T) % len(word)] == 1)
        assert cT == sub.get(T, 0), (word, T, cT, sub.get(T, 0))
    for t in range(min(xs) + 1):
        T = C0 + t * p
        if T >= len(word):
            continue
        lhs = sum(1 for i in range(len(word)) if word[i] == 1 and word[(i + T) % len(word)] == 1)
        assert lhs == xs.count(t) + mult * n_subarrays(gamma, T), (B, word, t, lhs)
    return C0, p, u, gamma, q

fg_claim_summary = []
for B, lab in [(tuple([0] * 9 + [1, 1]), "a^9b^2 d=11"),
               (tuple([0] * 11 + [1, 1]), "a^11b^2 d=13"),
               (tuple([0] * 12 + [1]), "a^12b d=13"),
               (tuple([0] * 10 + [1]), "a^10b d=11")]:
    words = eulerian_words_exc(B, 3)
    info = None
    for w in words:
        info = fg_claim_word(B, w, 3)
    C0, p, u, gamma, q = info
    fg_claim_summary.append(f"{lab}: words={len(words)} C0={C0} p={p} u={u} gamma={gamma}")
print("    NUMERIC-INT FG claim: " + "; ".join(fg_claim_summary) +
      "; C(T)=#{x_i=t}+3*N_T for t<=min x_i and gap-subsequence identity at all lags (exact)")

# Induction arithmetic: for t<u, #{x_i=t}=L1 is impossible given sum=L1*u.
ind_tuples = 0
def all_tuples(L1, total, prefix=()):
    if len(prefix) == L1:
        if total == 0:
            yield prefix
        return
    for x in range(total + 1):
        yield from all_tuples(L1, total - x, prefix + (x,))
for L1 in range(2, 6):
    for u in range(1, 6):
        for xs in all_tuples(L1, L1 * u):
            ind_tuples += 1
            for t in range(u):
                assert not all(x == t for x in xs)
                # under the induction hypothesis x_i>=t, count==0 forces >=t+1
                if xs.count(t) == 0 and all(x >= t for x in xs):
                    assert all(x >= t + 1 for x in xs)
print(f"    NUMERIC-INT FG induction arithmetic: {ind_tuples} tuples (L1<=5,u<=5); "
      f"count=L1 impossible for t<u given the sum (exact)")

# Direct all-zero pairs for two FG templates at (3,5).
for B, d, lab in [(tuple([0] * 9 + [1]), 10, "a^9b d=10"),
                  (tuple([0] * 9 + [1, 1]), 11, "a^9b^2 d=11")]:
    A = max(B) + 1
    gs, Ss = eulerian_words_exc(B, 3), eulerian_words_exc(B, 5)
    ms = pair_matches(gs, Ss, 3, 5, d, A)
    assert len(ms) == 1 and all(shift_inv(g, d) and shift_inv(S, d) for g, S in ms), (lab, ms)
    print(f"    NUMERIC-INT FG pairs {lab}: gwords={len(gs)} Swords={len(Ss)} "
          f"direct all-zero+E9 pairs=1, period-{d} (exact exhaustive)")

# ---------------------------------------------------------------- [D10]

def components_shift(d, s, i):
    parent = list(range(d))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
    for x in [(i + r) % d for r in range(8)]:
        union(x, (x + s) % d)
    comps = {}
    for x in range(d):
        comps.setdefault(find(x), set()).add(x)
    return list(comps.values())

def targets_connected(comps, a, b):
    return any(a in c and b in c for c in comps)

canonA = canon_rot_rename(TYPE_A, 2)
canonB = canon_rot_rename(TYPE_B, 2)
for i in range(10):
    for s in range(1, 10):
        comps = components_shift(10, s, i)
        t0, t1 = (i + 8) % 10, (i + 8 + s) % 10
        g = gcd(10, s)
        if g == 1:
            assert len(comps) == 2 and not targets_connected(comps, t0, t1), (i, s, comps)
            sizes = sorted(len(c) for c in comps)
            assert sizes in ([1, 9], [3, 7]), (i, s, sizes)
            word = [None] * 10
            for x in comps[0]:
                word[x] = 0
            for x in comps[1]:
                word[x] = 1
            if word[t0] != 0:
                word = [1 - v for v in word]
            word = tuple(word)
            canon = canon_rot_rename(word, 2)
            if sizes == [1, 9]:
                assert canon == canonA, (i, s, word)
            else:
                assert canon == canonB, (i, s, word)
            if s == 3:
                small = min(comps, key=len)
                assert small == {(i + 2) % 10, (i + 5) % 10, (i + 8) % 10}, (i, small)
            if s == 7:
                small = min(comps, key=len)
                assert small == {(i + 2) % 10, (i + 5) % 10, (i + 9) % 10}, (i, small)
        else:
            assert targets_connected(comps, t0, t1), (i, s, comps)
print("    NUMERIC-INT D10 shift graphs (all i,s): gcd1 s=1,9 sizes{1,9} -> a^9b, "
      "s=3,7 sizes{3,7} -> 0010010010 (s=7 small set {i+2,i+5,i+9}, rotation-equiv), "
      "gcd2 and s=5 targets connected (exact)")

# Ternary census at d=10: branching words up to rotation+renaming.
def has_branching_numeric(w):
    n = len(w)
    seen = {}
    code = 0
    w2 = list(w) * 3
    for j in range(9):
        code = code * 3 + w2[j]
    for i in range(n):
        pref, nxt = code // 3, code % 3
        if pref in seen and seen[pref] != nxt:
            return True
        seen[pref] = nxt
        code = (code % (3 ** 8)) * 3 + w2[i + 9]
    return False

canonA3 = canon_rot_rename(TYPE_A, 3)
canonB3 = canon_rot_rename(TYPE_B, 3)
branch_canons = set()
n_branch_raw = 0
for w in product(range(3), repeat=10):
    if has_branching_numeric(list(w)):
        n_branch_raw += 1
        branch_canons.add(canon_rot_rename(w, 3))
assert branch_canons == {canonA3, canonB3}, branch_canons
print(f"    NUMERIC-INT D10 ternary census: {n_branch_raw} raw branching words, "
      f"canonical classes={len(branch_canons)} (a^9b and 0010010010 only) (exact finite)")

# Type-B gap table from segments, and gap/block arithmetic census.
vB, excB = excursions2(TYPE_B)
seg_by = {seg: (ln, mu) for (seg, ln, mu, _) in excB}
def first_one(seg):
    return seg.index(1)
def last_one(seg):
    return len(seg) - 1 - seg[::-1].index(1)
cross = {}
for s1 in seg_by:
    for s2 in seg_by:
        cross[(s1, s2)] = (len(s1) - last_one(s1)) + first_one(s2)
assert cross[((0, 0, 1), (0, 0, 1))] == 3
assert cross[((0, 0, 1), (0, 0, 1, 0, 0, 1, 0))] == 3
assert cross[((0, 0, 1, 0, 0, 1, 0), (0, 0, 1))] == 4
assert cross[((0, 0, 1, 0, 0, 1, 0), (0, 0, 1, 0, 0, 1, 0))] == 4
tb_words = 0
for mult in (2, 3, 4, 5):
    for w in eulerian_words_exc(TYPE_B, mult):
        gaps = gaps_cyclic(w, 1)
        assert set(gaps) <= {3, 4} and gaps.count(4) == mult and gaps.count(3) == 2 * mult
        aa = sum(1 for i in range(len(gaps)) if gaps[i] == 3 and gaps[(i + 1) % len(gaps)] == 3)
        aaa = sum(1 for i in range(len(gaps))
                  if gaps[i] == gaps[(i + 1) % len(gaps)] == gaps[(i + 2) % len(gaps)] == 3)
        assert lag_matrix(w, 6, 2)[1][1] == aa and lag_matrix(w, 9, 2)[1][1] == aaa
        tb_words += 1

def cyclic_blocks_three(gaps):
    # sizes of maximal cyclic runs of 3s (both values present)
    n = len(gaps)
    start = next(i for i, v in enumerate(gaps) if v == 4)
    blocks, cur = [], 0
    for k in range(n):
        v = gaps[(start + 1 + k) % n]
        if v == 3:
            cur += 1
        else:
            if cur:
                blocks.append(cur)
            cur = 0
    if cur:
        blocks.append(cur)
    return blocks

block_cases = 0
for m in (2, 3, 4, 5):
    for four_pos in combinations(range(3 * m - 1), m - 1):
        tail = [4 if i in set(four_pos) else 3 for i in range(3 * m - 1)]
        gaps = [4] + tail
        blocks = cyclic_blocks_three(gaps)
        aa = sum(1 for i in range(len(gaps)) if gaps[i] == 3 and gaps[(i + 1) % len(gaps)] == 3)
        tt = sum(1 for i in range(len(gaps))
                 if gaps[i] == gaps[(i + 1) % len(gaps)] == gaps[(i + 2) % len(gaps)] == 3)
        assert aa == sum(x - 1 for x in blocks) == 2 * m - len(blocks)
        assert tt == sum(max(x - 2, 0) for x in blocks)
        assert tt == aa - sum(1 for x in blocks if x >= 2)
        assert m <= aa <= 2 * m - 1
        block_cases += 1
        if aa % m == 0 and tt % m == 0:
            assert all(x == 2 for x in blocks)
            assert sorted(gaps) == [3] * (2 * m) + [4] * m
            # each 4-block singleton: no two 4s cyclically adjacent
            assert all(not (gaps[i] == 4 and gaps[(i + 1) % len(gaps)] == 4)
                       for i in range(len(gaps)))
print(f"    NUMERIC-INT D10 type-B gaps: cross table X->* =3, Y->* =4; {tb_words} Eulerian "
      f"words gaps (2m,m) with C(6)=aa, C(9)=aaa; {block_cases} block cases verify "
      f"bounds/formulas and (aa,aaa divisible by m => (3,3,4) repeated) (exact)")

# Finite no-branching instances: binary templates with no branching vertex
# have shift period V0 = #support vertices <= d.
nb_checked = 0
for d in (10,):
    for B in product(range(2), repeat=d):
        branch, cnt, out = branch_vertices(B)
        if branch:
            continue
        verts = set()
        for e in cnt:
            verts.add(e[:8])
        V0 = len(verts)
        assert V0 <= d and shift_inv(B, V0), (B, V0)
        nb_checked += 1
print(f"    NUMERIC-INT D10 no-branching instances: {nb_checked} binary templates, "
      f"shift period V0<=10 on each (exact finite instances)")

# ---------------------------------------------------------------- [D9]

for d in range(1, 10):
    for s in range(1, d):
        for i in range(d):
            comps = components_shift(d, s, i)
            assert targets_connected(comps, (i + 8) % d, (i + 8 + s) % d), (d, s, i)
comps10 = components_shift(10, 1, 0)
assert not targets_connected(comps10, 8, 9)
print("    NUMERIC-INT D9 window graphs: targets connected for all d<=9, s!=0, i; "
      "d=10 s=1 i=0 disconnected (exact)")

def hierholzer_word(edge_counts):
    adj = defaultdict(list)
    for e, c in edge_counts.items():
        for _ in range(c):
            adj[e[:8]].append(e)
    start = next(iter(adj))
    circuit = []
    def dfs(v):
        while adj[v]:
            e = adj[v].pop()
            dfs(e[1:])
            circuit.append(e)
    dfs(start)
    circuit.reverse()
    verts = [start] + [e[1:] for e in circuit]
    assert verts[-1] == start
    Bprime = tuple(v[0] for v in verts[:-1])
    return Bprime, circuit, verts[:-1]

corr_checked = 0
for A, dmax in [(2, 9), (3, 5)]:
    for d in range(1, dmax + 1):
        for B in product(range(A), repeat=d):
            cnt = Counter(windows(B, 9))
            Bp, circuit, verts = hierholzer_word(cnt)
            assert len(circuit) == d
            reps = 9 // d + 2
            stream = Bp * reps
            for t in range(d):
                assert stream[t:t + 8] == verts[t], (B, Bp, t)
                assert stream[t:t + 9] == circuit[t], (B, Bp, t)
            assert Counter(windows(Bp, 9)) == cnt
            corr_checked += 1
print(f"    NUMERIC-INT D9 Eulerian correspondence: {corr_checked} templates "
      f"(binary d<=9, ternary d<=5) incl. d<9 wrapping (exact finite)")

g_edge, s_edge = (0, 1), (0, 1, 0, 1)
assert Fraction(g_edge.count(1), 2) == Fraction(s_edge.count(1), 4)
assert e9_pair(g_edge, s_edge) and allzero_direct(g_edge, s_edge, 2)
assert is_primitive_shift(g_edge)
print("    NUMERIC-INT D9 scope edge: L1=1 pair g=(0,1), S=(0,1,0,1) order-1/E9 equal, "
      "all-zero, g primitive; outside L<h<2L (exact)")

# ---------------------------------------------------------------- [C]

for B, lab in [(TYPE_A, "A"), (TYPE_B, "B")]:
    gs35, ss35 = eulerian_words_exc(B, 3), eulerian_words_exc(B, 5)
    gf35 = [w for w in gs35 if g_alone_ok(w, 3, 5, 10, 2)]
    ms35 = pair_matches(gs35, ss35, 3, 5, 10, 2)
    assert len(gf35) == 1 and shift_inv(gf35[0], 10) and not is_primitive_shift(gf35[0])
    assert len(ms35) == 1 and shift_inv(ms35[0][0], 10) and shift_inv(ms35[0][1], 10)
    gs47 = eulerian_words_exc(B, 4)
    ss47 = eulerian_words_exc(B, 7)
    gf47 = [w for w in gs47 if g_alone_ok(w, 4, 7, 10, 2)]
    ms47 = pair_matches(gs47, ss47, 4, 7, 10, 2)
    assert len(gf47) == 1 and shift_inv(gf47[0], 10)
    assert len(ms47) == 1 and shift_inv(ms47[0][0], 10) and shift_inv(ms47[0][1], 10)
    print(f"    NUMERIC-INT C d=10 type {lab}: (3,5) gwords={len(gs35)} Swords={len(ss35)} "
          f"g-survivors=1, direct pairs=1 period10; (4,7) gwords={len(gs47)} Swords={len(ss47)} "
          f"g-survivors=1, direct pairs=1 period10 (exact exhaustive)")

# ---------------------------------------------------------------- [F]

SHIPPED_D11 = [
    "00000000010", "00000000011", "00000000012", "00010000010", "00011000011",
    "00012000012", "00100100001", "01000100010", "01010101011", "01100110011",
    "01101101011", "01200120012", "02020202021", "02102102021", "10010010010",
    "10011001001", "10101010010", "10111011011", "10211021021", "11011011011",
    "11100111001", "11101111011", "11102111021", "11111111001", "11111111011",
    "11111111021", "12012012012", "12121212012",
]

def d11_generated_canons():
    out = []
    for s in range(1, 11):
        comps = components_shift(11, s, 0)
        assert len(comps) == 3
        t0, t1 = 8, (8 + s) % 11
        assert not targets_connected(comps, t0, t1)
        c0 = next(c for c in comps if t0 in c)
        c1 = next(c for c in comps if t1 in c)
        c2 = next(c for c in comps if c is not c0 and c is not c1)
        for l2 in (0, 1, 2):
            B = [None] * 11
            for x in c0:
                B[x] = 0
            for x in c1:
                B[x] = 1
            for x in c2:
                B[x] = l2
            out.append(tuple(B))
    return {canon_rot(B) for B in out}

shipped11 = [tuple(int(ch) for ch in s) for s in SHIPPED_D11]
assert len(shipped11) == 28
assert d11_generated_canons() == {canon_rot(B) for B in shipped11}
print("    NUMERIC-INT F d=11 generation: 28 rotation classes, set-equal to the "
      "shipped recorded list (exact)")

for B in sorted(shipped11):
    A = max(B) + 1
    branch, cnt, out = branch_vertices(B)
    assert len(branch) == 1, (B, branch)
    gs = eulerian_words_exc(B, 3)
    ss = eulerian_words_exc(B, 5)
    gf = [w for w in gs if g_alone_ok(w, 3, 5, 11, A)]
    ms = pair_matches(gs, ss, 3, 5, 11, A)
    assert len(gf) == 1 and shift_inv(gf[0], 11)
    assert len(ms) == 1 and shift_inv(ms[0][0], 11) and shift_inv(ms[0][1], 11), (B, len(ms))
    print(f"    NUMERIC-INT F B={''.join(map(str, B))} branch=1 gwords={len(gs)} "
          f"Swords={len(ss)} g-survivors=1 direct-pairs=1 period11 (exact finite)")

# Ternary census at d=11 (finite corroboration of generation completeness).
gen_canons3 = {canon_rot_rename(B, 3) for B in shipped11}
census_canons = set()
census_raw = 0
for w in product(range(3), repeat=11):
    if has_branching_numeric(list(w)):
        census_raw += 1
        census_canons.add(canon_rot_rename(w, 3))
assert census_canons == gen_canons3, (len(census_canons), len(gen_canons3))
print(f"    NUMERIC-INT F ternary census d=11: {census_raw} raw branching words, "
      f"{len(census_canons)} rotation+renaming classes, set-equal to generated 28 (exact finite)")

# ---------------------------------------------------------------- [FEAT]

def phi_bnd(gap):
    return (gap / 2) ** 2 / (8 + Fraction(2, 3) * gap)
def phi_um(gap_a, sigma2):
    return (gap_a / 2) ** 2 / (2 * sigma2 + gap_a / 3)
def phi_lin9(gap_w, fw, L):
    return (gap_w / 2) ** 2 / (400 * (fw + Fraction(1, L)) + Fraction(17, 30) * gap_w)
assert phi_bnd(Fraction(0)) == 0
assert phi_um(Fraction(0), Fraction(1, 100)) == 0
assert phi_lin9(Fraction(0), Fraction(1, 50), 30) == 0
lam2 = Fraction(14, 15) ** 2
assert lam2 == Fraction(196, 225)
for L in (2, 30, 11857):
    assert lam2 * Fraction(1, 2 * L) == Fraction(98, 225 * L)
t = 20000
L = t * t
val = Fraction(1, 300 * t)
assert Fraction(98, 225 * L) <= val < Fraction(1, 250 * t)
assert val / Fraction(1, L) == Fraction(t, 300)
print("    NUMERIC-INT FEAT: Phi_BND=Phi_UM=Phi_LIN9=0 at zero gap (exact Fractions); "
      "lambda^2/(2L)=98/(225L); [98/(225L),1/(250 sqrt L)) is not Theta(1/L) (sample exact)")

print("OK: all tiny4 audit checks passed")
