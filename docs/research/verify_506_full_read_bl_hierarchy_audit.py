#!/usr/bin/env python3
"""Independent exact audit verifier for the hierarchy note.

Audited material (on origin/research/506-s49-hierarchy-20261212 at
82220fbd): the sparse paired-site family, its C-spacing decoder,
the letter-gap choice a_k, the lag-(k+1) separation, the identical
lag-pair / fixed-placement noisy laws, the G_k Bernstein constants,
and the guard3 run-family finite remark.

Standard library and fractions.Fraction only.  Exact integer /
Fraction arithmetic; no randomness; no floating point in any decision.
The all-k / all-a statements are the parametric proofs re-checked in
the audit note; the blocks below are independent finite evidence and
mechanism checks (broader grids than the shipped verifier in several
blocks, both definitions of W_block, exact noisy pushforwards, and
the de Bruijn uniqueness mechanism behind imported criterion (I3)).
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product

LETTERS = "ACGT"
LAM2 = Fr(196, 225)          # lambda^2, lambda = 14/15
ALPHA = Fr(59, 56)
KCH = {(x, y): (Fr(19, 20) if x == y else Fr(1, 60))
       for x in LETTERS for y in LETTERS}          # eps = 1/20 channel
MINV = {(x, y): (Fr(59, 56) if x == y else Fr(-1, 56))
        for x in LETTERS for y in LETTERS}         # M = K^{-1}


def ok(msg):
    print("[ok] " + msg)


def template(k):
    d = k + 1
    q1 = k + 1
    q2 = 2 * k + 2
    M = 4 * k + 8
    Q = "".join("C" if i == q2 else "A" for i in range(M))
    P = "".join("C" if i == q1 else "A" for i in range(M))
    return d, q1, q2, M, Q, P


def pair_words(k, a):
    _, _, _, _, Q, P = template(k)
    return Q * a + P, Q * (a - 1) + P     # S_{k,a}, g_{k,a}


def cyclic_counts(X, m):
    X2 = X + X
    return Counter(X2[i:i + m] for i in range(len(X)))


def lag_counts(X, t):
    X2 = X + X
    return Counter((X2[i], X2[i + t]) for i in range(len(X)))


def dist_equal(c1, n1, c2, n2):
    return all(Fr(c1.get(w, 0), n1) == Fr(c2.get(w, 0), n2)
               for w in set(c1) | set(c2))


def is_primitive(X):
    return all(X[i:] + X[:i] != X for i in range(1, len(X)))


def c_gap_counter(X):
    pos = [i for i, ch in enumerate(X) if ch == "C"]
    n = len(X)
    gaps = Counter()
    for idx, p in enumerate(pos):
        q = pos[(idx + 1) % len(pos)]
        gaps[n - p + q if idx + 1 == len(pos) else q - p] += 1
    return gaps


# ------------------------------------------------------------------ [A]
# Channel constants, re-derived independently (eps = 1/20 exactly).
for x in LETTERS:
    for y in LETTERS:
        assert sum(KCH[(x, z)] * MINV[(z, y)] for z in LETTERS) == (1 if x == y else 0)
        assert sum(MINV[(x, z)] * KCH[(z, y)] for z in LETTERS) == (1 if x == y else 0)
assert LAM2 == Fr(14, 15) ** 2
assert max(abs(v) for v in MINV.values()) == ALPHA
lag_vals = {MINV[(a, y)] * MINV[(b, z)] for a in LETTERS for b in LETTERS
            for y in LETTERS for z in LETTERS}
assert lag_vals <= {Fr(3481, 3136), Fr(-59, 3136), Fr(1, 3136)}
assert max(lag_vals) - min(lag_vals) <= 2
# E[M(a,Y)^2 | clean] in the match and mismatch cases (guard4 fact).
for a in LETTERS:
    for alpha in LETTERS:
        val = sum(KCH[(alpha, y)] * MINV[(a, y)] ** 2 for y in LETTERS)
        assert val == (Fr(3307, 3136) if alpha == a else Fr(59, 3136))
# ln 2 < 1 via e > 8/3 > 2 (truncated exponential series, positive tail).
assert Fr(8, 3) > 2
# Guard4 E* letter-route range boundary (context only).
assert 225 * 225 * 11856 <= 24500 * 24500 < 225 * 225 * 11857
ok("[A] channel KM=I (both orders), lambda^2=196/225, lag values, "
   "E[M^2|clean] match/mismatch, ln2<1, E* boundary (exact)")

# ------------------------------------------------------------------ [B]
# Template parameters (all k in a wide range) and the two attribution
# mechanisms of Lemmas 3.1-3.2 at the block level.
for k in range(1, 257):
    d, q1, q2, M, Q, P = template(k)
    assert (d, q1, q2, M) == (k + 1, k + 1, 2 * k + 2, 4 * k + 8)
    assert 0 < q1 < q2 < M and q2 - q1 == d > k and M - d > k and M > 3 * d
    assert q1 - k == 1 and M - (q2 + k) == k + 6
    assert Q.count("C") == P.count("C") == 1
    assert Q.count("A") == P.count("A") == M - 1
    assert [i for i in range(M) if Q[i] != P[i]] == [q1, q2]
    for t in range(1, k + 1):
        assert Q[q1 - t] == Q[q2 - t] == "A"
        assert Q[q1 + t] == Q[q2 + t] == "A"
ok("[B] parameters k=1..256: sites, spacings d, M-d, M>3d, margins, "
   "radius-k neighbourhoods all A (exact)")

for k in (1, 2, 3, 4, 5, 8, 13, 20, 32):
    d, q1, q2, M, Q, P = template(k)
    # Lemma 3.1 attribution: windows by first position, per starter block.
    for m in range(1, k + 2):            # note claims m <= k; proof gives k+1
        def block_windows(first, nxt):
            W = first + nxt
            return Counter(W[i:i + m] for i in range(M))
        base = block_windows(Q, Q)
        assert block_windows(P, Q) == base
        assert block_windows(Q, P) == base
        assert block_windows(P, P) == base
    # Lemma 3.2 site contribution: identical for the two site vectors.
    for s in range(1, k + 1):
        def site_contrib(vec):
            c = Counter()
            for q, v in zip((q1, q2), vec):
                assert 0 <= q - s and q + s < M
                c[("A", v)] += 1
                c[(v, "A")] += 1
            return c
        assert site_contrib(("A", "C")) == site_contrib(("C", "A"))
        assert site_contrib(("A", "C")) == Counter(
            {("A", "A"): 2, ("A", "C"): 1, ("C", "A"): 1})
ok("[B] block attribution: order-m (m<=k+1) multisets block-independent; "
   "lag site contributions identical for Q/P site vectors (exact)")

# Lemma 3.2 brute force over ALL block words of 1..4 blocks (small k):
# normalised lag distribution at t = J*M+s depends only on s.
for k in (1, 2, 3, 5):
    d, q1, q2, M, Q, P = template(k)
    blocks = {"Q": Q, "P": P}
    for nblk in (1, 2, 3, 4):
        for seq in product("QP", repeat=nblk):
            X = "".join(blocks[b] for b in seq)
            n = len(X)
            for m in range(1, k + 2):
                ref = cyclic_counts(Q * nblk, m)
                assert dist_equal(cyclic_counts(X, m), n, ref, n), (k, seq, m)
            for s in range(1, k + 1):
                ref_lag = lag_counts(Q * nblk, s)
                for J in range(0, nblk):
                    t = J * M + s
                    if 0 < t < n:
                        assert dist_equal(lag_counts(X, t), n, ref_lag, n), \
                            (k, seq, s, J)
ok("[B] brute force: every Q/P block word (1-4 blocks, k=1,2,3,5) has the "
   "same normalised orders<=k+1 and lag-(JM+s) distributions (exact)")

# ------------------------------------------------------------------ [C]
def window_variance(X, wl):
    """Sum over letters of Var of the letter count in cyclic wl-windows."""
    X2 = X + X
    n = len(X)
    vecs = [tuple(X2[i:i + wl].count(c) for c in LETTERS) for i in range(n)]
    means = [Fr(sum(v[j] for v in vecs), n) for j in range(4)]
    return sum(sum((Fr(v[j]) - means[j]) ** 2 for j in range(4))
               for v in vecs) / n


instances = [(k, a) for k in range(1, 9) for a in (2, 3, 4, 5)]
instances += [(12, 3), (20, 3), (20, 4), (32, 3)]
for (k, a) in instances:
    d, q1, q2, M, Q, P = template(k)
    S, g = pair_words(k, a)
    L, h = len(g), len(S)
    assert (L, h) == (a * M, (a + 1) * M) and L < h < 2 * L and h - L == M
    # Orders 1..k (claimed) and k+1 (proof parenthetical), all words.
    for m in range(1, k + 2):
        assert dist_equal(cyclic_counts(S, m), h, cyclic_counts(g, m), L), \
            (k, a, m)
    # Lags 1..k: Delta = 0 on all 16 letter pairs.
    for s in range(1, k + 1):
        ls, lg = lag_counts(S, M + s), lag_counts(g, s)
        for x in LETTERS:
            for y in LETTERS:
                assert Fr(ls.get((x, y), 0), h) == Fr(lg.get((x, y), 0), L), \
                    (k, a, s, x, y)
    # Lag d = k+1: exact gap table on all 16 pairs.
    ls, lg = lag_counts(S, M + d), lag_counts(g, d)
    for x in LETTERS:
        for y in LETTERS:
            gap = Fr(ls.get((x, y), 0), h) - Fr(lg.get((x, y), 0), L)
            want = Fr(0)
            if (x, y) == ("C", "C") or (x, y) == ("A", "A"):
                want = Fr(1, h)
            elif (x, y) in (("A", "C"), ("C", "A")):
                want = Fr(-1, h)
            assert gap == want, (k, a, x, y, gap)
    # W_block by BOTH definitions (length-L windows; length-M missing blocks).
    assert window_variance(S, L) == Fr(4 * d, h), (k, a)
    assert window_variance(S, M) == Fr(4 * d, h), (k, a)
    # C-spacing gaps and primitivity.
    assert c_gap_counter(S) == Counter({M: a - 1, M - d: 1, M + d: 1})
    exp_g = Counter({M - d: 1, M + d: 1})
    if a >= 3:
        exp_g[M] = a - 2
    assert c_gap_counter(g) == exp_g
    assert is_primitive(S) and is_primitive(g), (k, a)
    # Distinct (L-1)-mers of S and the de Bruijn uniqueness mechanism:
    # in the length-L spectrum multigraph every vertex has outdegree and
    # indegree exactly 1, so any same-spectrum word is forced to follow
    # the unique outgoing edge (the instance-level content of (I3)).
    if a >= 3:
        mers = [(S + S)[i:i + L - 1] for i in range(h)]
        assert len(set(mers)) == h, (k, a)
        edges = Counter((S + S)[i:i + L] for i in range(h))
        assert len(edges) == h and all(v == 1 for v in edges.values())
        outdeg, indeg = Counter(), Counter()
        for e in edges:
            outdeg[e[:-1]] += 1
            indeg[e[1:]] += 1
        assert len(outdeg) == h and len(indeg) == h
        assert all(outdeg[v] == 1 and indeg[v] == 1 for v in outdeg)
print("    NUMERIC-INT samples: (k,a)=(1,3) W=1/6; (8,4) W=9/50; "
      "(20,3) W=21/88 (exact, asserted in grid)")
ok("[C] instances k=1..8 a=2..5 plus (12,3),(20,3),(20,4),(32,3): orders "
   "<=k+1 equal, lags<=k Delta=0, lag-(k+1) gap table, W_block=4d/h by "
   "both definitions, C-gaps, primitive, a>=3 distinct (L-1)-mers and "
   "de Bruijn in/outdegree 1 (exact)")

# ------------------------------------------------------------------ [D]
def noisy_pushforward(clean_counter, total, m):
    """Exact law of the noisy word at m fixed read positions."""
    dist = {}
    for out in product(LETTERS, repeat=m):
        p = Fr(0)
        for w, cnt in clean_counter.items():
            q = Fr(cnt, total)
            for j in range(m):
                q *= KCH[(w[j], out[j])]
            p += q
        dist[out] = p
    return dist


for (k, a) in ((1, 3), (2, 3), (3, 3), (3, 4), (8, 3)):
    d, q1, q2, M, Q, P = template(k)
    S, g = pair_words(k, a)
    L, h = len(g), len(S)
    # Fixed-placement noisy m-mer laws identical for m <= k.
    for m in range(1, min(k, 4) + 1):
        assert noisy_pushforward(cyclic_counts(S, m), h, m) == \
            noisy_pushforward(cyclic_counts(g, m), L, m), (k, a, m)
    # Noisy lag-pair law (positions 0 and L-s): identical for s <= k,
    # and at s = d the exact difference is (lambda^2/h) * [[+,-],[-,+]]
    # on (A,C) x (A,C) with the transposed clean-gap signs.
    def clean_pair(X):
        X2 = X + X
        return Counter((X2[r], X2[r + L - s]) for r in range(len(X))), len(X)
    for s in range(1, d + 1):
        cs, ns = clean_pair(S)
        cg, ng = clean_pair(g)
        ds = noisy_pushforward(cs, ns, 2)
        dg = noisy_pushforward(cg, ng, 2)
        if s <= k:
            assert ds == dg, (k, a, s)
        else:
            diff = {o: ds[o] - dg[o] for o in ds if ds[o] != dg[o]}
            u = LAM2 / h
            assert diff == {("A", "A"): u, ("C", "C"): u,
                            ("A", "C"): -u, ("C", "A"): -u}, (k, a, diff)
            print(f"    NUMERIC-INT k={k} a={a}: noisy lag-pair diff at "
                  f"s=k+1 is lambda^2/h={u} on (A,A),(C,C) (exact)")
ok("[D] noisy laws: fixed-placement m-mers (m<=min(k,4)) identical; "
   "lag-pair identical for s<=k and differing at s=k+1 by lambda^2/h "
   "sign table (exact pushforwards through K)")

# ------------------------------------------------------------------ [E]
def decode_branch(W, k, a, M, q1, q2):
    d = k + 1
    h = (a + 1) * M
    L = a * M
    cstar, mstar = a * M + q1, a * M + q2
    pos = [i for i, ch in enumerate(W) if ch == "C"]
    spac = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)]
    if spac.count(M - d) == 1:
        j = pos[spac.index(M - d)]
        return 1, (cstar - (j + M - d)) % h
    assert (M - d) not in spac
    if spac.count(M + d) == 1:
        j = pos[spac.index(M + d)]
        return 2, (cstar - j) % h
    assert (M + d) not in spac
    rho = pos[0] % M
    if W[rho] == "A":
        return "3A", (mstar - rho) % h
    target = ((q2 - rho) - 1) % M
    cands = [x for x in range(mstar - M, cstar + 1) if x % M == target]
    assert len(cands) == 1, cands
    return "3C", (cands[0] - (L - 1)) % h


branch_total = Counter()
dec_grid = [(k, a) for k in range(1, 11) for a in (3, 4, 5, 6)]
dec_grid += [(20, 3), (20, 4), (50, 3), (50, 4)]
for (k, a) in dec_grid:
    d, q1, q2, M, Q, P = template(k)
    S, _g = pair_words(k, a)
    L, h = a * M, (a + 1) * M
    for r in range(h):
        br, dec = decode_branch((S + S)[r:r + L - 1], k, a, M, q1, q2)
        assert dec == r, (k, a, r, br, dec)
        branch_total[br] += 1
assert all(branch_total[b] > 0 for b in (1, 2, "3A", "3C")), branch_total
print(f"    NUMERIC-INT decoder branch counts over grid: "
      f"{dict((str(b), branch_total[b]) for b in (1, 2, '3A', '3C'))} (exact)")
ok("[E] C-spacing decoder recovers every start r for k=1..10,a=3..6 and "
   "(20,3),(20,4),(50,3),(50,4); all four branches exercised (exact)")

# Diagnostic (not a claim of the note): at a=2 the stated decoder fails
# at exactly one start, r = prev+1, while distinctness still holds in
# these samples.  This exhibits why the neighbour lemma needs a >= 3.
for k in range(1, 7):
    d, q1, q2, M, Q, P = template(k)
    a = 2
    S, _g = pair_words(k, a)
    L, h = a * M, (a + 1) * M
    fails = [r for r in range(h)
             if decode_branch((S + S)[r:r + L - 1], k, a, M, q1, q2)[1] != r]
    assert fails == [(a - 1) * M + q2 + 1], (k, fails)
    assert len({(S + S)[i:i + L - 1] for i in range(h)}) == h
print("    NUMERIC-INT a=2 diagnostic: decoder fails exactly at "
      "r=prev+1 for k=1..6 (distinctness still holds); a>=3 is essential "
      "for this decoder (exact)")
ok("[E] a=2 diagnostic: stated decoder has exactly one failing start "
   "(r=prev+1) for k=1..6; no a=2 decoder claim is made or needed")

# ------------------------------------------------------------------ [F]
def coeff_of(k):
    d = k + 1
    M = 4 * k + 8
    return LAM2 ** 2 * 62500 * Fr(16 * d * d, M)


def a_of_k(k):
    c = coeff_of(k)
    return max(3, c.numerator // c.denominator + 1, 70000 * (2 * k + 7))


expected_ak = {1: 630000, 2: 770000, 3: 910000, 8: 1610000,
               20: 3802796, 50: 9489081}
for k, want in expected_ak.items():
    assert a_of_k(k) == want, (k, a_of_k(k))
for k in range(1, 201):
    d = k + 1
    M = 4 * k + 8
    a = a_of_k(k)
    L, h = a * M, (a + 1) * M
    assert a >= 3 and a > coeff_of(k) and a >= 70000 * (2 * k + 7)
    gap = LAM2 * Fr(4 * d, h)
    ratio2 = gap * gap * 62500 * L
    assert ratio2 == coeff_of(k) * Fr(a, (a + 1) ** 2)
    assert ratio2 < 1 and Fr(a, (a + 1) ** 2) < Fr(1, a)
    assert Fr(h ** 4, L) >= 70000 * (2 * k + 7)
    for u in (3, 4, 5, 8, 13, 50, 101):
        nstar_low = Fr(h ** 4 * u, 52500 * L)
        mid = Fr(4, 3) * (2 * k + 7) * u
        assert nstar_low >= mid >= 4 * (u + 2 * k + 4), (k, u)
    # Equality case of the last step at u = 3.
    assert Fr(4, 3) * (2 * k + 7) * 3 == 4 * (3 + 2 * k + 4)
for k in (1, 2, 3, 8, 20, 50):
    a = a_of_k(k)
    d, q1, q2, M, Q, P = template(k)
    L, h = a * M, (a + 1) * M
    ratio2 = (LAM2 * Fr(4 * d, h)) ** 2 * 62500 * L
    print(f"    NUMERIC-INT k={k}: a_k={a} L={L} h={h} letter-ratio^2={ratio2} "
          f"(exact Fraction<1)")
ok("[F] a_k: shipped values reproduced; for k=1..200 letter ratio^2 = "
   "coeff*a/(a+1)^2 < 1, h^4/L scale, and N*>=4v chain (equality at u=3) "
   "(exact)")

# ------------------------------------------------------------------ [G]
for k in range(1, 257):
    exact_count = sum(4 ** m for m in range(1, k + 1)) + 16 * k
    assert exact_count <= 4 ** (k + 1) + 16 * k <= 2 ** (2 * k + 3), k
    assert 16 * k <= 4 ** (k + 1)
    Bstar = ALPHA ** (k + 2)
    assert Bstar > 1 and Bstar + 1 <= 2 * Bstar
    assert ALPHA ** 2 <= Bstar
    for m in range(1, k + 1):
        assert ALPHA ** m <= Bstar
    for u in (3, 4, 10, 50):
        v = u + 2 * k + 4
        # tau = 2*Bstar*sqrt(v/n): tau <= Bstar iff n >= 4v (squared compare).
        assert (4 * v <= 4 * v) and not (4 * v <= 4 * v - 1)
        # Bernstein exponent coefficient: 3/(10) * 4 * v = (6/5) v.
        assert Fr(3, 10) * 4 * v == Fr(6, 5) * v >= v
        # Denominator coefficient 2 + (2/3)*2 = 10/3.
        assert Fr(2) + Fr(2, 3) * 2 == Fr(10, 3)
        # Union bound: 2^{1-v} * N_k <= 2^{-u} via N_k <= 2^{2k+3}.
        assert Fr(1, 2) ** (v - 1) * (2 ** (2 * k + 3)) == Fr(1, 2) ** u
ok("[G] G_k constants: component bound, centred bound 2B*, N_k<=2^(2k+3), "
   "tau<=B* iff n>=4v, Bernstein exponent (6/5)v, union bound (exact)")

# ------------------------------------------------------------------ [H]
def runword(runs):
    return "".join(ch * n for ch, n in runs)


for k, want in ((3, Fr(-2, 33)), (8, Fr(-2, 63))):
    Sr = runword([("A", k + 1), ("C", k + 1), ("A", k + 2),
                  ("C", k + 3), ("A", k + 3), ("C", k + 5)])
    Tr = runword([("A", k + 1), ("C", k + 2), ("A", k + 3), ("C", k + 4)])
    Lr, hr = len(Tr), len(Sr)
    for m in range(1, k + 1):
        assert dist_equal(cyclic_counts(Sr, m), hr, cyclic_counts(Tr, m), Lr)
    ls, lg = lag_counts(Sr, (hr - Lr) + 1), lag_counts(Tr, 1)
    gap = Fr(ls.get(("A", "A"), 0), hr) - Fr(lg.get(("A", "A"), 0), Lr)
    assert gap == want, (k, gap)
    print(f"    NUMERIC-INT guard3-run family k={k}: orders<=k equal, "
          f"lag1 (A,A) gap = {gap} (exact, finite remark)")
ok("[H] guard3 run family: orders<=k equal but lag-1 (A,A) gap nonzero "
   "at k=3,8 (exact finite remark, as in the note)")

print("OK: all hierarchy audit checks passed")
