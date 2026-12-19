#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-mw-506.md (O7 mw at the two-run pair).

Written for the `o7mwaudit` packet.  No code is shared with the packet verifier
docs/research/verify_506_x10_o7_mw.py or with any other 506 verifier:
everything here is recomputed from its definition.  Standard library only;
exact integers and Fractions; no randomness; no floating point in any
decision; no substring tests.

Blocks (each recomputes a stated claim from the definitions)
  [shift]    k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C], the B identity and the
             sum identity, exhaustive over all 4^L reads, L = 2..6
  [family]   the window family {A^L} u {w_j} u {B} and its multiplicities 13,
             2, ..., 2, 1, 1, 1 in g and 6, 1, ..., 1 in S, L = 2..12
  [spectral] q_g - q_S = (1/m)(K(.|A^L) + K(.|B) - K(.|w_0) - K(.|w_{L-1})),
             the exact TV, TV <= 2/m and the mean identity for several
             statistics, from the two full read laws, L = 2..5
  [profile]  the clean-window distance rows of Lemma 3.3, L = 2..12
  [three]    Delta(A^L) = Delta(B) = D_A, Delta(w_0) = Delta(w_{L-1}) = -D_A
             and the constant middle value, from the full read law (L = 2..4)
             and from G_d (L = 2..14)
  [table]    Table 1 of the note: the sign of D_A at the fourteen exceptions
  [pd]       P_d(k) against the channel enumeration of k, L = 2..4
  [moment]   the closed forms for G_d and G2_d against the full pmf, L = 2..20
  [cost]     the O(d)-term bound behind the O(K_L) per-window cost claim
  [barrier]  the exception tuple of the mean-shift barrier on [4,600]
  [scan]     the one-sided claim: some window has shift >= 5 at every L in
             [4,290] (and the two-sided version the packet verifier checks)
  [margin]   at the fourteen exceptions: w_1 maximises |shift|, |shift| >= 5,
             >= 60 at the four pinned values, the sign of the shift at w_1,
             and the largest positive shift over the family (which is below 5
             at L = 465)
  [joint]    the recorded n-fold state counts 9, 44, ..., 193800 (n = 1..14)
  [vacuity]  the (MW) hypothesis is false at L = 2, n = 1..6 (recorded failed
             approach; checked, not used)
  [pin]      n_L at L = 4, 25, 398

Peak memory: the exact n-fold law at L = 2 dominates; measured 95 MB
(default), far below 1.5 GB.
Run: python3 docs/research/verify_506_x10_o7_mw_audit.py         (measured 2 min 43 s;
     the [4,290] shift scan dominates and is slower on a loaded machine)
     python3 docs/research/verify_506_x10_o7_mw_audit.py --long  (adds the joint
     law at L = 2 up to n = 10; measured 3 min 51 s in total)
"""
import sys
from fractions import Fraction as Rat
from itertools import product
from math import comb

PASSED = [0]


def require(condition, label):
    if not condition:
        raise AssertionError("FAILED: " + label)
    PASSED[0] += 1
    print("  ok  " + label, flush=True)


A, C = 0, 1                       # A = 0, C = 1; 2 and 3 are the other letters
LETTERS = range(4)


# ------------------------------------------------------------------ setting
def truth_S(L):
    return (A,) * (L + 5) + (C,)


def truth_g(L):
    return (A,) * (L + 12) + (C,) + (A,) * (L - 2) + (C,)


def circ(x, L):
    """Multiplicities of the length-L circular windows of x."""
    out = {}
    h = len(x)
    for start in range(h):
        w = tuple(x[(start + i) % h] for i in range(L))
        out[w] = out.get(w, 0) + 1
    return out


def channel(u, y):
    """Product substitution law: probability of the read y from the window u."""
    p = Rat(1)
    for a, b in zip(u, y):
        p *= Rat(19, 20) if a == b else Rat(1, 60)
    return p


def read_law(x, L):
    q = {}
    for u, c in circ(x, L).items():
        for y in product(LETTERS, repeat=L):
            q[y] = q.get(y, Rat(0)) + Rat(c, len(x)) * channel(u, y)
    return q


def dist(u, w):
    return sum(1 for a, b in zip(u, w) if a != b)


def family(L):
    """(role, word, multiplicity in g, multiplicity in S)."""
    rows = [("A^L", (A,) * L, 13, 6)]
    for j in range(L):
        rows.append(("w_%d" % j, (A,) * j + (C,) + (A,) * (L - 1 - j),
                     1 if j in (0, L - 1) else 2, 1))
    rows.append(("B", (C,) + (A,) * (L - 2) + (C,), 1, 0))
    return rows


def profile_fast(x, w):
    """Distance profile of the clean windows of x against w.

    x and w contain only A and C, with A elsewhere; each window is scored
    by the C positions of x, so the cost is O(|x| #C(x)) rather than
    O(|x| |w|).  Cross-checked against profile_slow below.
    """
    assert all(t in (A, C) for t in x) and all(t in (A, C) for t in w)
    L, h = len(w), len(x)
    nC_w = [p for p in range(L) if w[p] == C]
    pos_C_x = [p for p in range(h) if x[p] == C]
    out = {}
    for start in range(h):
        score = 0                      # sum over covered C of (+1 if w=A else -1)
        for p in pos_C_x:
            q = (p - start) % h
            if q >= L:
                continue
            if w[q] == A:
                score += 1
            elif w[q] == C:
                score -= 1
        matches = L - len(nC_w) - score
        d = L - matches
        out[d] = out.get(d, 0) + 1
    return out


def profile_slow(x, w):
    out = {}
    for u, c in circ(x, len(w)).items():
        d = dist(u, w)
        out[d] = out.get(d, 0) + c
    return out


# ------------------------------------------------------- per-read moments
def pd_full(L, d):
    """Full pmf of k at clean distance d: Bin(L-d, 1/20) + Bin(d, 59/60)."""
    den = 20 ** (L - d) * 60 ** d
    num = [0] * (L + 1)
    for i in range(L - d + 1):
        for j in range(d + 1):
            num[i + j] += comb(L - d, i) * 19 ** (L - d - i) * comb(d, j) * 59 ** j
    return [Rat(v, den) for v in num]


def pd_single(L, d, k, terms=None):
    """P_d(k) = sum_i binom(L-d,i) 19^{L-d-i} binom(d,k-i) 59^{k-i} / (20^{L-d}60^d)."""
    s = 0
    for i in range(max(0, k - d), min(k, L - d) + 1):
        s += comb(L - d, i) * 19 ** (L - d - i) * comb(d, k - i) * 59 ** (k - i)
        if terms is not None:
            terms.append(1)
    return Rat(s, 20 ** (L - d) * 60 ** d)


def expect_full(L, d, x):
    """E[x^k] over k ~ P_d, as a product over positions."""
    return (Rat(19, 20) + x / 20) ** (L - d) * (Rat(1, 60) + 59 * x / 60) ** d


def near_sum(L, d, K, x, terms=None):
    """sum_{k<=K} P_d(k) x^k, by the double binomial sum."""
    s = Rat(0)
    for i in range(min(K, L - d) + 1):
        pi = Rat(comb(L - d, i) * 19 ** (L - d - i), 20 ** (L - d))
        for j in range(min(d, K - i) + 1):
            pj = Rat(comb(d, j) * 59 ** j, 60 ** d)
            s += pi * pj * x ** (i + j)
            if terms is not None:
                terms.append(1)
    return s


_G = {}


def g_of(L, d, K, terms=None):
    """E[F_w | clean distance d] = (59/56)^L (E_full[(-1/59)^k] - near sum)."""
    if d > L:
        return Rat(0)
    if terms is not None:          # the cost block counts terms, no caching
        return Rat(59, 56) ** L * (expect_full(L, d, Rat(-1, 59))
                                  - near_sum(L, d, K, Rat(-1, 59), terms))
    key = ("g", L, d, K)
    if key not in _G:
        _G[key] = Rat(59, 56) ** L * (expect_full(L, d, Rat(-1, 59))
                                     - near_sum(L, d, K, Rat(-1, 59)))
    return _G[key]


def g2_of(L, d, K, terms=None):
    """E[F_w^2 | clean distance d]."""
    if d > L:
        return Rat(0)
    x = Rat(1, 59 ** 2)
    if terms is not None:
        return Rat(59, 56) ** (2 * L) * (expect_full(L, d, x)
                                        - near_sum(L, d, K, x, terms))
    key = ("g2", L, d, K)
    if key not in _G:
        _G[key] = Rat(59, 56) ** (2 * L) * (expect_full(L, d, x)
                                           - near_sum(L, d, K, x))
    return _G[key]


def moments(L, x, w, K):
    prof = profile_fast(x, w)
    tot = sum(prof.values())
    key1 = (L, K)
    m1 = sum(Rat(c, tot) * g_of(L, d, K) for d, c in prof.items())
    m2 = sum(Rat(c, tot) * g2_of(L, d, K) for d, c in prof.items())
    return m1, m2 - m1 * m1


def n_star(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def barrier(L):
    K = L // 25
    w = (A,) * L
    mS, vS = moments(L, truth_S(L), w, K)
    mg, vg = moments(L, truth_g(L), w, K)
    n = n_star(L)
    v, Vp, D = n * vg, n * vS, n * abs(mg - mS)
    if D == 0:
        return Rat(0)
    return max(Rat(0), 1 - 16 * (v + Vp) / D ** 2) * max(Rat(0), 1 - 16 * v / D ** 2)


def window_family(L):
    return [w for _, w, _, _ in family(L)]


def shift_squares(L):
    """n (phi_g - phi_S)^2 / Var_S and the sign of phi_g - phi_S, per window."""
    K = L // 25
    n = n_star(L)
    rows = []
    for w in window_family(L):
        mS, vS = moments(L, truth_S(L), w, K)
        mg, vg = moments(L, truth_g(L), w, K)
        rows.append((n * (mg - mS) ** 2 / vS, 1 if mg > mS else (-1 if mg < mS else 0)))
    return rows


# ------------------------------------------------------------ joint laws
def joint_vectors(L):
    K = L // 25
    fam = window_family(L)
    def vec(y):
        out = []
        for w in fam:
            k = dist(y, w)
            out.append(0 if k <= K else (-1) ** k * 59 ** (L - k))
        return tuple(out)
    return fam, [vec(y) for y in product(LETTERS, repeat=L)]


def joint_state_counts(nmax):
    L = 2
    fam, reads = joint_vectors(L)
    cur = {tuple([0] * len(fam))}
    counts = []
    for _ in range(nmax):
        cur = {tuple(a + b for a, b in zip(s, v)) for s in cur for v in reads}
        counts.append(len(cur))
    return counts


def joint_rows(nmax):
    """Exact n-fold law of the window vector at L = 2: (n, H, H<=1/8, mintail)."""
    L, K = 2, 0
    fam, _ = joint_vectors(L)
    def vec(y):
        out = []
        for w in fam:
            k = dist(y, w)
            out.append(Rat(0) if k <= K else Rat(59, 56) ** L * Rat(-1, 59) ** k)
        return tuple(out)
    qS, qg = read_law(truth_S(L), L), read_law(truth_g(L), L)
    readsS = [(vec(y), p) for y, p in qS.items() if p]
    readsg = [(vec(y), p) for y, p in qg.items() if p]
    lawS = {tuple([Rat(0)] * len(fam)): Rat(1)}
    lawg = {tuple([Rat(0)] * len(fam)): Rat(1)}
    rows = []
    for n in range(1, nmax + 1):
        nS, ng = {}, {}
        for a, pa in lawS.items():
            for v, pv in readsS:
                b = tuple(x + z for x, z in zip(a, v))
                nS[b] = nS.get(b, Rat(0)) + pa * pv
        for a, pa in lawg.items():
            for v, pv in readsg:
                b = tuple(x + z for x, z in zip(a, v))
                ng[b] = ng.get(b, Rat(0)) + pa * pv
        lawS, lawg = nS, ng
        ell = []
        for i in range(len(fam)):
            atoms = sorted({v[i] for v in lawg})
            e = None
            for a in atoms:
                if sum(p for v, p in lawg.items() if v[i] >= a) >= Rat(7, 8):
                    e = a
            ell.append(e)
        H = sum(p for v, p in lawS.items() if all(v[i] >= ell[i] for i in range(len(fam))))
        mintail = min(sum(p for v, p in lawS.items() if v[i] >= ell[i]) for i in range(len(fam)))
        rows.append((n, H, H <= Rat(1, 8), mintail))
    return rows


# ---------------------------------------------------------------- blocks
def block_shift():
    for L in range(2, 7):
        fam = window_family(L)
        base, B = (A,) * L, (C,) + (A,) * (L - 2) + (C,)
        for y in product(LETTERS, repeat=L):
            k0 = dist(y, base)
            for j in range(L):
                assert dist(y, fam[1 + j]) == k0 + (1 if y[j] == A else 0) - (1 if y[j] == C else 0)
            assert dist(y, B) == (k0 + (1 if y[0] == A else 0) - (1 if y[0] == C else 0)
                                  + (1 if y[L - 1] == A else 0) - (1 if y[L - 1] == C else 0))
            assert sum(dist(y, fam[1 + j]) for j in range(L)) == \
                L * (L - y.count(A)) + y.count(A) - y.count(C)
        require(True, "[shift] all three shift identities, every 4^%d read, L = %d" % (L, L))


def block_family():
    for L in range(2, 13):
        WS, Wg = circ(truth_S(L), L), circ(truth_g(L), L)
        rows = family(L)
        for role, w, mg, mS in rows:
            assert Wg.get(w, 0) == mg and WS.get(w, 0) == mS
        assert set(Wg) == {w for _, w, _, _ in rows}
        assert set(WS) == {w for _, w, _, _ in rows if role_of(rows, w) != "B"}
        assert sum(Wg.values()) == 2 * L + 12 and sum(WS.values()) == L + 6
        require(True, "[family] {A^L} u {w_j} u {B} with multiplicities, L = %d" % L)


def role_of(rows, w):
    for role, v, _, _ in rows:
        if v == w:
            return role
    return None


def block_spectral():
    for L in range(2, 6):
        S, g = truth_S(L), truth_g(L)
        qS, qg = read_law(S, L), read_law(g, L)
        m = 2 * L + 12
        assert sum(qS.values()) == 1 and sum(qg.values()) == 1
        for y in product(LETTERS, repeat=L):
            lhs = qg.get(y, Rat(0)) - qS.get(y, Rat(0))
            rhs = (channel((A,) * L, y) + channel((C,) + (A,) * (L - 2) + (C,), y)
                   - channel((C,) + (A,) * (L - 1), y) - channel((A,) * (L - 1) + (C,), y)) / m
            assert lhs == rhs
        require(True, "[spectral] q_g - q_S identity on every 4^%d read, L = %d" % (L, L))
        tv = sum(abs(qg.get(y, Rat(0)) - qS.get(y, Rat(0))) for y in product(LETTERS, repeat=L)) / 2
        assert tv <= Rat(2, m)
        require(True, "[spectral] exact TV = %s <= 2/m = %s, L = %d" % (tv, Rat(2, m), L))
        stats = [lambda y, w=w: 1 if dist(y, w) > L // 25 else 0 for w in window_family(L)]
        stats += [lambda y: 1 if y[0] == A else 0, lambda y: Rat(len(set(y)), 7)]
        for Phi in stats:
            eg = sum(p * Phi(y) for y, p in qg.items())
            es = sum(p * Phi(y) for y, p in qS.items())
            ev = lambda v: sum(channel(v, y) * Phi(y) for y in product(LETTERS, repeat=L))
            assert eg - es == (ev((A,) * L) + ev((C,) + (A,) * (L - 2) + (C,))
                               - ev((C,) + (A,) * (L - 1)) - ev((A,) * (L - 1) + (C,))) / m
        require(True, "[spectral] mean identity for %d statistics, L = %d" % (len(stats), L))


def block_profile():
    for L in range(2, 13):
        for role, w, _, _ in family(L):
            ps = {k: v for k, v in profile_slow(truth_S(L), w).items() if v}
            pg = {k: v for k, v in profile_slow(truth_g(L), w).items() if v}
            if profile_fast(truth_S(L), w) != profile_slow(truth_S(L), w):
                raise AssertionError("profile_fast disagrees at L = %d" % L)
            assert sum(ps.values()) == L + 6 and sum(pg.values()) == 2 * L + 12
            if role == "A^L":
                assert ps == {0: 6, 1: L}
                assert pg == {0: 13, 1: 2 * L - 2, 2: 1}
            elif role == "B":
                assert ps == {k: v for k, v in {1: 2, 2: 6, 3: L - 2}.items() if v}
                assert pg == {k: v for k, v in {0: 1, 1: 2, 2: 13, 3: 2 * L - 4}.items() if v}
            elif role in ("w_0", "w_%d" % (L - 1)):
                assert ps == {0: 1, 1: 6, 2: L - 1}
                assert pg == {k: v for k, v in {0: 1, 1: 14, 2: 2 * L - 3}.items() if v}
            else:
                assert ps == {0: 1, 1: 6, 2: L - 1}
                assert pg == {k: v for k, v in {0: 2, 1: 13, 2: 2 * L - 4, 3: 1}.items() if v}
        require(True, "[profile] Lemma 3.3 rows for every family word, L = %d" % L)


def block_three():
    for L in range(2, 5):
        qg, qS = read_law(truth_g(L), L), read_law(truth_S(L), L)
        K = L // 25
        def F(w, y):
            k = dist(y, w)
            return Rat(0) if k <= K else Rat(59, 56) ** L * Rat(-1, 59) ** k
        delta = {}
        for role, w, _, _ in family(L):
            delta[role] = (sum(p * F(w, y) for y, p in qg.items())
                           - sum(p * F(w, y) for y, p in qS.items()))
        assert delta["B"] == delta["A^L"] and delta["w_0"] == -delta["A^L"]
        assert delta["w_%d" % (L - 1)] == -delta["A^L"]
        mids = {delta["w_%d" % j] for j in range(1, L - 1)}
        assert len(mids) <= 1
        require(True, "[three] three values from the full read law, L = %d, D_A = %s"
                % (L, delta["A^L"]))
    for L in range(2, 15):
        K = L // 25
        delta = {}
        for role, w, _, _ in family(L):
            mg, _ = moments(L, truth_g(L), w, K)
            mS, _ = moments(L, truth_S(L), w, K)
            delta[role] = mg - mS
        assert delta["B"] == delta["A^L"] and delta["w_0"] == -delta["A^L"]
        assert delta["w_%d" % (L - 1)] == -delta["A^L"]
        if L >= 4:
            mids = {delta["w_%d" % j] for j in range(1, L - 1)}
            assert len(mids) == 1
        require(True, "[three] three values from G_d, L = %d, D_A = %s" % (L, delta["A^L"]))


TABLE1 = {398: -1, 420: 1, 421: -1, 443: 1, 465: 1, 487: -1, 509: 1,
          510: -1, 531: -1, 532: 1, 553: 1, 554: -1, 575: -1, 576: 1}
EXCEPTIONS = [398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576]


def dA(L):
    K = L // 25
    mg, _ = moments(L, truth_g(L), (A,) * L, K)
    mS, _ = moments(L, truth_S(L), (A,) * L, K)
    return mg - mS


def block_table():
    signs = {L: (1 if dA(L) > 0 else (-1 if dA(L) < 0 else 0)) for L in EXCEPTIONS}
    assert signs == TABLE1, (signs, TABLE1)
    require(True, "[table] the note's Table 1 sign of D_A at all fourteen exceptions")
    assert set(signs.values()) == {1, -1}
    require(True, "[table] the sign of D_A is not constant on the exceptions")
    for L in range(4, 601, 37):
        w0 = (C,) + (A,) * (L - 1)
        mg, _ = moments(L, truth_g(L), w0, L // 25)
        mS, _ = moments(L, truth_S(L), w0, L // 25)
        assert dA(L) + (mg - mS) == 0
    require(True, "[table] Delta(A^L) + Delta(w_0) = 0 at sampled L")


def block_pd():
    for L in range(2, 5):
        v = (A,) * L
        for d in range(0, L + 1):
            w = (C,) * d + (A,) * (L - d)
            cnt = {}
            for y in product(LETTERS, repeat=L):
                k = dist(y, w)
                cnt[k] = cnt.get(k, Rat(0)) + channel(v, y)
            full = pd_full(L, d)
            for k in range(L + 1):
                assert cnt.get(k, Rat(0)) == full[k]
        require(True, "[pd] P_d(k) = [z^k](19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d), L = %d" % L)


def block_moment():
    for L in range(2, 21):
        K = L // 25
        for d in range(0, min(3, L) + 1):
            P = pd_full(L, d)
            direct1 = sum(p * Rat(-1, 59) ** k for k, p in enumerate(P) if k > K)
            direct2 = sum(p * Rat(1, 59 ** 2) ** k for k, p in enumerate(P) if k > K)
            assert g_of(L, d, K) == Rat(59, 56) ** L * direct1
            assert g2_of(L, d, K) == Rat(59, 56) ** (2 * L) * direct2
            for k in range(0, min(K, L) + 1):
                assert pd_single(L, d, k) == P[k]
        require(True, "[moment] G_d and G2_d closed forms equal the full-pmf sums, L = %d" % L)


def block_cost():
    for L in range(4, 41):
        K = L // 25
        for d in range(4):
            terms = []
            near_sum(L, d, K, Rat(-1, 59), terms)
            assert len(terms) <= (K + 1) * (min(d, K) + 1) <= 4 * (K + 1)
    require(True, "[cost] at most (K_L+1)(d+1) <= 4(K_L+1) terms per (window, d), L = 4..40")


def block_barrier():
    found = [L for L in range(4, 601) if barrier(L) < Rat(3, 8)]
    assert found == EXCEPTIONS, found
    require(True, "[barrier] the exception tuple on [4,600] is the note's fourteen")


def scan_pair(lo, hi):
    """L in [lo,hi] with no positive-shift >= 5 window, and with no |shift| >= 5."""
    bad_signed, bad_abs = [], []
    for L in range(lo, hi + 1):
        rows = shift_squares(L)
        if not any(sg > 0 and r >= 25 for r, sg in rows):
            bad_signed.append(L)
        if not any(r >= 25 for r, _ in rows):
            bad_abs.append(L)
    return bad_signed, bad_abs


def block_scan(lo=4, hi=290):
    bad_signed, bad_abs = scan_pair(lo, hi)
    assert not bad_signed, bad_signed
    require(True, "[scan] every L in [%d,%d] has a window with POSITIVE shift >= 5" % (lo, hi))
    assert not bad_abs, bad_abs
    require(True, "[scan] every L in [%d,%d] has a window with |shift| >= 5" % (lo, hi))


SIGN_W1 = {398: 1, 420: -1, 421: -1, 443: 1, 465: -1, 487: 1, 509: -1,
           510: -1, 531: 1, 532: 1, 553: -1, 554: -1, 575: 1, 576: 1}


def block_margin():
    for L in EXCEPTIONS:
        rows = shift_squares(L)
        best = max(range(len(rows)), key=lambda i: rows[i][0])
        assert best == 2, (L, best)                      # w_1
        assert rows[2][0] >= 25
        assert rows[2][1] == SIGN_W1[L]
    require(True, "[margin] at the fourteen: w_1 maximises |shift|, |shift| >= 5, sign as tabulated")
    for L in (398, 420, 465, 576):
        assert shift_squares(L)[2][0] >= 3600
    require(True, "[margin] at L = 398, 420, 465, 576: |shift| at w_1 >= 60")
    for L in (420, 421, 465, 509, 510, 553, 554):
        assert shift_squares(L)[2][1] == -1
    require(True, "[margin] the w_1 shift is NEGATIVE at the seven L = 420, 421, 465, 509, 510, 553, 554")
    best_pos = {L: max([r for r, sg in shift_squares(L) if sg > 0] or [Rat(0)])
                for L in EXCEPTIONS}
    assert best_pos[465] < 25
    require(True, "[margin] at L = 465 the largest POSITIVE shift over the family is < 5 (exactly %s)"
            % (float(best_pos[465]) ** 0.5,))


def block_joint():
    counts = joint_state_counts(14)
    assert counts == [9, 44, 156, 450, 1122, 2508, 5148, 9867, 17875, 30888,
                      51272, 82212, 127908, 193800], counts
    require(True, "[joint] n-fold state counts 9, 44, ..., 193800 for n = 1..14 at L = 2")


def block_vacuity(nmax):
    rows = joint_rows(nmax)
    for n, H, H_le, mintail in rows:
        assert not H_le, (n, H)
    require(True, "[vacuity] (MW) hypothesis false at L = 2, n = 1..%d (recorded, not used)" % nmax)


def block_pin():
    assert n_star(4) == 14720000 and n_star(25) == 3841847360
    assert n_star(398) == 1382694669697024
    require(True, "[pin] n_L at L = 4, 25, 398")


def main():
    long = "--long" in sys.argv
    print("verify_506_x10_o7_mw_audit" + (" --long" if long else ""))
    block_shift()
    block_family()
    block_spectral()
    block_profile()
    block_three()
    block_table()
    block_pd()
    block_moment()
    block_cost()
    block_barrier()
    block_scan()
    block_margin()
    block_joint()
    block_vacuity(10 if long else 6)
    block_pin()
    print("OK (%d exact checks)" % PASSED[0])


if __name__ == "__main__":
    main()
