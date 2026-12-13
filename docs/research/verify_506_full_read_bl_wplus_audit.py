#!/usr/bin/env python3
"""Independent exact verifier for the wplus COLLAPSE audit (506 milestone 2).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
Finite checks are evidence for the listed instances/ranges only; the
all-parameter statements are proved in
full-read-bl-wplus-audit-506.md.  Nothing here reuses the shipped
wplus verifier's code: profiles are recomputed from words with
integer bitmasks (binary C11 profiles after the determination check
[A2], full lag profiles for alphabets 3 and 4).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


# ---------------------------------------------------------------- helpers
def popcnt(x):
    return x.bit_count()


def primitive(w):
    """No nontrivial rotation fixes w (cyclic word)."""
    n = len(w)
    return all(any(w[i] != w[(i + s) % n] for i in range(n)) for s in range(1, n))


def mask_of(w):
    m = 0
    for i, b in enumerate(w):
        if b:
            m |= 1 << i
    return m


def rot_mask(m, t, n):
    full = (1 << n) - 1
    t %= n
    if t == 0:
        return m & full
    return ((m << t) | (m >> (n - t))) & full


def c_same(masks_a, masks_b, t, n):
    return popcnt(masks_a & rot_mask(masks_b, t, n))


def lag_matrix_direct(w, t, alpha):
    n = len(w)
    return tuple(
        Fraction(sum(1 for i in range(n) if w[i] == a and w[(i + t) % n] == b), n)
        for a in range(alpha)
        for b in range(alpha)
    )


def window_count_vectors(w, L, alpha):
    n = len(w)
    out = []
    for r in range(n):
        c = [0] * alpha
        for j in range(L):
            c[w[(r + j) % n]] += 1
        out.append(tuple(c))
    return out


def w_block_direct(w, L, alpha):
    vecs = window_count_vectors(w, L, alpha)
    n = len(vecs)
    total = Fraction(0)
    for a in range(alpha):
        mean = Fraction(sum(v[a] for v in vecs), n)
        total += sum((Fraction(v[a]) - mean) ** 2 for v in vecs) / n
    return total


def all_zero_direct(S, g, alpha):
    L = len(g)
    h = len(S)
    g0 = h - L
    for s in range(1, L):
        if lag_matrix_direct(S, g0 + s, alpha) != lag_matrix_direct(g, s, alpha):
            return False
    return True


def same_lag_direct(S, g, alpha):
    L = len(g)
    for t in range(1, L):
        if lag_matrix_direct(S, t, alpha) != lag_matrix_direct(g, t, alpha):
            return False
    return True


def order1_equal(S, g, alpha):
    h, L = len(S), len(g)
    return all(
        Fraction(S.count(a), h) == Fraction(g.count(a), L) for a in range(alpha)
    )


def bin_profile_from_mask(m, n, lags):
    """(p1, C11(t)/n for t=1..lags) as exact Fractions."""
    return (
        Fraction(popcnt(m), n),
        tuple(Fraction(c_same(m, m, t, n), n) for t in range(1, lags + 1)),
    )


def full_profile(w, alpha, lags):
    n = len(w)
    masks = []
    for a in range(alpha):
        masks.append(sum(1 << i for i, x in enumerate(w) if x == a))
    key = [tuple(Fraction(popcnt(m), n) for m in masks)]
    for t in range(1, lags + 1):
        key.append(
            tuple(
                Fraction(c_same(masks[a], masks[b], t, n), n)
                for a in range(alpha)
                for b in range(alpha)
            )
        )
    return tuple(key)


# ---------------------------------------------------------------- [A]
def check_a():
    # Triangular identity per letter and summed, cyclic windows.
    total_words = 0
    for n in range(2, 10):
        for w in product((0, 1), repeat=n):
            total_words += 1
            for L in range(2, n + 1):
                # per-letter second moment, binary
                vecs = window_count_vectors(w, L, 2)
                for a in (0, 1):
                    counts = [v[a] for v in vecs]
                    e2_direct = Fraction(sum(c * c for c in counts), n)
                    p_aa0 = Fraction(counts and sum(1 for x in w if x == a), n)
                    rhs = L * p_aa0 + 2 * sum(
                        (L - t)
                        * Fraction(
                            sum(
                                1
                                for i in range(n)
                                if w[i] == a and w[(i + t) % n] == a
                            ),
                            n,
                        )
                        for t in range(1, L)
                    )
                    assert e2_direct == rhs, (w, L, a)
                assert w_block_direct(w, L, 2) == sum(
                    Fraction(sum(v[a] * v[a] for v in vecs), n)
                    - Fraction(sum(v[a] for v in vecs), n) ** 2
                    for a in (0, 1)
                )
    for w in product((0, 1, 2), repeat=7):
        for L in (3, 4, 7):
            assert w_block_direct(w, L, 3) == sum(
                L * Fraction(sum(1 for x in w if x == a), 7)
                + 2
                * sum(
                    (L - t)
                    * Fraction(
                        sum(
                            1
                            for i in range(7)
                            if w[i] == a and w[(i + t) % 7] == a
                        ),
                        7,
                    )
                    for t in range(1, L)
                )
                - (L * Fraction(sum(1 for x in w if x == a), 7)) ** 2
                for a in range(3)
            )
    for w in product((0, 1, 2, 3), repeat=6):
        wb = w_block_direct(w, 4, 4)
        tri = Fraction(0)
        for a in range(4):
            p0 = Fraction(sum(1 for x in w if x == a), 6)
            tri += (
                4 * p0
                + 2
                * sum(
                    (4 - t)
                    * Fraction(
                        sum(
                            1
                            for i in range(6)
                            if w[i] == a and w[(i + t) % 6] == a
                        ),
                        6,
                    )
                    for t in range(1, 4)
                )
                - (4 * p0) ** 2
            )
        assert wb == tri
    print(
        "[ok] [A] triangular identity E[count^2]=L*R0+2*sum (L-t)Rt: "
        "all binary words N=2..9 all L=2..N per letter, all ternary N=7 "
        "L=3,4,7, all alphabet-4 N=6 L=4 (exact Fractions)"
    )


def check_a2():
    # Binary determination: full lag matrix from C11(t) and letter counts.
    for n in (8, 9, 10):
        for w in product((0, 1), repeat=n):
            c1 = sum(w)
            c0 = n - c1
            for t in range(1, n):
                c11 = sum(1 for i in range(n) if w[i] == 1 and w[(i + t) % n] == 1)
                mat = (
                    c0 - c1 + c11,
                    c1 - c11,
                    c1 - c11,
                    c11,
                )
                assert mat == tuple(
                    sum(
                        1
                        for i in range(n)
                        if w[i] == a and w[(i + t) % n] == b
                    )
                    for a in (0, 1)
                    for b in (0, 1)
                ), (w, t)
    print(
        "[ok] [A2] binary lag-matrix determination from C11+counts: "
        "all binary words N=8,9,10 every lag (exact integers)"
    )


def check_a_lin():
    # Diagnostic (finite): the cyclic triangular identity FAILS for the
    # non-cyclic (linear-start) second moment, showing cyclic windows
    # are the load-bearing definition (as in the sources).
    found = None
    for w in product((0, 1), repeat=8):
        L = 5
        n = 8
        a = 1
        lin_counts = [
            sum(1 for j in range(L) if w[r + j] == a) for r in range(n - L + 1)
        ]
        e2_lin = Fraction(sum(c * c for c in lin_counts), len(lin_counts))
        rhs = L * Fraction(sum(w), n) + 2 * sum(
            (L - t)
            * Fraction(
                sum(1 for i in range(n) if w[i] == a and w[(i + t) % n] == a), n
            )
            for t in range(1, L)
        )
        if e2_lin != rhs:
            found = (w, lin_counts, e2_lin, rhs)
            break
    assert found is not None
    w, counts, e2_lin, rhs = found
    print(
        f"    NUMERIC-INT linear-window diagnostic: w={w} L=5 a=1 linear "
        f"starts counts={counts} E_lin[count^2]={e2_lin} != cyclic-triangular "
        f"RHS={rhs} (exact; cyclic hypothesis essential, finite instance)"
    )
    print("[ok] [A3] linear (non-cyclic) windows break the triangular RHS (finite diagnostic)")


# ---------------------------------------------------------------- [B]
def check_b():
    cases = [
        (2, 4, 5),
        (2, 4, 6),
        (2, 5, 7),
        (2, 6, 8),
        (2, 6, 9),
        (3, 4, 5),
    ]
    grand = 0
    no_order1 = 0
    for alpha, L, h in cases:
        g0 = h - L
        # precompute lag matrices per word: lags 1..len-1
        def profiles(words):
            out = []
            for w in words:
                n = len(w)
                out.append(
                    (w, tuple(lag_matrix_direct(w, t, alpha) for t in range(1, n)))
                )
            return out

        gs = profiles(product(range(alpha), repeat=L))
        Ss = profiles(product(range(alpha), repeat=h))
        equiv = 0
        total = 0
        for g, gp in gs:
            for S, sp in Ss:
                total += 1
                allzero = all(sp[g0 + s - 1] == gp[s - 1] for s in range(1, L))
                samelag = all(sp[t - 1] == gp[t - 1] for t in range(1, L))
                assert allzero == samelag, (alpha, L, h, g, S)
                equiv += 1
                if not order1_equal(S, g, alpha):
                    no_order1 += 1
        grand += total
        print(
            f"    NUMERIC-INT SL alpha={alpha} L={L} h={h}: pairs={total} "
            f"all-zero<->same-lag holds on all (exact)"
        )
    print(
        f"[ok] [B] Lemma SL equivalence exhaustive on listed pairs "
        f"({grand} pairs; {no_order1} of them without order-1 equality, "
        f"so SL itself needs no order-1 hypothesis; exact Fractions)"
    )


# ---------------------------------------------------------------- [C]
def assert_collapse_pair(S, g, alpha):
    L = len(g)
    h = len(S)
    d = gcd(L, h)
    assert order1_equal(S, g, alpha)
    assert all_zero_direct(S, g, alpha)
    assert same_lag_direct(S, g, alpha)
    assert w_block_direct(S, L, alpha) == 0
    # gamma_Let = lambda^2 [W_block + L^2 sum (p_a(S)-p_a(g))^2] = 0
    gamma = Fraction(196, 225) * (
        w_block_direct(S, L, alpha)
        + L * L * sum((Fraction(S.count(a), h) - Fraction(g.count(a), L)) ** 2 for a in range(alpha))
    )
    assert gamma == 0
    vecs = window_count_vectors(S, L, alpha)
    assert all(v == vecs[0] for v in vecs)
    assert vecs[0] == tuple(g.count(a) for a in range(alpha))
    assert all(S[(i + L) % h] == S[i] for i in range(h))
    assert all(S[(i + d) % h] == S[i] for i in range(h))
    assert not primitive(S), ("primitive S collapse match", S, g)
    if d < L:
        assert all(g[(i + d) % L] == g[i] for i in range(L))


def check_c():
    # Binary pairs via C11 profile (determination [A2]); every match is
    # rechecked with direct full lag matrices in assert_collapse_pair.
    for L, h in ((4, 5), (4, 6), (6, 8), (6, 9), (6, 10), (8, 12), (9, 12), (10, 15), (12, 18)):
        d = gcd(L, h)
        mp = defaultdict(list)
        for g in product((0, 1), repeat=L):
            mp[bin_profile_from_mask(mask_of(g), L, L - 1)].append(g)
        matches = 0
        for S in product((0, 1), repeat=h):
            key = bin_profile_from_mask(mask_of(S), h, L - 1)
            for g in mp.get(key, ()):  # candidates; direct recheck decides
                if same_lag_direct(S, g, 2) and order1_equal(S, g, 2):
                    matches += 1
                    assert_collapse_pair(S, g, 2)
        print(
            f"    NUMERIC-INT collapse binary L={L} h={h} d={d}: "
            f"order1+same-lag matches={matches}, primitive-S matches=0 (exact)"
        )
    # Alphabets 3 and 4 via full profiles.
    for alpha, L, h in ((3, 6, 9), (3, 4, 6), (4, 4, 6)):
        d = gcd(L, h)
        mp = defaultdict(list)
        for g in product(range(alpha), repeat=L):
            mp[full_profile(g, alpha, L - 1)].append(g)
        matches = 0
        for S in product(range(alpha), repeat=h):
            key = full_profile(S, alpha, L - 1)
            for g in mp.get(key, ()):
                matches += 1
                assert_collapse_pair(S, g, alpha)
        print(
            f"    NUMERIC-INT collapse alpha={alpha} L={L} h={h} d={d}: "
            f"order1+same-lag matches={matches}, primitive-S matches=0 (exact)"
        )
    print(
        "[ok] [C] exhaustive pair search (listed alphabets/lengths): every "
        "order-1+same-lag/all-zero match has W_block=0, gamma=0, constant "
        "counts, S period d, S non-primitive (finite evidence only)"
    )


# ---------------------------------------------------------------- [D]
def check_d():
    checked = 0
    inrange = 0
    for alpha, hmax in ((2, 12), (3, 8), (4, 7)):
        for h in range(3, hmax + 1):
            for w in product(range(alpha), repeat=h):
                for L in range(2, h):
                    checked += 1
                    if L < h < 2 * L:
                        inrange += 1
                    vecs = window_count_vectors(w, L, alpha)
                    const = all(v == vecs[0] for v in vecs)
                    shiftL = all(w[(i + L) % h] == w[i] for i in range(h))
                    d = gcd(L, h)
                    shiftd = all(w[(i + d) % h] == w[i] for i in range(h))
                    assert const == shiftL == shiftd, (alpha, w, L)
        print(
            f"    NUMERIC-INT constant<->shiftL<->shiftd alpha={alpha} "
            f"h<={hmax}: word-L checks cumulative={checked} (exact)"
        )
    # Positive Bezout multiplier: k in 1..h1 with kL = d (mod h), for all
    # 2<=L<h<=300, built as the inverse of L1 modulo h1 (exact).
    for L in range(2, 301):
        for h in range(L + 1, 301):
            d = gcd(L, h)
            L1, h1 = L // d, h // d
            assert gcd(L1, h1) == 1 and h1 >= 2
            k = pow(L1, -1, h1)
            assert 1 <= k < h1 and (k * L) % h == d
    # The shipped verifier's large sample, recomputed by inverse:
    L, h = 3035232, 3035328
    d = gcd(L, h)
    k = pow(L // d, -1, h // d)
    assert (k * L) % h == d
    print(
        f"[ok] [D] constant counts <=> shift-by-L <=> shift-by-d on all "
        f"listed words ({checked} word-L checks, {inrange} with L<h<2L); "
        f"positive Bezout k for all 2<=L<h<=300 and at (3035232,3035328) (exact)"
    )


# ---------------------------------------------------------------- [E]
def check_e():
    # d>=10 direct exhaustive binary g-alone filter at (L1,h1,d)=(2,3,10):
    # L=20, h=30, g0=10, e=1.  Necessary conditions from an order-1
    # same-lag partner S: ones count even (=2*k1), C_g(t) all entries
    # even (L1=2 divides all lag counts), autocorrelation period g0,
    # and the (1,1) entry of (S1).  Survivors must be exactly period-10.
    N = 20
    survivors = []
    enumerated = 0
    for k1 in range(11):
        ones = 2 * k1
        for pos in combinations(range(N), ones):
            enumerated += 1
            m = 0
            for p in pos:
                m |= 1 << p
            cs = [0] * N
            ok = True
            for t in range(1, N):
                c = c_same(m, m, t, N)
                cs[t] = c
                if c % 2:
                    ok = False
                    break
            if not ok:
                continue
            if any(cs[t + 10] != cs[t] for t in range(1, 10)):
                continue
            if sum(cs[1:11]) // 2 != k1 * k1:  # (S1) at (1,1), e=1
                continue
            w = tuple(1 if (m >> i) & 1 else 0 for i in range(N))
            survivors.append(w)
    assert enumerated == 524288, enumerated
    assert len(survivors) == 1024, len(survivors)
    for w in survivors:
        assert all(w[(i + 10) % N] == w[i] for i in range(N))
        assert not primitive(w)
        # full direct recheck of the three filter conditions
        for t in range(1, N):
            mat = lag_matrix_direct(w, t, 2)
            assert all((x * N).denominator == 1 and (x * N) % 2 == 0 for x in mat)
    print(
        "[ok] [E] d=10 binary exhaustive g-alone filter (L1,h1)=(2,3): "
        "524288 even-count words length20 -> 1024 survivors, exactly the "
        "period-10 words, none primitive (finite evidence only)"
    )


# ---------------------------------------------------------------- [F]
def gen_orders(counts):
    if all(c == 0 for c in counts):
        yield ()
        return
    for i, c in enumerate(counts):
        if c:
            nc = list(counts)
            nc[i] -= 1
            for rest in gen_orders(tuple(nc)):
                yield (i,) + rest


def cyc_kmers(w, k):
    n = len(w)
    return Counter(tuple(w[(i + j) % n] for j in range(k)) for i in range(n))


def check_f():
    templates = [
        ("A10 a^9b", ["0", "000000001"], [1, 1]),
        ("B10 0010010010", ["001", "0010010"], [1, 1]),
        ("FG11 a^10b", ["0", "000000001"], [2, 1]),
        ("FG12 a^11b", ["0", "000000001"], [3, 1]),
        ("FG11b2 a^9b^2", ["0", "0000000011"], [1, 1]),
        ("FG13b2 a^11b^2", ["0", "0000000011"], [3, 1]),
    ]
    param_sets = [(3, 5), (2, 3)]
    for name, segstr, mu in templates:
        segs = [tuple(int(ch) for ch in s) for s in segstr]
        B = []
        for s, c in zip(segs, mu):
            for _ in range(c):
                B.extend(s)
        B = tuple(B)
        d = len(B)
        Bk = cyc_kmers(B, 9)
        for L1, h1 in param_sets:
            gwords = []
            swords = []
            for scale, store in ((L1, gwords), (h1, swords)):
                counts = tuple(mu[i] * scale for i in range(len(segs)))
                expect = 1
                rem = sum(counts)
                for c in counts:
                    expect *= comb(rem, c)
                    rem -= c
                made = 0
                for seq in gen_orders(counts):
                    w = []
                    for i in seq:
                        w.extend(segs[i])
                    w = tuple(w)
                    made += 1
                    assert len(w) == scale * d
                    assert cyc_kmers(w, 9) == {kk: vv * scale for kk, vv in Bk.items()}
                    store.append(w)
                assert made == expect, (name, scale, made, expect)
            Lg = L1 * d
            hg = h1 * d
            mp = defaultdict(list)
            for g in gwords:
                mp[bin_profile_from_mask(mask_of(g), Lg, Lg - 1)].append(g)
            matches = 0
            for S in swords:
                key = bin_profile_from_mask(mask_of(S), hg, Lg - 1)
                for g in mp.get(key, ()):
                    matches += 1
                    assert_collapse_pair(S, g, 2)
            print(
                f"    NUMERIC-INT template {name} d={d} (L1,h1)=({L1},{h1}): "
                f"g-orders={len(gwords)} S-orders={len(swords)} E9 pairs all-zero/"
                f"same-lag matches={matches}, primitive matches=0 (exact)"
            )
    print(
        "[ok] [F] branching/FG templates (tiny2 a^9b, tiny4 types A/B and "
        "a^{d-1}b / a^{d-2}b^2 excursion templates) at (3,5) and (2,3): "
        "exhaustive excursion orders, all-zero matches exactly periodic "
        "(finite evidence only)"
    )


# ---------------------------------------------------------------- [G]
def check_g():
    # Single-P block templates, M=10 (so d=10), (L1,h1)=(3,5), binary
    # Q,P with popcount 5, P!=Q: g=Q^2 P, S=Q^4 P.  Finite evidence.
    def words_k(n, k):
        out = []
        for pos in combinations(range(n), k):
            w = [0] * n
            for p in pos:
                w[p] = 1
            out.append(tuple(w))
        return out

    def mask_repeat(blocks):
        m = 0
        shift = 0
        for b in blocks:
            m |= mask_of(b) << shift
            shift += len(b)
        return m

    blocks = words_k(10, 5)
    assert len(blocks) == 252
    mp = defaultdict(list)
    pairs = 0
    for Q in blocks:
        for P in blocks:
            if P == Q:
                continue
            pairs += 1
            gm = mask_repeat([Q, Q, P])
            mp[bin_profile_from_mask(gm, 30, 29)].append((Q, P))
    matches = 0
    for Q in blocks:
        for P in blocks:
            if P == Q:
                continue
            sm = mask_repeat([Q, Q, Q, Q, P])
            key = bin_profile_from_mask(sm, 50, 29)
            for (Q2, P2) in mp.get(key, ()):
                g = Q2 + Q2 + P2
                S = Q + Q + Q + Q + P
                if same_lag_direct(S, g, 2) and order1_equal(S, g, 2):
                    matches += 1
                    assert_collapse_pair(S, g, 2)
    assert pairs == 252 * 251
    print(
        f"[ok] [G] single-P templates M=10 popcount5 (L1,h1)=(3,5): "
        f"{pairs} P!=Q pairs, all-zero/same-lag matches={matches} "
        f"(finite evidence only; BT case)"
    )


# ---------------------------------------------------------------- [H]
def check_h():
    # Sporadic tiny2 word at (L1,h1,d)=(3,5,8): divisibility + period-g0
    # hold, (S1) and 9-mer divisibility fail, word primitive.
    w = tuple(int(ch) for ch in "100110011101010001000000")
    assert len(w) == 24 and w.count(1) == 9 and w.count(0) == 15
    assert primitive(w)
    assert not all(w[(i + 8) % 24] == w[i] for i in range(24))
    for t in range(1, 24):
        mat = lag_matrix_direct(w, t, 2)
        assert all((x * 24) % 3 == 0 for x in mat), t
    for t in range(1, 8):
        assert lag_matrix_direct(w, t + 16, 2) == lag_matrix_direct(w, t, 2)
    s1_00 = sum(
        (lag_matrix_direct(w, r, 2)[0] * 24) // 3 for r in range(1, 17)
    )
    s1_11 = sum(
        (lag_matrix_direct(w, r, 2)[3] * 24) // 3 for r in range(1, 17)
    )
    assert (s1_00, s1_11) == (48, 16)
    assert (s1_00, s1_11) != (50, 18)  # e*k^2 for k=(5,3), e=2
    kmers = cyc_kmers(w, 9)
    assert len(kmers) == 24 and all(v == 1 for v in kmers.values())
    print(
        "[ok] [H] sporadic (3,5,8) word: divisibility+period-g0 hold, "
        "primitive, (S1) sums (48,16)!=(50,18), 24 distinct 9-mers "
        "(exact finite instance; no same-lag partner, so no COLLAPSE conflict)"
    )


# ---------------------------------------------------------------- [I]
def check_i():
    theta = Fraction(98, 225) ** 2 * 250 * 10**9 / (253 * 6125)
    assert theta == Fraction(627200000, 20493)
    assert theta.numerator // theta.denominator == 30605
    assert Fraction(30605) <= theta < Fraction(30606)
    bound16 = 16 * theta
    assert bound16.numerator // bound16.denominator == 489689
    assert Fraction(489689) <= bound16 < Fraction(489690)

    def let_holds(L, h):
        return theta * Fraction(h**4, L**5) >= 1

    assert let_holds(30605, 30605)
    assert not let_holds(30606, 30606)  # algebraic h=L extreme only
    # Integer-admissible refinement: h>=L+1.  (LET) is increasing in h;
    # at h=L+1 the ratio theta*(L+1)^4/L^5 = (theta/L)*(1+1/L)^4 is a
    # product of two decreasing positive factors, hence decreasing in L.
    for L in (30606, 30607, 30608, 30609):
        assert let_holds(L, L + 1), L
    assert not let_holds(30610, 30611)
    # Impossibility as stated, and the integer-sharp existence edge:
    # at maximal h=2L-1 the ratio (16*theta/L)*(1-1/(2L))^4 decreases in L.
    assert let_holds(489687, 2 * 489687 - 1)
    assert not let_holds(489688, 2 * 489688 - 1)
    assert not let_holds(489690, 2 * 489690 - 1)
    assert Fraction(489690) > bound16
    print(
        f"    NUMERIC-INT LET theta={theta} floor=30605; 16*theta floor=489689; "
        f"uniform over integer h>L holds through L=30609 (h=L+1), fails at "
        f"L=30610,h=L+1; existence at h=2L-1 holds at 489687, fails at 489688 (exact)"
    )
    print(
        "[ok] [I] LET ceiling algebra: theta=627200000/20493; L<=30605 via "
        "h>=L alone; integer h>=L+1 uniform threshold exactly 30609; "
        "(LET) impossible for L>=489690 at every h<2L (exact Fractions)"
    )


# ---------------------------------------------------------------- [J]
def check_j():
    # (196/225)(1/h) > 98/(225L) iff 2L>h: checked on a range; the
    # one-line cross-multiplication proof is in the audit note.
    for L in range(2, 400):
        for h in range(L + 1, 2 * L):
            assert Fraction(196, 225) * Fraction(1, h) > Fraction(98, 225 * L)
    for L in (2, 17, 11856, 30605, 489690):
        gamma = Fraction(0)
        phi_untr = gamma * gamma / (L * L * (1 + 3 * gamma))
        assert phi_untr == 0
    print(
        "[ok] [J] (196/225)(1/h)>98/(225L) for all checked L<400<h<2L; "
        "Phi_Let^untr=0 at gamma_Let=0 (exact)"
    )


def main():
    check_a()
    check_a2()
    check_a_lin()
    check_b()
    check_c()
    check_d()
    check_e()
    check_f()
    check_g()
    check_h()
    check_i()
    check_j()
    print("OK: all wpaudit checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
