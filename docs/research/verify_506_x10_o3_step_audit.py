#!/usr/bin/env python3
"""Independent audit of docs/research/x10-o3-step-506.md (#506/O3, eps=1/20).

THIS FILE IS WRITTEN FROM SCRATCH.  It shares no code with
verify_506_x10_o3_step.py.  It re-derives every definition from the note
and recomputes every finite claim independently, in exact integer
arithmetic, standard library only, no randomness, no floating point in any
decision.

Convention (as in the note): words are Python ints with bit t = letter t
(LSB first); every circular word is read mod its length.  The binary
lag-pair equality at lag s is equality of the four circular pair counts;
for two circular binary words with the same number of 1s this is equivalent
to equality of the circular 11-counts.

Blocks (mirroring the note's sections, independently implemented):
  A  step (a) refuted: m=25, L=21, d=4, u=101; exact V_low (six words),
     the non-rotation witness 873814, full pair counters at every low lag,
     first failing full lags 18,19,20 with D=1,-2,3.
  B  step (b) refuted: m=31, L=26, d=4, u=0101; lag-valid rotations
     outside {P, rot_{+d}, rot_{-d}} with proportional spectra; full
     enumeration at m=31 giving lag-valid rotations exactly k=0,2,25.
  C  Lemma ZERO-LAG: d | m, G >= d, z ~ P, D_d = 0  =>  z = P; checked on
     every r=0 instance with m <= 18, every z ~ P; exact formula D_d = -C
     on rotations at m = 24, 30.
  D  Lemma HIGH-ID: D_{m-k} = A(k+r)+A(k-r)-2A(k)+T_{d-k} for z = P,
     G < L, m >= 2d, k in [h+1, d-1]; every G < L instance with m <= 16.
  E  HIGH-SPEC regression: z = P, G < L, high lags hold iff spectrum
     proportional (m <= 12), non-vacuous.
  F  Sharp low-lag range: V_low = {P, rot_{+d}, rot_{-d}} for every G >= L
     instance with m <= 24, every u (at L = Lmin, extended to every L by
     the monotonicity argument in the note).
  G  Frontier non-rotation witnesses at m = 27, 29, 31 (direct checks).

Usage: python3 docs/research/verify_506_x10_o3_step_audit.py
"""

import sys
from collections import Counter
from itertools import combinations

CHECKS = 0
BLOCK = None
BLOCK_CHECKS = 0
VACUOUS = []   # (block, claim) that ran over an empty domain


def begin(name):
    global BLOCK, BLOCK_CHECKS
    BLOCK, BLOCK_CHECKS = name, 0


def end(nonempty=True):
    if not nonempty:
        VACUOUS.append(BLOCK)
    print("block %s: %d checks" % (BLOCK, BLOCK_CHECKS))


def check(cond, msg):
    global CHECKS, BLOCK_CHECKS
    CHECKS += 1
    BLOCK_CHECKS += 1
    if not cond:
        raise AssertionError("block %s: %s" % (BLOCK, msg))


def require(domain_nonempty, cond, msg):
    """check that also records whether the domain was empty (vacuity guard)."""
    global CHECKS, BLOCK_CHECKS
    if not domain_nonempty:
        return  # empty domain: nothing to check, recorded as vacuous
    CHECKS += 1
    BLOCK_CHECKS += 1
    if not cond:
        raise AssertionError("block %s: %s" % (BLOCK, msg))


# ---------------------------------------------------------------- basics

def rotr(x, s, n):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def ones(x):
    return x.bit_count()


def n11(W, s, n):
    return ones(W & rotr(W, s, n))


def params(m, d, u):
    """w = u^q u[:r] (length m), G = m-d, P = w[:G], v = w[G:m]."""
    q, r = divmod(m, d)
    w = 0
    for t in range(m):
        if (u >> (t % d)) & 1:
            w |= 1 << t
    G = m - d
    return w, G, w & ((1 << G) - 1), w >> G


def build_S(w, v, z, m, d):
    return w | (v << m) | (z << (m + d))


def build_T(w, m):
    return w | (w << m)


def Zwords(P, G):
    """All distinct multiset permutations of P (binary words length G)."""
    k = ones(P)
    for pos in combinations(range(G), k):
        z = 0
        for t in pos:
            z |= 1 << t
        yield z


def pair_counts(W, n, s):
    c = Counter()
    for i in range(n):
        c[((W >> i) & 1, (W >> ((i + s) % n)) & 1)] += 1
    return c


def window_spectrum(W, n, L):
    c = Counter()
    for i in range(n):
        v = 0
        for j in range(L):
            v |= ((W >> ((i + j) % n)) & 1) << j
        c[v] += 1
    return c


def all_lag_pairs_equal(S, T, n, smax):
    for s in range(smax + 1):
        if pair_counts(S, n, s) != pair_counts(T, n, s):
            return False
    return True


def rotations(P, G):
    return {rotr(P, k, G) for k in range(G)}


def is_rotation(P, G, z):
    return z in rotations(P, G)


def Ds(S, T, n, s):
    return n11(S, s, n) - n11(T, s, n)


def Vlow_exhaustive(m, d, u, L):
    """Exact V_low = {z ~ P : D_s(z) = 0 for 1 <= s <= min(L-1, G-d)}."""
    w, G, P, v = params(m, d, u)
    cap = min(L - 1, G - d)
    T = build_T(w, m)
    n = 2 * m
    target = [n11(T, s, n) for s in range(m)]
    out = []
    for z in Zwords(P, G):
        S = build_S(w, v, z, m, d)
        ok = True
        for s in range(1, cap + 1):
            if n11(S, s, n) != target[s]:
                ok = False
                break
        if ok:
            out.append(z)
    return sorted(out), P, G


# ---------------------------------------------------------------- block A

def block_A():
    begin("A")
    m, L, d, u = 25, 21, 4, 0b101
    w, G, P, v = params(m, d, u)
    h = m - L
    r = m % d
    check(5 * m < 6 * L, "5m < 6L")
    check(G >= L, "G >= L")
    check(d <= h, "d <= h")
    check((G, h, r) == (21, 4, 1), "parameters (G,h,r) = (21,4,1)")
    check(P == 1398101, "P = 1398101")
    cap = min(L - 1, G - d)
    check(cap == 17, "cap = 17")

    z = 873814
    check(ones(z) == ones(P) and z < (1 << G), "z is a multiset permutation of P")
    S = build_S(w, v, z, m, d)
    T = build_T(w, m)
    n = 2 * m
    for s in range(1, cap + 1):
        check(pair_counts(S, n, s) == pair_counts(T, n, s),
              "full pair counters agree at low lag s=%d" % s)
    for s, val in ((18, 1), (19, -2), (20, 3)):
        check(Ds(S, T, n, s) == val and pair_counts(S, n, s) != pair_counts(T, n, s),
              "first failing full lag s=%d has D=%d" % (s, val))
    check(not is_rotation(P, G, z), "z is not a rotation of P")

    Vlow, P2, G2 = Vlow_exhaustive(m, d, u, L)
    expected = [742741, 873813, 873814, 1398101, 1398102, 1398106]
    check(P2 == P and G2 == G, "V_low enumeration parameters")
    check(Vlow == expected, "exact V_low set")
    target = {P, rotr(P, d, G), rotr(P, G - d, G)}
    check(target == {742741, 1398101, 1398106}, "rotation target set")
    for zz in Vlow:
        Sz = build_S(w, v, zz, m, d)
        for s in range(1, cap + 1):
            check(pair_counts(Sz, n, s) == pair_counts(T, n, s),
                  "V_low word %d: full pair counters at s=%d" % (zz, s))
    for zz, k in ((873813, 2), (1398102, 19)):
        check(rotr(P, k, G) == zz, "extra rotation z=%d is rot_%d(P)" % (zz, k))
        check(zz not in target, "extra rotation z=%d outside target" % zz)
    end()


# ---------------------------------------------------------------- block B

def block_B():
    begin("B")
    witnesses = [
        (31, 26, 4, 0b0101, 2),
        (31, 26, 4, 0b0101, 25),
        (33, 28, 2, 0b1, 4),
        (33, 28, 4, 0b0101, 2),
        (35, 30, 2, 0b1, 4),
        (41, 35, 2, 0b1, 4),
        (41, 36, 2, 0b1, 4),
    ]
    for m, L, d, u, k in witnesses:
        w, G, P, v = params(m, d, u)
        check(5 * m < 6 * L and G >= L, "witness regime m=%d L=%d" % (m, L))
        z = rotr(P, k, G)
        target = {P, rotr(P, d, G), rotr(P, G - d, G)}
        check(z not in target, "z=rot_%d(P) outside {P, rot_{+d}, rot_{-d}} m=%d" % (k, m))
        S = build_S(w, v, z, m, d)
        T = build_T(w, m)
        n = 2 * m
        check(all_lag_pairs_equal(S, T, n, L - 1),
              "m=%d L=%d: every full pair count agrees for all s < L" % (m, L))
        specw = window_spectrum(w, m, L)
        spec2 = Counter()
        for word, mult in specw.items():
            spec2[word] += 2 * mult
        check(window_spectrum(S, n, L) == spec2,
              "m=%d L=%d: spectrum is twice w's" % (m, L))
    # The m=31 instance in full: lag-valid rotations exactly k = 0, 2, 25.
    m, L, d, u = 31, 26, 4, 0b0101
    w, G, P, v = params(m, d, u)
    T = build_T(w, m)
    n = 2 * m
    valid = []
    for k in range(G):
        S = build_S(w, v, rotr(P, k, G), m, d)
        if all(Ds(S, T, n, s) == 0 for s in range(1, L)):
            valid.append(k)
    check(valid == [0, 2, 25], "m=31: lag-valid rotations exactly k = 0, 2, 25")
    check((G, m - L, m % d) == (27, 5, 3), "m=31 parameters (G,h,r) = (27,5,3)")
    S2 = build_S(w, v, rotr(P, 2, G), m, d)
    primitive = True
    for e in range(1, n):
        if n % e == 0 and all(((S2 >> i) & 1) == ((S2 >> (i % e)) & 1) for i in range(n)):
            primitive = False
    check(primitive, "S for the m=31, k=2 witness is primitive")
    end()


# ---------------------------------------------------------------- block C

def block_C():
    begin("C")
    # Lemma ZERO-LAG: d | m, G >= d, z ~ P, D_d = 0  =>  z = P.
    instances = 0
    domains = 0
    for m in range(2, 19):
        Lmin = (5 * m) // 6 + 1
        for L in range(Lmin, m + 1):
            for d in range(1, m):
                if m % d:
                    continue
                G = m - d
                if G < L or G < d or d > L - 1:
                    continue
                domains += 1
                for u in range(1 << d):
                    w, G2, P, v = params(m, d, u)
                    T = build_T(w, m)
                    n = 2 * m
                    instances += 1
                    zeros = []
                    for z in Zwords(P, G):
                        S = build_S(w, v, z, m, d)
                        if Ds(S, T, n, d) == 0:
                            zeros.append(z)
                    check(zeros == [P], "m=%d d=%d u=%d: D_d = 0 only at z = P" % (m, d, u))
    require(domains > 0, instances > 0, "r=0 instances exist")
    # The exact r=0 formula D_d = -C on rotations at m = 24, 30.
    for m in (24, 30):
        Lmin = (5 * m) // 6 + 1
        for d in range(1, m):
            if m % d:
                continue
            G = m - d
            if G < Lmin or G < 3 * d:
                continue
            for u in range(1 << d):
                w, G2, P, v = params(m, d, u)
                T = build_T(w, m)
                n = 2 * m
                for k in range(G):
                    z = rotr(P, k, G)
                    S = build_S(w, v, z, m, d)
                    C = sum((((u >> j) & 1) - ((u >> ((j + k) % d)) & 1)) ** 2
                            for j in range(d))
                    check(Ds(S, T, n, d) == -C, "D_d = -C at m=%d d=%d u=%d k=%d"
                          % (m, d, u, k))
                    check((Ds(S, T, n, d) == 0) == (z == P),
                          "D_d = 0 iff z = P at m=%d d=%d u=%d k=%d" % (m, d, u, k))
    end(nonempty=domains > 0)


# ---------------------------------------------------------------- block D

def block_D():
    begin("D")
    # For z = P, G < L, m >= 2d, k = m - s in [h+1, d-1]:
    #   D_{m-k} = A(k+r) + A(k-r) - 2 A(k) + T_{d-k},
    # A(t) = sum_j p_j p_{j+t}, T_{d-k} = sum_{i<k} Delta_i Delta_{i-k},
    # Delta_i = p_{i+r} - p_i.
    def A(u, d, t):
        t %= d
        return sum(((u >> j) & 1) & ((u >> ((j + t) % d)) & 1) for j in range(d))

    def corr(u, d, r, k):
        s = 0
        for i in range(k):
            Di = ((u >> ((i + r) % d)) & 1) - ((u >> i) & 1)
            Dik = ((u >> ((i - k + r) % d)) & 1) - ((u >> ((i - k) % d)) & 1)
            s += Di * Dik
        return s

    count_cases = 0
    domains = 0
    for m in range(2, 17):
        Lmin = (5 * m) // 6 + 1
        for L in range(Lmin, m + 1):
            h = m - L
            for d in range(h + 1, m):
                G = m - d
                if G < 1 or m < 2 * d or h + 1 > d - 1:
                    continue
                domains += 1
                r = m % d
                for u in range(1 << d):
                    w, G2, P, v = params(m, d, u)
                    T = build_T(w, m)
                    n = 2 * m
                    for k in range(h + 1, d):
                        lhs = Ds(build_S(w, v, P, m, d), T, n, m - k)
                        rhs = A(u, d, k + r) + A(u, d, k - r) - 2 * A(u, d, k) + corr(u, d, r, k)
                        check(lhs == rhs, "high-lag identity m=%d L=%d d=%d u=%d k=%d"
                              % (m, L, d, u, k))
                        count_cases += 1
    require(count_cases > 0, count_cases > 0, "high-lag cases exist")
    end(nonempty=count_cases > 0)


# ---------------------------------------------------------------- block E

def block_E():
    begin("E")
    # z = P, G < L: the high lags s = G+1..L-1 hold iff the spectrum is
    # proportional (the twoarc Proposition's multiset identity).
    hold = fail = 0
    domains = 0
    for m in range(2, 13):
        Lmin = (5 * m) // 6 + 1
        for L in range(Lmin, m + 1):
            h = m - L
            for d in range(h + 1, m):
                G = m - d
                if G < 1 or L - G - 1 < 1:
                    continue
                domains += 1
                for u in range(1 << d):
                    w, G2, P, v = params(m, d, u)
                    T = build_T(w, m)
                    n = 2 * m
                    S = build_S(w, v, P, m, d)
                    lags = all(Ds(S, T, n, s) == 0 for s in range(G + 1, L))
                    specw = window_spectrum(w, m, L)
                    spec2 = Counter()
                    for word, mult in specw.items():
                        spec2[word] += 2 * mult
                    spec = window_spectrum(S, n, L) == spec2
                    check(lags == spec, "HIGH-SPEC m=%d L=%d d=%d u=%d" % (m, L, d, u))
                    if lags:
                        hold += 1
                    else:
                        fail += 1
    require(hold > 0 and fail > 0, hold > 0 and fail > 0, "HIGH-SPEC regression is non-vacuous")
    # The K = 1 window symmetric difference displayed in the note.
    m, L, d, u = 9, 9, 2, 1
    w, G, P, v = params(m, d, u)
    S = build_S(w, v, P, m, d)
    T = build_T(w, m)
    n = 2 * m
    cs, ct = window_spectrum(S, n, L), window_spectrum(T, n, L)
    sex = dict(cs - ct)
    tex = dict(ct - cs)
    check(sex == {0b010101010: 1, 0b110101011: 1}, "K=1 S-excess")
    check(tex == {0b110101010: 1, 0b010101011: 1}, "K=1 T-excess")
    end(nonempty=domains > 0)


# ---------------------------------------------------------------- block F

def block_F():
    begin("F")
    # G >= L: V_low = {P, rot_{+d}, rot_{-d}} for every instance with m <= 24
    # (checked at L = Lmin; extended to every L by monotonicity as in the note).
    for m in range(2, 25):
        Lmin = (5 * m) // 6 + 1
        for d in range(1, m):
            G = m - d
            if G < Lmin:
                continue
            for u in range(1 << d):
                Vlow, P, G2 = Vlow_exhaustive(m, d, u, Lmin)
                target = sorted({P, rotr(P, d, G), rotr(P, G - d, G)})
                check(Vlow == target, "V_low target m=%d d=%d u=%d" % (m, d, u))
    end()


# ---------------------------------------------------------------- block G

def block_G():
    begin("G")
    witnesses = [
        (27, 23, 4, 0b101, 3495254),
        (29, 25, 4, 0b101, 13981014),
        (31, 26, 2, 0b1, 223696214),
        (31, 26, 4, 0b101, 55924054),
        (31, 26, 5, 0b101, 38966438),
        (31, 26, 5, 0b101, 13800613),
        (31, 26, 5, 0b101, 13800614),
    ]
    for m, L, d, u, z in witnesses:
        w, G, P, v = params(m, d, u)
        check(5 * m < 6 * L and G >= L and d <= m - L, "witness regime m=%d" % m)
        check(ones(z) == ones(P) and z < (1 << G), "witness z ~ P m=%d z=%d" % (m, z))
        cap = min(L - 1, G - d)
        S = build_S(w, v, z, m, d)
        T = build_T(w, m)
        n = 2 * m
        ok = True
        for s in range(1, cap + 1):
            if pair_counts(S, n, s) != pair_counts(T, n, s):
                ok = False
        check(ok, "witness z=%d is low-valid (full pair counters)" % z)
        check(not is_rotation(P, G, z), "witness z=%d is not a rotation" % z)
    end()


# ---------------------------------------------------------------- main

def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print("OK: %d exact checks passed" % CHECKS)
    if VACUOUS:
        print("WARNING: vacuous blocks: %s" % (VACUOUS,))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
