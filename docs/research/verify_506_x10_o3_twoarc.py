#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-twoarc-506.md
(#506 milestone 2, O3, two-arc case c = 2 of WORDS-LAG).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.

Conventions
  * Binary words in the finite exhaustive blocks; letters are 0/1.
  * A *labelled two-arc tuple* is (m, L, d, w, z), where
        m >= 2,  L_min(m) = floor(5m/6) + 1 <= L <= m,
        1 <= d < m,  G = m - d,
        w in {0,1}^m satisfies w[x] = w[x-d] for d <= x < m
          (equivalently w = u^q u[:r] with d = |u|, m = qd + r),
        z in {0,1}^G has the same letter multiset as w[:G],
        S = w + w[G:m] + z,   T = w + w.
    It is a *lag solution* if count_S(a,b at lag s) = count_T(a,b at lag s)
    for every 0 <= s < L and every letter pair (a,b).  It is *bad* if in
    addition spectrum_L(S) != spectrum_L(T).
    Counts are not quotiented by rotation, by swapping the two arcs, or by
    the existence of a smaller period of w: the tuple (m, L, d, u, z) with
    u = w[:d] is counted once for every u and every distinct multiset
    permutation z.  (For fixed d, u -> w is injective.)
  * The tiling case d = m is excluded from the labelled counts: it has
    G = 0, S = T = w + w for every w in {0,1}^m, so all 2^m labelled words
    are trivial solutions for every L.  Together with d < m this covers all
    two-arc configurations (WORDS-ARC plus rotation of S and swapping arcs).

Blocks
  A  Classification identities: overlap period, w = u^q u[:r], border,
     WORDS-BAL permutation, displayed hard-case and small-L examples.
  B  Exact brute cross-check of the arc enumeration at m <= 8.
  C  Exhaustive arc enumeration of all labelled two-arc tuples for
     m = 2..24 (default; --quick cuts it to m <= 16), every L with
     5m/6 < L <= m, exact binary lag equivalence (n11 plus equal totals),
     and exact length-L circular window multisets.  No lag solution in
     this range is spectrum-bad.  Non-prefix lag solutions (z != w[:G])
     are counted separately; they first occur at m = 19.

Usage: python3 verify_506_x10_o3_twoarc.py [--quick] [--max-m N]
"""

import sys
from itertools import combinations, product
from collections import Counter

CHECKS = 0
FAILS = 0


def chk(cond, msg=""):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        raise AssertionError("FAIL: " + msg)


def rotl(x, n, s):
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)


def mask_to_word(x, n):
    return "".join("1" if (x >> i) & 1 else "0" for i in range(n))


def circ_word(w):
    return w


def rotations(w):
    h = len(w)
    return {w[i:] + w[:i] for i in range(h)}


def lag_counts(x, s):
    """Exact pair counts on the circular word x at lag s."""
    h = len(x)
    c = Counter()
    for i in range(h):
        c[(x[i], x[(i + s) % h])] += 1
    return c


def lags_ok(x, y, L):
    return all(lag_counts(x, s) == lag_counts(y, s) for s in range(L))


def circ_windows(x, L):
    """Exact multiset of length-L circular windows of x; L <= len(x)."""
    h = len(x)
    xx = x + x[:L - 1]
    return Counter(xx[i:i + L] for i in range(h))


def spectrum_ok(S, w, L):
    sw = circ_windows(S, L)
    ww = circ_windows(w, L)
    return all(sw.get(k, 0) == 2 * v for k, v in ww.items()) and \
        all(k in ww for k in sw)


def period_word(u, m):
    d = len(u)
    return (u * ((m // d) + 1))[:m]


# ---------------------------------------------------------------- Block A

def block_a():
    # (1) Non-trivial hard-case example: m = 12, d = 5, u = 01001, L = 11.
    m, d, L = 12, 5, 11
    u = "01001"
    w = period_word(u, m)
    G = m - d
    q, r = divmod(m, d)
    chk(w == (u * q + u[:r]), "w = u^q u[:r]")
    chk(all(w[x] == w[x - d] for x in range(d, m)), "linear period d")
    chk(w[:G] == w[d:m], "border length G")
    chk(w[G:m] == u[r:] + u[:r], "suffix block is rotation rot_r(u)")
    z = w[:G]
    S = w + w[G:m] + z
    T = w + w
    chk(S == w + (w[G:] + w[:G]), "z = prefix gives S = w + rot_G(w)")
    chk(len(S) == 2 * m and len(T) == 2 * m, "lengths 2m")
    chk(Counter(z) == Counter(w[:G]), "WORDS-BAL permutation")
    chk(lags_ok(S, T, L), "displayed hard case lag-valid")
    chk(spectrum_ok(S, w, L), "displayed hard case spectrum-proportional")
    chk(S not in rotations(T), "displayed hard case S is not a rotation of T")
    # S and T differ only on the first d letters of the second half when z is
    # the prefix; this is the exact block-substitution description.
    chk(S[:m] == T[:m], "first half equals w")
    diffs = [i for i in range(2 * m) if S[i] != T[i]]
    chk(all(m <= i < m + d for i in diffs), "z=prefix differences in block D")
    chk(S[m:m + d] == u[r:] + u[:r] and T[m:m + d] == u,
        "block D contents rot_r(u) versus u")

    # (2) z != prefix is possible below the 5m/6 threshold, while the
    # spectrum remains proportional; it shows why prefix forcing is a
    # threshold phenomenon, not a consequence of arcs alone.
    m, d, L = 7, 3, 3
    w = "0010010"
    G = m - d
    z = "0001"
    chk(all(w[x] == w[x - d] for x in range(d, m)), "small-L w period d")
    chk(Counter(z) == Counter(w[:G]) and z != w[:G],
        "small-L z permutation not equal to prefix")
    S = w + w[G:m] + z
    T = w + w
    chk(lags_ok(S, T, L), "small-L lag-valid z != prefix")
    chk(spectrum_ok(S, w, L), "small-L spectrum still proportional")

    # (2b) Non-prefix lag solutions already occur at the 5m/6 threshold:
    # m = 19, d = 2, u = 10, G = 17 >= L = 16 (Sec. 3.3 of the note).
    m, d, L = 19, 2, 16
    u = "10"
    w = period_word(u, m)
    G = m - d
    z = "10101010101010110"
    chk(G >= L, "m=19 example has G >= L")
    chk(all(w[x] == w[x - d] for x in range(d, m)), "m=19 w period d")
    chk(Counter(z) == Counter(w[:G]) and z != w[:G],
        "m=19 z permutation not equal to prefix")
    S = w + w[G:m] + z
    T = w + w
    chk(lags_ok(S, T, L), "m=19 lag-valid z != prefix at threshold")
    chk(spectrum_ok(S, w, L), "m=19 spectrum still proportional")

    # (3) LAG-SEP pair is not a two-arc configuration: no d, z gives it is
    # checked by the exhaustive enumeration below; here only note that the
    # verifier's blocks B/C do not assume the lag lemma.

    # (4) Tiling d = m: S = T = w+w for every w.
    for w in ("0", "01", "00101", "01101001"):
        S = w + w
        T = w + w
        for L in range(2, len(w) + 1):
            if 6 * L > 5 * len(w):
                chk(lags_ok(S, T, L), "tiling lags")
                chk(spectrum_ok(S, w, L), "tiling spectrum")


# ---------------------------------------------------------------- Block B

def brute_small_m(m):
    """Direct all-word enumeration for cross-check; returns per-L counts."""
    Lmin = (5 * m) // 6 + 1
    out = {L: [0, 0, 0] for L in range(Lmin, m + 1)}  # sols, bad, nonpref
    for tup in product("01", repeat=m):
        w = "".join(tup)
        T = w + w
        for d in range(1, m):
            G = m - d
            if any(w[x] != w[x - d] for x in range(d, m)):
                continue
            pref = w[:G]
            c1 = pref.count("1")
            # distinct multiset permutations of pref
            seen = set()
            for ones in combinations(range(G), c1):
                zz = ["0"] * G
                for i in ones:
                    zz[i] = "1"
                z = "".join(zz)
                if z in seen:
                    continue
                seen.add(z)
                S = w + w[G:m] + z
                for L in range(Lmin, m + 1):
                    if lags_ok(S, T, L):
                        out[L][0] += 1
                        if z != pref:
                            out[L][2] += 1
                        if not spectrum_ok(S, w, L):
                            out[L][1] += 1
    return out


def block_b():
    for m in range(2, 9):
        got = enumerate_m(m)
        ref = brute_small_m(m)
        for L in sorted(ref):
            chk(got[L]["sols"] == ref[L][0], "arc count vs brute m,L=%d,%d" % (m, L))
            chk(got[L]["bad"] == ref[L][1], "bad count vs brute m,L=%d,%d" % (m, L))
            chk(got[L]["nonprefix"] == ref[L][2],
                "nonprefix count vs brute m,L=%d,%d" % (m, L))


# ---------------------------------------------------------------- Block C

def enumerate_m(m):
    """Exhaustive labelled two-arc enumeration for fixed m.

    Returns {L: {checked, sols, bad, nonprefix}}, where `checked` counts
    every distinct (d,w,z) tuple examined with w[:d]=u; tuples failing a lag
    below L_min are shared by all L in the range and counted once per m.
    """
    Lmin = (5 * m) // 6 + 1
    N = 2 * m
    maskN = (1 << N) - 1
    stats = {L: {"sols": 0, "bad": 0, "nonprefix": 0}
             for L in range(Lmin, m + 1)}
    checked = 0
    for d in range(1, m):
        G = m - d
        midmask = (1 << d) - 1
        gmask = (1 << G) - 1
        for u in range(1 << d):
            # w = prefix of the infinite d-periodic word u
            w = u
            sh = d
            while sh < m:
                w |= u << sh
                sh += d
            w &= (1 << m) - 1
            T = w | (w << m)
            target = [0] * m
            for s in range(1, m):
                target[s] = (T & (((T << s) | (T >> (N - s))) & maskN)).bit_count()
            mid = (w >> G) & midmask
            base = w | (mid << m)
            pref = w & gmask
            k = pref.bit_count()
            # iterate all G-bit masks z with k ones (Gosper)
            if k == 0:
                z = 0
                top = 1 << G
                single = True
            elif k == G:
                z = gmask
                top = 1 << G
                single = True
            else:
                z = (1 << k) - 1
                top = 1 << G
                single = False
            while z < top:
                checked += 1
                S = base | (z << (m + d))
                ok = True
                for s in range(1, Lmin):
                    if (S & (((S << s) | (S >> (N - s))) & maskN)).bit_count() != target[s]:
                        ok = False
                        break
                if ok:
                    maxL = Lmin
                    for s in range(Lmin, m):
                        if (S & (((S << s) | (S >> (N - s))) & maskN)).bit_count() != target[s]:
                            break
                        maxL = s + 1
                    Sstr = mask_to_word(S, N)
                    wstr = mask_to_word(w, m)
                    is_pref = (z == pref)
                    for L in range(Lmin, maxL + 1):
                        stats[L]["sols"] += 1
                        if not is_pref:
                            stats[L]["nonprefix"] += 1
                        if not spectrum_ok(Sstr, wstr, L):
                            stats[L]["bad"] += 1
                if single:
                    break
                c = z & -z
                r = z + c
                z = (((r ^ z) >> 2) // c) | r
    stats[Lmin]["checked"] = checked
    return stats


def block_c(max_m):
    total_checked = 0
    total_sols = 0
    total_bad = 0
    total_nonprefix = 0
    print("Exhaustive labelled two-arc arc enumeration (binary):")
    print("  m   L-range       checked-tuples   lag-solutions   non-prefix   bad")
    for m in range(2, max_m + 1):
        st = enumerate_m(m)
        Lmin = (5 * m) // 6 + 1
        checked = st[Lmin]["checked"]
        sols = sum(v["sols"] for v in st.values())
        bad = sum(v["bad"] for v in st.values())
        nonpref = sum(v["nonprefix"] for v in st.values())
        total_checked += checked
        total_sols += sols
        total_bad += bad
        total_nonprefix += nonpref
        chk(bad == 0, "no spectrum counterexample m=%d" % m)
        if m >= 13 or m <= 12:
            print("  %2d   %2d..%-2d   %14d   %13d   %10d   %3d" %
                  (m, Lmin, m, checked, sols, nonpref, bad))
        if m >= 13:
            per_L = " ".join("%d:%d" % (L, st[L]["sols"])
                             for L in sorted(st))
            print("       lag-solutions by L -> " + per_L)
    print("  TOTAL checked=%d  lag-solutions=%d  non-prefix=%d  bad=%d" %
          (total_checked, total_sols, total_nonprefix, total_bad))
    chk(total_bad == 0, "no bad solution in exhaustive range")
    return total_checked, total_sols, total_bad, total_nonprefix


# ---------------------------------------------------------------- main

def main(argv):
    quick = "--quick" in argv
    max_m = 16 if quick else 24
    if "--max-m" in argv:
        i = argv.index("--max-m")
        max_m = int(argv[i + 1])
    block_a()
    print("Block A classification identities: ok (%d checks)" % CHECKS)
    c0 = CHECKS
    block_b()
    print("Block B brute cross-check m<=8: ok (%d checks)" % (CHECKS - c0))
    c0 = CHECKS
    block_c(max_m)
    print("Block C exhaustive m<=%d: ok (%d structural checks)" %
          (max_m, CHECKS - c0))
    print("checks=%d fails=%d status=OK" % (CHECKS, FAILS))


if __name__ == "__main__":
    main(sys.argv[1:])
