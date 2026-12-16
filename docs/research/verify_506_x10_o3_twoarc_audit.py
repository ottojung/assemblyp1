#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-twoarc-506.md
(#506 milestone 2, O3 two-arc case c = 2).

Written from scratch for the independent audit of 2026-12-16.  It shares no
code with the packet verifier docs/research/verify_506_x10_o3_twoarc.py.
Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.

Blocks
  A  Theorem TWO-ARC-CLASS: the classification identities on displayed
     examples, and an exhaustive reconstruction of every two-arc
     configuration (all arc distances, all arc words, all gap fills) for
     m <= 8.
  B  Proved subcases: tiling d = m; aligned r = 0 prefix gap; prefix gap
     with G >= L; and the exact G < L window-type reduction, including the
     corrected excess-pure phase set (complement of the cyclic interval
     [r, r+h] mod d, not h+1..d-1 when r != 0).
  C  The m = 19, L = 16 non-prefix lag-valid, spectrum-proportional
     example, checked with full pair counters and the exact window
     multiset.
  D  Independent labelled arc enumeration for m = 2..MAXM (default 24;
     --quick cuts it to 16) with the same labelled counting convention as
     the note, checked against every number stated there.
  E  Scope assertions read from the note text.

Usage: python3 verify_506_x10_o3_twoarc_audit.py [--quick] [--max-m N]
"""

import sys
from collections import Counter
from itertools import product

CHECKS = 0
FAILS = 0


def chk(cond, msg=""):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        raise AssertionError("FAIL: " + msg)


# ------------------------------------------------------------------ basics

def double(c):
    """Exact 2 * multiset."""
    out = Counter()
    for k, v in c.items():
        out[k] = 2 * v
    return out


def pair_counts(word, s):
    n = len(word)
    return Counter((word[i], word[(i + s) % n]) for i in range(n))


def windows(word, L):
    n = len(word)
    if L > n:
        return Counter()
    ext = word + word[:L - 1]
    return Counter(ext[i:i + L] for i in range(n))


def spectrum_proportional(S, w, L):
    """Exact: length-L circular window multiset of S equals 2 copies of w's."""
    return windows(S, L) == double(windows(w, L))


def periodic(u, m):
    d = len(u)
    return (u * (m // d + 1))[:m]


def words(n):
    return ("".join(t) for t in product("01", repeat=n))


# ------------------------------------------------------- Block A: theorem

def block_a(max_exhaustive=8):
    # (1) Displayed instances of the classification identities.
    examples = [
        (12, 5, "01001", 11),   # packet hard case
        (19, 2, "10", 16),      # threshold non-prefix example
        (7, 3, "001", 6),       # G < L example
        (9, 4, "0110", 8),
    ]
    for m, d, u, L in examples:
        w = periodic(u, m)
        G = m - d
        q, r = divmod(m, d)
        chk(w == u * q + u[:r], "w = u^q u[:r] m=%d d=%d" % (m, d))
        chk(all(w[x] == w[x - d] for x in range(d, m)), "linear period")
        chk(w[d:] == w[:G], "border w[d:m] = w[:G]")
        chk(w[:G] == w[m - G:], "border w[:G] = w[m-G:m]")
        z = w[:G]
        S = w + w[G:] + z
        T = w + w
        chk(S == w + w[G:m] + z, "classified shape")
        chk(Counter(z) == Counter(w[:G]), "gap permutation")
        # T is a rotation of g^2 with g = w, and its pair counts are two
        # copies of the circular pair counts of w.
        for s in range(m):
            chk(pair_counts(T, s) == double(pair_counts(w, s)),
                "T pair counts = 2 circular w, s=%d" % s)
        chk(L <= m and 5 * m < 6 * L, "R1 range m=%d L=%d" % (m, L))

    # The displayed hard case is also lag-valid, spectrum-proportional and
    # not a rotation of T.
    m, d, u, L = 12, 5, "01001", 11
    w = periodic(u, m)
    G = m - d
    S = w + w[G:] + w[:G]
    T = w + w
    for s in range(L):
        chk(pair_counts(S, s) == pair_counts(T, s), "hard case lags")
    chk(spectrum_proportional(S, w, L), "hard case spectrum")
    chk(S not in {T[i:] + T[:i] for i in range(2 * m)}, "hard case not rotation")

    # Non-prefix gap below the 5m/6 threshold: m = 7, L = 3, z = 0001.
    m, d, u, L = 7, 3, "001", 3
    w = periodic(u, m)
    G = m - d
    z = "0001"
    chk(Counter(z) == Counter(w[:G]) and z != w[:G], "small-L non-prefix gap")
    S = w + w[G:] + z
    T = w + w
    for s in range(L):
        chk(pair_counts(S, s) == pair_counts(T, s), "small-L lags")
    chk(spectrum_proportional(S, w, L), "small-L spectrum")

    # (2) Exhaustive reconstruction: every S covered by exactly two full
    # arcs of length m spelling the same w is, after a rotation, of the
    # classified form w + w[G:m] + z with G = m - d, and every balanced gap
    # fill is a multiset permutation of w[:G].
    for m in range(2, max_exhaustive + 1):
        for d0 in range(1, 2 * m):
            for w in words(m):
                pos = [None] * (2 * m)
                cons = True
                for x in range(m):
                    for i in (x, (d0 + x) % (2 * m)):
                        if pos[i] is None:
                            pos[i] = w[x]
                        elif pos[i] != w[x]:
                            cons = False
                if not cons:
                    continue
                gap = [i for i in range(2 * m) if pos[i] is None]
                d = min(d0, 2 * m - d0)
                G = m - d
                chk(len(gap) == G, "gap size m=%d d0=%d" % (m, d0))
                for fill in product("01", repeat=G):
                    S = pos[:]
                    for i, c in zip(gap, fill):
                        S[i] = c
                    S = "".join(S)
                    if d0 > m:
                        S = S[d0:] + S[:d0]
                    # now arc 0 starts at 0 and arc 1 at d
                    chk(S[:m] == w, "first arc is w")
                    chk(S[m:m + d] == w[G:], "second arc supplies w[G:m]")
                    z = S[m + d:]
                    # WORDS-BAL is exactly the lag-0 condition here:
                    # balanced gap iff multiset(S) = 2 multiset(w).
                    balanced = Counter(z) == Counter(w[:G])
                    chk(balanced == (Counter(S) == double(Counter(w))),
                        "balanced gap iff lag 0")
                    chk(S == w + w[G:m] + z, "classified decomposition")


# ------------------------------------------- Block B: proved subcases

def slips_in_window(i, L, slip_positions, n):
    """Slips strictly inside the window [i, i+L) (offset 1..L-1)."""
    out = []
    for p in slip_positions:
        off = (p - i) % n
        if 1 <= off <= L - 1:
            out.append(off)
    return sorted(out)


def block_b(max_m=12):
    # (1) Tiling d = m: S = T = w+w and the spectrum is trivially proportional.
    for m in range(2, 9):
        for w in words(m):
            S = w + w
            for L in range(2, m + 1):
                if 5 * m < 6 * L:
                    chk(spectrum_proportional(S, w, L), "tiling spectrum")
                    for s in range(L):
                        chk(pair_counts(S, s) == double(pair_counts(w, s)),
                            "tiling lags")

    # (2) Aligned r = 0 with prefix gap: S = T exactly.
    for m in range(2, max_m + 1):
        for d in range(1, m):
            if m % d:
                continue
            G = m - d
            for u in words(d):
                w = periodic(u, m)
                S = w + w[G:] + w[:G]
                T = w + w
                chk(S == T, "r=0 prefix gap gives S=T m=%d d=%d" % (m, d))

    # (3) Prefix gap with G >= L: slip-count conclusion.
    n_ge = 0
    for m in range(2, max_m + 1):
        Lmin = (5 * m) // 6 + 1
        for d in range(1, m):
            G = m - d
            for u in words(d):
                w = periodic(u, m)
                S = w + w[G:] + w[:G]
                for L in range(Lmin, m + 1):
                    if G >= L:
                        n_ge += 1
                        chk(spectrum_proportional(S, w, L),
                            "G>=L prefix spectrum m=%d d=%d L=%d" % (m, d, L))
    chk(n_ge > 0, "G>=L block nonempty")

    # (4) G < L window-type reduction.
    n_lt = 0
    n_k0 = 0
    n_spec = 0
    n_nospec = 0
    for m in range(2, 11):
        for d in range(1, m):
            G = m - d
            r = m % d
            for u in words(d):
                w = periodic(u, m)
                S = w + w[G:] + w[:G]
                T = w + w
                n = 2 * m
                slipS = [m + d, 0]
                slipT = [m, 0]
                for L in range(2, m + 1):
                    if G >= L:
                        continue
                    n_lt += 1
                    h = m - L
                    K = d - h - 1
                    chk(K == L - G - 1 and K >= 0, "K formula")
                    # window multisets
                    ws = windows(S, L)
                    wt = windows(T, L)
                    signed = Counter(ws)
                    signed.subtract(wt)
                    # per-window classification
                    pureS = Counter()
                    pureT = Counter()
                    oneS = Counter()
                    oneT = Counter()
                    twoS = Counter()
                    for i in range(n):
                        win = (S + S)[i:i + L]
                        sl = slips_in_window(i, L, slipS, n)
                        if not sl:
                            pureS[win] += 1
                        elif len(sl) == 1:
                            oneS[win] += 1
                        else:
                            chk(len(sl) == 2, "at most two slips in S")
                            twoS[win] += 1
                    for i in range(n):
                        win = (T + T)[i:i + L]
                        sl = slips_in_window(i, L, slipT, n)
                        if not sl:
                            pureT[win] += 1
                        elif len(sl) == 1:
                            oneT[win] += 1
                        else:
                            chk(False, "T has no two-slip window")
                    pure_excess = pureS - pureT
                    one_missing = oneT - oneS
                    predicted = Counter(pure_excess)
                    predicted.update(twoS)
                    predicted.subtract(one_missing)
                    chk(signed == predicted,
                        "signed window difference = pure excess + two-slip - missing one-slip")
                    chk(sum(pure_excess.values()) == K, "K pure excess")
                    chk(sum(twoS.values()) == K, "K two-slip")
                    chk(sum(one_missing.values()) == 2 * K, "2K missing one-slip")
                    # excess pure phases = complement of [r, r+h] mod d
                    phases = set()
                    # recompute with phase labels
                    phS = Counter()
                    phT = Counter()
                    for i in range(n):
                        if not slips_in_window(i, L, slipS, n):
                            phS[i % d] += 1
                    for i in range(n):
                        if not slips_in_window(i, L, slipT, n):
                            phT[i % d] += 1
                    for a in range(d):
                        if phS[a] - phT[a]:
                            chk(phS[a] - phT[a] == 1, "one per excess phase")
                            phases.add(a)
                    interval = {(r + t) % d for t in range(h + 1)}
                    chk(phases == set(range(d)) - interval,
                        "excess phases = complement of [r, r+h]")
                    # spectrum equality iff the multiset identity holds
                    ident = (pure_excess + twoS) == one_missing
                    spec = ws == double(windows(w, L))
                    chk(spec == (signed == Counter()),
                        "spectrum iff zero signed window difference")
                    chk(spec == ident, "spectrum iff multiset identity")
                    if spec:
                        n_spec += 1
                    else:
                        n_nospec += 1
                    if K == 0:
                        n_k0 += 1
                        chk(spec, "K=0 implies spectrum equality")
    chk(n_lt > 0 and n_k0 > 0 and n_spec > 0 and n_nospec > 0,
        "G<L block exercises both outcomes")

    # (5) The note's original phase set h+1..d-1 is wrong when r != 0:
    # exhibit a concrete counterexample to that sentence (m=7, d=3, u=001,
    # L=6 has r=1, h=1, excess phase 0, claimed phase 2).
    m, d, u, L = 7, 3, "001", 6
    w = periodic(u, m)
    G = m - d
    S = w + w[G:] + w[:G]
    T = w + w
    n = 2 * m
    phS = Counter()
    phT = Counter()
    for i in range(n):
        if not slips_in_window(i, L, [m + d, 0], n):
            phS[i % d] += 1
    for i in range(n):
        if not slips_in_window(i, L, [m, 0], n):
            phT[i % d] += 1
    excess = {a for a in range(d) if phS[a] - phT[a]}
    h = m - L
    chk(excess == {0} and excess != set(range(h + 1, d)),
        "note phase set h+1..d-1 is wrong for r != 0")


# ------------------------------------ Block C: the threshold example

def block_c():
    m, d, L = 19, 2, 16
    u = "10"
    w = periodic(u, m)
    G = m - d
    z = "10101010101010110"
    chk(len(z) == G and z != w[:G], "z is a non-prefix gap word")
    chk(Counter(z) == Counter(w[:G]), "z is a permutation of w[:G]")
    chk(G >= L, "example is in the G >= L regime")
    S = w + w[G:] + z
    T = w + w
    for s in range(L):
        chk(pair_counts(S, s) == pair_counts(T, s), "full pairs s=%d" % s)
    chk(spectrum_proportional(S, w, L), "spectrum proportional")
    chk(S not in {T[i:] + T[:i] for i in range(2 * m)}, "S not a rotation of T")
    # It is not a counterexample to WORDS-LAG: the spectrum is proportional.
    chk(all(pair_counts(S, s) == double(pair_counts(w, s)) for s in range(L)),
        "lags proportional to circular w")


# ----------------------------------- Block D: labelled enumeration

EXPECTED_ROWS = {
    13: (21738, {11: 266, 12: 156, 13: 24}),
    14: (46020, {12: 418, 13: 236, 14: 164}),
    15: (96324, {13: 306, 14: 216, 15: 112}),
    16: (201796, {14: 626, 15: 432, 16: 320}),
    17: (419402, {15: 482, 16: 272, 17: 32}),
    18: (873012, {16: 1042, 17: 788, 18: 692}),
    19: (1806234, {16: 1098, 17: 614, 18: 342, 19: 36}),
    20: (3743212, {17: 1934, 18: 1586, 19: 1328, 20: 1184}),
    21: (7711202, {18: 1498, 19: 762, 20: 556, 21: 328}),
    22: (15905392, {19: 3502, 20: 2850, 21: 2308, 22: 2108}),
    23: (32696774, {20: 1690, 21: 926, 22: 506, 23: 44}),
    24: (67270374, {21: 6062, 22: 5330, 23: 5008, 24: 4832}),
}
EXPECTED_TOTAL_CHECKED = 130810706
EXPECTED_TOTAL_SOLS = 53868
EXPECTED_NONPREFIX = {19: 4, 21: 4, 23: 4}


def enumerate_m(m, verify_full=False):
    """Labelled two-arc enumeration for one m.

    Returns (checked, sols[L], nonprefix[L], bad[L], nonprefix_below_G)
    where nonprefix_below_G counts lag solutions with z != w[:G] and G < L.
    """
    Lmin = (5 * m) // 6 + 1
    n = 2 * m
    maskn = (1 << n) - 1
    maskm = (1 << m) - 1
    sols = Counter()
    nonprefix = Counter()
    nonprefix_details = []
    bad = Counter()
    checked = 0
    nonprefix_below_G = 0
    full_checked = 0
    for d in range(1, m):
        G = m - d
        for u in range(1 << d):
            w = u
            sh = d
            while sh < m:
                w |= u << sh
                sh += d
            w &= maskm
            tgt = [None] * m
            pref = w & ((1 << G) - 1)
            k = pref.bit_count()
            mid = (w >> G) & ((1 << d) - 1)
            base = w | (mid << m)
            # z masks with exactly k ones in G bits
            z = (1 << k) - 1 if 0 < k < G else (0 if k == 0 else (1 << G) - 1)
            top = 1 << G
            single = (k == 0 or k == G)
            while z < top:
                checked += 1
                S = base | (z << (m + d))
                chk_on = True
                maxL = Lmin
                for s in range(1, Lmin):
                    tv = tgt[s]
                    if tv is None:
                        tv = 2 * ((w & (((w << s) | (w >> (m - s))) & maskm)).bit_count())
                        tgt[s] = tv
                    nv = (S & (((S << s) | (S >> (n - s))) & maskn)).bit_count()
                    if nv != tv:
                        chk_on = False
                        break
                if chk_on:
                    for s in range(Lmin, m):
                        tv = tgt[s]
                        if tv is None:
                            tv = 2 * ((w & (((w << s) | (w >> (m - s))) & maskm)).bit_count())
                            tgt[s] = tv
                        nv = (S & (((S << s) | (S >> (n - s))) & maskn)).bit_count()
                        if nv != tv:
                            break
                        maxL = s + 1
                    nonpref = (z != pref)
                    if nonpref and G < maxL:
                        # some valid L in [Lmin, maxL] has G < L
                        nonprefix_below_G += 1
                    Sstr = "".join("1" if (S >> i) & 1 else "0" for i in range(n))
                    wstr = "".join("1" if (w >> i) & 1 else "0" for i in range(m))
                    for L in range(Lmin, maxL + 1):
                        sols[L] += 1
                        if nonpref:
                            nonprefix[L] += 1
                            nonprefix_details.append((d, u, z, G, L))
                        if not spectrum_proportional(Sstr, wstr, L):
                            bad[L] += 1
                        if verify_full and (nonpref or m <= 10):
                            full_checked += 1
                            for s in range(L):
                                chk(pair_counts(Sstr, s) == pair_counts(wstr * 2, s),
                                    "full pair check on solution")
                if single:
                    break
                c = z & -z
                r = z + c
                z = (((r ^ z) >> 2) // c) | r
    return (checked, sols, nonprefix, bad, nonprefix_below_G,
            full_checked, nonprefix_details)


def block_d(max_m):
    total_checked = 0
    total_sols = 0
    total_bad = 0
    total_nonprefix = 0
    nbelow = 0
    for m in range(2, max_m + 1):
        (checked, sols, nonpref, bad, nb, _,
         details) = enumerate_m(m, verify_full=True)
        for d, u, z, G, L in details:
            chk(G >= L, "every non-prefix certificate has G >= L")
        total_checked += checked
        total_sols += sum(sols.values())
        total_bad += sum(bad.values())
        total_nonprefix += sum(nonpref.values())
        nbelow += nb
        if m in EXPECTED_ROWS:
            exp_checked, exp_sols = EXPECTED_ROWS[m]
            chk(checked == exp_checked, "checked m=%d" % m)
            chk(dict(sols) == exp_sols, "sols m=%d got %s" % (m, dict(sols)))
        chk(sum(bad.values()) == 0, "bad m=%d" % m)
        if m in EXPECTED_NONPREFIX:
            chk(sum(nonpref.values()) == EXPECTED_NONPREFIX[m],
                "nonprefix m=%d" % m)
            if m == 19:
                chk(dict(nonpref) == {16: 4}, "m=19 nonprefix exactly at L=16")
        else:
            chk(sum(nonpref.values()) == 0, "no nonprefix m=%d" % m)
    if max_m >= 24:
        chk(total_checked == EXPECTED_TOTAL_CHECKED, "grand total checked")
        chk(total_sols == EXPECTED_TOTAL_SOLS, "grand total lag solutions")
        chk(total_bad == 0, "no bad tuple in the full range")
        chk(total_nonprefix == 12, "12 non-prefix certificates")
    chk(nbelow == 0, "no non-prefix lag solution with G < L in range")
    print("  enumeration m<=%d: checked=%d lag-solutions=%d non-prefix=%d bad=%d"
          % (max_m, total_checked, total_sols, total_nonprefix, total_bad))


# --------------------------------------- Block E: note text and scope

def block_e(note_path):
    text = open(note_path, encoding="utf-8").read()
    for needle in (
        "FULL IMPLICATION OPEN",
        "**O3 stays OPEN.**",
        "`O3` stays **OPEN**",
        "No leaf changes status, no constant changes, milestone 2 is not complete.",
        "the `c >= 3` arc configurations",
        "Nothing changes.",
    ):
        chk(needle in text, "note contains %r" % needle)
    for forbidden in ("m = 25", "m = 27", "m=25", "m=27"):
        chk(forbidden not in text, "note does not claim %r" % forbidden)


# ---------------------------------------------------------------- main

def main(argv):
    quick = "--quick" in argv
    max_m = 16 if quick else 24
    if "--max-m" in argv:
        max_m = int(argv[argv.index("--max-m") + 1])
    note = "docs/research/x10-o3-twoarc-506.md"
    block_a(max_exhaustive=8 if not quick else 6)
    print("Block A theorem TWO-ARC-CLASS: ok (%d checks)" % CHECKS)
    c0 = CHECKS
    block_b(max_m=12 if not quick else 9)
    print("Block B proved subcases: ok (%d checks)" % (CHECKS - c0))
    c0 = CHECKS
    block_c()
    print("Block C threshold example: ok (%d checks)" % (CHECKS - c0))
    c0 = CHECKS
    block_d(max_m)
    print("Block D enumeration: ok (%d checks)" % (CHECKS - c0))
    c0 = CHECKS
    block_e(note)
    print("Block E scope text: ok (%d checks)" % (CHECKS - c0))
    print("checks=%d fails=%d status=OK" % (CHECKS, FAILS))


if __name__ == "__main__":
    main(sys.argv[1:])
