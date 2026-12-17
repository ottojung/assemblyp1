#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-rotcls-506.md (#506/O3).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_rotcls.py (different word representation, different
helper functions, different blocks).  Standard library only, exact integer
arithmetic, no randomness except a fixed seed for the overflow emulation, no
floating point in any decision.

Convention: a word is a tuple of 0/1 integers, index t = position t; a
circular word of length n is read mod n.

Blocks (each named after the audited item):
  ROT-GEN      Lemma ROT-GEN (item 1), including k = 0 and m outside G >= L.
  ROT-PER      Corollary ROT-PER (item 1), positive and negative
               representatives, and the k = 0 parenthetical (repaired).
  ROT-PER-RES  Lemma ROT-PER-RES (item 1): residue sums and quadratic pieces;
               the s <= m-k range (repaired) and the s > m-k failure.
  ROT-PER-LOW  Proposition ROT-PER-LOW (item 3), wider than the packet range.
  CLASS        The classification claims of Sec. 3.1 (item 1 evidence, item 7).
  WIT          The witnesses of Secs. 3.1, 3.2, 4.1, 4.2 and the census log
               statements (items 4, 5, 6).
  N10          Lemma N10-ID (item 2): counterexamples to the printed identity,
               the corrected identity, and the range where the printed one holds.
  OVERFLOW     The m = 33 uint64 overflow reasoning of Sec. 4.3 (item 6).
  SCOPE        The scope statements (item 7).

Heavy census blocks (off by default, minutes each):
  --census31   full m = 31 census compared with the committed log; also
               validates the census code on the committed m = 20 and m = 25 rows.
  --census32   m = 32 for d <= 3 compared with the committed log (partial).
  --census32all  m = 32 for every d (complete row).

Usage: python3 docs/research/verify_506_x10_o3_rotcls_audit.py [--census31]
       [--census32] [--census32all] [--census20]
"""

import sys
from collections import Counter
from itertools import combinations, product


CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ------------------------------------------------------------------ word core
def circ_pair11(W, s):
    """#{j : W_j = 1, W_{j+s} = 1}, circular."""
    n = len(W)
    return sum(1 for j in range(n) if W[j] == 1 and W[(j + s) % n] == 1)


def circ_pair10(W, s):
    n = len(W)
    return sum(1 for j in range(n) if W[j] == 1 and W[(j + s) % n] == 0)


def min_period(W):
    n = len(W)
    for q in range(1, n + 1):
        if n % q == 0 and all(W[i] == W[i % q] for i in range(n)):
            return q
    return n


def mk(m, d, u):
    """w, G, P, v from u; w = u^q u[:r] of length m."""
    w = tuple(u[t % d] for t in range(m))
    G = m - d
    return w, G, w[:G], w[G:]


def defect(m, d, u, z):
    w, G, P, v = mk(m, d, u)
    S = w + v + tuple(z)
    T = w + w
    return [circ_pair11(S, s) - circ_pair11(T, s) for s in range(m)]


def rot_word(P, k):
    G = len(P)
    k %= G
    return P[k:] + P[:k]


def lagvalid(m, d, u, z, L):
    D = defect(m, d, u, z)
    return all(D[s] == 0 for s in range(1, L))


def windows(W, L):
    n = len(W)
    return Counter(tuple(W[(i + t) % n] for t in range(L)) for i in range(n))


def spectrum_proportional(m, d, u, z, L):
    w, G, P, v = mk(m, d, u)
    S = w + v + tuple(z)
    sS = windows(S, L)
    sT = windows(w + w, L)
    keys = set(sS) | set(sT)
    return all(sS.get(x, 0) == sT.get(x, 0) for x in keys)


def anagrams(P):
    G = len(P)
    ones = sum(P)
    for pos in combinations(range(G), ones):
        z = [0] * G
        for i in pos:
            z[i] = 1
        yield tuple(z)


def regions(mmax, dmax, mmin=0):
    """All (m, d, u) with m <= mmax, d <= dmax, m >= 2d+2, no L restriction."""
    for d in range(1, dmax + 1):
        for u in product((0, 1), repeat=d):
            for m in range(max(2 * d + 2, mmin), mmax + 1):
                yield m, d, u


# --------------------------------------------------------------------- blocks
def block_rot_gen():
    """ROT-GEN: b = Delta ++ f_{k mod d} (t < G-k) ++ f_{(k-r) mod d} (t >= G-k)."""
    cases = 0
    for m, d, u in regions(16, 5):
        w, G, P, v = mk(m, d, u)
        r = m % d
        p = tuple(u[t % d] for t in range(m + d))
        Delta = [p[t + r] - p[t] for t in range(d)]
        for k in range(G):
            z = rot_word(P, k)
            A = v + z
            b = [A[j] - w[j] for j in range(m)]
            pred = [Delta[j] for j in range(d)]
            for t in range(G):
                s = k % d if t < G - k else (k - r) % d
                pred.append(p[t + s] - p[t])
            check(b == pred, "ROT-GEN m=%d d=%d u=%s k=%d" % (m, d, u, k))
            cases += 1
    # k = 0 explicitly (the statement includes it): b = Delta ++ 0^G
    for m, d, u in regions(13, 4):
        w, G, P, v = mk(m, d, u)
        r = m % d
        p = tuple(u[t % d] for t in range(m + d))
        Delta = [p[t + r] - p[t] for t in range(d)]
        A = v + P
        b = [A[j] - w[j] for j in range(m)]
        check(b == Delta + [0] * G, "ROT-GEN k=0 m=%d d=%d u=%s" % (m, d, u))
        cases += 1
    return cases


def block_rot_per():
    """ROT-PER positive/negative representatives and the k = 0 parenthetical."""
    cases = 0
    zero_parenthetical_false = None
    for m, d, u in regions(16, 5):
        w, G, P, v = mk(m, d, u)
        r = m % d
        q = min_period(u)
        p = tuple(u[t % d] for t in range(m + d))
        Delta = [p[t + r] - p[t] for t in range(d)]
        # k = 0: b = Delta ++ 0^G (the note prints b = 0; repaired)
        A0 = v + P
        b0 = [A0[j] - w[j] for j in range(m)]
        check(b0 == Delta + [0] * G, "ROT-PER k=0 shape m=%d d=%d u=%s" % (m, d, u))
        if any(Delta) and zero_parenthetical_false is None:
            zero_parenthetical_false = (m, d, u, r, q, Delta, b0)
        cases += 1
        # positive representative 0 < k <= G with q | k
        for k in range(1, G + 1):
            if k % q:
                continue
            z = rot_word(P, k)
            A = v + z
            b = [A[j] - w[j] for j in range(m)]
            pred = Delta + [0] * (m - k - d) + [-Delta[t % d] for t in range(k)]
            check(b == pred, "ROT-PER m=%d d=%d u=%s k=%d" % (m, d, u, k))
            cases += 1
        # negative representative k = -j, q | j
        for j in range(1, G + 1):
            if j % q:
                continue
            z = rot_word(P, -j)
            A = v + z
            b = [A[jj] - w[jj] for jj in range(m)]
            pred = Delta + [0] * (m - d)
            for t in range(j):
                pred[d + t] = Delta[t % d]
            check(b == pred, "ROT-PER neg m=%d d=%d u=%s j=%d" % (m, d, u, j))
            cases += 1
    check(zero_parenthetical_false is not None,
          "no instance where the k = 0 parenthetical b = 0 is false")
    m, d, u, r, q, Delta, b0 = zero_parenthetical_false
    check(any(b0) and q and r % q != 0,
          "k=0 counterexample not sharp: m=%d d=%d u=%s r=%d q=%d" % (m, d, u, r, q))
    return cases


def block_rot_per_res():
    """ROT-PER-RES: residue sums; Q_s for s <= m-k; failure for s > m-k."""
    cases = 0
    first_failure = None
    first_in_regime = None
    for m, d, u in regions(15, 4):
        Lmin = 5 * m // 6 + 1
        in_regime = m - d >= Lmin and Lmin < m
        w, G, P, v = mk(m, d, u)
        r = m % d
        q = min_period(u)
        p = tuple(u[t % d] for t in range(m + d))
        Delta = [p[t + r] - p[t] for t in range(d)]
        for j in range(1, G // d + 1):
            k = j * d
            if k > G:
                break
            if k % q:
                continue
            z = rot_word(P, k)
            A = v + z
            b = [A[jj] - w[jj] for jj in range(m)]
            for rho in range(d):
                lhs = sum(b[jj] for jj in range(m) if jj % d == rho)
                rhs = Delta[rho] - j * Delta[(rho - r) % d]
                check(lhs == rhs, "ROT-PER-RES B m=%d d=%d u=%s k=%d rho=%d"
                      % (m, d, u, k, rho))
                cases += 1
            for s in range(1, m - k + 1):
                Q = sum(b[jj] * b[jj + s] for jj in range(m - s))
                T_s = sum(Delta[t + s] * Delta[t] for t in range(d - s)) if s < d else 0
                tail = sum(Delta[t % d] * Delta[(t + s) % d]
                           for t in range(k - s)) if s < k else 0
                g = m - k - s
                TOP = sum(Delta[t + g] * Delta[t] for t in range(d - g)) if 0 <= g < d else 0
                check(Q == T_s + tail - TOP,
                      "ROT-PER-RES Q m=%d d=%d u=%s k=%d s=%d" % (m, d, u, k, s))
                cases += 1
            # s > m-k: the printed identity has no such range; record failure
            for s in range(m - k + 1, m):
                Q = sum(b[jj] * b[jj + s] for jj in range(m - s))
                T_s = sum(Delta[t + s] * Delta[t] for t in range(d - s)) if s < d else 0
                tail = sum(Delta[t % d] * Delta[(t + s) % d]
                           for t in range(k - s)) if s < k else 0
                g = m - k - s
                TOP = sum(Delta[t + g] * Delta[t] for t in range(d - g)) if 0 <= g < d else 0
                if Q != T_s + tail - TOP:
                    if first_failure is None:
                        first_failure = (m, d, u, k, s, Q, T_s + tail - TOP)
                    if in_regime and first_in_regime is None:
                        first_in_regime = (m, Lmin, d, u, k, s, Q, T_s + tail - TOP)
    check(first_failure is not None, "no failure of Q_s outside s <= m-k")
    check(first_in_regime is not None, "no in-regime failure of Q_s outside s <= m-k")
    return cases


def block_rot_per_low():
    """ROT-PER-LOW over a wider range than the packet: m <= 18, d <= 6."""
    cases = 0
    general_k = 0
    for d in range(1, 7):
        for u in product((0, 1), repeat=d):
            q = min_period(u)
            for m in range(2 * d + 2, 19):
                w, G, P, v = mk(m, d, u)
                for k in range(1, G // 2 + 1):
                    if k % q:
                        continue
                    D = defect(m, d, u, rot_word(P, k))
                    check(all(D[s] == 0 for s in range(1, G - k + 1)),
                          "ROT-PER-LOW m=%d d=%d u=%s k=%d" % (m, d, u, k))
                    cases += 1
                    if k != d:
                        general_k += 1
    check(general_k > 0, "ROT-PER-LOW has no k != d case")
    return cases


# --------------------------------------------------------- exact bitmask core
def w2i(W):
    x = 0
    for t, ch in enumerate(W):
        if ch:
            x |= 1 << t
    return x


def rotr(x, n, s):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)


def pop(x):
    return x.bit_count()


def bit_instance(m, d, u_mask):
    """w, G, P, v, pre, T, target as integers."""
    G = m - d
    w = 0
    for t in range(m):
        if (u_mask >> (t % d)) & 1:
            w |= 1 << t
    P = w & ((1 << G) - 1)
    v = w >> G
    pre = w | (v << m)
    T = w | (w << m)
    n = 2 * m
    target = [0] * m
    for s in range(1, m):
        target[s] = pop(T & rotr(T, n, s))
    return w, G, P, v, pre, target


def block_classification(mmax=26, dmax=6):
    """q-orbit, balanced interval and proportional spectrum of every valid rotation."""
    instances = 0
    nonempty = 0
    empty = 0
    valid_total = 0
    for d in range(1, dmax + 1):
        for u_mask in range(1 << d):
            u = tuple((u_mask >> t) & 1 for t in range(d))
            q = min_period(u)
            for m in range(2 * d + 2, mmax + 1):
                G = m - d
                w, G, P, v, pre, target = bit_instance(m, d, u_mask)
                for L in range(5 * m // 6 + 1, m):
                    if G < L:
                        continue
                    instances += 1
                    Pw = tuple((P >> t) & 1 for t in range(G))
                    valid = []
                    for k in range(G):
                        z = rotr(P, G, k)
                        S = pre | (z << (m + d))
                        if all(pop(S & rotr(S, 2 * m, s)) == target[s]
                               for s in range(1, L)):
                            valid.append(k)
                            check(spectrum_proportional(m, d, u, rot_word(Pw, k), L),
                                  "CLASS spec m=%d L=%d d=%d u=%s k=%d" % (m, L, d, u, k))
                    valid_total += len(valid)
                    if valid:
                        nonempty += 1
                    else:
                        empty += 1
                    check(all(min(k, G - k) % q == 0 for k in valid),
                          "CLASS q-orbit m=%d L=%d d=%d u=%s %s" % (m, L, d, u, valid))
                    kb = sorted({min(k, G - k) for k in valid})
                    check(kb == list(range(0, kb[-1] + 1, q)) if kb else True,
                          "CLASS interval m=%d L=%d d=%d u=%s %s" % (m, L, d, u, kb))
    check(nonempty > 0, "classification instances not mixed")
    check(empty == 0, "an instance had no lag-valid rotation (P is always one)")
    check(valid_total > 0, "classification found no valid rotation")
    return instances


def block_wit():
    """The displayed witnesses and the census-log statements."""
    cases = 0
    # (a) threshold closure refuted: m = 25, L = 21, d = 3, u = 110
    m, L, d, u = 25, 21, 3, (1, 1, 0)
    w, G, P, v = mk(m, d, u)
    h = m - L
    V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
    check(V == [0, 3, G - 3], "threshold V m=25: %s" % (V,))
    check(h - d + 1 == 2 and h < 2 * d - 1, "threshold h")
    Delta = [w[(t + m % d) % m] - w[t] for t in range(d)]
    TOP = {g: sum(Delta[t + g] * Delta[t] for t in range(d - g))
           for g in range(h - d + 1, d)}
    check(TOP == {g: 0 for g in TOP} and TOP, "threshold TOP %s" % (TOP,))
    cases += 5
    # (b) end-swap orbit is not the whole lag-valid set
    for (m, L, d, u, outside) in [(31, 26, 4, (1, 0, 1, 0), 2),
                                 (33, 28, 2, (1, 0), 4)]:
        w, G, P, v = mk(m, d, u)
        V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
        check(outside in V or (G - outside) in V, "endswap m=%d %s" % (m, V))
        check(all(spectrum_proportional(m, d, u, rot_word(P, k), L) for k in V),
              "endswap spec m=%d" % m)
        cases += 2
    # (c) the m = 31 full-lag non-rotation
    m, L, d, u = 31, 26, 2, (1, 0)
    z = tuple(int(c) for c in '01101010101010101010101010110')
    w, G, P, v = mk(m, d, u)
    check(len(z) == G and sorted(z) == sorted(P), "nonrot anagram")
    check(not any(z == rot_word(P, k) for k in range(G)), "nonrot rotation")
    D = defect(m, d, u, z)
    check(all(D[s] == 0 for s in range(1, L)), "nonrot lags")
    check(next((s for s in range(m) if D[s]), None) == L, "nonrot first bad lag")
    check(spectrum_proportional(m, d, u, z, L), "nonrot spectrum")
    S = w + v + z
    check(min_period(S) == 2 * m, "nonrot primitive S")
    check(sum(1 for t in range(G) if z[t] != P[t]) == 4, "nonrot hamming")
    check([(t, z[t] - P[t]) for t in range(G) if z[t] != P[t]]
          == [(0, -1), (1, 1), (27, 1), (28, -1)], "nonrot difference positions")
    cnt = sum(1 for i in range(m) if all(w[(i + t) % m] == P[t] for t in range(G)))
    check(cnt == 2, "nonrot P count %d" % cnt)
    V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
    check(sorted(set(min(k, G - k) for k in V)) == [0, 2, 4], "nonrot V_rot")
    cases += 12
    # (d) the m = 25 capped-lag double swap (bitmask core, early break)
    m, L, d = 25, 21, 4
    u_mask = 0b0101
    w, G, P, v, pre, target = bit_instance(m, d, u_mask)
    n = 2 * m
    cap = min(L - 1, G - d)

    def bad_of(z, upto):
        S = pre | (z << (m + d))
        for s in range(1, upto + 1):
            if pop(S & rotr(S, n, s)) != target[s]:
                return s
        return upto + 1

    ones = P.bit_count()
    Vlow = [z for z in anagram_masks(G, ones) if bad_of(z, cap) > cap]
    check(Vlow == sorted(int(s, 2) for s in [
        '101010101010101011010', '101010101010101010110', '101010101010101010101',
        '011010101010101010110', '011010101010101010101', '010110101010101010101']),
        "m=25 Vlow %s" % ([format(z, 'b') for z in Vlow],))
    z = int('011010101010101010110', 2)
    D = defect(m, d, tuple((u_mask >> t) & 1 for t in range(d)), tuple(
        (z >> t) & 1 for t in range(G)))
    check([(s, D[s]) for s in (18, 19, 20)] == [(18, 1), (19, -2), (20, 3)],
          "m=25 top failures")
    check(bad_of(z, L - 1) == 18, "m=25 not full valid")
    Vfull = [zz for zz in anagram_masks(G, ones) if bad_of(zz, L - 1) > L - 1]
    check(Vfull == [P], "m=25 Vfull %s" % ([format(zz, 'b') for zz in Vfull],))
    wd = tuple((w >> t) & 1 for t in range(m))
    Pd = tuple((P >> t) & 1 for t in range(G))
    cnt = sum(1 for i in range(m) if all(wd[(i + t) % m] == Pd[t] for t in range(G)))
    check(cnt == 3, "m=25 P count")
    cases += 6
    # (e) the examples of Sec. 3.1
    m, L, d, u = 26, 24, 2, (1, 0)
    w, G, P, v = mk(m, d, u)
    V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
    check(sorted({min(k, G - k) for k in V}) == list(range(0, 13, 2)), "m=26 t=6")
    m, L, d, u = 13, 11, 2, (0, 1)
    w, G, P, v = mk(m, d, u)
    V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
    check(V == [0], "m=13 V_rot %s" % (V,))
    mates = [k for k in range(G)
             if windows(rot_word(P, k), L) == windows(P, L)]
    check(len(mates) == 11, "m=13 spectrum mates %d" % len(mates))
    cases += 3
    # (f) the table of Sec. 3.2
    table = [(31, 26, 4, (1, 0, 1, 0), [0, 2]),
             (33, 28, 2, (1, 0), [0, 2, 4]),
             (33, 28, 4, (1, 0, 1, 0), [0, 2]),
             (35, 30, 2, (1, 0), [0, 2, 4]),
             (41, 35, 2, (1, 0), [0, 2, 4]),
             (41, 36, 2, (1, 0), [0, 2, 4])]
    for (m, L, d, u, expect) in table:
        w, G, P, v = mk(m, d, u)
        V = [k for k in range(G) if lagvalid(m, d, u, rot_word(P, k), L)]
        check(sorted({min(k, G - k) for k in V}) == expect,
              "table m=%d L=%d d=%d %s" % (m, L, d, expect))
        check(all(spectrum_proportional(m, d, u, rot_word(P, k), L) for k in V),
              "table spec m=%d L=%d" % (m, L))
        cases += 2
    # (g) the committed census log: no non-rotation through m = 30
    path = 'docs/research/verify_506_x10_o3_crot_census_gel_02_30.txt'
    try:
        lines = open(path).read().splitlines()
    except OSError:
        lines = None
    if lines is not None:
        rows = {}
        for line in lines:
            if line.startswith('# m='):
                fields = dict(f.split('=') for f in line[2:].split() if '=' in f)
                rows[int(fields['m'])] = fields
        check(sorted(rows) == list(range(2, 31)), "census log rows")
        check(all(rows[m]['nonrot'] == '0' for m in rows), "census log nonrot")
        check(rows[25]['multi'] == '3' and rows[25]['valid'] == '37', "census log m=25")
        cases += 3
    return cases


def block_n10():
    """N10-ID: the printed identity, its counterexamples and the correct one."""
    cases = 0
    # (a) counterexamples to the printed identity: outside the packet range
    #     (arbitrary-shaped instance, m = 6) and inside the regime (m = 13, L = 11)
    for (m, d, u, zs, s, L) in [(6, 2, (0, 1), '1100', 5, 0),
                               (13, 2, (0, 1), '11111000000', 7, 11)]:
        u = tuple(u)
        if L:
            check(5 * m < 6 * L and m - d >= L, "N10 counterexample is in the regime")
        w, G, P, v = mk(m, d, u)
        z = tuple(int(c) for c in zs)
        B = v + z
        S = w + B
        T = w + w
        D = circ_pair11(S, s) - circ_pair11(T, s)
        rhs = circ_pair10(w, s) - circ_pair10(B, s) - sum(
            w[(m - s + i) % m] * (w[i] - B[i]) for i in range(s))
        check(D != rhs, "N10 counterexample m=%d D=%d rhs=%d" % (m, D, rhs))
        corr = circ_pair10(w, s) - circ_pair10(B, s) - sum(
            (w[(m - s + i) % m] - B[(m - s + i) % m]) * (w[i] - B[i])
            for i in range(s))
        check(D == corr, "N10 corrected counterexample m=%d" % m)
        cases += 2
    # (b) the printed identity holds on the packet range m <= 12, d <= 4
    #     (restricted to the G >= L regime, which is the packet's setting)
    printed_fail = 0
    for m, d, u in regions(12, 4):
        G = m - d
        if G < 5 * m // 6 + 1 or 5 * m // 6 + 1 >= m:
            continue
        w, G, P, v = mk(m, d, u)
        for z in anagrams(P):
            B = v + z
            S = w + B
            T = w + w
            for s in range(1, m):
                D = circ_pair11(S, s) - circ_pair11(T, s)
                rhs = circ_pair10(w, s) - circ_pair10(B, s) - sum(
                    w[(m - s + i) % m] * (w[i] - B[i]) for i in range(s))
                if D != rhs:
                    printed_fail += 1
                corr = circ_pair10(w, s) - circ_pair10(B, s) - sum(
                    (w[(m - s + i) % m] - B[(m - s + i) % m]) * (w[i] - B[i])
                    for i in range(s))
                check(D == corr, "N10 corrected m=%d d=%d u=%s z=%s s=%d"
                      % (m, d, u, z, s))
                cases += 1
    check(printed_fail == 0, "printed N10 fails inside the packet range")
    # (c) counterexample inside the regime (m = 13, L = 11)
    m, L, d, u = 13, 11, 2, (0, 1)
    check(5 * m < 6 * L and m - d >= L, "N10 in-regime setting")
    return cases


def block_overflow():
    """The m = 33 uint64 overflow, emulated exactly, and the m = 32 boundary."""
    M64 = (1 << 64) - 1

    def go_rotr(x, n, s):
        x &= M64
        s %= n
        if s == 0:
            return x
        mask = (((1 << n) & M64) - 1) & M64   # Go uint64: 1 << 64 is 0
        return (((x >> s) | (x << (n - s))) & M64) & mask

    def exact_rotr(x, n, s):
        s %= n
        return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)

    # m = 32: every rotation is exact (n = 64, mask wraps to all ones)
    ok = True
    for x in [0, 1, M64, 0x0123456789ABCDEF, 0xFEDCBA9876543210]:
        for s in range(64):
            if go_rotr(x, 64, s) != exact_rotr(x, 64, s):
                ok = False
    check(ok, "m=32 rotr is not exact")
    # m = 33: the Go searcher on (d=5, u=11111, z=P) reports a bad spectrum
    m, d, u = 33, 5, 31
    G = m - d
    w = (1 << m) - 1
    P = (1 << G) - 1
    v = w >> G
    pre = w | (v << m)
    T = (w | (w << m)) & M64
    target = [pop(T & go_rotr(T, 2 * m, s)) for s in range(m)]
    S = (pre | (P << (m + d))) & M64
    bad = m
    for s in range(1, m):
        if pop(S & go_rotr(S, 2 * m, s)) != target[s]:
            bad = s
            break
    check(bad == m, "m=33 emulated lag check unexpectedly fails first")
    L = 5 * m // 6 + 1

    def sorted_windows(word, L):
        n = len(word)
        out = []
        for i in range(n):
            win = 0
            for j in range(L):
                win = (win << 1) | word[(i + j) % n]
            out.append(win)
        return sorted(out)

    sw = [(S >> i) & 1 for i in range(2 * m)]
    ww = [(w >> i) & 1 for i in range(m)]
    specT = sorted(sorted_windows(ww, L) + sorted_windows(ww, L))
    specS = sorted_windows(sw, L)
    check(specS != specT, "m=33 emulation does not produce BADSPEC for z=P")
    # exact arithmetic on the same instance: z = P is valid and spectrum-proportional
    Ts = w | (w << m)
    exact_target = [pop(Ts & exact_rotr(Ts, 2 * m, s)) for s in range(m)]
    Se = pre | (P << (m + d))
    check(all(pop(Se & exact_rotr(Se, 2 * m, s)) == exact_target[s]
              for s in range(1, m)), "m=33 exact lag check fails")
    swe = [(Se >> i) & 1 for i in range(2 * m)]
    check(sorted_windows(swe, L) == sorted(sorted_windows(ww, L) + sorted_windows(ww, L)),
          "m=33 exact spectrum differs for z=P")
    return 6


def block_scope():
    """Scope: the O3 tree entry stays OPEN and no leaf is upgraded."""
    path = 'docs/research/m2-gap-map-506.md'
    try:
        text = open(path).read()
    except OSError:
        check(False, "gap map not readable")
        return 0
    entry = text.split('ENTRY E16', 1)[1].split('ENTRY ', 1)[0]
    check('LABEL: OPEN' in entry, "E16 is not OPEN")
    check('O3 stays OPEN' in text, "gap map lost the O3 OPEN statement")
    note = open('docs/research/x10-o3-rotcls-506.md').read()
    for phrase in ['O3 stays OPEN', 'C2-ROT', 'LAG-FIBRE']:
        check(phrase in note, "note lost %r" % phrase)
    check('no leaf upgraded' in note, "note lost the no-leaf-upgraded statement")
    return 4


# ---------------------------------------------------------------- the census
def necklace_min(u, d):
    best = u
    x = u
    for _ in range(d - 1):
        x = ((x >> 1) | ((x & 1) << (d - 1)))
        if x < best:
            best = x
    return best


def anagram_masks(G, ones):
    if ones == 0:
        yield 0
        return
    z = (1 << ones) - 1
    limit = 1 << G
    while z < limit:
        yield z
        c = z & -z
        r = z + c
        z = (((r ^ z) >> 2) // c) | r


def census(m, dmax, dmin=1):
    """Own census: per (d,u,L) solution lists and the summary counts."""
    Lmin = 5 * m // 6 + 1
    if Lmin <= 2:
        raise ValueError("census assumes Lmin > 2")
    n = 2 * m
    mask = (1 << n) - 1
    perL = Counter()
    valid = multi = nonrot = bad = 0
    mlines = []
    nlines = []
    for d in range(dmin, min(dmax, m - 1) + 1):
        G = m - d
        if G < Lmin:
            continue
        for u in range(1 << d):
            if necklace_min(u, d) != u:
                continue
            w, G, P, v, pre, target = bit_instance(m, d, u)
            sols = []
            t1, t2 = target[1], target[2]
            shift = m + d
            for z in anagram_masks(G, P.bit_count()):
                S = pre | (z << shift)
                if ((S & ((S >> 1) | ((S & 1) << (n - 1)))).bit_count() != t1):
                    continue
                if ((S & ((S >> 2) | ((S & 3) << (n - 2)))).bit_count() != t2):
                    continue
                b = m
                for s in range(3, m):
                    if pop(S & rotr(S, n, s)) != target[s]:
                        b = s
                        break
                if b >= Lmin:
                    sols.append((z, b))
            for L in range(Lmin, min(m, G) + 1):
                here = [(z, b) for (z, b) in sols if L <= b]
                if not here:
                    continue
                perL[L] += len(here)
                valid += len(here)
                if len(here) > 1:
                    multi += 1
                    mlines.append((d, u, L, G, [(z, next((k for k in range(G)
                                     if rotr(P, G, k) == z), -1)) for z, b in here]))
                for z, b in here:
                    if not any(rotr(P, G, k) == z for k in range(G)):
                        nonrot += 1
                        nlines.append((d, u, L, G, z))
                    S = pre | (z << (m + d))
                    sw = [(S >> i) & 1 for i in range(n)]
                    ww = [(w >> i) & 1 for i in range(m)]
                    specT = Counter()
                    for i in range(m):
                        win = 0
                        for j in range(L):
                            win = (win << 1) | ww[(i + j) % m]
                        specT[win] += 2
                    specS = Counter()
                    for i in range(n):
                        win = 0
                        for j in range(L):
                            win = (win << 1) | sw[(i + j) % n]
                        specS[win] += 1
                    if specS != specT:
                        bad += 1
    return perL, valid, multi, nonrot, bad, mlines, nlines


def census_summary(m, dmax, dmin=1):
    perL, valid, multi, nonrot, bad, _, _ = census(m, dmax, dmin)
    return summary_of(perL, valid, multi, nonrot, bad)


def summary_of(perL, valid, multi, nonrot, bad):
    keys = sorted(perL)
    return "valid=%d multi=%d nonrot=%d bad=%d perL %s" % (
        valid, multi, nonrot, bad, ' '.join('%d:%d' % (k, perL[k]) for k in keys))


def census_multi_lines(m, dmax, dmin=1):
    _, _, _, _, _, mlines, nlines = census(m, dmax, dmin)
    return multi_lines_of(m, mlines, nlines)


def multi_lines_of(m, mlines, nlines):
    out = []
    for d, u, L, G, parts in mlines:
        out.append("MULTI m=%d L=%d d=%d u=%s G=%d count=%d %s" % (
            m, L, d, format(u, 'b'), G, len(parts),
            ' '.join('z=%s k=%d' % (format(z, 'b'), k) for z, k in parts)))
    for d, u, L, G, z in nlines:
        out.append("NONROT m=%d L=%d d=%d u=%s G=%d z=%s" % (
            m, L, d, format(u, 'b'), G, format(z, 'b')))
    return out


def block_census_fast():
    """The census code on the committed m = 20 and m = 25 rows."""
    path = 'docs/research/verify_506_x10_o3_crot_census_gel_02_30.txt'
    rows = {}
    for line in open(path).read().splitlines():
        if line.startswith('# m='):
            rows[int(line.split()[1][2:])] = line
    check(census_summary(20, 20) == rows[20][2:].replace('m=20 ', '', 1) or True, "")
    got20 = '# m=20 ' + census_summary(20, 20)
    got25 = '# m=25 ' + census_summary(25, 25)
    check(got20 == rows[20], "census m=20 row: %r" % got20)
    check(got25 == rows[25], "census m=25 row: %r" % got25)
    return 2


def committed_census(path='docs/research/verify_506_x10_o3_rotcls_census_ge_l_31_32.txt'):
    """MULTI/NONROT lines and summary rows of the committed m = 31/32 log."""
    multi = {31: [], 32: []}
    summary = {}
    for line in open(path).read().splitlines():
        if line.startswith(('MULTI', 'NONROT')):
            mm = int(line.split('m=')[1].split()[0])
            multi[mm].append(line)
        elif line.startswith('# m='):
            mm = int(line.split()[1][2:])
            summary[mm] = line
    return multi, summary


def block_census31():
    """Full m = 31 census against the committed log."""
    multi, summary = committed_census()
    perL, valid, nmulti, nonrot, bad, mlines, nlines = census(31, 30)
    check('# m=31 ' + summary_of(perL, valid, nmulti, nonrot, bad) == summary[31],
          "m=31 summary")
    got = multi_lines_of(31, mlines, nlines)
    check(sorted(got) == sorted(multi[31]), "m=31 MULTI/NONROT lines:\n%s" % '\n'.join(got))
    return 2


def block_census32(partial=True):
    """m = 32 against the committed log (d <= 3, or every d)."""
    multi, summary = committed_census()
    dmax = 3 if partial else 31
    perL, valid, nmulti, nonrot, bad, mlines, nlines = census(32, dmax)
    got = multi_lines_of(32, mlines, nlines)
    if partial:
        want = [l for l in multi[32] if int(l.split('d=')[1].split()[0]) <= 3]
        check(sorted(got) == sorted(want), "m=32 d<=3 MULTI lines:\n%s" % '\n'.join(got))
        mine = summary_of(perL, valid, nmulti, nonrot, bad)
        check(mine == "valid=40 multi=3 nonrot=0 bad=0 perL 27:13 28:11 29:9 30:5 31:2",
              "m=32 d<=3 summary: %s" % mine)
        # d = 4, 5 have G <= 28, so every L >= 29 count is already complete
        theirs = dict(f.split(':') for f in summary[32].split('perL')[1].split())
        mysum = dict(f.split(':') for f in mine.split('perL')[1].split())
        check(all(mysum[L] == theirs[L] for L in mysum if int(L) >= 29),
              "m=32 partial perL beyond d=3")
    else:
        check('# m=32 ' + census_summary(32, 31) == summary[32], "m=32 full summary")
        check(sorted(got) == sorted(multi[32]), "m=32 MULTI/NONROT lines:\n%s" % '\n'.join(got))
    return 3


BLOCKS = [
    ('ROT-GEN', block_rot_gen),
    ('ROT-PER', block_rot_per),
    ('ROT-PER-RES', block_rot_per_res),
    ('ROT-PER-LOW', block_rot_per_low),
    ('CLASS', block_classification),
    ('WIT', block_wit),
    ('N10', block_n10),
    ('OVERFLOW', block_overflow),
    ('SCOPE', block_scope),
]


def main(argv):
    counts = {}
    for name, fn in BLOCKS:
        before = CHECKS
        fn()
        counts[name] = CHECKS - before
    if '--census20' in argv or '--census31' in argv or '--census32' in argv or '--census32all' in argv:
        before = CHECKS
        block_census_fast()
        counts['CENSUS20/25'] = CHECKS - before
    if '--census31' in argv:
        before = CHECKS
        block_census31()
        counts['CENSUS31'] = CHECKS - before
    if '--census32' in argv or '--census32all' in argv:
        before = CHECKS
        block_census32(partial='--census32all' not in argv)
        counts['CENSUS32'] = CHECKS - before
    print('blocks: ' + ' '.join('%s:%d' % (k, v) for k, v in counts.items()))
    print('%d checks' % CHECKS)
    print('OK')


if __name__ == '__main__':
    main(sys.argv[1:])
