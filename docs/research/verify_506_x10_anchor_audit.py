#!/usr/bin/env python3
"""Independent exact verifier for docs/research/x10-anchor-audit-506.md.

This is the auditor's own computation.  It does not import or copy the
author's verifier (`verify_506_x10_anchor.py`); every object is rebuilt here
from the definitions of the audited note.  Standard library only; exact
integer / `fractions.Fraction` arithmetic; no randomness; no floating point
in any decision (floats are used only to *display* a fraction and are never
compared).

Blocks:
  [A] the home class SING cap H^(16): witnesses, census, exact emptiness bound
  [B] the anchor lemmas: the Hamming-1 sum, the chain, L < 16
  [C] Theorem A constants: Bernstein union, anchor union, located tail,
      N_q against N*, consensus exponent
  [D] Theorem B exact: A-runs, A^16 count, anchor means, locator failure,
      lag-200 separation, marker-gap ratio
  [E] cross-note facts: S_SING is not a U cap H^(16) witness
"""

import sys
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


def show(x, digits=9):
    """Truncated decimal of a Fraction (display only; no decision uses it)."""
    if not isinstance(x, F):
        return str(x)
    scaled = x.numerator * 10 ** digits // x.denominator
    return f"{F(scaled, 10 ** digits)}  ({scaled / 10 ** digits:.9f})"


# ----------------------------------------------------------------- words
def rot(w, s):
    return w[s:] + w[:s]


def windows(w, k):
    """The L cyclic k-windows, for k possibly larger than L."""
    n = len(w)
    ww = w * ((k + n - 1) // n + 1)
    return [ww[s:s + k] for s in range(n)]


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def in_Hk(w, k):
    return len(set(windows(w, k))) == len(w)


def kstar(w, kmin=9):
    for k in range(kmin, len(w) + 1):
        if in_Hk(w, k):
            return k
    return len(w) + 1


def has_sing(w):
    return min(w.count(a) for a in set(w)) == 1


def hamming(a, b):
    return sum(x != y for x, y in zip(a, b))


def lyndon_classes(length, alphabet):
    def lyndon(w):
        n = len(w)
        for p in range(1, n):
            if n % p == 0 and w == w[:p] * (n // p):
                return False
        return all(rot(w, s) > w for s in range(1, n))

    return ["".join(t) for t in product(alphabet, repeat=length)
            if lyndon("".join(t))]


def de_bruijn(k, n):
    """A de Bruijn cycle of order n over k symbols, as a list of ints."""
    a = [0] * (k * n)
    seq = []

    def db(t, p):
        if t > n:
            if n % p == 0:
                seq.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return seq


# --------------------------------------------------------- exact exp bounds
def exp_lower(x, K=120):
    """sum_{k<=K} x^k/k!  <=  e^x   (all terms positive)."""
    return sum(x ** k / factorial(k) for k in range(K + 1))


def exp_upper(x, K=120):
    """e^x <= sum_{k<=K} x^k/k! + x^{K+1}/(K+1)! * 1/(1 - x/(K+2))."""
    s = sum(x ** k / factorial(k) for k in range(K + 1))
    rem = x ** (K + 1) / factorial(K + 1) / (1 - x / (K + 2))
    return s + rem


# ---------------------------------------------- anchor match count (exact DP)
def anchor_match_dist():
    """Distribution of the number of anchor windows matching a T at q.

    A window W_j = S[p-j .. p-j+15] carries the marker at offset j.  A
    corruption at q+d (d != 0) kills exactly the offsets j with
    -j <= d <= 15-j.  DP over the 2^16 masks of killed offsets; this is the
    definition, not the author's closed-form state formula.
    """
    masks = []
    for q in list(range(-15, 0)) + list(range(1, 16)):
        m = 0
        for j in range(16):
            if -j <= q <= 15 - j:
                m |= 1 << j
        masks.append(m)
    dp = {0: F(1)}
    for m in masks:
        nd = {}
        for st, pr in dp.items():
            nd[st] = nd.get(st, 0) + pr * F(19, 20)
            nd[st | m] = nd.get(st | m, 0) + pr * F(1, 20)
        dp = nd
    dist = {}
    for st, pr in dp.items():
        t = 16 - bin(st).count("1")
        dist[t] = dist.get(t, 0) + pr
    return dist


def main():
    # ---------------------------------------------------------------- [A]
    print("== [A] the home class SING cap H^(16) ==")
    # L < 16 witnesses: A^{L-1} C is SING and in H^(16), and the 16 anchor
    # values collapse to L < 16 distinct strings.
    for L in range(2, 16):
        w = "A" * (L - 1) + "C"
        check(is_primitive(w) and has_sing(w) and in_Hk(w, 16),
              f"[A] L={L}: {w} is primitive, SING, in H^(16)")
        c = "C"
        p = w.index(c)
        anchors = [windows(w, 16)[(p - j) % L] for j in range(16)]
        check(len(set(anchors)) == L < 16,
              f"[A] L={L}: the 16 anchor values have only {L} distinct values")
        offsets = [sorted({i for i, a in enumerate(x) if a == c})
                   for x in set(anchors)]
        check(any(len(o) > 1 for o in offsets),
              f"[A] L={L}: some anchor value carries c at several offsets")

    # L = 400 witness by construction: a de Bruijn segment over {A,G} of
    # length 399 plus a single C.
    D = "".join("AG"[x] for x in de_bruijn(2, 16))
    for L in list(range(16, 40)) + [64, 100, 200, 400, 401, 1000]:
        S = D[:L - 1] + "C"
        check(is_primitive(S) and has_sing(S) and in_Hk(S, 16),
              f"[A] L={L}: de Bruijn segment + C is primitive, SING, in H^(16)")

    # Exact emptiness bound: a SING cap H^(16) word has L-16 sixteen-windows
    # avoiding the unique letter, all distinct, over the other three letters.
    check(3 ** 16 == 43046721, "[A] 3^16 = 43046721 c-free 16-mers")
    check(all(L - 16 > 3 ** 16 for L in (3 ** 16 + 17, 3 ** 16 + 18, 10 ** 8)),
          "[A] L-16 > 3^16 for L > 3^16+16 (so SING cap H^(16) is empty there)")

    # Census, recomputed (the author's L<16 parenthetical 'H^16 vacuous' is
    # not a census: H^(16) is nonempty at L<16).
    bin_census = {}
    for L in range(2, 19):
        classes = lyndon_classes(L, "AC")
        sing = [w for w in classes if has_sing(w)]
        hk = [w for w in classes if in_Hk(w, 16)]
        both = [w for w in classes if has_sing(w) and in_Hk(w, 16)]
        bin_census[L] = (len(classes), len(sing), len(hk), len(both))
    print("    binary (classes, SING, H^16, SING cap H^16):", bin_census)
    check(all(all(in_Hk(w, 16) for w in
                  ("".join(t) for t in product("AC", repeat=L)) if is_primitive(w))
              for L in range(2, 16)),
          "[A] H^(16) = H_10 for every binary word at L = 2..15")
    check(bin_census[16] == (4080, 2, 4080, 2), "[A] binary L=16 census")
    check(bin_census[17] == (7710, 2, 7710, 2), "[A] binary L=17 census")
    check(bin_census[18] == (14532, 2, 14526, 0), "[A] binary L=18 census")
    check(bin_census[16][2] == bin_census[16][0] and bin_census[17][2] == bin_census[17][0],
          "[A] H^(16) = H_10 at L = 16, 17; at L = 18 it is strictly smaller")
    check(all(bin_census[L][3] > 0 for L in range(2, 16)),
          "[A] binary SING cap H^(16) is nonempty for every L=2..15")

    tri_classes = [18, 48, 116, 312, 810, 2184, 5880, 16104, 44220]
    tri_sing = [15, 36, 81, 174, 363, 744, 1509, 3042, 6111]
    for i, L in enumerate(range(4, 13)):
        classes = lyndon_classes(L, "ACG")
        sing = [w for w in classes if has_sing(w)]
        check(len(classes) == tri_classes[i] and len(sing) == tri_sing[i],
              f"[A] ternary L={L}: {len(classes)} classes, {len(sing)} SING")

    # ---------------------------------------------------------------- [B]
    print("== [B] anchor lemmas ==")
    total = F(0)
    for d in range(1, 17):
        total += 16 * F(19, 20) ** (16 - d) * F(1, 60) ** d
        total += comb(15, d - 1) * 3 ** d * F(19, 20) ** (16 - d) * F(1, 60) ** d
    check(total == F(154941066006598241418377, 881596846080000000000000)
          and total < F(1, 4),
          "[B] the Hamming-1 sum is 0.1757504... < 1/4")
    check(total > F(703, 4000),
          "[B] 703/4000 is a truncation, not the exact sum")

    S400 = D[:399] + "C"
    p = S400.index("C")
    anchors = [rot(S400, (p - j) % 400)[:16] for j in range(16)]
    check(len(set(anchors)) == 16, "[B] L=400: 16 distinct anchor windows")
    check(all(a[j] == "C" for j, a in enumerate(anchors)),
          "[B] L=400: anchor j carries C at offset j")
    check(all(anchors[j + 1][1:] == anchors[j][:15] for j in range(15)),
          "[B] L=400: anchor chain overlaps")
    ws400 = windows(S400, 16)
    check(all(ws400.count(a) == 1 for a in anchors),
          "[B] L=400: every anchor window occurs exactly once")

    # ---------------------------------------------------------------- [C]
    print("== [C] Theorem A constants ==")
    ex = (F(7, 15) ** 2) / (2 * (F(1, 4) + F(7, 15) / 3))
    check(ex == F(98, 365), "[C] Bernstein coefficient is exactly 98/365")
    check(ex > F(268493, 10 ** 6),
          "[C] 268493/10^6 is a truncation of 98/365")
    # The union over four letters and the factor 2 need exponent >= (u+3) ln2.
    # With N_q = 3L(u+2) the exponent is 3(u+2) ex.
    for u in (3, 4):
        x = 3 * (u + 2) * ex
        check(exp_upper(x) < 8 * 2 ** u,
              f"[C] u={u}: 8 exp(-x) > 2^-u (the claimed 2^-u fails)")
    x5 = 3 * 7 * ex
    check(exp_lower(x5) > 256,
          "[C] u=5: 8 exp(-x) < 2^-5 (and the ratio improves with u)")
    check(all(exp_lower(4 * (u + 2) * ex) > 8 * 2 ** u for u in range(3, 60)),
          "[C] N_q = 4L(u+2) gives 2^-u for every u = 3..59")

    # Anchor-set union at L=16, u=3, n=N_q=240: nL exp(-n/100) > 1/8.
    n, L = 240, 16
    check(exp_upper(F(n, 100)) < 12,
          "[C] exp(2.4) < 12, so exp(-2.4) > 1/12")
    check(n * L * F(1, 12) > F(1, 8),
          "[C] L=16,u=3: nL exp(-n/100) > 1/8 (anchor union does not close)")
    n400 = 4 * 400 * 5
    check(exp_lower(F(n400, 100)) > 8 * n400 * 400,
          "[C] L=400,u=3,N_q=4L(u+2): nL exp(-n/100) < 1/8")

    # The m >= 2 case of (P-sound): the 16m windows are a multiset; the set of
    # starting positions is the interval [p_min-15, p_max], of size >= 17 for
    # m >= 2, not 32.  More than 16 already kills the chain bijection.
    starts = set()
    for p1, p2 in ((0, 1), (0, 15), (0, 100)):
        starts = {p1 - j for j in range(16)} | {p2 - j for j in range(16)}
        check(len(starts) >= 17,
              f"[C] two c's at {p1},{p2}: the anchor set has {len(starts)} > 16 values")

    # Located-read tail with the recorded p = 65733/125000 at n=240:
    # P(Bin(240,p) < 120) > 1/8, by exact integer arithmetic.
    p_loc_lb = F(19, 20) ** 31 + 30 * F(1, 20) * F(19, 20) ** 30
    check(p_loc_lb > F(65733, 125000),
          "[C] the recorded located prob 65733/125000 is a truncation")
    a, b, Dd, nn, th = 65733, 125000 - 65733, 125000, 240, 119
    num = sum(comb(nn, k) * a ** k * b ** (nn - k) for k in range(th + 1))
    check(8 * num > Dd ** nn,
          "[C] L=16,u=3: P(Bin(240,65733/125000)<120) > 1/8 exactly")

    # The exact located probability (p uncorrupted and some window clean) is
    # 1 - dist[0] times 19/20; at n=240 Hoeffding gives < 2^-3.
    dist = anchor_match_dist()
    p_loc = F(19, 20) * (1 - dist[0])
    check(p_loc > F(3, 4), "[C] exact located probability > 3/4")
    check(exp_lower(2 * 240 * (p_loc - F(1, 2)) ** 2) > 8,
          "[C] with the exact located probability the n=240 tail is < 1/8")
    check(exp_lower(3) > 8, "[C] ln 8 < 3")
    check(2 * (p_loc_lb - F(1, 2)) ** 2 * 6000 > 3,
          "[C] L=400,u=3: Pinsker gives the located tail < 1/8")

    # N_q <= 6e8 N*: (I-YARD) gives N* >= 1e-8 L (u + ln L) >= 1e-8 L u.
    check(all(3 * (u + 2) <= 6 * u for u in range(3, 200)),
          "[C] 3(u+2) <= 6(u+ln L) for u>=3, L>=2 (using ln L >= 0)")

    cons = 2 * (F(1, 2) - F(1, 20)) ** 2
    check(cons == F(81, 200), "[C] consensus exponent 81/200")
    check(cons * (3 * 400 * 5 // 2) > 3 * F(7, 10) + 6,
          "[C] L=400,u=3: consensus exponent 1215 exceeds 3 ln2 + ln 400")
    # The author's verifier checks cons*(3/2)*400 = 243, not cons*(n/2)=1215.
    check(cons * F(3, 2) * 400 == 243,
          "[C] recorded check is 243 (it omits the factor u+2)")

    # ---------------------------------------------------------------- [D]
    print("== [D] Theorem B exact ==")
    L = 2000
    S = ["A"] * L
    for a_, pos in (("T", 0), ("C", 100), ("G", 300)):
        S[pos] = a_
    S = "".join(S)
    Sp = list(S)
    Sp[300] = "A"
    Sp[500] = "G"
    Sp = "".join(Sp)

    def a_runs(w):
        marks = sorted(i for i, a in enumerate(w) if a != "A")
        return sorted((marks[(i + 1) % len(marks)] - marks[i] - 1) % len(w)
                      for i in range(len(marks)))

    check(a_runs(S) == [99, 199, 1699], "[D] S_U A-runs 99,199,1699")
    check(a_runs(Sp) == [99, 399, 1499], "[D] S_U' A-runs 99,399,1499")
    check(sum(max(0, r - 15) for r in a_runs(S)) == 1952,
          "[D] A^16 occurs 1952 times in S_U")
    check(sum(max(0, r - 15) for r in a_runs(Sp)) == 1952,
          "[D] A^16 occurs 1952 times in S_U'")

    d16 = {}
    for x in windows(S, 16):
        d16[x] = d16.get(x, 0) + 1
    d16p = {}
    for x in windows(Sp, 16):
        d16p[x] = d16p.get(x, 0) + 1
    check(d16 == d16p, "[D] D_16(S_U) = D_16(S_U')")
    check(not in_Hk(S, 16) and not in_Hk(Sp, 16),
          "[D] neither S_U nor S_U' is in H^(16)")

    ws = windows(S, 16)

    def exp_count(word):
        return sum(F(19, 20) ** (16 - hamming(e, word)) * F(1, 60) ** hamming(e, word)
                   for e in ws)

    W0 = rot(S, 0)[:16]
    e_true = exp_count(W0)
    e_fake = exp_count("T" + "A" * 14 + "C")
    check(all(exp_count(rot(S, (-j) % L)[:16]) == e_true for j in range(16)),
          "[D] all 16 true anchor windows have the same mean")
    check(e_true == F(1908826972335310165069, 122880000000000000000),
          "[D] exact true anchor mean")
    check(e_fake == F(103408286333690108081, 368640000000000000000),
          "[D] exact 2-error fake mean")
    check(e_true > F(15534073, 10 ** 6), "[D] true mean > 15.534073 (truncated)")
    check(e_fake > F(1, 4), "[D] fake mean > n/4")

    # Locator failure, exact, from the definition-level mask DP.
    Fcdf, acc = {}, F(0)
    for t in sorted(dist):
        acc += dist[t]
        Fcdf[t] = acc
    G = {t: F(59, 60) + Fcdf[t] / 60 for t in dist}
    fail = 1 - sum(dist[t] * G[t] ** 57 for t in dist)
    fail = F(1, 20) + F(19, 20) * fail
    check(fail > F(7, 20), f"[D] locator failure > 7/20: {show(fail)}")
    check(fail > F(3, 10), "[D] locator failure > 3/10")

    # The recorded closed form for the match count is wrong on the right
    # side: one corruption at +5 leaves j=11..15 (5 matches), not 10.
    pos_max, neg_max = 5, 16
    check(max(0, neg_max - pos_max - 1) == 10,
          "[D] recorded formula gives 10 for one +5 corruption")
    check(sum(1 for j in range(16) if not (-j <= 5 <= 15 - j)) == 5,
          "[D] the definition gives 5 matches for one +5 corruption")

    # Lag-200 means, exact.
    def mean_lag(w, lag):
        tot = F(0)
        for i in range(len(w)):
            x, y = w[i], w[(i + lag) % len(w)]
            tot += (F(19, 20) if x == "C" else F(1, 60)) * \
                   (F(19, 20) if y == "G" else F(1, 60))
        return tot

    mu1, mu2 = mean_lag(S, 200), mean_lag(Sp, 200)
    check(mu1 == F(328, 225), f"[D] lag-200 mean on S_U is 328/225 = {show(mu1)}")
    check(mu2 == F(44, 75), f"[D] lag-200 mean on S_U' is 44/75 = {show(mu2)}")
    sep = mu1 - mu2
    check(sep == F(196, 225) and sep > F(4, 5), "[D] separation 196/225 > 4/5")
    n0 = 32 * L * mu1 / sep ** 2
    check(n0 == F(295200000, 2401) and n0 < 10 ** 7,
          f"[D] Chebyshev needs n >= {show(n0)}; n = 10^7 is ample")

    # Marker-gap ratio, exact.
    ratio = lambda Lg: F(3249 * Lg, (Lg + 59) ** 2)
    check(ratio(3129) > 1 and ratio(3130) < 1,
          "[D] marker-gap ratio exceeds 1 exactly for L <= 3129")
    check(ratio(2000) == F(6498000, 4239481),
          "[D] at L=2000 the exact ratio is 6498000/4239481, not 3249/2000")

    # ---------------------------------------------------------------- [E]
    print("== [E] cross-note facts ==")
    # The literal S_SING of x10-remainder-506.md (Theorem A2) is in U cap E_16
    # and has k* = 200, so it is NOT a U cap H^(16) witness.
    S_SING = (
        "AAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGGCGCGGCCCCCGCCCGGCGCCCTCGGG"
        "GGGCGGGCGGGCCGCGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCCCCCGCCCGGGCCGG"
        "CCCCCGGGGGGCCCGGCCCGGCGCGGCCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGCGG"
        "CGAAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGGCGCGGCCCCCGCCCGGCGCCCCCG"
        "GGGGGCGGGCGGGCCGCGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCCCCCGCCCGGGCC"
        "GGCCCCCGGGGGGCCCGGCCCGGCGCGGCCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGC"
        "GGCG")
    check(len(S_SING) == 400 and has_sing(S_SING), "[E] S_SING is length 400, SING")
    check(kstar(S_SING) == 200, "[E] k*(S_SING) = 200, so not H^(16)")

    print(f"\nall checks passed ({sum(CHECKS)} recorded checks)")


if __name__ == "__main__":
    main()
