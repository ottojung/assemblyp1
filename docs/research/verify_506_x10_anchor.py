#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-anchor-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision or printed value.

Blocks:
  [A] channel and elementary exact constants
  [B] small-L census over primitive circular classes (binary and ternary)
  [C] the Hamming-1 window bound of Lemma 3 (exhaustive small L + the
      general counting sum)
  [D] deterministic run of the ANCHOR decoder components on small words
  [E] the audited pair S_U / S_U' (L = 2000): A-rich counts, threshold
      failure, locator failure bound, class separation
  [F] the concentration constants of Theorems A and B
"""

import sys
from fractions import Fraction
from itertools import product
from math import comb

sys.set_int_max_str_digits(0)

CHECKS = []


def check(cond, label):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + label)
    print("[ok] " + label)


def show(x, digits=6):
    """Exact floor of x to `digits` decimals, printed as a plain fraction."""
    if not isinstance(x, Fraction):
        return str(x)
    scaled = x.numerator * 10 ** digits // x.denominator
    return f"{Fraction(scaled, 10 ** digits)}"


# ---------------------------------------------------------------- words
def rot(w, s):
    return w[s:] + w[:s]


def canon(w):
    return min(rot(w, s) for s in range(len(w)))


def is_primitive(w):
    n = len(w)
    for p in range(1, n):
        if n % p == 0 and w == w[:p] * (n // p):
            return False
    return True


def windows(w, k):
    n = len(w)
    ww = w * ((k + n - 1) // n + 1)
    return [ww[s:s + k] for s in range(n)]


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

    return ["".join(t) for t in product(alphabet, repeat=length) if lyndon("".join(t))]


def main():
    # ---------------------------------------------------------------- [A]
    print("== [A] channel and constants ==")
    letters = "ACGT"
    for a in letters:
        for b in letters:
            s = sum((Fraction(19, 20) if a == c else Fraction(1, 60))
                    * (Fraction(59, 56) if c == b else Fraction(-1, 56)) for c in letters)
            check(s == (1 if a == b else 0), f"[A] K M = I at eps=1/20, entry ({a},{b})")
    check(Fraction(59, 56) ** 2 > Fraction(11, 10), "[A] alpha^2 > 11/10")
    p16 = Fraction(19, 20) ** 16
    p15 = Fraction(19, 20) ** 15
    print("    (19/20)^16 =", show(p16), " (19/20)^15 =", show(p15))
    check(p16 > Fraction(43, 100), "[A] (19/20)^16 > 43/100")
    check(p15 > Fraction(46, 100), "[A] (19/20)^15 > 46/100")

    # ---------------------------------------------------------------- [C]
    print("== [C] per-distance window bound ==")
    total = Fraction(19, 20) ** 15 / 60 + 15 * Fraction(19, 20) ** 14 / 60 ** 2 + Fraction(1, 20)
    print("    E[count(w)]/n <= A_1 + 1/20 =", show(total))
    check(total < Fraction(1, 16), "[C] non-anchor mean < 1/16 (per-distance counts)")
    check(total < Fraction(1, 4), "[C] non-anchor mean < 1/4")
    over = Fraction(0)
    for d in range(1, 17):
        over += 16 * Fraction(19, 20) ** (16 - d) * Fraction(1, 60) ** d
        over += comb(15, d - 1) * 3 ** d * Fraction(19, 20) ** (16 - d) * Fraction(1, 60) ** d
    check(over > total, "[C] the 16-window overcount is strictly larger")

    instances = 0
    for L in range(16, 19):
        for w0 in lyndon_classes(L, "AC"):
            if not (has_sing(w0) and in_Hk(w0, 16)):
                continue
            c = min(a for a in set(w0) if w0.count(a) == 1)
            ws = windows(w0, 16)
            for w in set(ws):
                if c not in w:
                    continue
                d1 = sum(1 for e in ws if hamming(e, w) <= 1)
                check(d1 <= 19, f"[C] L={L} {w0}: #{w} at dist<=1 is {d1} <= 19")
                instances += 1
    print("    exhaustive binary instances L=16..18 checked:", instances)

    # ---------------------------------------------------------------- [B]
    print("== [B] census ==")
    for L in range(4, 19):
        classes = lyndon_classes(L, "AC")
        sing = [w for w in classes if has_sing(w)]
        if L >= 16:
            hk = [w for w in classes if in_Hk(w, 16)]
            both = [w for w in classes if has_sing(w) and in_Hk(w, 16)]
            print(f"    L={L} alphabet=AC: primitive classes={len(classes)}, "
                  f"SING={len(sing)}, H^16={len(hk)}, SING cap H^16={len(both)}")
        else:
            print(f"    L={L} alphabet=AC: primitive classes={len(classes)}, SING={len(sing)} (L<16: H^16 vacuous)")
    for L in range(4, 13):
        classes = lyndon_classes(L, "ACG")
        sing = [w for w in classes if has_sing(w)]
        print(f"    L={L} alphabet=ACG: primitive classes={len(classes)}, SING={len(sing)} (L<16: H^16 vacuous)")

    # ---------------------------------------------------------------- [D]
    print("== [D] ANCHOR components on a small word ==")
    # L = 17 binary word in SING cap H^(16): the anchor windows are unique
    # and every rotation is located exactly.
    w0 = "AAAAAAAAAAAAAAAAC"
    L = len(w0)
    check(is_primitive(w0), f"[D] {w0} primitive")
    check(has_sing(w0), "[D] SING")
    check(in_Hk(w0, 16), "[D] H^(16)")
    c = min(a for a in set(w0) if w0.count(a) == 1)
    p = w0.index(c)
    anchors = [rot(w0, (p - j) % L)[:16] for j in range(16)]
    check(len(set(anchors)) == 16, "[D] 16 anchor windows are distinct")
    check(all(a[j] == c for j, a in enumerate(anchors)), "[D] anchor j carries c at offset j")
    check(all(anchors[j + 1][1:] == anchors[j][:15] for j in range(15)),
          "[D] anchor chain overlaps")
    # each rotation of w0 contains exactly one anchor window start per j,
    # and all matches point at the same position
    for r in range(L):
        rd = rot(w0, r)
        hits = set()
        for t in range(L):
            win = rd[t:] + rd[:t]
            win = win[:16]
            if win in anchors:
                hits.add((t + anchors.index(win)) % L)
        check(hits == {(p - r) % L}, f"[D] rotation {r}: located at {(p - r) % L}")
    # spurious 16-mer counts: every non-anchor window containing c is at
    # distance >= 1 from at most 19 true windows (checked in [C])

    # ---------------------------------------------------------------- [E]
    print("== [E] the audited pair S_U / S_U' (L = 2000) ==")
    L = 2000
    S = ["A"] * L
    for a, p in (("T", 0), ("C", 100), ("G", 300)):
        S[p] = a
    S = "".join(S)
    Sp = list(S)
    Sp[300] = "A"
    Sp[500] = "G"
    Sp = "".join(Sp)
    check(canon(S) != canon(Sp), "[E] S_U and S_U' are distinct rotation classes")
    check(has_sing(S) and has_sing(Sp), "[E] both in SING")
    check(not in_Hk(S, 16) and not in_Hk(Sp, 16), "[E] neither is in H^(16)")
    d16 = {}
    for x in windows(S, 16):
        d16[x] = d16.get(x, 0) + 1
    d16p = {}
    for x in windows(Sp, 16):
        d16p[x] = d16p.get(x, 0) + 1
    check(d16 == d16p, "[E] equal D_16 (the audited collision, re-checked)")

    ws = windows(S, 16)

    def aruns(w):
        marks = sorted(i for i, a in enumerate(w) if a != "A")
        return [(marks[(i + 1) % len(marks)] - marks[i] - 1) % len(w) for i in range(len(marks))]

    runs = aruns(S)
    runs_p = aruns(Sp)
    check(sorted(runs) == [99, 199, 1699], "[E] S_U A-runs are 99, 199, 1699")
    check(sorted(runs_p) == [99, 399, 1499], "[E] S_U' A-runs are 99, 399, 1499")
    check(sum(max(0, r - 15) for r in runs) == 1952, "[E] A^16 occurs 1952 times in S_U")
    check(sum(max(0, r - 15) for r in runs_p) == 1952, "[E] A^16 occurs 1952 times in S_U'")

    def exp_count(word):
        tot = Fraction(0)
        for e in ws:
            d = hamming(e, word)
            tot += Fraction(19, 20) ** (16 - d) * Fraction(1, 60) ** d
        return tot

    pT = 0
    W0 = rot(S, pT)[:16]
    e_true = exp_count(W0)
    fake = "T" + "A" * 13 + "A" + "C"
    fake = "T" + "A" * 14 + "C"
    e_fake = exp_count(fake)
    print("    E[count(true anchor)]/n =", show(e_true), " E[count(2-error fake)]/n =", show(e_fake))
    check(e_true > 15, "[E] true anchor mean > 15 n")
    check(e_fake > Fraction(1, 4), "[E] 2-error fake mean > n/4 (threshold test cannot isolate)")

    # locator failure: a spurious T inside an A-run matches the anchors W_j
    # exactly when the non-T positions of that window are uncorrupted.  A
    # corruption at q+d (d != 0) kills exactly the offsets j with
    # -j <= d <= 15-j (a corruption at +d kills j <= 15-d, one at -d kills
    # j >= d).  The match count is 16 minus the size of the union of the
    # killed offset sets; the DP below runs over the 2^16 masks, which is the
    # definition.  (The first version of this verifier maximised the positive
    # offset instead of taking the nearest one, which overcounted matches for
    # right-hand corruptions.)
    def match_dist():
        masks = []
        for q in list(range(-15, 0)) + list(range(1, 16)):
            m = 0
            for j in range(16):
                if -j <= q <= 15 - j:
                    m |= 1 << j
            masks.append(m)
        dp = {0: Fraction(1)}
        for m in masks:
            nd = {}
            for st, pr in dp.items():
                nd[st] = nd.get(st, 0) + pr * Fraction(19, 20)
                nd[st | m] = nd.get(st | m, 0) + pr * Fraction(1, 20)
            dp = nd
        dist = {}
        for st, pr in dp.items():
            t = 16 - bin(st).count("1")
            dist[t] = dist.get(t, 0) + pr
        return dist

    dist = match_dist()
    check(sum(dist.values()) == 1, "[E] match-count distribution normalised")
    F = {}
    acc = Fraction(0)
    for t in sorted(dist):
        acc += dist[t]
        F[t] = acc
    # 57 positions pairwise more than 30 apart and more than 30 from the true
    # T (floor(69/31)+floor(169/31)+floor(1669/31) = 2+5+53 = 60, minus 3 near
    # the true T).  Their corruption neighbourhoods are disjoint, so their
    # match counts are iid with CDF F and independent of the true T's.
    # Z = number of them that are T is Bin(57, 1/60):
    #   P(some beats the true T) = 1 - sum_t dist[t] E[F(t)^Z].
    npos = 57
    G = {t: Fraction(59, 60) + F[t] / 60 for t in dist}
    fail = 1 - sum(dist[t] * G[t] ** npos for t in dist)
    # add the event that the true T itself is corrupted (1/20)
    fail = Fraction(1, 20) + Fraction(19, 20) * fail
    print("    P(a spurious T beats the true T) >=", show(fail))
    check(fail > Fraction(1, 4), "[E] locator fails with probability > 1/4")
    check(fail > Fraction(7, 20), "[E] locator fails with probability > 7/20")
    check(fail > Fraction(3, 10), "[E] locator fails with probability > 3/10")

    # fixed-lag separation of the pair: count of (C,G) pairs at lag 200.
    # Under S_U the true (C,G) pair at gap 200 exists; under S_U' the C-G gap
    # is 400.  Exact first two moments of the per-read count.
    def lag_pairs(w, lag):
        Lw = len(w)
        return sum(1 for i in range(Lw) if w[i] == "C" and w[(i + lag) % Lw] == "G")

    # expectation under the read law, computed exactly from the truth:
    # E[#{(i): Y_i = C, Y_{i+lag} = G}] = sum_i P(K(S_i)=C) P(K(S_{i+lag})=G)
    def mean_lag(w, lag):
        Lw = len(w)
        tot = Fraction(0)
        for i in range(Lw):
            a, b = w[i], w[(i + lag) % Lw]
            pa = Fraction(19, 20) if a == "C" else Fraction(1, 60)
            pb = Fraction(19, 20) if b == "G" else Fraction(1, 60)
            tot += pa * pb
        return tot

    mu1 = mean_lag(S, 200)
    mu2 = mean_lag(Sp, 200)
    print("    E[M_200(C,G)]/read under S_U =", show(mu1), " under S_U' =", show(mu2))
    check(mu1 - mu2 > Fraction(8, 10), "[E] the lag-200 (C,G) mean separates the pair by > 4/5")
    # variance bound: the per-read count is a sum of L indicators, each
    # bounded by 1, so Var <= L/4 + (mean differences) -- use Var <= L/4 + L^2/4 * 0
    # crude but exact: Var[X] <= E[X^2] <= L * E[X] (sum over i of indicator
    # times X <= L)  ==> Var <= L * mu.
    check(Fraction(1) * L * mu1 < Fraction(10 ** 6), "[E] Var bound L*mu < 10^6")
    # at n >= C N* >= 10^-8 L (u+ln L) reads, the means differ by > 8/10 n,
    # the standard deviations by <= 2 sqrt(n L mu1) <= 2 sqrt(n * 2000 * 2) < 0.1 n
    # for n >= 10^7; the gate has n >= C * 10^-8 * 2000 * 9 = C * 1.8e-4:
    n_gate = 10 ** 7
    # 2 sqrt(n L mu) < n/10  <=>  400 L mu < n, checked with integers only.
    check(400 * L * 2 < n_gate,
          "[E] at n >= 10^7 the fluctuation 2 sqrt(n L mu) < n/10 < separation/8")

    # ---------------------------------------------------------------- [F]
    print("== [F] concentration constants ==")
    t = Fraction(7, 15)
    ex = t ** 2 / (2 * (Fraction(1, 4) + t / 3))
    print("    Bernstein exponent coefficient (n/L) =", show(ex))
    C_mult = 4
    check(5 * C_mult * ex > Fraction(49, 10),
          "[F] n = 4 L (u+2) at u=3 gives exponent >= (u+4) ln2 (ln2 <= 7/10)")
    check(C_mult * ex > Fraction(7, 10), "[F] exponent coefficient in (u+2) exceeds ln2")
    # Pinsker for the anchor step: D(1/4 || 11/25) >= 2 (1/4 - 11/25)^2
    gap = Fraction(11, 25) - Fraction(1, 4)
    print("    Pinsker lower bound on D(1/4||11/25) =", show(2 * gap * gap))
    check(2 * gap * gap > Fraction(7, 100), "[F] anchor KL > 7/100")
    # Pinsker constants used in Lemma 3.3
    check(2 * (Fraction(1, 4) - Fraction(43, 100)) ** 2 > Fraction(1, 16),
          "[F] D(1/4||43/100) >= 1/16 (Pinsker)")
    check(2 * (Fraction(1, 4) - total) ** 2 > Fraction(1, 100),
          "[F] D(1/4||p0) >= 1/100 (Pinsker; the exact 9/50 is in the fix verifier)")
    # located probability: no corruption, or exactly one corruption away
    # from the marker position p (a corruption at p kills all 16 windows)
    loc = Fraction(19, 20) ** 31 + 30 * Fraction(1, 20) * Fraction(19, 20) ** 30
    print("    P(read located) >= P(no corruption or one outside p) =", show(loc))
    check(loc > Fraction(1, 2), "[F] a read is located with probability > 1/2")
    cons = 2 * (Fraction(1, 2) - Fraction(1, 20)) ** 2
    check(cons == Fraction(81, 200), "[F] consensus exponent 81/200 per located read")
    # n = 4 L (u+2) at L=400,u=3 is 8000, so n/2 = 4000.
    check(cons * (4 * 400 * 5 // 2) > 8,
          "[F] at L=400,u=3 the consensus exponent (81/200)(n/2) exceeds u ln2 + ln L")
    # N_q = 4 L (u+2) <= c_q N* with N* >= 10^-8 L (u+ln L), c_q = 6*10^8:
    # 4(u+2) <= 6(u+ln L), at L=2 worst: 4(u+2) <= 6u + 6 ln 2.
    check(all(Fraction(4 * (u + 2)) <= 6 * 10 ** 8 * Fraction(1, 10 ** 8) * (u + Fraction(693, 1000))
              for u in range(3, 60)), "[F] N_q = 4 L (u+2) <= 6*10^8 N* for u = 3..59, L >= 2")

    print(f"\nall checks passed ({sum(CHECKS)} recorded checks)")


if __name__ == "__main__":
    main()
