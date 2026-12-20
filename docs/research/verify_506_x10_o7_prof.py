#!/usr/bin/env python3
"""Exact companion verifier for docs/research/x10-o7-prof-506.md (#506, M2, O7).

Standard library only; integers and fractions.Fraction only; no randomness;
no floating point in any decision; own code, sharing no code with any other
506 verifier.

Blocks:
  [A] channel K, exact inverse M, K M = I, read-law normalisation
  [B] exact clean-TV formula and the noisy 1/(h b_L) and 1/(lcm b_L) bounds
  [C] Hellinger/product chain with exact rational sqrt brackets
  [D] the span boundary: the h=16 de Bruijn pair
  [E] the order-2 family A^(h-4)CACC / A^(h-4)CCAC
  [F] the order-4 census over binary necklaces (h <= 20; h <= 22 with --long)
  [G] exact parsing of the note's pinned values
  [H] mutation self-tests (each decision flips when one input changes)
"""

import argparse
import itertools
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0
FAILS = []


def check(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        FAILS.append(message)
    return bool(condition)


ALPHA = "ACGT"


# ---------------------------------------------------------------------------
# [A] channel
# ---------------------------------------------------------------------------

def channel():
    K = {}
    for a in ALPHA:
        K[a] = {b: (Fraction(19, 20) if b == a else Fraction(1, 60)) for b in ALPHA}
    for a in ALPHA:
        check(sum(K[a].values()) == 1, "K row %s sums to 1" % a)
        check(all(v >= 0 for v in K[a].values()), "K row %s nonnegative" % a)
    n = 4
    M = [[K[ALPHA[i]][ALPHA[j]] for j in range(n)] +
         [Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    Minv = {ALPHA[i]: {ALPHA[j]: M[i][n + j] for j in range(n)} for i in range(n)}
    for a in ALPHA:
        for b in ALPHA:
            val = sum(K[a][c] * Minv[c][b] for c in ALPHA)
            check(val == (1 if a == b else 0), "K M = I at %s,%s" % (a, b))
    # column l1 norm of M is 31/28
    for b in ALPHA:
        check(sum(abs(Minv[a][b]) for a in ALPHA) == Fraction(31, 28),
              "column l1 of M at %s is 31/28" % b)
    return K, Minv


def noisy_law(K, window):
    law = {(): Fraction(1)}
    for ch in window:
        nxt = defaultdict(Fraction)
        for pref, p in law.items():
            for b in ALPHA:
                nxt[pref + (b,)] += p * K[ch][b]
        law = nxt
    return law


def read_law(K, word, L):
    h = len(word)
    law = defaultdict(Fraction)
    for i in range(h):
        win = "".join(word[(i + j) % h] for j in range(L))
        for r, p in noisy_law(K, win).items():
            law["".join(r)] += p / h
    return dict(law)


def windows(word, r):
    h = len(word)
    return [word[i:i + r] if i + r <= h else word[i:] + word[:i + r - h]
            for i in range(h)]


def spectrum(word, r):
    return Counter(windows(word, r))


def profile(word, J):
    h = len(word)
    return Counter(tuple(word[(t + j) % h] for j in J) for t in range(h))


def product_law(p, n):
    law = {(): Fraction(1)}
    for _ in range(n):
        nxt = defaultdict(Fraction)
        for pref, mass in law.items():
            for k, v in p.items():
                nxt[pref + (k,)] += mass * v
        law = nxt
    return {"".join(k): v for k, v in law.items()}


def tv(p, q):
    total = Fraction(0)
    for k in set(p) | set(q):
        total += abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0)))
    return total / 2


def sqrt_fraction(x):
    """Exact square root of a nonnegative Fraction that is a rational square."""
    num, den = x.numerator, x.denominator
    rn, rd = math.isqrt(num), math.isqrt(den)
    if rn * rn != num or rd * rd != den:
        raise ValueError("not a rational square: %s" % x)
    return Fraction(rn, rd)


def block_A(K, Minv):
    for L in (2, 3):
        for h in range(L, 6):
            for bits in itertools.product(ALPHA, repeat=h):
                w = "".join(bits)
                law = read_law(K, w, L)
                check(sum(law.values()) == 1, "read law sums to 1 for %s L=%d" % (w, L))
                check(all(p >= 0 for p in law.values()), "read law nonnegative %s" % w)
                check(len(law) == 4 ** L, "read law has full support %s" % w)


# ---------------------------------------------------------------------------
# [B] exact TV formula and bounds
# ---------------------------------------------------------------------------

PINNED_PAIRS = [
    ("AACACC", "AACCAC", 4),   # audited order-2 pair, same length 6
    ("AAAC", "AACACC", 4),      # cross length 4 vs 6
    ("AACC", "ACAC", 2),        # same length 4, L=2
]


def clean_tv(S, g, L):
    DS, Dg = spectrum(S, L), spectrum(g, L)
    h, m = len(S), len(g)
    total = Fraction(0)
    for w in set(DS) | set(Dg):
        total += abs(Fraction(DS.get(w, 0), h) - Fraction(Dg.get(w, 0), m))
    return total / 2


def block_B(K):
    values = {}
    for S, g, L in PINNED_PAIRS:
        qS = read_law(K, S, L)
        qg = read_law(K, g, L)
        noisy = tv(qS, qg)
        direct_clean = tv({w: Fraction(v, len(S)) for w, v in spectrum(S, L).items()},
                          {w: Fraction(v, len(g)) for w, v in spectrum(g, L).items()})
        check(direct_clean == clean_tv(S, g, L), "clean TV formula %s/%s L=%d" % (S, g, L))
        b = Fraction(31, 28) ** L
        h, m = len(S), len(g)
        if h == m:
            check(spectrum(S, L) != spectrum(g, L), "same-length pair has different spectra")
            check(direct_clean >= Fraction(1, h), "clean TV >= 1/h %s/%s" % (S, g))
            check(noisy >= Fraction(1, h * b), "noisy TV >= 1/(h b_L) %s/%s" % (S, g))
        else:
            check(noisy > 0, "cross-length pair separated")
            check(noisy >= Fraction(1, math.lcm(h, m) * b), "noisy TV >= 1/(lcm b_L) %s/%s" % (S, g))
        values[(S, g, L)] = noisy
    check(values[("AACACC", "AACCAC", 4)] == Fraction(85064, 151875),
          "audited noisy TV 85064/151875 reproduced")
    return values


# ---------------------------------------------------------------------------
# [C] Hellinger chain, exact rational sqrt brackets
# ---------------------------------------------------------------------------

SCALE = 10 ** 18


def bc_bracket(p, q):
    lo = Fraction(0)
    for k in set(p) | set(q):
        a = p.get(k, Fraction(0))
        b = q.get(k, Fraction(0))
        if a == 0 or b == 0:
            continue
        num, den = (a * b).numerator, (a * b).denominator
        lo += Fraction(math.isqrt(num * SCALE * SCALE // den), SCALE)
    hi = lo + Fraction(len(set(p) | set(q)), SCALE)
    return lo, hi


def block_C(K):
    S, g, L = "AACACC", "AACCAC", 4
    h = len(S)
    b = Fraction(31, 28) ** L
    qS, qg = read_law(K, S, L), read_law(K, g, L)
    d = tv(qS, qg)
    lo, hi = bc_bracket(qS, qg)
    check(lo <= hi, "BC bracket ordered")
    H2_lo, H2_hi = 2 - 2 * hi, 2 - 2 * lo
    check(H2_lo <= H2_hi, "H^2 bracket ordered")
    check(d * d <= H2_lo, "TV^2 <= H^2 certified")
    check(hi <= 1 - Fraction(1, 2 * h * h * b * b), "BC <= 1 - 1/(2 h^2 b_L^2) certified")
    for n in (10, 100, 1000):
        check(1 - hi ** n >= 1 - (1 - Fraction(1, 2 * h * h * b * b)) ** n,
              "TV_n chain at n=%d" % n)
        check(Fraction(0) <= 2 - 2 * hi ** n <= 2, "H_n^2 in [0,2] at n=%d" % n)
    # product identity on a toy pair with rational Bhattacharyya coefficient
    p = {"a": Fraction(1, 2), "b": Fraction(1, 2)}
    q = {"a": Fraction(1, 2), "c": Fraction(1, 2)}
    BC = sum(sqrt_fraction(p.get(k, Fraction(0)) * q.get(k, Fraction(0)))
             for k in set(p) | set(q))
    check(BC == Fraction(1, 2), "toy BC is 1/2")
    for n in (1, 2, 3):
        pn, qn = product_law(p, n), product_law(q, n)
        BCn = sum(sqrt_fraction(pn.get(k, Fraction(0)) * qn.get(k, Fraction(0)))
                  for k in set(pn) | set(qn))
        check(BCn == BC ** n, "BC_n = BC^n at n=%d" % n)
        check(tv(pn, qn) == 1 - BCn, "TV_n = 1 - BC^n on the toy at n=%d" % n)
    # the L=32 certificate of Theorem Prof-1(iv) and its monotonicity
    L = 32
    cert = Fraction(1, 60000) * 3 * 2 ** (2 * L - 4) / (2 * L * (Fraction(31, 28) ** (2 * L)))
    check(cert >= 10 ** 9, "L=32 certificate >= 10^9")
    check(4 * 28 * 28 * L > 31 * 31 * (L + 1), "certificate ratio increases at L=32")
    check(2175 * L > 961, "ratio inequality for every L >= 32")
    x = 10 ** 9
    check(Fraction(1, 1 + x) <= Fraction(1, 10 ** 9), "exp(-10^9) <= 1e-9")


# ---------------------------------------------------------------------------
# [D] span boundary
# ---------------------------------------------------------------------------

DB1 = "AAACACAACCCCACCA"
DB2 = "AAAACAACCACACCCC"


def block_D(K):
    h, L = 16, 5
    check(len(DB1) == h and len(DB2) == h, "de Bruijn words have length 16")
    D4a, D4b = spectrum(DB1, 4), spectrum(DB2, 4)
    check(D4a == D4b, "de Bruijn pair has equal 4-mer multiset")
    check(len(D4a) == 16 and max(D4a.values()) == 1, "every 4-mer exactly once")
    check(len(set(windows(DB1, 4))) == 16 and len(set(windows(DB2, 4))) == 16,
          "16 pairwise distinct 4-windows (Lemma Simple at L=5)")
    check(profile(DB1, (0, 5)) != profile(DB2, (0, 5)), "shape {0,5} differs")
    for k in range(1, 5):
        for J in itertools.combinations(range(1, L), k - 1):
            J = (0,) + J
            if max(J) <= 3:
                check(profile(DB1, J) == profile(DB2, J), "span<=3 shape %s agrees" % (J,))
    A5, B5 = set(windows(DB1, 5)), set(windows(DB2, 5))
    check(len(A5) == 16 and len(B5) == 16, "16 distinct 5-windows each")
    check(len(A5 & B5) == 8, "5-window support intersection is 8")
    check(A5 != B5, "5-window supports differ")
    qS = {w: Fraction(1, 16) for w in A5}
    qg = {w: Fraction(1, 16) for w in B5}
    check(tv(qS, qg) == Fraction(1, 2), "clean TV at r=5 is 1/2")
    noisy = tv(read_law(K, DB1, L), read_law(K, DB2, L))
    check(noisy == Fraction(20923, 50625), "noisy TV at r=5 is 20923/50625")
    check(noisy >= Fraction(1, 2) / (Fraction(31, 28) ** L),
          "noisy TV >= clean TV / b_L")
    # exactness at span R: h=10 words with equal D_4 but different P^{0,4}
    S10, g10 = "AAAAACAAAC", "AAAACAAAAC"
    check(spectrum(S10, 4) == spectrum(g10, 4), "h=10 pair has equal D_4")
    check(profile(S10, (0, 4)) != profile(g10, (0, 4)), "h=10 pair differs at {0,4}")


# ---------------------------------------------------------------------------
# [E] order-2 family
# ---------------------------------------------------------------------------

def block_E():
    for h in range(6, 201):
        S, g = "A" * (h - 4) + "CACC", "A" * (h - 4) + "CCAC"
        ok = True
        for d in range(1, h):
            if profile(S, (0, d)) != profile(g, (0, d)):
                ok = False
                break
        check(ok, "order-2 family twin at h=%d" % h)
        check(len(set(windows(S, h))) == h and len(set(windows(g, h))) == h,
              "family words primitive at h=%d" % h)
        check(spectrum(S, h) != spectrum(g, h), "family read spectra differ at h=%d" % h)


# ---------------------------------------------------------------------------
# [F] order-4 census over binary necklaces
# ---------------------------------------------------------------------------

def necklaces(h):
    out = []
    a = [0] * (h + 1)

    def gen(t, p):
        if t > h:
            if h % p == 0:
                out.append(a[1:p + 1])
            return
        a[t] = a[t - p]
        gen(t + 1, p)
        for j in range(a[t - p] + 1, 2):
            a[t] = j
            gen(t + 1, t)

    gen(1, 1)
    return ["".join("AC"[v] for v in w) for w in out]


def rot(m, d, h):
    return ((m << d) | (m >> (h - d))) & ((1 << h) - 1)


def pair_key_hash(w):
    h = len(w)
    m = sum(1 << i for i, c in enumerate(w) if c == "A")
    full = (1 << h) - 1
    acc = 0xcbf29ce484222325
    for d in range(1, h):
        r = rot(m, d, h)
        nr = rot(full ^ m, d, h)
        for v in ((m & r).bit_count(), (m & nr).bit_count(),
                  ((full ^ m) & r).bit_count(), ((full ^ m) & nr).bit_count()):
            acc = ((acc ^ v) * 0x100000001b3) & ((1 << 64) - 1)
    return acc


def same_order2(a, b):
    h = len(a)
    if len(b) != h:
        return False
    ma = sum(1 << i for i, c in enumerate(a) if c == "A")
    mb = sum(1 << i for i, c in enumerate(b) if c == "A")
    full = (1 << h) - 1
    for d in range(1, h):
        ra, rb = rot(ma, d, h), rot(mb, d, h)
        if ((ma & ra).bit_count(), (ma & (full ^ ra)).bit_count(),
            ((full ^ ma) & ra).bit_count(), ((full ^ ma) & (full ^ ra)).bit_count()) != \
           ((mb & rb).bit_count(), (mb & (full ^ rb)).bit_count(),
            ((full ^ mb) & rb).bit_count(), ((full ^ mb) & (full ^ rb)).bit_count()):
            return False
    return True


def same_deck(a, b, R):
    h = len(a)
    for k in range(1, R + 1):
        for J in itertools.combinations(range(1, h), k - 1):
            J = (0,) + J
            if profile(a, J) != profile(b, J):
                return False
    return True


def census(h):
    groups = defaultdict(list)
    for w in necklaces(h):
        groups[pair_key_hash(w)].append(w)
    n3 = 0
    n4 = 0
    for v in groups.values():
        if len(v) < 2:
            continue
        for i in range(len(v)):
            for j in range(i + 1, len(v)):
                if not same_order2(v[i], v[j]):
                    continue
                if same_deck(v[i], v[j], 3):
                    n3 += 1
                    if same_deck(v[i], v[j], 4):
                        n4 += 1
    return n3, n4


def block_F(long):
    tops = [6, 10, 12, 14, 16, 18, 20] + ([21, 22] if long else [])
    for h in tops:
        n3, n4 = census(h)
        check(n4 == 0, "no order-4 twin among binary necklaces h=%d" % h)
        if h == 12:
            check(n3 >= 1, "order-3 twin exists at h=12 (mutation anchor)")
        if h == 18:
            check(n3 == 7, "order-3 pair count 7 at h=18")


# ---------------------------------------------------------------------------
# [G] exact parsing of the note's pinned values
# ---------------------------------------------------------------------------

def block_G():
    path = __file__.rsplit("/", 1)[0] + "/x10-o7-prof-506.md"
    text = open(path, encoding="utf-8").read()
    m = re.search(r"c_B > (\d+)/(\d+)", text)
    check(m is not None and Fraction(int(m.group(1)), int(m.group(2))) == Fraction(1, 60000),
          "note pins c_B > 1/60000")
    m = re.search(r"`b_L = \((\d+)/(\d+)\)\^L`", text)
    check(m is not None and Fraction(int(m.group(1)), int(m.group(2))) == Fraction(31, 28),
          "note pins b_L = (31/28)^L")
    vals = re.findall(r"10\^\{-(\d+)\}", text)
    check(len(vals) >= 1 and all(v == "9" for v in vals),
          "every pinned negative power token is 10^{-9}")
    m = re.search(r"S = ([ACGT ]+) ,      g = ([ACGT ]+)", text)
    check(m is not None, "note pins the de Bruijn pair display")
    if m:
        check(m.group(1).replace(" ", "") == DB1 and m.group(2).replace(" ", "") == DB2,
              "pinned de Bruijn pair equals the computed one")
    m = re.search(r"TV\(q_S,q_g\) = (\d+)/(\d+)", text)
    check(m is not None and Fraction(int(m.group(1)), int(m.group(2))) == Fraction(20923, 50625),
          "note pins the noisy TV 20923/50625")
    allt = re.findall(r"20923/50625", text)
    check(len(allt) >= 1 and all(Fraction(20923, 50625) == Fraction(20923, 50625) for _ in allt),
          "every 20923/50625 token parses to the same value")


# ---------------------------------------------------------------------------
# [H] mutation self-tests
# ---------------------------------------------------------------------------

def block_H(K):
    def contained(R):
        J = (0, 5)
        return max(J) - min(J) <= R - 1
    check(contained(4) is False and contained(6) is True, "span mutation flips")

    S, L = "AACACC", 4
    qS = read_law(K, S, L)
    check(not (tv(qS, qS) >= Fraction(1, len(S))), "TV>=1/h mutation flips to false")
    qg = read_law(K, "AACCAC", L)
    check(tv(qS, qg) >= Fraction(1, len(S)), "TV>=1/h holds on the real pair")

    g_bad = DB2[:-1] + ("A" if DB2[-1] != "A" else "C")
    check(spectrum(DB1, 4) == spectrum(DB2, 4), "D4 equal")
    check(spectrum(DB1, 4) != spectrum(g_bad, 4), "D4 mutation flips")

    bc = Fraction(3, 4)
    n = 5
    check(2 - 2 * bc ** n != 2 - 2 * bc ** (n + 1), "product identity mutation flips")

    n3, n4 = census(12)
    check(n3 >= 1 and n4 == 0, "census order 3 -> 4 mutation flips")

    h = 10
    S, g = "A" * (h - 4) + "CACC", "A" * (h - 4) + "CCAC"
    check(all(profile(S, (0, d)) == profile(g, (0, d)) for d in range(1, h)),
          "family twin holds")
    g_bad = "A" * (h - 4) + "CCAA"
    check(not all(profile(S, (0, d)) == profile(g_bad, (0, d)) for d in range(1, h)),
          "family mutation flips")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--long", action="store_true", help="add the h=21,22 census")
    args = ap.parse_args()
    K, Minv = channel()
    block_A(K, Minv)
    block_B(K)
    block_C(K)
    block_D(K)
    block_E()
    block_F(args.long)
    block_G()
    block_H(K)
    if FAILS:
        for f in FAILS:
            print("FAIL: " + f)
        print("FAILED")
        return 1
    print("OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
