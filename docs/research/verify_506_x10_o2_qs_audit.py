#!/usr/bin/env python3
"""Independent exact checks for x10-o2-qs-506.md (#506 milestone 2, O2/E13).

This checker was written for the independent audit.  It shares no code with
verify_506_x10_o2_qs.py: the window encoding, the de Bruijn construction, the
pair-distance computation and the exact-profile computations are separate
implementations.

Standard library only; exact int/Fraction arithmetic; no floating point in
any decision; no randomness; every block is fatal.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb
import sys

CHECKS = 0
L_INSTANCE = 400
LETTERS = "ACGT"
CODE = {c: i for i, c in enumerate(LETTERS)}


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + label)


def circular(word, start, length):
    h = len(word)
    return "".join(word[(start + i) % h] for i in range(length))


def windows(word, length):
    return [circular(word, x, length) for x in range(len(word))]


def primitive(word):
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and word == word[:p] * (h // p):
            return False
    return True


def s_of(h):
    s = 0
    while 4 ** s < 2 * h:
        s += 1
    return s


def tau_of(L):
    return 8 * L // 25 - 1


def K_of(L):
    """Least K with K^2 3136^L >= L^2 3307^L."""
    target = L * L * pow(3307, L)
    lo, hi = 1, 2 * L
    while hi * hi * pow(3136, L) < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * pow(3136, L) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def pack2(word):
    value = 0
    for c in word:
        value = (value << 2) | CODE[c]
    return value


def low_mask(length):
    value = 0
    for _ in range(length):
        value = (value << 2) | 1
    return value


def hamming(a, b, mask):
    diff = a ^ b
    return ((diff | (diff >> 1)) & mask).bit_count()


def components_and_min_distance(words, tau):
    """Union-find components of the threshold graph; exact Hamming distances."""
    n = len(words)
    packed = [pack2(w) for w in words]
    mask = low_mask(len(words[0]))
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    minimum = len(words[0]) + 1
    for i in range(n):
        for j in range(i + 1, n):
            d = hamming(packed[i], packed[j], mask)
            if d < minimum:
                minimum = d
            if d < tau:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[rj] = ri
    sizes = Counter(find(i) for i in range(n))
    return len(sizes), max(sizes.values()), minimum


def de_bruijn(k, order):
    """Lexicographically first de Bruijn cycle of order `order` on k letters."""
    a = [0] * (k * order)
    out = []

    def db(t, p):
        if t > order:
            if order % p == 0:
                out.extend(a[1:p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, k):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return "".join(LETTERS[i] for i in out)


def background(y):
    digest = sha256(("506-qs-%d" % y).encode()).hexdigest()
    return LETTERS[int(digest, 16) % 4]


def planted_instance(h, L):
    s = s_of(h)
    gap = 16 * s
    letters = [background(y) for y in range(h)]
    starts = []
    p = 20
    while p + s <= h:
        for q in range(s):
            letters[p + q] = "A"
        starts.append(p)
        p += gap
    return "".join(letters), starts, s, gap


def block_a_debruijn_counterexample():
    """A simple (L-1)-profile does not imply a simple middle profile."""
    L = 4
    h = 64
    S = de_bruijn(4, L - 1)
    check(len(S) == h, "A de Bruijn sequence has length 4^(L-1)")
    check(primitive(S), "A de Bruijn word is primitive")
    mers = windows(S, L - 1)
    check(len(set(mers)) == h, "A all (L-1)-mers occur once")
    mids = windows(S, L - 2)
    counts = Counter(mids)
    check(len(counts) == 4 ** (L - 2), "A distinct (L-2)-mer count is 4^(L-2)")
    check(set(counts.values()) == {4}, "A every (L-2)-mer has multiplicity four")
    check(len(counts) < h, "A |Z| < h although the (L-1)-profile is simple")
    return S, len(counts)


def block_b_instance():
    h = 1200
    L = L_INSTANCE
    S, starts, s, gap = planted_instance(h, L)
    check(len(S) == h, "B |S| = h")
    check(s == 6, "B s = ceil(log_4(2h)) = 6")
    check(gap == 96 and len(starts) == 13, "B 13 planted A^6 runs at gap 96")
    check(1200 < K_of(L), "B h = 1200 is below K(400)")
    check(1200 >= (6 * L + 4) // 5, "B h >= ceil(6L/5)")
    wins = windows(S, L)
    check(len(set(wins)) == h, "B all L-windows distinct")
    check(len({w[:-1] for w in wins}) == h, "B all (L-1)-mers distinct")
    mids = [w[1:-1] for w in wins]
    check(len(set(mids)) == h, "B all middle (L-2)-mers distinct")
    check(primitive(S), "B S primitive")
    nxt = {w[:-1]: w[1:] for w in wins}
    start = wins[0][:-1]
    x = start
    seen = 0
    while True:
        x = nxt[x]
        seen += 1
        if x == start:
            break
    check(seen == h, "B de Bruijn successor is one cycle")
    comps, largest, minimum = components_and_min_distance(wins, tau_of(L))
    check(tau_of(L) == 127, "B tau = 127")
    check(comps == h and largest == 1, "B every G_tau component is a singleton")
    check(minimum == 260, "B minimum pairwise window distance is 260")

    d = L - 2
    Z = sorted(set(mids))
    q_at = []
    for i in range(0, d - s + 1):
        q_at.append(max(Counter(z[i:i + s] for z in Z).values()))
    check(max(q_at) == 20, "B Q_6 = 20")
    check(q_at[0] == 20, "B the maximum Q_6 is attained at i = 0")
    occ = sum(1 for p in range(h) if circular(S, p, s) == "A" * s)
    check(occ == 20, "B N_{A^6}(S) = 20")
    check(Counter(mids).most_common(1)[0][1] == 1, "B every middle multiplicity is one")

    dev = 0
    for j in range(d):
        cnt = Counter(z[j] for z in Z)
        for c in cnt.values():
            dev = max(dev, abs(c - h // 4))
    check(dev == 57, "B maximum marginal deviation at the instance is 57")
    check((4 * dev) ** 3 <= 64 * h * h, "B 57 <= h^(2/3) at h = 1200")
    return S, len(Z)


def block_c_extreme_and_exponent():
    L = L_INSTANCE
    K = K_of(L)
    check(K == 16356417, "C K(400) = 16356417")
    h = K - 1
    s = s_of(h)
    check(s == 13, "C s = 13 at h = K(400)-1")
    gap = 16 * s
    t = (h - s - 20) // gap + 1
    check(t * s > 0, "C planted set nonempty")
    check(2 * t * s > h // 8, "C 2ts <= h/8 is false at the extreme (16ts > h)")
    check(16 * t * s <= h + 16 * s, "C repaired 2ts <= h/8 + 2s")
    check(h.bit_length() <= 2 * (h - 2 * t * s),
          "C h < 4^(h-2ts), so the repaired primitivity union is < 1")
    check((h * h).bit_length() <= 2 * (7 * h // 8),
          "C h^2 <= 4^(7h/8) (the verifier's sufficient pin)")

    c_ub = 2 * s * (L // gap + 1)
    check(c_ub == 52, "C c_ub = 52")
    N = L - c_ub
    a = tau_of(L) - 1
    check(N == 348 and a == 126, "C N = 348, a = 126")
    check(3 * (N - a) >= a + 1, "C binomial terms increase up to a")
    tail = Fraction((a + 1) * comb(N, a) * 3 ** a, 4 ** N)
    check(tail * h * h < 1, "C E2 union bound < 1")
    check(h * h < 4 ** (L - 1 - c_ub), "C E1 union bound < 1")
    check(2 * a < N, "C a < N/2")
    check(2 * c_ub < L, "C c_ub < L/2")
    return h, s, c_ub, tail


def block_d_balance_failure():
    """The planted construction is not balanced once h is large."""
    L = 100000
    c = Fraction(1, 100)
    h = 2 ** 1000
    check(h == 2 ** (c * L), "D h = 2^(cL) at L = 100000, c = 1/100")
    check(h >= L ** 12, "D h >= L^12")
    s = s_of(h)
    gap = 16 * s
    t = (h - s - 20) // gap + 1
    check((t * s) ** 3 > h * h, "D ts > h^(2/3)")
    # At every middle coordinate j, n_j(A) is the number of A letters in S,
    # hence at least the ts planted A letters.
    check(t * s > 0, "D the planted A letters force n_j(A) >= ts")
    return s, t


def block_e_lemma_4_2():
    """Recompute the finite grid and record the asymptotic weakness exactly."""
    for k in (1, 2, 3, 5, 10, 50, 100, 200):
        h = 4 ** k
        def f(p):
            return Fraction(19, 20) ** p / (p + (h - 1) * Fraction(1, 4 ** p))
        best = max(f(p) for p in range(0, 399))
        check(best <= 2 * f(k), "E max_p f(p) <= 2 f(s0) on the finite grid k=%d" % k)
    # For s0 = 4^30 and p = s0 - 30, the exact ratio is bounded below by
    # (20/19)^30 * s0/(s0+4^30) / 2 > 2 if (20/19)^30 > 4.
    check(20 ** 30 > 4 * 19 ** 30, "E (20/19)^30 > 4 at s0 = 4^30, p = s0-30")


def block_f_kappa_identity():
    """Exact check of the averaging identity in Theorem 4.1 on a small truth."""
    L = 4
    h = 8
    S = "AACAGATT"
    check(len(S) == h and primitive(S), "F the small truth is primitive")
    wins = windows(S, L)
    mids = [w[1:-1] for w in wins]
    check(len(set(mids)) == h, "F the small truth has a simple middle profile")
    Z = mids
    P = (0, 1)
    n = {j: Counter(z[j] for z in Z) for j in P}

    def kappa(j, x):
        return Fraction(n[j][x] * 19, 20 * h) + Fraction((h - n[j][x]), 60 * h)

    mismatches = 0
    for z in Z:
        expected = Fraction(1)
        for j in P:
            expected *= kappa(j, z[j])
        actual = Fraction(0)
        for zs in Z:
            for m in product(LETTERS, repeat=L - 2):
                if all(m[j] == z[j] for j in P):
                    prob = Fraction(1, h)
                    for j in range(L - 2):
                        prob *= Fraction(19, 20) if m[j] == zs[j] else Fraction(1, 60)
                    actual += prob
        if actual != expected:
            mismatches += 1
    check(mismatches > 0, "F the delivered product identity fails at a balanced truth")

    total = Fraction(0)
    for zs in Z:
        for m in product(LETTERS, repeat=L - 2):
            if all(m[j] == zs[j] for j in P):
                prob = Fraction(1, h)
                for j in range(L - 2):
                    prob *= Fraction(19, 20) if m[j] == zs[j] else Fraction(1, 60)
                total += prob
    check(total == Fraction(19, 20) ** len(P), "F sum_z* P(x* in A) = (19/20)^|P|")


def block_g_coefficients():
    """The two exact coefficients used in the all-L passage of R-O2Q-4."""
    L = L_INSTANCE
    check(3307 ** 25 < 4 * 3136 ** 25, "G V = 3307/3136 < 4^(1/25)")
    logterm = 0
    while 4 ** logterm < 2 * L:
        logterm += 1
    bound = L // 50 + logterm + 1
    check(4 ** bound >= 2 * (K_of(L) - 1),
          "G s <= L/50 + ceil(log_4(2L)) + 1 at L = 400")


def main():
    S_db, n_db = block_a_debruijn_counterexample()
    S, nZ = block_b_instance()
    hmax, smax, c_ub, tail = block_c_extreme_and_exponent()
    sbal, tbal = block_d_balance_failure()
    block_e_lemma_4_2()
    block_f_kappa_identity()
    block_g_coefficients()
    print("de Bruijn counterexample: L=4 h=64, |Z|=%d < h" % n_db)
    print("instance: L=400 h=1200 |Z|=%d Q_6=20" % nZ)
    print("extreme: h=%d s=%d c_ub=%d E2-tail<%s" % (hmax, smax, c_ub, "1"))
    print("balance: h=2^1000 s=%d, ts has %d bits, ts > h^(2/3)"
          % (sbal, tbal.bit_length()))
    print("OK: %d exact checks passed" % CHECKS)


if __name__ == "__main__":
    main()
