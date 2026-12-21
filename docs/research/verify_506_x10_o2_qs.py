#!/usr/bin/env python3
"""Finite exact checks for x10-o2-qs-506.md (#506 milestone 2, O2/E13).

Standard library only; exact int/Fraction arithmetic; no floating point in any
decision; no randomness; every block fatal; a mutation block requires real
checks to fail on semantically changed inputs.

What is checked: the explicit instances of the construction (membership in
C_506 cap R2_small, the exact middle profile, the exact value of Q_s and its
identity with the occurrence count of the planted s-gram), and the exact
arithmetic of the union bounds in the proof of Theorem 3.2 of the note.
What is not checked: the analytical proof (the union bounds themselves).
"""
import hashlib
import sys
from fractions import Fraction
from math import comb

CHECKS = 0
L = 400
LETTERS = "ACGT"


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + label)


def expect_failure(action, label):
    global CHECKS
    try:
        action()
    except AssertionError:
        CHECKS += 1
        return
    raise AssertionError("mutation survived: " + label)


# ---------------------------------------------------------------- utilities
CODE = {c: 1 << i for i, c in enumerate(LETTERS)}  # one-hot, 4 bits per position


def pack(word):
    value = 0
    for i, c in enumerate(word):
        value |= CODE[c] << (4 * i)
    return value


def hamming_packed(a, b):
    return bin(a ^ b).count("1") // 2


def circular_windows(word, length):
    h = len(word)
    out = []
    for x in range(h):
        if x + length <= h:
            out.append(word[x:x + length])
        else:
            out.append(word[x:] + word[:x + length - h])
    return out


def s_of(h):
    """s = ceil(log_4(2h)), by exact integer comparison."""
    s = 0
    while 4 ** s < 2 * h:
        s += 1
    return s


def tau_of(L):
    return 8 * L // 25 - 1


def k_of(L):
    """K = ceil(L sqrt(V^L)), V = 3307/3136: least k with k^2 3136^L >= L^2 3307^L."""
    target = L * L * 3307 ** L
    lo, hi = 1, L * 2
    while hi * hi * 3136 ** L < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * 3136 ** L >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def bg(y):
    """Deterministic pseudo-random background letter (sha256), no state."""
    return LETTERS[int(hashlib.sha256(("506-qs-%d" % y).encode()).hexdigest(), 16) % 4]


GAP_FACTOR = 16


def build(h, L, gap_factor=GAP_FACTOR, mutate=None):
    """The construction: A^s every gap_factor*s positions, sha256 background."""
    s = s_of(h)
    g = gap_factor * s
    S = [bg(y) for y in range(h)]
    starts = []
    p = 20
    while p + s <= h:
        for q in range(s):
            S[p + q] = "A"
        starts.append(p)
        p += g
    if mutate == "flip_one":
        S[starts[0]] = "C"
    if mutate == "periodic_bg":
        planted = set()
        for st in starts:
            planted.update(range(st, st + s))
        for y in range(h):
            if y not in planted:
                S[y] = LETTERS[y % 4]
    if mutate == "no_plant":
        starts = []
        S = [bg(y) for y in range(h)]
    return "".join(S), starts


def components_all_singletons(wins, tau):
    """True iff every component of G_tau is a singleton; returns the min distance."""
    packed = [pack(w) for w in wins]
    n = len(packed)
    mind = L + 1
    for i in range(n):
        pi = packed[i]
        for j in range(i + 1, n):
            d = hamming_packed(pi, packed[j])
            if d < mind:
                mind = d
    return mind >= tau, mind


def middle_profile(wins):
    mult = {}
    for w in wins:
        z = w[1:-1]
        mult[z] = mult.get(z, 0) + 1
    return mult


def q_of(Z, s, i):
    table = {}
    for z in Z:
        key = z[i:i + s]
        table[key] = table.get(key, 0) + 1
    return max(table.values()), table


def occurrences(S, u):
    h = len(S)
    return sum(1 for p in range(h) if (S[p:] + S)[:len(u)] == u)


def is_primitive(S):
    h = len(S)
    return not any(h % p == 0 and S == S[:p] * (h // p) for p in range(1, h))


def window_successor_is_one_cycle(wins):
    if len({w[:-1] for w in wins}) != len(wins):
        return False
    nxt = {w[:-1]: w[1:] for w in wins}
    if len(nxt) != len(wins):
        return False
    start = wins[0][:-1]
    x = start
    seen = 0
    while True:
        x = nxt[x]
        seen += 1
        if x == start:
            break
        if seen > len(wins):
            return False
    return seen == len(wins)


# ---------------------------------------------------------------- blocks
def block_a():
    h = 1200
    tau = tau_of(L)
    S, starts = build(h, L)
    check(len(S) == h, "A |S| = h")
    check(s_of(h) == 6, "A s = 6 at h = 1200")
    check(len(starts) == 13, "A 13 planted runs")
    wins = circular_windows(S, L)
    check(len(set(wins)) == h, "A all L-windows distinct")
    ok, mind = components_all_singletons(wins, tau)
    check(ok, "A every component is a singleton (pairwise distance >= tau)")
    check(mind >= tau, "A min pairwise distance >= tau")
    check(is_primitive(S), "A primitive")
    check(window_successor_is_one_cycle(wins), "A de Bruijn map is one cycle")
    check(h * h * 3136 ** L < L * L * 3307 ** L, "A h < K")
    check(h >= 6 * L // 5, "A h >= 6L/5")
    return S, wins, starts, mind


def block_b(S, wins, starts):
    s = 6
    Z = sorted(middle_profile(wins))
    check(len(Z) == 1200, "B |Z| = 1200")
    q, table = q_of(Z, s, 0)
    q_all = max(q_of(Z, s, i)[0] for i in range(0, L - 1 - s))
    check(q_all == q, "B the maximum over i equals Q_s at i = 0")
    occ = occurrences(S, "A" * s)
    check(table.get("A" * s, 0) == occ, "B |T_0(A^s)| = N_{A^s}(S)")
    check(q == 20, "B Q_6 = 20")
    check(occ == 20, "B N_{A^6}(S) = 20")
    check(occ > 9, "B Q_6 exceeds the pair's audited Q_6 = 9")
    check(occ >= 13, "B at least one occurrence per planted run")
    check(set(middle_profile(wins).values()) == {1}, "B every middle multiplicity is one")
    return q


def block_c():
    """Exact arithmetic of the union bounds of Theorem 3.2 at the extreme h."""
    hmax = k_of(L) - 1
    check(k_of(L) == 16356417, "C K(400) = 16356417")
    s = s_of(hmax)
    check(4 ** (s - 1) < 2 * hmax <= 4 ** s, "C s = ceil(log_4(2h))")
    g = GAP_FACTOR * s
    c_ub = 2 * s * (L // g + 1)
    N = L - c_ub
    a = tau_of(L) - 1
    # P(Bin(N,3/4) <= a) <= (a+1) C(N,a) 3^a / 4^N  (terms increase up to a)
    check(3 * (N - a) >= (a + 1), "C max term at k = a")
    tail = Fraction((a + 1) * comb(N, a) * 3 ** a, 4 ** N)
    check(tail * hmax * hmax < 1, "C union bound E2: h^2 (a+1) C(N,a) 3^a/4^N < 1")
    check(2 * a < N, "C a < N/2")
    check(hmax * hmax < 4 ** (L - 1 - c_ub), "C union bound E1")
    check(hmax * hmax <= 4 ** (7 * hmax // 8), "C union bound E3 (h^2 <= 4^(7h/8))")
    check(2 * c_ub < L, "C overlap c <= 2 s (L/g + 1) < L/2")
    return hmax, s, c_ub, tail


def block_d():
    check(tau_of(L) == 127, "D tau = 127")
    check(k_of(L) == 16356417, "D K(400) = 16356417")
    check(1200 < k_of(L) and 1200 >= 6 * L // 5, "D h = 1200 is in R2")
    check(k_of(L) - 1 < k_of(L), "D K-1 is in R2")


def block_e():
    """Mutations: each is a real semantic change that a named check catches."""
    tau = tau_of(L)

    def tau_plus():
        ok, mind = components_all_singletons(circular_windows(build(1200, L)[0], L), tau + 200)
        check(ok, "E tau+200 must fail")

    expect_failure(tau_plus, "tau + 200")

    def periodic():
        S, _ = build(1200, L, mutate="periodic_bg")
        ok, _ = components_all_singletons(circular_windows(S, L), tau)
        check(ok, "E periodic background must fail")

    expect_failure(periodic, "periodic background")

    def no_plant():
        S, starts = build(1200, L, mutate="no_plant")
        check(len(starts) == 13, "E no-plant starts")

    expect_failure(no_plant, "no planted runs")

    def flip():
        S, _ = build(1200, L, mutate="flip_one")
        Z = sorted(middle_profile(circular_windows(S, L)))
        _, table = q_of(Z, 6, 0)
        check(table.get("A" * 6, 0) == 20, "E flipped planted letter must change N_A6")

    expect_failure(flip, "one planted letter flipped")

    def gap_factor():
        S, starts = build(1200, L, gap_factor=8)
        check(len(starts) == 13, "E tighter gap must change the run count")

    expect_failure(gap_factor, "gap factor 8 instead of 16")


def block_f():
    """Balance of the letter marginals at the instance (a hypothesis of Theorem 4.1)."""
    S, _ = build(1200, L)
    Z = sorted(middle_profile(circular_windows(S, L)))
    h = len(Z)
    dev = Fraction(0)
    for j in range(L - 2):
        cnt = {}
        for z in Z:
            cnt[z[j]] = cnt.get(z[j], 0) + 1
        for c in cnt.values():
            dev = max(dev, abs(Fraction(c) - Fraction(h, 4)))
    # dev <= h^(2/3)  <=>  (4 dev)^3 <= 64 h^2
    check((4 * dev) ** 3 <= 64 * h * h, "F max_j max_x |n_j(x) - h/4| <= h^(2/3)")
    check(dev == Fraction(57, 1), "F max marginal deviation = 57 at h = 1200")


def block_g():
    """Grid evidence for the calculus bound max_p f(p) <= 2 f(s0), h = 4^s0."""
    for k in (1, 2, 3, 5, 10, 50, 100, 200):
        h = 4 ** k
        best = max(Fraction(19, 20) ** p / (p + (h - 1) * Fraction(1, 4 ** p))
                   for p in range(0, 400))
        check(best <= 2 * Fraction(19, 20) ** k / (k + (h - 1) * Fraction(1, 4 ** k)),
              "G max_p f(p) <= 2 f(s0) at h = 4^%d" % k)


def main():
    S, wins, starts, mind = block_a()
    q = block_b(S, wins, starts)
    hmax, s, c_ub, tail = block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print("instance: L=%d h=1200 s=6 g=96 runs=13 min-pairwise-distance=%d Q_6=%d"
          % (L, mind, q))
    print("extreme: h=K(400)-1=%d s=%d c<=%d  h^2 (a+1) C(N,a) 3^a/4^N < 1"
          % (hmax, s, c_ub))
    print("OK: %d exact checks passed" % CHECKS)


if __name__ == "__main__":
    main()
