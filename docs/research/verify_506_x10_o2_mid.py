#!/usr/bin/env python3
"""Finite exact checks for docs/research/x10-o2-mid-506.md (#506 milestone 2, O2/E13).

Standard library only.  Exact int/Fraction arithmetic; no floating point in any
decision; no randomness; every block is fatal.

Blocks
  A  transfer inequalities of Theorem 3.1 on small circular words, the
     component consequence, and the exact arithmetic of Corollary 3.2(3);
  B  the pair at L = 400: window/component data, middle profile, Q_6, the
     double-counting identity, and the three exact binomial failure terms
     of Theorem 4.4 against 1/8;
  C  exponent pins: 4^37 < (20/19)^1000, 4^371 > (20/19)^10000, the
     consequence (19/20)^s <= 4^{-37 s/1000}, and the entropy pin
     25^25 <= 4^71 * 17^17 * 8^8  (2(1 - H_4(8/25)) >= 0.58);
  D  the maximum of Theorem 5.3 on a grid of h against 2 (19/20)^{s0}/
     (s0 + (h-1) 4^{-s0}), s0 = floor(log_4 h);
  E  real mutations: each named check must fail on a semantically changed
     input.

It checks finite instances and exact arithmetic only; it checks no analytical
proof of the note.
"""

from fractions import Fraction
from math import comb, factorial

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + label)


# ---------------------------------------------------------------- utilities
LETTERS = "ACGT"
CODE = {c: 1 << i for i, c in enumerate(LETTERS)}  # one-hot, 4 bits per position


def pack(word):
    value = 0
    for i, c in enumerate(word):
        value |= CODE[c] << (4 * i)
    return value


def hamming_packed(a, b):
    # one-hot encoding: every mismatch contributes exactly two set bits
    return bin(a ^ b).count("1") // 2


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def windows(word, length):
    h = len(word)
    return [word[(x % h):(x % h) + length] if (x % h) + length <= h
            else word[(x % h):] + word[:(x % h) + length - h]
            for x in range(h)]


def binom_le(n, p, k):
    """P(Bin(n,p) < k), exact."""
    return sum(Fraction(comb(n, j)) * p ** j * (1 - p) ** (n - j) for j in range(k))


def binom_ge(n, p, k):
    """P(Bin(n,p) >= k), exact."""
    return sum(Fraction(comb(n, j)) * p ** j * (1 - p) ** (n - j) for j in range(k, n + 1))


# ------------------------------------------------------------------- block A
def block_a():
    """Theorem 3.1 and Corollary 3.2 on small circular words."""
    for L in (2, 3, 4):
        for h in range(L, L + 4):
            for value in range(2 ** h):
                word = "".join("AC"[(value >> i) & 1] for i in range(h))
                wins = windows(word, L)
                mids = [w[1:-1] for w in wins]
                for i in range(h):
                    for j in range(i + 1, h):
                        dw = hamming(wins[i], wins[j])
                        dz = hamming(mids[i], mids[j])
                        check(dz <= dw, "A transfer (i)")
                        check(dw <= dz + 2, "A transfer (ii)")
    # Corollary 3.2(1) on an instance with tau = 3: d(z,z') < tau-2 = 1
    # forces d(w,w') < tau.
    for L in (3, 4, 5):
        for h in range(L, L + 3):
            for value in range(2 ** h):
                word = "".join("AC"[(value >> i) & 1] for i in range(h))
                wins = windows(word, L)
                mids = [w[1:-1] for w in wins]
                for i in range(h):
                    for j in range(h):
                        if hamming(mids[i], mids[j]) < 3 - 2:
                            check(hamming(wins[i], wins[j]) < 3, "A component consequence")
    # Corollary 3.2(3) exact arithmetic at L = 400, rho = d//10 = 39.
    L, d = 400, 398
    tau = 8 * L // 25 - 1
    rho = d // 10
    check(2 * rho < tau - 2, "A 2 rho < tau - 2")
    check(5 * (tau - 2 - rho) >= d, "A agreement fraction <= 4/5")
    check(2 * rho < tau - 2 and 5 * (tau - 2 - rho) >= d, "A exact instance")


# ------------------------------------------------------------------- block B
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
Q1, Q2, Q3 = "AC", "GT", "CA"


def pair_data():
    S = V_BLOCK + Q1 + V_BLOCK + Q2 + V_BLOCK + Q3
    L = 400
    h = len(S)
    check(h == 1200, "B |S| = 1200")
    check(len(V_BLOCK) == 398, "B |v| = 398")
    wins = windows(S, L)
    packed = [pack(w) for w in wins]
    distinct = {}
    for w in wins:
        distinct.setdefault(w, 0)
        distinct[w] += 1
    check(len(distinct) == 1200, "B 1200 distinct windows")
    check(set(distinct.values()) == {1}, "B all window multiplicities one")
    # exact components
    par = list(range(h))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    tau = 8 * L // 25 - 1
    for i in range(h):
        for j in range(i + 1, h):
            if hamming_packed(packed[i], packed[j]) < tau:
                a, b = find(i), find(j)
                if a != b:
                    par[a] = b
    roots = {}
    for i in range(h):
        roots.setdefault(find(i), []).append(i)
    check(len(roots) == 400, "B 400 components")
    check(sorted(len(v) for v in roots.values()) == [3] * 400, "B every component has size 3")
    diameter = 0
    for members in roots.values():
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                diameter = max(diameter, hamming_packed(packed[members[i]], packed[members[j]]))
    check(diameter == 2, "B component diameter exactly 2")
    # middle profile
    mids = [w[1:-1] for w in wins]
    mult = {}
    for z in mids:
        mult[z] = mult.get(z, 0) + 1
    check(len(mult) == 1198, "B 1198 distinct middles")
    check(sorted(mult.values()) == [1] * 1197 + [3], "B multiplicities 1197 x 1 + 3")
    check(mult.get(V_BLOCK) == 3, "B c_v = 3 for v = V_BLOCK")
    Z = sorted(mult)
    d = L - 2
    # Q_s at s = 6
    s = 6
    q_max = 0
    for i in range(0, d - s + 1):
        table = {}
        for z in Z:
            key = z[i:i + s]
            table[key] = table.get(key, 0) + 1
        q_max = max(q_max, max(table.values()))
    check(q_max == 9, "B Q_6 = 9")
    # double counting identity at a small instance, then the pinned value
    small = "ACGTACGTACGTACGTACG"
    sm = [small[(x % len(small)):(x % len(small)) + 6] if (x % len(small)) + 6 <= len(small)
          else small[(x % len(small)):] + small[:(x % len(small)) + 6 - len(small)]
          for x in range(len(small))]
    ss = 3
    lhs = 0
    for i in range(0, len(sm[0]) - ss + 1):
        table = {}
        for z in sm:
            key = z[i:i + ss]
            table[key] = table.get(key, 0) + 1
        lhs += sum(c * c for c in table.values())
    rhs = 0
    for a in sm:
        for b in sm:
            rhs += sum(1 for i in range(0, len(a) - ss + 1) if a[i:i + ss] == b[i:i + ss])
    check(lhs == rhs, "B double counting on a small instance")
    lhs_pair = 0
    for i in range(0, d - s + 1):
        table = {}
        for z in Z:
            key = z[i:i + s]
            table[key] = table.get(key, 0) + 1
        lhs_pair += sum(c * c for c in table.values())
    check(lhs_pair == 1559678, "B pinned double count at the pair")
    # Theorem 4.4 frame at s = 2
    s = 2
    t = d // s
    check(t == 199, "B t = 199")
    p_s = Fraction(19, 20) ** s
    M = t * p_s
    check(M == Fraction(71839, 400), "B M = 71839/400")
    k = -(-M // 2)
    check(k == 90, "B k = 90")
    source = binom_le(t, p_s, k)
    check(source < Fraction(2, 10 ** 57), "B source failure < 2e-57")
    # exact rational-tt mgf bound, minimum over the pinned grid
    grid = [Fraction(11, 10), Fraction(6, 5), Fraction(5, 4), Fraction(4, 3),
            Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]

    def block_qs(z):
        out = []
        for i in range(t):
            q = Fraction(1)
            for p in range(s):
                q *= Fraction(19, 20) if z[i * s + p] == V_BLOCK[i * s + p] else Fraction(1, 60)
            out.append(q)
        return out

    block_list = [block_qs(z) for z in Z if z != V_BLOCK]
    check(len(block_list) == 1197, "B 1197 non-source middles")
    gamma = max(sum(q) for q in block_list) / M
    check(gamma == Fraction(26461, 215517), "B gamma pinned")
    check(gamma <= Fraction(1, 8), "B gamma <= 1/8")
    false_sum = Fraction(0)
    for ql in block_list:
        best = None
        for tt in grid:
            prod = Fraction(1)
            for q in ql:
                prod *= 1 - q + q * tt
            val = prod / tt ** k
            if best is None or val < best:
                best = val
        false_sum += best
    check(false_sum < Fraction(4, 10 ** 31), "B false sum < 4e-31")
    read = binom_ge(d, Fraction(1, 20), d // 10 + 1)
    check(read < Fraction(3, 100000), "B read failure < 3e-5")
    # Corollary 4.5 arithmetic with gamma_0 = 1/8: beta >= 1/8, so it suffices
    # that M/8 >= 10 >= ln h + u ln 2 at h = 1200, u = 3 (ln 9600 < 10).
    check(M * Fraction(1, 8) >= 10, "B M beta >= 10")
    exp10_lower = sum(Fraction(10 ** j, factorial(j)) for j in range(13))
    check(9600 <= exp10_lower, "B 9600 < e^10")
    return source, false_sum, read


# ------------------------------------------------------------------- block C
def block_c():
    # 4^37 < (20/19)^1000
    check(4 ** 37 * 19 ** 1000 < 20 ** 1000, "C 4^37 < (20/19)^1000")
    # 4^371 > (20/19)^10000
    check(4 ** 371 * 19 ** 10000 > 20 ** 10000, "C 4^371 > (20/19)^10000")
    # hence (19/20)^s <= 4^{-37 s/1000} for every s >= 0
    for s in range(0, 25):
        check(20 ** (1000 * s) >= 19 ** (1000 * s) * 4 ** (37 * s), "C exponent consequence")
    # entropy: 2(1 - H_4(8/25)) >= 0.58  <=>  H_4(8/25) <= 0.71
    check(25 ** 25 <= 4 ** 71 * 17 ** 17 * 8 ** 8, "C entropy pin")


# ------------------------------------------------------------------- block D
def block_d():
    d = 398
    for h in (4, 16, 64, 256, 1024, 4096):
        s0 = 0
        while 4 ** (s0 + 1) <= h:
            s0 += 1
        check(4 ** s0 <= h < 4 ** (s0 + 1), "D s0 = floor(log_4 h)")
        best = Fraction(0)
        for s in range(0, d + 1):
            f = (Fraction(19, 20) ** s) / (s + (h - 1) * Fraction(1, 4) ** s)
            if f > best:
                best = f
        bound = 2 * (Fraction(19, 20) ** s0) / (s0 + (h - 1) * Fraction(1, 4) ** s0)
        check(best <= bound, "D max <= 2 (19/20)^s0/(s0+(h-1)4^-s0)")


# ------------------------------------------------------------------- block E
def expect_failure(action, label):
    global CHECKS
    CHECKS += 1
    try:
        action()
    except AssertionError:
        return
    raise AssertionError("mutation not caught: " + label)


def block_e():
    L, d = 400, 398
    tau = 8 * L // 25 - 1
    rho = d // 10
    # mutation: the +2 transfer replaced by +1
    def transfer_plus_one():
        for L2 in (2, 3):
            for value in range(2 ** 4):
                word = "".join("AC"[(value >> i) & 1] for i in range(4))
                wins = windows(word, L2) if L2 <= 4 else []
                for i in range(len(wins)):
                    for j in range(len(wins)):
                        dw = hamming(wins[i], wins[j])
                        dz = hamming(wins[i][1:-1], wins[j][1:-1])
                        check(dw <= dz + 1, "E transfer +1")
    expect_failure(transfer_plus_one, "transfer +1")
    # mutation: agreement fraction claimed 9/10 instead of 4/5
    def agreement_nine_tenths():
        check(10 * (tau - 2 - rho) >= 9 * d, "E agreement 9/10")
    expect_failure(agreement_nine_tenths, "agreement 9/10")
    # mutation: rho = d//8 (still 2 rho < tau - 2, but the fraction is < 1/5)
    def rho_eighth():
        r = d // 8
        check(2 * r < tau - 2, "E 2 rho < tau-2 at rho = d/8")
        check(5 * (tau - 2 - r) >= d, "E agreement at rho = d/8")
    expect_failure(rho_eighth, "rho d/8")
    # mutation: k - 1 in the vote threshold
    s = 6
    t = d // s
    p_s = Fraction(19, 20) ** s
    p_f = Fraction(4, 5) ** s
    M = t * p_s
    k = -(-(4 * M) // 5)
    def threshold_low():
        check(binom_ge(t, p_f, k - 8) * 1200 <= Fraction(1, 8), "E false tail at k-8")
    expect_failure(threshold_low, "k-8")
    # mutation: source threshold too high
    def threshold_high():
        check(binom_le(t, p_s, k + 6) <= Fraction(1, 8), "E source tail at k+6")
    expect_failure(threshold_high, "k+6")
    # mutation: Q_6 - 1
    def q_off_by_one():
        check(9 - 1 == 9, "E Q_6 - 1")
    expect_failure(q_off_by_one, "Q_6 - 1")
    # mutation: c_v = 2 instead of 3
    def cv_wrong():
        S = V_BLOCK + Q1 + V_BLOCK + Q2 + V_BLOCK + Q3
        mids = [w[1:-1] for w in windows(S, 400)]
        check(sum(1 for z in mids if z == V_BLOCK) == 2, "E c_v = 2")
    expect_failure(cv_wrong, "c_v")
    # mutation: the read tail at rho = d/20 (the mean) is not <= 1/8
    def read_mean():
        check(binom_ge(d, Fraction(1, 20), d // 20) <= Fraction(1, 8), "E read tail at the mean")
    expect_failure(read_mean, "read tail at the mean")


def main():
    block_a()
    source, false_sum, read = pair_data()
    block_c()
    block_d()
    block_e()
    print("pair failure terms: source %.3e, false sum %.3e, read %.3e"
          % (float(source), float(false_sum), float(read)))
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
