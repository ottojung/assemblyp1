#!/usr/bin/env python3
"""Verifier for the repaired docs/research/x10-fastlr-506.md (B=L pairwise likelihood).

Checks exact small instances of:
  [A] Lemma 1 profile formula from the channel definition K(a,a)=19/20,
      K(a,b)=1/60; cancellation of (1/L)(1/60)^L; strict-sign/tie convention.
  [B] Lemma 2 cyclic-convolution orientation (reversed chi gives M_theta;
      the tilde-eta form gives M_{-theta}, with its explicit counterexample)
      and cyclic-convolution profiles.
  [C] Lemma 3 sum identity, dominance decomposition and exact tail bound.
  [D] Lemma 4 residue indexing and background table, Lemma 5 repaired
      defect-set formula (with the counterexample to the old printed form),
      Corollaries 1-2.
  [E] Proposition 1 exact sign: convolution profiles agree with direct
      evaluation (and with exact Fraction channel products for small L).
  [F] SEP/non-SEP classification sanity for d_1, tau_0, including a
      tau_0-separated word and the distinct-rotation-class requirement.

Standard library only, exact integer/Fraction arithmetic.  Default run:
< 20s, < 200MB.  --mutate runs 10 semantic mutations.
"""
from __future__ import annotations

import argparse
import itertools
import math
import random
import sys
from fractions import Fraction

SIGMA = "ACGT"
IDX = {c: i for i, c in enumerate(SIGMA)}
MATCH = Fraction(19, 20)
DIFF = Fraction(1, 60)


def rot(g: str, t: int) -> str:
    L = len(g)
    t %= L
    return g[t:] + g[:t]


def mm(x: str, y: str) -> int:
    return sum(a != b for a, b in zip(x, y))


def M_theta(Y: str, g: str, theta: int) -> int:
    L = len(g)
    return sum(Y[j] == g[(j + theta) % L] for j in range(L))


def profile_direct(Y: str, g: str):
    L = len(g)
    return [M_theta(Y, g, t) for t in range(L)]


def indicator(w: str, a: str):
    return [1 if c == a else 0 for c in w]


def reversed_arr(arr):
    n = len(arr)
    return [arr[(-i) % n] for i in range(n)]


def cyclic_conv(a, b):
    """Exact cyclic convolution: out[t] = sum_j a[j] * b[(t-j) mod n]."""
    n = len(a)
    out = [0] * n
    for t in range(n):
        s = 0
        for j in range(n):
            s += a[j] * b[(t - j) % n]
        out[t] = s
    return out


def profile_convolution(Y: str, g: str):
    """Repaired Lemma 2: sum_a (tilde chi_Y^a * eta_g^a)(theta) = M_theta."""
    L = len(g)
    out = [0] * L
    for a in SIGMA:
        chi = reversed_arr(indicator(Y, a))
        eta = indicator(g, a)
        conv = cyclic_conv(chi, eta)
        for t in range(L):
            out[t] += conv[t]
    return out


def profile_convolution_wrong_eta(Y: str, g: str):
    """Original printed orientation: sum_a (chi * tilde eta)(theta) = M_{-theta}."""
    L = len(g)
    out = [0] * L
    for a in SIGMA:
        chi = indicator(Y, a)
        eta = reversed_arr(indicator(g, a))
        conv = cyclic_conv(chi, eta)
        for t in range(L):
            out[t] += conv[t]
    return out


def S_from_profile(prof):
    return sum(pow(57, m) for m in prof)


def S_direct(Y: str, g: str) -> int:
    return S_from_profile(profile_direct(Y, g))


def channel_prob(Y: str, g: str) -> Fraction:
    """Exact P_g(Y) from the channel definition, as a Fraction."""
    L = len(g)
    total = Fraction(0)
    for theta in range(L):
        term = Fraction(1)
        for j in range(L):
            term *= MATCH if Y[j] == g[(j + theta) % L] else DIFF
        total += term
    return total / L


def lambda_sign(reads, g: str, gp: str) -> int:
    Pg = 1
    Pgp = 1
    for Y in reads:
        Pg *= S_direct(Y, g)
        Pgp *= S_direct(Y, gp)
    return (Pg > Pgp) - (Pg < Pgp)


def lambda_sign_profile(reads, g: str, gp: str) -> int:
    Pg = 1
    Pgp = 1
    for Y in reads:
        Pg *= S_from_profile(profile_convolution(Y, g))
        Pgp *= S_from_profile(profile_convolution(Y, gp))
    return (Pg > Pgp) - (Pg < Pgp)


def lambda_sign_channel(reads, g: str, gp: str) -> int:
    Pg = Fraction(1)
    Pgp = Fraction(1)
    for Y in reads:
        Pg *= channel_prob(Y, g)
        Pgp *= channel_prob(Y, gp)
    return (Pg > Pgp) - (Pg < Pgp)


def smallest_period(p: str) -> int:
    L = len(p)
    for q in range(1, L + 1):
        if L % q == 0 and all(p[i] == p[i % q] for i in range(L)):
            return q
    return L


def background_table(Y: str, p: str, q: int):
    """Lemma 4 background B_p(Y,t) for t=0..q-1, using p[(r+t) mod q]."""
    L = len(Y)
    assert L == len(p) and L % q == 0
    assert all(p[i] == p[i % q] for i in range(L))
    c = [[0] * 4 for _ in range(q)]
    for j in range(L):
        c[j % q][IDX[Y[j]]] += 1
    B = [0] * q
    for t in range(q):
        s = 0
        for r in range(q):
            s += c[r][IDX[p[(r + t) % q]]]
        B[t] = s
    return B, c


def delta_defect(Y: str, g: str, p: str, theta: int) -> int:
    """Lemma 5 repaired formula, indexed by the defect set D(g,p)."""
    L = len(g)
    total = 0
    for i in range(L):
        if g[i] != p[i]:
            j = (i - theta) % L
            total += (1 if Y[j] == g[i] else 0) - (1 if Y[j] == p[i] else 0)
    return total


def delta_old_printed(Y: str, g: str, p: str, theta: int) -> int:
    """The false formula printed before repair R-FLR-4."""
    L = len(g)
    total = 0
    for j in range(L):
        if g[j] != p[j]:
            total += (1 if Y[j] == g[(j + theta) % L] else 0) - (
                1 if Y[j] == p[(j + theta) % L] else 0)
    return total


def M_via_decomp(Y: str, g: str, p: str, q: int):
    L = len(g)
    B, _ = background_table(Y, p, q)
    return [B[t % q] + delta_defect(Y, g, p, t) for t in range(L)]


def S_via_decomp(Y: str, g: str, p: str, q: int) -> int:
    return S_from_profile(M_via_decomp(Y, g, p, q))


def is_primitive_word(w: str) -> bool:
    return smallest_period(w) == len(w)


def d1(L: int) -> int:
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355))


def tau0(L: int) -> int:
    return d1(L) + math.ceil(math.log(8 * L) / 1.255)


def rot_distance(g: str, gp: str) -> int:
    L = len(g)
    return min(mm(gp, rot(g, r)) for r in range(L))


def self_sep(g: str, tau: int) -> bool:
    L = len(g)
    return all(mm(g, rot(g, s)) >= tau for s in range(1, L))


def is_sep(g: str, gp: str) -> bool:
    L = len(g)
    if rot_distance(g, gp) == 0:
        return False  # SEP is a class of distinct rotation classes
    if rot_distance(g, gp) >= d1(L):
        return True
    t = tau0(L)
    return self_sep(g, t) or self_sep(gp, t)


def all_words(L):
    for t in itertools.product(SIGMA, repeat=L):
        yield ''.join(t)


def primitive_block(q: int, rng: random.Random) -> str:
    for _ in range(1000):
        w = ''.join(rng.choice(SIGMA) for _ in range(q))
        if is_primitive_word(w):
            return w
    raise RuntimeError("no primitive block found")


def check_A():
    cases = 0
    assert MATCH + 3 * DIFF == 1
    assert MATCH == Fraction(19, 20) and DIFF == Fraction(1, 60)
    # exhaustive L=2,3 against the exact channel definition
    for L in (2, 3):
        words = list(all_words(L))
        for g in words:
            for Y in words:
                S = S_direct(Y, g)
                assert S > 0
                assert channel_prob(Y, g) == Fraction(S, L * pow(60, L)), (L, g, Y)
                cases += 1
    # cancellation of (1/L)(1/60)^L in a read-law ratio
    for L in (2, 3):
        for g, gp in [("AC", "CA"), ("ACGT", "AGGT"), ("AAA", "ACA")]:
            if len(g) != L:
                continue
            Y = g
            assert channel_prob(Y, g) / channel_prob(Y, gp) == Fraction(
                S_direct(Y, g), S_direct(Y, gp))
            cases += 1
    # samples L=4,5
    rng = random.Random(0)
    for L in (4, 5):
        for _ in range(40):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            Y = ''.join(rng.choice(SIGMA) for _ in range(L))
            assert channel_prob(Y, g) == Fraction(S_direct(Y, g), L * pow(60, L))
            cases += 1
    # sign/tie convention, including a non-rotation tie
    for _ in range(30):
        L = rng.randint(2, 4)
        g = ''.join(rng.choice(SIGMA) for _ in range(L))
        gp = ''.join(rng.choice(SIGMA) for _ in range(L))
        reads = [''.join(rng.choice(SIGMA) for _ in range(L))
                 for _ in range(rng.randint(1, 4))]
        assert lambda_sign(reads, g, gp) == lambda_sign_channel(reads, g, gp)
        cases += 1
    g, gp, Y = "AACC", "ACAC", "AAAA"
    assert all(rot(g, s) != gp for s in range(len(g)))
    assert channel_prob(Y, g) == channel_prob(Y, gp)
    assert lambda_sign([Y], g, gp) == 0
    assert lambda_sign([Y], g, g) == 0
    cases += 4
    return cases


def check_B():
    cases = 0
    # exhaustive small cases: repaired identity and orientation of old form
    for L in (2, 3):
        words = list(all_words(L))
        for g in words:
            for Y in words:
                d = profile_direct(Y, g)
                assert profile_convolution(Y, g) == d
                assert profile_convolution_wrong_eta(Y, g) == [d[(-t) % L] for t in range(L)]
                cases += 2
    # explicit counterexample to the originally printed tilde-eta formula
    Y, g = "AACC", "ACCA"
    d = profile_direct(Y, g)
    assert d[1] == 0 and d[3] == 4
    assert profile_convolution_wrong_eta(Y, g)[1] == 4
    assert profile_convolution(Y, g)[1] == 0
    cases += 3
    # sampled L=4..8
    rng = random.Random(1)
    for L in range(4, 9):
        for _ in range(30):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            Y = ''.join(rng.choice(SIGMA) for _ in range(L))
            d = profile_direct(Y, g)
            assert profile_convolution(Y, g) == d
            assert profile_convolution_wrong_eta(Y, g) == [d[(-t) % L] for t in range(L)]
            cases += 2
    return cases


def check_C():
    cases = 0
    rng = random.Random(2)
    pairs = [("AAG", "AAC"), ("ACGT", "AGTC"), ("AACC", "AAAA")]
    for L in (2, 3, 4, 5, 6, 8):
        for _ in range(50):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            Y = ''.join(rng.choice(SIGMA) for _ in range(L))
            pairs.append((Y, g))
    for Y, g in pairs:
        L = len(g)
        prof = profile_direct(Y, g)
        # sum identity
        lhs = sum(prof)
        rhs = sum(Y.count(a) * g.count(a) for a in SIGMA)
        assert lhs == rhs, (Y, g, lhs, rhs)
        # dominance decomposition
        Mstar = max(prof)
        S = S_from_profile(prof)
        assert pow(57, Mstar) <= S <= L * pow(57, Mstar)
        r = [0] * (Mstar + 1)
        for m in prof:
            r[Mstar - m] += 1
        scaled = sum(Fraction(r[k], pow(57, k)) for k in range(Mstar + 1))
        assert Fraction(S) == pow(57, Mstar) * scaled
        assert 1 <= scaled <= L
        # exact tail for K = 0..Mstar
        for K in range(Mstar + 1):
            partial = sum(r[k] * pow(57, Mstar - k) for k in range(K + 1))
            tail = S - partial
            assert tail == sum(pow(57, m) for m in prof if m < Mstar - K)
            cut = Mstar - K - 1
            if cut >= 0:
                assert tail <= L * pow(57, cut)
            else:
                assert tail == 0
            cases += 1
    return cases


def check_D():
    cases = 0
    rng = random.Random(3)
    # counterexample to the old printed defect formula and repaired formula
    p, g, Y, theta = "AAAA", "CAAA", "AAAA", 1
    assert M_theta(Y, g, theta) == 3 and M_theta(Y, p, theta) == 4
    assert delta_old_printed(Y, g, p, theta) == 0
    assert delta_defect(Y, g, p, theta) == -1
    assert M_theta(Y, g, theta) == M_theta(Y, p, theta) + delta_defect(Y, g, p, theta)
    cases += 5
    # direct check of residue indexing, including r+t >= q
    L = 4
    p = "ACGT"
    assert smallest_period(p) == 4
    for Y in ("ACGT", "TTTT", "AGGT"):
        B, _ = background_table(Y, p, 4)
        for t in range(4):
            assert B[t] == M_theta(Y, p, t)
            cases += 1
    # constructed periodic backgrounds with exact period q dividing L
    word_cache = {}
    qs = [1, 2, 3, 4, 6]
    for L in [2, 3, 4, 6, 8, 9, 12]:
        for q in qs:
            if L % q != 0:
                continue
            if q not in word_cache:
                word_cache[q] = primitive_block(q, rng)
            p = (word_cache[q] * (L // q))[:L]
            assert smallest_period(p) == q
            for d in range(min(4, L) + 1):
                g = list(p)
                for pos in rng.sample(range(L), d):
                    g[pos] = rng.choice([a for a in SIGMA if a != g[pos]])
                g = ''.join(g)
                gp = list(p)
                for pos in rng.sample(range(L), min(3, L)):
                    gp[pos] = rng.choice([a for a in SIGMA if a != gp[pos]])
                gp = ''.join(gp)
                for _ in range(4):
                    Y = ''.join(rng.choice(SIGMA) for _ in range(L))
                    B, _ = background_table(Y, p, q)
                    prof_p = [M_theta(Y, p, t) for t in range(L)]
                    for t in range(L):
                        assert prof_p[t] == B[t % q]
                        assert abs(delta_defect(Y, g, p, t)) <= d
                        cases += 2
                    prof_g = profile_direct(Y, g)
                    prof_dec = M_via_decomp(Y, g, p, q)
                    assert prof_g == prof_dec
                    assert S_direct(Y, g) == S_via_decomp(Y, g, p, q)
                    for t in range(L):
                        dg = delta_defect(Y, g, p, t)
                        dgp = delta_defect(Y, gp, p, t)
                        assert prof_g[t] - profile_direct(Y, gp)[t] == dg - dgp
                        cases += 1
                    cases += 2
    # specific near-periodic close pair
    p = "ACGTACGT"
    g = "ACGTACGT"
    gp = "ACGTACAT"
    assert smallest_period(p) == 4
    for _ in range(50):
        Y = ''.join(rng.choice(SIGMA) for _ in range(8))
        assert S_direct(Y, g) == S_via_decomp(Y, g, p, 4)
        assert S_direct(Y, gp) == S_via_decomp(Y, gp, p, 4)
        cases += 2
    return cases


def check_E():
    cases = 0
    rng = random.Random(5)
    for L in [3, 4, 5, 6]:
        for _ in range(30):
            g = ''.join(rng.choice(SIGMA) for _ in range(L))
            gp = ''.join(rng.choice(SIGMA) for _ in range(L))
            reads = [''.join(rng.choice(SIGMA) for _ in range(L)) for _ in range(4)]
            s1 = lambda_sign(reads, g, gp)
            s2 = lambda_sign_profile(reads, g, gp)
            assert s1 == s2
            assert s1 == lambda_sign_channel(reads, g, gp)
            cases += 1
    # exhaustive ordered pairs for L=2,3 (fixed small read multiset)
    for L in [2, 3]:
        words = list(all_words(L))
        reads = words[:3]
        for g in words:
            for gp in words:
                s = lambda_sign(reads, g, gp)
                assert s == lambda_sign_profile(reads, g, gp)
                assert s == lambda_sign_channel(reads, g, gp)
                cases += 1
    return cases


def check_F():
    cases = 0
    for L in [2, 3, 4, 5, 6]:
        words = list(all_words(L))
        pairs = [(g, gp) for g in words[:30] for gp in words[:30] if g < gp]
        for g, gp in pairs[:200]:
            d = rot_distance(g, gp)
            if d == 0:
                assert not is_sep(g, gp)
                continue
            sep = is_sep(g, gp)
            by_dist = d >= d1(L)
            by_self = self_sep(g, tau0(L)) or self_sep(gp, tau0(L))
            assert sep == (by_dist or by_self)
            if not sep:
                assert d < d1(L)
                assert not self_sep(g, tau0(L)) and not self_sep(gp, tau0(L))
            if by_dist:
                assert sep
            for r in range(1, L):
                assert not is_sep(g, rot(g, r))
            cases += 1
    # explicit tau_0-separated word at L=36 (first small check that
    # self-separation really drives is_sep)
    L = 36
    g = "ACCATCTAAAGGGTGGTGTTCGATGTACCGATTCAC"
    gp = "ACCATATAAAGGGTGGTGTTCGATGTACCGATTCAC"
    assert self_sep(g, tau0(L))
    assert rot_distance(g, gp) == 1 < d1(L)
    assert is_sep(g, gp)
    assert is_sep(g, g) is False
    cases += 4
    return cases


def mutate():
    caught = 0
    total = 0

    def expect_fail(name, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except Exception:
            caught += 1
            print(f"  caught: {name}")
            return
        print(f"  MISSED: {name}")

    def m1():
        Y, g = "ACGT", "AAGT"
        bad = sum(pow(56, m) for m in profile_direct(Y, g))
        assert bad == S_direct(Y, g)
    expect_fail("base 56 instead of 57", m1)

    def m2():
        Y, g = "AACC", "ACCA"
        assert profile_convolution_wrong_eta(Y, g) == profile_direct(Y, g)
    expect_fail("convolution orientation reversed", m2)

    def m3():
        Y, g = "ACGTA", "AGCTA"
        d = profile_direct(Y, g)
        bad = [0] * len(g)
        for t in range(len(g)):
            bad[t] = sum(Y[j] == g[(j + t + 1) % len(g)] for j in range(len(g)))
        assert d == bad
    expect_fail("off-by-one in convolution", m3)

    def m4():
        q = 2
        p_block = "AC"
        Y = "ACACACAC"
        p_full = "ACACACAC"
        B, _ = background_table(Y, p_full, q)
        bad = []
        for t in range(q):
            s = 0
            for r in range(q):
                # wrong: no reduction of (r+t) mod q
                s += Y.count(p_block[r + t])  # raises for r+t >= q
            bad.append(s)
        assert bad == B
    expect_fail("background index not reduced mod q", m4)

    def m5():
        p, g, Y, theta = "AAAA", "CAAA", "AAAA", 1
        old = delta_old_printed(Y, g, p, theta)
        true_delta = M_theta(Y, g, theta) - M_theta(Y, p, theta)
        assert old == true_delta
    expect_fail("printed Lemma 5 defect index", m5)

    def m6():
        p = "ACGTACGT"; q = 4; g = "ACCTACGT"; Y = "ACGTTCGT"
        Btab, _ = background_table(Y, p, q)
        bad = [Btab[t % q] - delta_defect(Y, g, p, t) for t in range(len(g))]
        assert bad == profile_direct(Y, g)
    expect_fail("defect correction sign flipped", m6)

    def m7():
        rng = random.Random(9)
        found = False
        for _ in range(200):
            Y = ''.join(rng.choice(SIGMA) for _ in range(5))
            g = ''.join(rng.choice(SIGMA) for _ in range(5))
            gp = ''.join(rng.choice(SIGMA) for _ in range(5))
            sb = (sum(profile_direct(Y, g)) > sum(profile_direct(Y, gp))) - (
                sum(profile_direct(Y, g)) < sum(profile_direct(Y, gp)))
            if sb != lambda_sign([Y], g, gp):
                found = True
                break
        assert not found
    expect_fail("linear sum instead of 57-power sum", m7)

    def m8():
        Y, g = "AAG", "AAC"
        prof = profile_direct(Y, g)
        Mstar = max(prof)
        assert prof == [2, 1, 1] and Mstar == 2
        tail = sum(pow(57, m) for m in prof if m < Mstar)
        assert tail <= pow(57, Mstar - 1)  # wrong: missing factor L
    expect_fail("tail bound missing L factor", m8)

    def m9():
        reads = ["ACGT", "AAGT"]
        g = "ACGT"; gp = "AAAA"
        assert lambda_sign(reads, g, gp) == -lambda_sign(reads, g, gp)
    expect_fail("sign reversal identity", m9)

    def m10():
        L = 36
        g = "ACCATCTAAAGGGTGGTGTTCGATGTACCGATTCAC"
        gp = "ACCATATAAAGGGTGGTGTTCGATGTACCGATTCAC"
        assert self_sep(g, tau0(L))
        sep_bad = rot_distance(g, gp) >= d1(L)  # wrong: ignores self-separation
        assert is_sep(g, gp) == sep_bad
    expect_fail("SEP ignores self-separation", m10)

    print(f"OK: {caught}/{total} semantic mutations caught")
    return caught, total


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mutate', action='store_true')
    args = ap.parse_args()
    random.seed(0)
    nA = check_A()
    nB = check_B()
    nC = check_C()
    nD = check_D()
    nE = check_E()
    nF = check_F()
    total = nA + nB + nC + nD + nE + nF
    print(f"OK: {total} exact checks passed (A={nA} B={nB} C={nC} D={nD} E={nE} F={nF})")
    if args.mutate:
        caught, tot = mutate()
        if caught != tot:
            sys.exit(1)
    return 0


if __name__ == '__main__':
    sys.exit(main())
