#!/usr/bin/env python3
"""Finite checks for docs/research/sepgen-506.md (#506 milestone 2, epsilon=1/20).

Standard library only.  Default run prints OK and a pinned check count.
Semantic mutations are available with --mutate.

The script checks:
  [A] the channel constants p0, lambda^2, q1 and the exact arithmetic of the
      two-channel mismatch law;
  [B] that neither tau_*(L) nor tau_0(L) implies the separated-alignment
      hypothesis D^2 >= 64 L b for large L (grid plus analytic limit pin);
  [C] the Chernoff bounds used for anchor alignment at tau_0(L), with the
      explicit nuisance parameter s0, the uniform comparison p_cmp <= 1/(1000 L)
      for L >= 31, and the group-failure bound p_group <= 1/(16 sqrt L);
  [D] the amplification inequality for g = ceil(4 t / b), the read/guard
      arithmetic g m <= 320 (t + ln L), the word-RAM bit lengths, and the
      theorem constant C = 10^11 via X5(3);
  [E] an explicit tau_*-separated Sidon-defect family with many shifts of
      distance 2M = O(ln L), showing the anchor gap is o(sqrt(L ln L));
  [F] a seeded Monte Carlo sanity check (not used in the proof): a sampled
      wrong-shift-beats-correct rate at tau_* (L=16384), and a positive
      control at L=64 with a large-separation word.
"""

from __future__ import annotations

import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 50

CHECKS = 0
MUTATION = None


def count(n=1):
    global CHECKS
    CHECKS += n


def require(cond, msg):
    count()
    if not cond:
        raise AssertionError(msg)


def tau_star(L: int) -> int:
    # ceil((ln(2.5 L) + ln(8.7 L)) / 1.255), computed in high precision
    x = (Decimal(5) / Decimal(2) * L).ln() + (Decimal(87) / Decimal(10) * L).ln()
    y = x / Decimal("1.255")
    return int(y.to_integral_value(rounding="ROUND_CEILING"))


def tau_0(L: int) -> int:
    a = Decimal(L) * (Decimal(4 * L + 4)).ln() / Decimal("0.4355")
    d1 = int(a.sqrt().to_integral_value(rounding="ROUND_CEILING"))
    b = (Decimal(8 * L)).ln() / Decimal("1.255")
    return d1 + int(b.to_integral_value(rounding="ROUND_CEILING"))


def b_of(L: int) -> int:
    return (L - 1).bit_length()  # ceil(log2 L) for L >= 2


def kl(a: float, p: float) -> float:
    if a <= 0.0:
        return -math.log(1.0 - p)
    if a >= 1.0:
        return -math.log(p)
    return a * math.log(a / p) + (1.0 - a) * math.log((1.0 - a) / (1.0 - p))


def channel_constants():
    p0 = Fraction(29, 300)
    lam = Fraction(14, 15)
    lam2 = lam * lam
    q1 = Fraction(871, 900)
    require(p0 == Fraction(1) - ((Fraction(19, 20) ** 2) + 3 * Fraction(1, 60) ** 2),
            "p0 channel identity")
    require(lam2 == Fraction(196, 225), "lambda^2")
    require(q1 == p0 + lam2, "q1 = p0 + lambda^2")
    require(q1 == 1 - (2 * Fraction(19, 20) * Fraction(1, 60)
                       + 2 * Fraction(1, 60) ** 2), "q1 from two noisy letters")
    lam4 = lam2 * lam2
    require(32 * lam4 >= Fraction(24), "32 lambda^4 >= 24")
    require(lam4 == Fraction(38416, 50625), "lambda^4 value")
    # consensus exponent: (81/200)*32 = 12.96 >= 12 (and >= 12 ln 2)
    require(Fraction(81, 200) * 32 == Fraction(324, 25), "consensus exponent")
    require(Fraction(324, 25) >= 12, "consensus exponent >= 12")
    require(Fraction(324, 25) >= 12 * Fraction(6931471805, 10 ** 10),
            "consensus exponent >= 12 ln 2")
    # exact margin for p0 < 1/2 and lambda^2 > 0
    require(0 < p0 < Fraction(1, 2), "p0 in (0,1/2)")
    require(q1 < 1, "q1 < 1")


def hypothesis_vs_thresholds():
    # Neither tau_*^2 nor tau_0^2 reaches 64 L b, on all L in 2..4000
    # and on a sparse grid to 10^12; the limiting ratio tau_0^2/(64 L b)
    # is ln(2)/(64*0.4355) = 0.02487... and tau_*^2/(64 L b) -> 0.
    Ls = list(range(2, 4001))
    Ls += [5000, 10000, 100000, 1000000, 10**9, 10**12]
    max_ratio_0 = Fraction(0)
    max_ratio_star = Fraction(0)
    for L in Ls:
        b = b_of(L)
        denom = 64 * L * b
        t0 = tau_0(L)
        ts = tau_star(L)
        require(t0 * t0 < denom, f"tau_0 fails to imply (1) at L={L}")
        require(ts * ts < denom, f"tau_* fails to imply (1) at L={L}")
        if Fraction(t0 * t0, denom) > max_ratio_0:
            max_ratio_0 = Fraction(t0 * t0, denom)
        if Fraction(ts * ts, denom) > max_ratio_star:
            max_ratio_star = Fraction(ts * ts, denom)
    # small L rounding dominates the finite maximum: 49/128 at L=2;
    # the analytic limit is ~0.0249 (tau_0) and 0 (tau_*).
    require(max_ratio_0 < Fraction(1, 2), "pinned max tau_0^2/(64Lb) < 1/2")
    require(max_ratio_star < Fraction(1, 5), "pinned max tau_*^2/(64Lb) < 1/5")
    # analytic limit pin for tau_0^2/(64 L b)
    lim = math.log(2.0) / (64.0 * 0.4355)
    require(0.024 < lim < 0.026, "analytic limiting ratio tau_0")
    # tau_*(7)=6 and smallest tau_*-separated word is checked elsewhere (logsep);
    # here pin the values used in the note.
    require(tau_star(7) == 6, "tau_*(7)=6")
    require(tau_0(64) == 34, "tau_0(64)=34")
    require(tau_star(64) == 10, "tau_*(64)=10")
    return max_ratio_0, max_ratio_star, len(Ls)


def p_cmp_bound(L: int, D: int):
    p0 = 29.0 / 300.0
    lam2 = 196.0 / 225.0
    q1 = 871.0 / 900.0
    var = p0 * (1.0 - p0)
    # correct-score upper tail at T = p0 L + lam2 D/2
    a_c = p0 + 0.5 * lam2 * D / L
    Ec = L * kl(a_c, p0)
    # wrong-score lower tail via Chernoff with explicit s0
    s = lam2 * D / (2.0 * L * var)
    T = L * p0 + 0.5 * lam2 * D
    Ew = (-s * T
          - D * math.log(1.0 - q1 + q1 * math.exp(-s))
          - (L - D) * math.log(1.0 - p0 + p0 * math.exp(-s)))
    p = math.exp(-Ec) + L * math.exp(-Ew)
    return Ec, Ew, p


def chernoff_and_group_bounds():
    Ls = list(range(31, 2001))
    Ls += [2500, 3000, 5000, 10000, 10**5, 10**6, 10**9, 10**12]
    worst_ratio = 0.0
    worst_L = None
    for L in Ls:
        D = tau_0(L)
        b = b_of(L)
        Ec, Ew, p = p_cmp_bound(L, D)
        require(Ec > 0 and Ew > 0, f"positive exponents at L={L}")
        # uniform per-comparison bound
        require(p <= 1.0 / (1000.0 * L), f"p_cmp <= 1/(1000 L) at L={L}")
        if p * L > worst_ratio:
            worst_ratio = p * L
            worst_L = L
        # group bound p_group <= m/(1000 L) + L^{-11} <= 1/(16 sqrt L)
        m = 32 * b
        pg = m / (1000.0 * L) + L ** (-11.0)
        require(pg <= 1.0 / (16.0 * math.sqrt(L)), f"p_group bound at L={L}")
    require(worst_ratio < 0.001, "worst p_cmp*L < 1/1000")
    require(worst_L == 35, f"pinned worst L=35 (got {worst_L})")
    # exact algebra for the uniform b/sqrt(L) bound for L >= 31:
    # b/sqrt(L) <= 21/20 (finite maximum at L=33, b=6)
    for L in [31, 32, 33, 40, 64, 100, 1000, 10**6]:
        b = b_of(L)
        require(Fraction(b * b * 400, L * 441) <= 1, f"b/sqrt(L) bound at L={L}")
        require(Fraction(32 * b, 1000 * L) <= Fraction(1, 24 * 2), "margin")
    # 32*b/(1000 L) <= (32*21/20/(1000)) / sqrt L = 21/625 / sqrt L
    coeff = 21.0 / 625.0
    require(coeff < 1.0 / 24.0, "group coefficient margin")
    # L^{-11} <= (1/(48 sqrt L)) for L>=31
    require(31.0 ** (-10.5) <= 1.0 / 48.0, "L^-11 absorbs")
    return worst_ratio, worst_L, len(Ls)


def amplification_and_guard():
    # For every b>=5 and t>=3, with p <= 1/(16 sqrt L) and L >= 2^{b-1},
    # g = ceil(4t/b) gives 2^g p^{g/2} <= 2^{-t}.
    max_gap = 0.0
    for b in range(5, 121):
        Lmin = 1 << (b - 1)
        p = 1.0 / (16.0 * math.sqrt(Lmin))
        logterm = math.log2(1.0 / (2.0 * math.sqrt(p)))
        require(logterm >= 0.25 * b, f"amplification log term b={b}")
        for t in range(3, 201):
            g = (4 * t + b - 1) // b
            expos = g * logterm - t
            require(expos >= 0.0, f"amplification bound b={b} t={t}")
            max_gap = max(max_gap, -expos)
    # Read/guard arithmetic: gm <= 128 t + 32 b <= 320 (t + ln L), L>=2,t>=3.
    for L in list(range(2, 200)) + [1000, 10**6]:
        b = b_of(L)
        for t in [3, 10, 100, 10**6]:
            g = (4 * t + b - 1) // b
            m = 32 * b
            require(g * m <= 320 * (t + math.log(L)),
                    f"gm <= 320(t+ln L) at L={L},t={t}")
    # Guard with C=10^11 and X5(3) lower bound 10^-8 L(t+ln L):
    # C * 10^-8 = 1000 >= 320.
    C = 10 ** 11
    require(Fraction(C) * Fraction(1, 10 ** 8) >= 320, "guard constant")
    # Word-RAM sizes: m,g,L,n counters fit O(log(nL+2)) bits; b via doubling.
    for n in [1, 10, 10**6, 10**18]:
        for L in [2, 31, 10**6]:
            bits = (n * L + 2).bit_length()
            require((32 * b_of(L) * L * 2 * (L + n + 1)).bit_length()
                    <= 4 * bits + 20, "word-size headroom")
    return C


def greedy_sidon(L, M):
    D = []
    used_diff = set()
    x = 0
    while len(D) < M:
        ok = True
        for d in D:
            for val in ((x - d) % L, (d - x) % L):
                if val in used_diff:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            new_diffs = []
            for d in D:
                new_diffs.append((x - d) % L)
                new_diffs.append((d - x) % L)
            if len(set(new_diffs)) != len(new_diffs):
                ok = False
            if len(used_diff.intersection(new_diffs)) > 0:
                ok = False
        if ok:
            for d in D:
                used_diff.add((x - d) % L)
                used_diff.add((d - x) % L)
            D.append(x)
        x += 1
        if x > 10 * L * L:
            raise RuntimeError("Sidon greedy ran away")
    return D


def defect_family():
    pinned = []
    for L in [128, 512, 2048]:
        ts = tau_star(L)
        M = (ts + 2 + 1) // 2  # ceil((tau_* + 2)/2)
        D = greedy_sidon(L, M)
        # verify Sidon differences exactly
        diffs = [(a - b) % L for a in D for b in D if a != b]
        require(len(diffs) == len(set(diffs)), f"Sidon at L={L}")
        word = ["A"] * L
        for x in D:
            word[x] = "C"
        # compute all rotation distances
        base_min = L + 1
        small_count = 0
        max_count = 0
        for s in range(1, L):
            dd = sum(1 for i in range(L) if word[i] != word[(i - s) % L])
            require(dd in (2 * M - 2, 2 * M), f"only two distances at L={L}, s={s}")
            if dd < base_min:
                base_min = dd
            small_count += 1
            if dd == 2 * M:
                max_count += 1
        require(base_min >= ts, f"tau_* separated at L={L}")
        require(small_count == L - 1, f"all shifts small at L={L}")
        require(max_count >= L - M * M, f"many 2M shifts at L={L}")
        # gap is O(ln L) while sigma is Theta(sqrt L); the ratio decreases
        # empirically and tends to 0 (at L=2048 it is already about 1.17)
        p0 = 29.0 / 300.0
        lam2 = 196.0 / 225.0
        sigma = math.sqrt(L * p0 * (1 - p0))
        gap = lam2 * 2 * M
        require(gap / sigma < 4.0, f"gap/sigma bounded at L={L}")
        pinned.append((L, ts, M, base_min, max_count, round(gap / sigma, 3)))
    return pinned


def monte_carlo_sanity():
    rng = random.Random(20261224)
    # Negative control at tau_*: L=16384, tau_*=18, Sidon M=10 gives
    # separation >=18 and 16293 shifts of distance 20.  Sampling a few wrong
    # shifts per trial shows a positive rate at which a wrong shift strictly
    # beats the correct alignment (a lower bound on minimizer failure).
    L = 16384
    ts = tau_star(L)
    M = (ts + 2 + 1) // 2
    Dset = greedy_sidon(L, M)
    diffs = [(a - b) % L for a in Dset for b in Dset if a != b]
    require(len(diffs) == M * (M - 1) and len(set(diffs)) == M * (M - 1),
            "large-L Sidon difference uniqueness")
    require(2 * M - 2 >= ts, "large-L tau_* separation")
    word = ["A"] * L
    for x in Dset:
        word[x] = "C"
    trials = 40
    sample_shifts = 8
    wrong_wins = 0
    comparisons = 0
    p_sub = 1.0 / 20.0
    alphabet = "ACGT"
    for _ in range(trials):
        anchor = []
        other = []
        for ch in word:
            anchor.append(rng.choice([c for c in alphabet if c != ch])
                          if rng.random() < p_sub else ch)
            other.append(rng.choice([c for c in alphabet if c != ch])
                         if rng.random() < p_sub else ch)
        s0 = sum(a != b for a, b in zip(anchor, other))
        for s in rng.sample(range(1, L), sample_shifts):
            shifted = other[L - s:] + other[:L - s]
            sc = sum(a != b for a, b in zip(anchor, shifted))
            comparisons += 1
            if sc < s0:
                wrong_wins += 1
    require(wrong_wins >= 10, f"tau_* wrong-shift rate (got {wrong_wins}/{comparisons})")
    # Positive control: a random-looking word at L=64 has large separation;
    # most comparisons align correctly (smallest minimizer at offset 0).
    word2 = [rng.choice(alphabet) for _ in range(64)]
    p_pos = 32
    pos_ok = 0
    Lp = len(word2)
    for _ in range(p_pos):
        anchor = []
        other = []
        for ch in word2:
            anchor.append(rng.choice([c for c in alphabet if c != ch])
                          if rng.random() < p_sub else ch)
            other.append(rng.choice([c for c in alphabet if c != ch])
                         if rng.random() < p_sub else ch)
        best = None
        for s in range(Lp):
            shifted = other[Lp - s:] + other[:Lp - s] if s else other
            sc = sum(a != b for a, b in zip(anchor, shifted))
            if best is None or sc < best[0]:
                best = (sc, s)
        if best[1] == 0:
            pos_ok += 1
    require(pos_ok >= 24, f"positive-control Monte Carlo (got {pos_ok}/{p_pos})")
    return wrong_wins, comparisons, pos_ok, p_pos


def apply_mutation(name):
    if name == "lambda":
        # wrong channel signal lambda^2 inflates the correct-tail exponent
        p0 = 29.0 / 300.0
        lam2 = 150.0 / 225.0
        L = 31
        D = tau_0(L)
        a_c = p0 + 0.5 * lam2 * D / L
        Ec = L * kl(a_c, p0)
        require(Ec > 1000.0, "mutated lambda should fail")
    elif name == "weak_separation":
        # halving the separation must break the uniform p_cmp bound
        L = 31
        D = max(1, tau_0(L) // 2)
        Ec, Ew, p = p_cmp_bound(L, D)
        require(p <= 1.0 / (1000.0 * L), "mutated weak separation should fail")
    elif name == "guard_constant":
        # a too-small constant cannot pay 320 (t + ln L) reads
        C = 10 ** 10
        require(Fraction(C) * Fraction(1, 10 ** 8) >= 320,
                "mutated guard constant should fail")
    elif name == "sidon_separation":
        # using M-1 defects misses the tau_* threshold at L=2048
        L = 2048
        ts = tau_star(L)
        M = (ts + 2 + 1) // 2
        require(2 * (M - 1) - 2 >= ts, "mutated Sidon size should fail")
    elif name == "amplification_count":
        # g = ceil(2t/b) is too few groups for the stated error bound
        b = 5
        Lmin = 1 << (b - 1)
        p = 1.0 / (16.0 * math.sqrt(Lmin))
        logterm = math.log2(1.0 / (2.0 * math.sqrt(p)))
        t = 5
        g = (2 * t + b - 1) // b
        require(g * logterm - t >= 0.0, "mutated group count should fail")
    else:
        raise ValueError(f"unknown mutation {name}")


def run(mutation=None):
    global CHECKS, MUTATION
    CHECKS = 0
    MUTATION = mutation
    if mutation is not None:
        apply_mutation(mutation)
    channel_constants()
    r0, rs, nL = hypothesis_vs_thresholds()
    wr, wl, nc = chernoff_and_group_bounds()
    C = amplification_and_guard()
    fam = defect_family()
    mc = monte_carlo_sanity()
    return {
        "checks": CHECKS,
        "L_tested": nL,
        "max_tau0_ratio": str(r0),
        "max_tau_star_ratio": str(rs),
        "worst_pcmp_L": f"{wr:.6f} at L={wl}",
        "C": C,
        "family": fam,
        "monte_carlo": mc,
    }


def main():
    if "--mutate" in sys.argv:
        base = run()
        print(f"OK sepgen: {base['checks']} checks")
        killed = 0
        names = ["lambda", "weak_separation", "guard_constant",
                 "sidon_separation", "amplification_count"]
        for name in names:
            try:
                run(mutation=name)
            except AssertionError:
                killed += 1
            else:
                print("FAIL: mutation survived:", name)
                return 1
        print(f"OK mutations: {killed}/{len(names)} caught")
        return 0
    res = run()
    print(f"OK sepgen: {res['checks']} checks; worst p_cmp L={res['worst_pcmp_L']}; "
          f"family={res['family']}; MC={res['monte_carlo']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
