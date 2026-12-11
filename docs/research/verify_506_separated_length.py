#!/usr/bin/env python3
"""Exact finite checks of the separated-length certificate algebra.

This is bounded arithmetic evidence, not a risk proof and not a substitute
for independent review of the analytical argument.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random


def K(a, b):
    return F(19, 20) if a == b else F(1, 60)


def rot(w, s):
    return w[s:] + w[:s]


def hd(w, v):
    return sum(a != b for a, b in zip(w, v))


def ceil_sqrt(x):
    return isqrt(x - 1) + 1


def nearest_integer(x):
    return (x + F(1, 2)).numerator // (x + F(1, 2)).denominator


eps = F(1, 20)
lam = F(14, 15)
p0 = F(29, 300)

# Channel constants used by the certificate.
assert eps * (1 + lam) == p0
assert 5 * lam**2 - lam == F(154, 45) > 3
channel_moments = 0
for a, c in product(range(4), repeat=2):
    assert sum(K(a, y) for y in range(4) if y != c) == eps + lam * int(a != c)
    assert sum(K(a, x) * K(c, y)
               for x, y in product(range(4), repeat=2)
               if x != y) == p0 + lam**2 * int(a != c)
    channel_moments += 1

rng = Random(506)
windows = 0
guards = 0
rounds = 0
premises = 0
budgets = 0
majorities = 0

for L in range(2, 100):
    b = (L - 1).bit_length()
    assert 2**(b - 1) < L <= 2**b
    eta = F(1, 2**(32 * b))
    assert 4 * L * eta <= F(1, 64)
    m = 2**18 * L**3
    a = ceil_sqrt(16 * L * b)
    assert a * a >= 16 * L * b and (a - 1) * (a - 1) < 16 * L * b
    for h in range(L, 2 * L):
        if 5 * h >= 6 * L:
            continue
        # Near-full band: L <= h and 5h < 6L.
        assert h < 2 * L
        k = h - L
        bh = (h - 1).bit_length()
        assert 2**(bh - 1) < h <= 2**bh
        assert bh <= 2 * b
        ah = ceil_sqrt(16 * h * bh)
        assert ah * ah >= 16 * h * bh and (ah - 1) * (ah - 1) < 16 * h * bh
        # Premise (A): D >= 2k+5a_h implies both #533 premises.
        assert ah >= a
        assert 25 * a * a >= 64 * L * b
        assert 25 * ah * ah >= 96 * h * bh
        premises += 1
        # Anchor-good event and count-one start mass.
        assert eta <= F(1, 16 * h * h)
        assert F(1, h) + eta <= F(2, h)
        assert F(1, h) - eta > 0
        # Chebyshev frequency bound.
        assert F(512 * h**3, m) <= F(1, 64)
        # Reciprocal rounding in the 1/(8h^2) neighbourhood.
        assert F(1, 8 - F(1, h)) < F(1, 2)
        for delta in (-F(1, 8 * h * h), F(0), F(1, 8 * h * h)):
            z = F(1, h) + delta
            assert z > 0
            assert abs(1 / z - h) < F(1, 2)
            assert nearest_integer(1 / z) == h
            rounds += 1
        # Window sandwich: delete at most k unseen positions.
        w = tuple(rng.randrange(4) for _ in range(h))
        for anchor in (0, h // 2, h - 1):
            W = rot(w, anchor)
            for s in range(h):
                V = rot(w, s)
                assert hd(W, V) - k <= hd(W[:L], V[:L]) <= hd(W, V)
                windows += 1
        for t in (3, 4, 16, 63, 1024):
            # Second-block work and sample guard.
            assert (m + 1) * (t + 2) >= 97 * h * (t + 2 + bh)
            # Guard (G) covers every valid selected length h_hat < 2L.
            assert (m + 1) * (t + 2) >= 97 * (2 * L) * (t + 2 + 2 * b)
            # Boyer-Moore failure bound for g = t+2 groups.
            g = t + 2
            assert F(2**g) * F(1, 16)**((g + 1) // 2) <= F(1, 2**g)
            assert F(1, 2**g) == F(1, 2**t) / 4
            assert F(1, 32) <= F(1, 16)
            budgets += 1
            majorities += 1
            guards += 1

# Conditional mean for all anchors and truths of length three by
# independent exact noise enumeration.
words = list(product(range(4), repeat=3))
conditional = 0
for R in words:
    for W in words:
        mean = sum(
            sum(x != y for x, y in zip(R, Y))
            * K(W[0], Y[0]) * K(W[1], Y[1]) * K(W[2], Y[2])
            for Y in words
        )
        assert mean == 3 * eps + lam * hd(R, W)
        conditional += 1

print(f"channel moments={channel_moments}; premise implications={premises}; "
      f"window inequalities={windows}; reciprocal cases={rounds}; "
      f"guard cases={guards}; budget cases={budgets}; "
      f"majority bounds={majorities}; conditional means={conditional}")
