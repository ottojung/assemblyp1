#!/usr/bin/env python3
"""Exact arithmetic checks for full-read-bl-guard5-meanvar-506.md."""
from fractions import Fraction as F


def check(label, condition):
    assert condition, label
    print(f"[ok] {label}")


check("mean range 2 gives variance bound 1", F(2**2, 4) == 1)
check("1/(L-8)^2 <= 1/L at L=17 boundary", F(1, 9**2) <= F(1, 17))
check("polynomial margin at L=17", 17**2 - 17 * 17 + 64 == 64)
check("51/L variance constant is 50/L + 1/L", F(50, 1) + 1 == 51)
check("2^48 dominates 52500*2040000*7", 2**48 >= 52500 * 2040000 * 7)
check("B_w<=10 implies L_w<=u+18", 8 + 10 == 18)

print("OK: meanvar exact arithmetic checks passed")
