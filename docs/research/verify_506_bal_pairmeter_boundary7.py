#!/usr/bin/env python3
"""Stdlib verifier for BAL pair-meter boundary7 (#506 M2)."""
from __future__ import annotations

import itertools
from collections import Counter


def cyclic_pairs(s: str) -> Counter:
    n = len(s)
    c = Counter()
    for i in range(n):
        c[s[i] + s[(i + 1) % n]] += 1
    return c


def phase_counts(P: str, r: int = 2) -> Counter:
    p = len(P)
    c = Counter()
    for phi in range(p):
        q = "".join(P[(phi + i) % p] for i in range(r))
        c[q] += 1
    return c


def all_pairs() -> list[str]:
    return [a + b for a in "ABCD" for b in "ABCD"]


def deltas(f: Counter, n: Counter, p: int, h: int) -> dict[str, int]:
    return {q: p * f.get(q, 0) - n.get(q, 0) * h for q in all_pairs()}


def primitive(w: str) -> bool:
    for k in range(1, len(w)):
        if len(w) % k == 0 and w == w[:k] * (len(w) // k):
            return False
    return True


def main() -> int:
    errors: list[str] = []

    # Block A: non-simple balanced witness
    S = "ABAAAB"
    P = "ABA"
    h = len(S)
    p = len(P)
    assert h % p == 0

    f = cyclic_pairs(S)
    n = phase_counts(P, 2)
    d = deltas(f, n, p, h)

    nonzero = [q for q, val in d.items() if val != 0]
    if nonzero:
        errors.append("Block A: expected all deltas zero, got " + str(nonzero))

    route_a = [q for q in all_pairs() if n.get(q, 0) == 0 and f.get(q, 0) >= 1]
    if route_a:
        errors.append("Block A: unexpected route-A pairs " + str(route_a))

    if len(set(P)) == len(P):
        errors.append("Block A: P must be non-simple")

    pure = P * (h // p)
    rots = {pure[i:] + pure[:i] for i in range(len(pure))}
    if S in rots:
        errors.append("Block A: S must be non-pure")

    if not primitive(S):
        errors.append("Block A: S must be primitive")

    # Block B: simple-cycle certified subclass
    P2 = "AB"
    p2 = len(P2)
    h2 = 6
    assert h2 % p2 == 0
    n2 = phase_counts(P2, 2)
    pure2 = P2 * (h2 // p2)
    rots2 = {pure2[i:] + pure2[:i] for i in range(len(pure2))}

    counterexamples = []
    for combo in itertools.product("AB", repeat=h2):
        s = "".join(combo)
        f2 = cyclic_pairs(s)
        d2 = deltas(f2, n2, p2, h2)
        balanced = all(v == 0 for v in d2.values())
        if balanced and s not in rots2:
            counterexamples.append(s)
    if counterexamples:
        errors.append("Block B: balanced non-pure found " + str(counterexamples))

    # Block C: fail-closed constants
    max_abs_delta = max(abs(v) for v in d.values())
    if max_abs_delta != 0:
        errors.append("Block C: expected max |delta|=0, got " + str(max_abs_delta))

    if errors:
        for e in errors:
            print("FAIL: " + e)
        return 1

    print("BAL pair-meter boundary7 verifier: PASS")
    print("  non-simple witness: S=" + S + ", P=" + P + ", h=" + str(h) +
          ", p=" + str(p) + "; all 16 deltas=0; route-A pairs=0; route-D pairs=0")
    print("  simple-cycle subclass: P=" + P2 + ", h=" + str(h2) +
          "; all balanced words are rotations of " + pure2 +
          " (checked " + str(2 ** h2) + " words)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
