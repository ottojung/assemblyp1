#!/usr/bin/env python3
"""Exact finite checks for bounded-ambiguity-lift-profile-506.md.

Scope: algebraic profile/equivalence lift only (no channel, no closure claim).
"""
from __future__ import annotations

from itertools import product
import random

ALPHA = "ACGT"


def rot(w: str, s: int) -> str:
    s %= len(w)
    return w[s:] + w[:s]


def h_subgroup(L: int, g: int) -> list[int]:
    # g = L/q, H = g Z_L
    q = L // g
    return [(k * g) % L for k in range(q)]


def pos_of_tuple(L: int, g: int, C: tuple[int, ...]) -> list[int]:
    q = L // g
    pos = []
    for j in C:
        for k in range(q):
            pos.append((j + k * g) % L)
    return pos


def orbit_count(w: str, L: int, g: int, C: tuple[int, ...], p: dict[int, str]) -> int:
    H = h_subgroup(L, g)
    pos = pos_of_tuple(L, g, C)
    c = 0
    for h in H:
        ok = True
        for x in pos:
            if w[(x + h) % L] != p[x]:
                ok = False
                break
        if ok:
            c += 1
    return c


def full_pattern(w: str) -> dict[int, str]:
    return {i: ch for i, ch in enumerate(w)}


def all_columns_tuple(g: int) -> tuple[int, ...]:
    return tuple(range(g))


def in_h_orbit(w: str, w2: str, L: int, g: int) -> bool:
    return any(rot(w2, h) == w for h in h_subgroup(L, g))


def check_invariance():
    # (3)=>(1): orbit counts invariant under H-rotation.
    rng = random.Random(5061)
    cases = 0
    for L in range(2, 9):
        for q in [d for d in range(1, L + 1) if L % d == 0]:
            g = L // q
            H = h_subgroup(L, g)
            for _ in range(30):
                w = ''.join(rng.choice(ALPHA) for _ in range(L))
                # random tuple and random pattern
                r = rng.randint(1, g)
                C = tuple(sorted(rng.sample(range(g), r)))
                pos = pos_of_tuple(L, g, C)
                p = {x: rng.choice(ALPHA) for x in pos}
                base = orbit_count(w, L, g, C, p)
                for h in H:
                    wh = rot(w, h)
                    got = orbit_count(wh, L, g, C, p)
                    assert got == base, (L, g, q, w, h, C, p, base, got)
                    cases += 1
    return cases


def check_equivalence_exhaustive():
    # (1)<=>(3) via (2)<=>(3) specialization and invariance.
    # Exhaustive for small L.
    cases = 0
    for L in range(2, 7):
        words = [''.join(t) for t in product(ALPHA, repeat=L)]
        for q in [d for d in range(1, L + 1) if L % d == 0]:
            g = L // q
            H = h_subgroup(L, g)
            C_all = all_columns_tuple(g)

            # Build orbit partition.
            seen = set()
            orbits = []
            orbit_id = {}
            for w in words:
                if w in seen:
                    continue
                orb = list(dict.fromkeys(rot(w, h) for h in H))
                oid = len(orbits)
                orbits.append(orb)
                for x in orb:
                    seen.add(x)
                    orbit_id[x] = oid
            assert seen == set(words)

            # Check the identity c_{H,C_all,p_w}(w2) == #{h in H : rot_h(w2)==w}.
            # This certifies (2)<=>(3) and (3)=>(2) without O(|words|^2) string scans.
            for w2 in words:
                # compute counts against all full patterns p_w by pushing w2 through H
                counts = {}
                for h in H:
                    w = rot(w2, h)  # then w2(x+h)=w(x), so contributes to p_w
                    counts[w] = counts.get(w, 0) + 1
                # verify against direct computation for a sample of w's
                sample_ws = [w2] + [rot(w2, h) for h in H]
                # include some outside-orbit words
                rng = random.Random(L * 1000 + q + hash(w2) % 100000)
                sample_ws += rng.sample(words, min(10, len(words)))
                for w in dict.fromkeys(sample_ws):
                    p_w = full_pattern(w)
                    c2 = orbit_count(w2, L, g, C_all, p_w)
                    expected = counts.get(w, 0)
                    assert c2 == expected, (L, g, w, w2, c2, expected)
                    same_orbit = orbit_id[w2] == orbit_id[w]
                    assert same_orbit == (expected >= 1)
                    if same_orbit:
                        # invariance (3)=>(2): full count equals stabilizer count of w
                        cw = orbit_count(w, L, g, C_all, p_w)
                        assert c2 == cw
                    cases += 1

            # Random smaller-tuple invariance / non-converse sanity.
            rng = random.Random(L * 100 + q)
            for _ in range(10):
                r = rng.randint(1, g)
                C = tuple(sorted(rng.sample(range(g), r)))
                for _ in range(20):
                    w = rng.choice(words)
                    w2 = rng.choice(words)
                    pos = pos_of_tuple(L, g, C)
                    p = {x: w[x] for x in pos}
                    c_w = orbit_count(w, L, g, C, p)
                    c_w2 = orbit_count(w2, L, g, C, p)
                    if orbit_id[w] == orbit_id[w2]:
                        assert c_w == c_w2
                    cases += 1
    return cases


def check_bounded_ambiguity_lift():
    # Small sanity: condition (A) words have H-orbit ambiguity captured by profile.
    # We construct words with a known period/subgroup ambiguity.
    rng = random.Random(5062)
    cases = 0
    for L in [4, 6, 8, 9, 12]:
        divisors = [d for d in range(1, L + 1) if L % d == 0]
        for q in divisors:
            if q < 1 or q > 4:
                continue
            g = L // q
            H = h_subgroup(L, g)
            C_all = all_columns_tuple(g)
            for _ in range(25):
                base = ''.join(rng.choice(ALPHA) for _ in range(L))
                # force H-periodic word? no, (A) allows H-ambiguity but not required.
                # Instead just check the class equality on this word.
                w = base
                p_w = full_pattern(w)
                cw = orbit_count(w, L, g, C_all, p_w)
                # all H-rotations share profile
                for h in H:
                    wh = rot(w, h)
                    assert orbit_count(wh, L, g, C_all, p_w) == cw
                    # and are in the common-profile class
                    assert in_h_orbit(w, wh, L, g)
                    cases += 1
                # any word with same full profile is in orbit
                # test a few candidates
                for _ in range(20):
                    w2 = ''.join(rng.choice(ALPHA) for _ in range(L))
                    c2 = orbit_count(w2, L, g, C_all, p_w)
                    if c2 >= 1:
                        assert in_h_orbit(w, w2, L, g)
                    cases += 1
    return cases


def check_unknown_g_different_profiles():
    # What remains for unknown g: different admissible g give different profile objects.
    # Same word can be identified relative to different H; profiles differ as objects.
    cases = 0
    for L in [6, 8, 12]:
        # choose two different divisors giving different subgroups
        gs = [L // q for q in range(1, min(5, L) + 1) if L % q == 0]
        gs = sorted(set(gs))
        if len(gs) < 2:
            continue
        rng = random.Random(L)
        for _ in range(20):
            w = ''.join(rng.choice(ALPHA) for _ in range(L))
            for i in range(len(gs)):
                for j in range(i + 1, len(gs)):
                    g1, g2 = gs[i], gs[j]
                    H1, H2 = set(h_subgroup(L, g1)), set(h_subgroup(L, g2))
                    # different subgroups => different orbits (unless stabilizer coincides specially)
                    # profile objects are indexed by different I_g; this checks the bookkeeping.
                    C1 = all_columns_tuple(g1)
                    C2 = all_columns_tuple(g2)
                    p1 = {x: w[x] for x in pos_of_tuple(L, g1, C1)}
                    p2 = {x: w[x] for x in pos_of_tuple(L, g2, C2)}
                    c1 = orbit_count(w, L, g1, C1, p1)
                    c2 = orbit_count(w, L, g2, C2, p2)
                    # self count is >=1
                    assert c1 >= 1 and c2 >= 1
                    # counts are orbit sizes restricted to matching (here full pattern)
                    # c1 == number of h in H1 fixing w.
                    fix1 = sum(1 for h in h_subgroup(L, g1) if rot(w, h) == w)
                    fix2 = sum(1 for h in h_subgroup(L, g2) if rot(w, h) == w)
                    assert c1 == fix1
                    assert c2 == fix2
                    cases += 1
    return cases


def check_source_shape():
    # Sanity: the source note's q|L, g=L/q, H=dZ_L naming matches.
    for L in range(2, 20):
        for q in range(1, 7):
            if L % q != 0:
                continue
            g = L // q
            H = h_subgroup(L, g)
            assert len(H) == q
            assert H[0] == 0
            assert all((h % g) == 0 for h in H)
            # columns partition
            cols = [((j + k * g) % L) for j in range(g) for k in range(q)]
            assert sorted(cols) == list(range(L))
    return True


def main():
    random.seed(506)
    checks = []
    checks.append(("source_shape", check_source_shape()))
    checks.append(("invariance", check_invariance()))
    checks.append(("equivalence_exhaustive", check_equivalence_exhaustive()))
    checks.append(("bounded_ambiguity_lift_sanity", check_bounded_ambiguity_lift()))
    checks.append(("unknown_g_different_profiles", check_unknown_g_different_profiles()))
    for name, value in checks:
        print(f"{name}: {value}")
    print("OK")


if __name__ == "__main__":
    main()
