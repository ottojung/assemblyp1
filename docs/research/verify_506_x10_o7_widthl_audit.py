#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-widthl-506.md (O7/E27 width-L boundary).

Scope-locked: epsilon=1/20 only. No randomness, no floats in decisions.
Stdlib only; no code reuse from the packet verifier.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import resource
import sys

ALPH = "ACGT"
EPS = Fraction(1, 20)


def k_prob(a: str, b: str) -> Fraction:
    return Fraction(19, 20) if a == b else EPS / Fraction(3)


def m_inv(a: str, b: str) -> Fraction:
    # inverse of K on 4-letter symmetric channel
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


def rot_set(w: str) -> set[str]:
    n = len(w)
    return {w[i:] + w[:i] for i in range(n)}


def primitive(w: str) -> bool:
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w[:d] * (n // d) == w:
            return False
    return True


def l_windows(w: str, L: int) -> list[str]:
    n = len(w)
    out = []
    for i in range(n):
        out.append("".join(w[(i + j) % n] for j in range(L)))
    return out


def d_profile(w: str, L: int) -> dict[str, int]:
    d: dict[str, int] = {}
    for win in l_windows(w, L):
        d[win] = d.get(win, 0) + 1
    return d


def q_law(x: str, L: int) -> dict[str, Fraction]:
    h = len(x)
    out: dict[str, Fraction] = {}
    for y in product(ALPH, repeat=L):
        ys = "".join(y)
        total = Fraction(0, 1)
        for r in range(h):
            pr = Fraction(1, 1)
            for i, yi in enumerate(y):
                pr *= k_prob(x[(r + i) % h], yi)
            total += pr
        out[ys] = total / Fraction(h, 1)
    return out


def recover_profile_from_q(x: str, L: int) -> dict[str, Fraction]:
    h = len(x)
    q = q_law(x, L)
    rec: dict[str, Fraction] = {}
    for w in product(ALPH, repeat=L):
        ws = "".join(w)
        val = Fraction(0, 1)
        for y, qy in q.items():
            m = Fraction(1, 1)
            for wi, yi in zip(ws, y):
                m *= m_inv(wi, yi)
            val += m * qy
        rec[ws] = val
    return rec


def singleton_fibre(word: str, L: int) -> bool:
    h = len(word)
    target = d_profile(word, L)
    seen: set[str] = set()
    for tup in product(ALPH, repeat=h):
        w = "".join(tup)
        if w in seen:
            continue
        seen.update(rot_set(w))
        if d_profile(w, L) == target and w not in rot_set(word):
            return False
    return True


def order_shape_profile(word: str, shape: tuple[int, ...]) -> dict[tuple[str, ...], int]:
    h = len(word)
    d: dict[tuple[str, ...], int] = {}
    for t in range(h):
        key = tuple(word[(t + j) % h] for j in shape)
        d[key] = d.get(key, 0) + 1
    return d


def shapes_upto(L: int, R: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for s in range(0, R):
        for rest in combinations(range(1, L), s):
            out.append((0,) + tuple(rest))
    return out


def n_tot(R: int, L: int) -> int:
    # sum_{s=1}^{R} C(L-1,s-1) * 4^s
    total = 0
    for s in range(1, R + 1):
        # C(L-1,s-1)
        c = 1
        for i in range(s - 1):
            c = c * (L - 1 - i) // (i + 1)
        total += c * (4 ** s)
    return total


def fo_condition(L: int, R: int) -> bool:
    return (2 ** (L - 1)) >= L + (L - 1) * n_tot(R, L)


def main() -> int:
    checks = 0

    # A. K invertible: M*K = I
    for a in ALPH:
        for b in ALPH:
            s = sum(m_inv(a, c) * k_prob(c, b) for c in ALPH)
            if a == b:
                assert s == Fraction(1, 1)
            else:
                assert s == Fraction(0, 1)
            checks += 1

    # B. inverse-channel recovery q_x -> D_L(x)
    for x, L in [("ACGT", 2), ("AACG", 2), ("AAAC", 2), ("AACC", 3), ("AACACC", 4)]:
        rec = recover_profile_from_q(x, L)
        D = d_profile(x, L)
        h = len(x)
        total = Fraction(0, 1)
        for w, val in rec.items():
            expected = Fraction(D.get(w, 0), h)
            assert val == expected
            checks += 1
            total += val
        assert total == Fraction(1, 1)
        checks += 1

    # C. C_506 same-length D_L equality iff rotation (small exhaustive)
    for L, h in [(2, 3), (2, 4), (3, 4)]:
        reps: list[str] = []
        seen: set[str] = set()
        for tup in product(ALPH, repeat=h):
            w = "".join(tup)
            if w in seen:
                continue
            seen.update(rot_set(w))
            if primitive(w) and singleton_fibre(w, L):
                reps.append(w)
        assert reps
        checks += 1
        for i, s1 in enumerate(reps):
            d1 = d_profile(s1, L)
            r1 = rot_set(s1)
            for s2 in reps[i:]:
                same_d = d1 == d_profile(s2, L)
                same_rot = s2 in r1
                assert same_d == same_rot
                checks += 1

    # D. audited order-2 pair: equal order<=2 profiles but different D_L and q
    S = "AACACC"
    g = "AACCAC"
    L = 4
    assert primitive(S) and primitive(g)
    assert singleton_fibre(S, L) and singleton_fibre(g, L)
    assert g not in rot_set(S)
    checks += 5
    for sh in shapes_upto(L, 2):
        assert order_shape_profile(S, sh) == order_shape_profile(g, sh)
        checks += 1
    assert d_profile(S, L) != d_profile(g, L)
    checks += 1
    qS = q_law(S, L)
    qg = q_law(g, L)
    assert any(qS[y] != qg[y] for y in qS)
    checks += 1
    recS = recover_profile_from_q(S, L)
    recg = recover_profile_from_q(g, L)
    assert any(recS[w] != recg[w] for w in recS)
    checks += 1
    # recovered profiles match actual
    for w, val in recS.items():
        assert val == Fraction(d_profile(S, L).get(w, 0), len(S))
        assert recg[w] == Fraction(d_profile(g, L).get(w, 0), len(g))
        checks += 1

    # E. FO-L/8 counting condition / boundary
    assert fo_condition(128, 16)
    checks += 1
    for R in [1, 2, 4, 8, 16]:
        L0 = max(128, 8 * R)
        for Lv in range(L0, L0 + 20):
            assert fo_condition(Lv, R)
            checks += 1
    for Lv in [8, 16, 32]:
        assert not fo_condition(Lv, Lv)
        checks += 1

    # F. width-L boundary sanity: full-profile family union is [0,L-1]
    union = set()
    for sh in shapes_upto(4, 2):
        union.update(sh)
    assert union == {0, 1, 2, 3}
    checks += 1
    # one shape alone is not width-L
    assert len(set(shapes_upto(4, 2)[0])) <= 2
    checks += 1

    # G. Lemma-1 mechanism on small exhaustive C_506 pairs: same-length distinct
    # rotation => D_L differs and q differs (independent of packet verifier's [C] structure).
    for L, h in [(2, 3), (2, 4), (3, 4)]:
        reps = []
        seen = set()
        for tup in product(ALPH, repeat=h):
            w = "".join(tup)
            if w in seen:
                continue
            seen.update(rot_set(w))
            if primitive(w) and singleton_fibre(w, L):
                reps.append(w)
        recs = [recover_profile_from_q(w, L) for w in reps]
        dls = [d_profile(w, L) for w in reps]
        for i in range(len(reps)):
            for j in range(i + 1, len(reps)):
                # distinct rotation representatives
                assert reps[j] not in rot_set(reps[i])
                assert dls[i] != dls[j]
                # q differs (read law differs) via recovered profile difference
                assert recs[i] != recs[j]
                checks += 1

    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"OK x10-o7-widthl-audit: {checks} checks")
    print(f"peak_rss_kb={peak}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
