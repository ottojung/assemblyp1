#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL7-506 (h=L, M2, epsilon=1/20).

Checks the mismatch-profile permutation obstruction on the explicit balanced
large-D period-4 relabeling family. Stdlib only; python3 -I; exact integer
comparisons.  --mutate flips one assertion and exits 1.
"""
from __future__ import annotations

import argparse
import itertools
import random
import sys
from fractions import Fraction

EPS = Fraction(1, 20)
Q = 4
ALPH = ("A", "C", "G", "T")


def mutate_active() -> bool:
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--mutate", action="store_true")
    return p.parse_known_args()[0].mutate


class Checker:
    def __init__(self, mutate: bool):
        self.mutate = mutate
        self.flipped = False
        self.ok = True

    def __call__(self, name: str, ok: bool, mutate_one: str | None = None) -> bool:
        # mutate_one: if set, flip this specific check when mutate mode is on
        if self.mutate and (mutate_one == name) and not self.flipped:
            ok = not ok
            self.flipped = True
        if not ok:
            print(f"FAIL: {name}")
            self.ok = False
            return False
        return True


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and any(rot(a, r) == b for r in range(len(a)))


def hist(s: str) -> tuple[int, ...]:
    return tuple(s.count(c) for c in ALPH)


def D_eff(s: str) -> int:
    return len(s) - max(hist(s))


def M_d(s: str, d: int) -> int:
    L = len(s)
    d %= L
    return sum(1 for j in range(L) if s[j] != s[(j + d) % L])


def full_profile(s: str) -> tuple[int, ...]:
    L = len(s)
    return tuple(M_d(s, d) for d in range(1, L))


def apply_perm(s: str, pi: dict[str, str]) -> str:
    return "".join(pi[c] for c in s)


def all_perms():
    for p in itertools.permutations(ALPH):
        yield dict(zip(ALPH, p))


def noise_constants():
    # same input: mismatch when output differs
    p_same = 1 - ((1 - EPS) ** 2 + (Q - 1) * (EPS / (Q - 1)) ** 2)
    # different input: mismatch when output differs
    p_diff = 1 - (2 * (1 - EPS) * (EPS / (Q - 1)) + (Q - 2) * (EPS / (Q - 1)) ** 2)
    return p_same, p_diff


def noisy_read(rng: random.Random, s: str) -> str:
    out = []
    for c in s:
        if rng.random() < float(EPS):
            others = [x for x in ALPH if x != c]
            out.append(rng.choice(others))
        else:
            out.append(c)
    return "".join(out)


def rotation_classes(L: int):
    # period-4 relabelings S_pi = (pi(A),pi(C),pi(G),pi(T))^(L/4)
    base = ALPH
    assert L % 4 == 0
    reps = []
    seen = []
    for pi in all_perms():
        word = "".join(pi[c] for c in base) * (L // 4)
        if not any(is_rotation(word, t) for t in seen):
            seen.append(word)
            reps.append((pi, word))
    return reps


def main() -> int:
    mutate = mutate_active()
    C = Checker(mutate)
    # mutate target: flip the family-size check
    mt = "family size L=16" if mutate else None

    p_same, p_diff = noise_constants()
    gap = p_diff - p_same
    C("noise p_same", p_same == Fraction(29, 300))
    C("noise p_diff", p_diff == Fraction(871, 900))
    C("noise gap", gap == Fraction(196, 225))

    # Lemma 1: permutation invariance of M_d (deterministic)
    rng = random.Random(506172)
    for L in (8, 12, 16, 20):
        for _ in range(30):
            s = "".join(rng.choice(ALPH) for _ in range(L))
            prof = full_profile(s)
            for pi in all_perms():
                sp = apply_perm(s, pi)
                C(f"perm-invariance L={L}", full_profile(sp) == prof)
                # coupling identity on concrete reads: M_d(pi(Y)) == M_d(Y)
                for _r in range(3):
                    y = "".join(rng.choice(ALPH) for _ in range(L))
                    yp = apply_perm(y, pi)
                    C(f"read-perm-invariance L={L}", full_profile(yp) == full_profile(y))

    # Proposition 2: explicit balanced large-D period-4 relabeling family
    for L in (16, 32, 64):
        reps = rotation_classes(L)
        C(f"family size L={L}", len(reps) == 6, mt)
        words = [w for _, w in reps]
        # balanced large-D
        for w in words:
            C(f"balanced L={L}", hist(w) == (L // 4, L // 4, L // 4, L // 4))
            C(f"D_eff L={L}", D_eff(w) == 3 * L // 4)
        # not rotations
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                C(f"not-rotation L={L} {i}{j}", not is_rotation(words[i], words[j]))
        # identical full mismatch profile
        prof0 = full_profile(words[0])
        for w in words[1:]:
            C(f"same-profile L={L}", full_profile(w) == prof0)
        # explicit profile value: L when d not multiple of 4 else 0
        expected = tuple(0 if d % 4 == 0 else L for d in range(1, L))
        C(f"profile-formula L={L}", prof0 == expected)
        # hL6 M_1 cannot distinguish (and in fact no M_d can)
        C(f"M1 equal L={L}", len(set(M_d(w, 1) for w in words)) == 1)
        C(f"M1 value L={L}", M_d(words[0], 1) == L)

    # Cross-check: hL6 witness S2 differs by M_1 from this family (boundary)
    L = 16
    s1 = ("ACGT") * 4
    s2 = ("AACCGGTT") * 2
    s3 = "A" * 4 + "C" * 4 + "G" * 4 + "T" * 4
    C("hL6 witness M1 s1", M_d(s1, 1) == 16)
    C("hL6 witness M1 s2", M_d(s2, 1) == 8)
    C("hL6 witness M1 s3", M_d(s3, 1) == 4)
    # permutation family member has same profile as s1 but is a different genome
    s1p = ("AGTC") * 4  # a relabeling
    C("relabel same profile", full_profile(s1p) == full_profile(s1))
    C("relabel not rotation", not is_rotation(s1p, s1))
    C("relabel same hist", hist(s1p) == hist(s1))

    # Expectation identity (exact, from Lemma 1 + hL6 Lemma 2): E[M_d(Y)|S]
    # depends on S only through M_d(S), so equal profiles => equal expectations.
    Lm = 16
    s = ("ACGT") * 4
    sp = ("AGTC") * 4
    for d in range(1, Lm):
        e = (Lm - M_d(s, d)) * p_same + M_d(s, d) * p_diff
        ep = (Lm - M_d(sp, d)) * p_same + M_d(sp, d) * p_diff
        C(f"expectation identical d={d}", e == ep)
    E_s = tuple((Lm - M_d(s, d)) * p_same + M_d(s, d) * p_diff for d in range(1, Lm))
    E_sp = tuple((Lm - M_d(sp, d)) * p_same + M_d(sp, d) * p_diff for d in range(1, Lm))
    C("full expectation vector identical", E_s == E_sp)

    # Monte Carlo sanity (labeled, not proof): sample means close.
    def mean_profile(word: str, nreads: int, seed: int) -> list[float]:
        rr = random.Random(seed)
        acc = [0] * (len(word) - 1)
        for _ in range(nreads):
            y = noisy_read(rr, word)
            for i, d in enumerate(range(1, len(word))):
                acc[i] += M_d(y, d)
        return [a / nreads for a in acc]

    m1 = mean_profile(s, 2000, 1)
    m2 = mean_profile(sp, 2000, 2)
    maxdiff = max(abs(a - b) for a, b in zip(m1, m2))
    C("monte-carlo mean sanity", maxdiff < 1.5)

    if not C.ok:
        print("verify_506_spread_nearperiodic_hL7: FAILED")
        return 1
    print("verify_506_spread_nearperiodic_hL7: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
