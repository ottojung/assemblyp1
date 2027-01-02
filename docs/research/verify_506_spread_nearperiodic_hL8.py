#!/usr/bin/env python3
"""Verifier for spread-nearperiodic-hL8-506 (h=L, M2, epsilon=1/20).

Checks the same-symbol per-symbol lag-agreement obstruction boundary for the
hL7 period-4 relabeling family. Stdlib only; python3 -I; exact integer/Fraction
comparisons.  --mutate flips one assertion and exits 1.
"""
from __future__ import annotations

import argparse
import itertools
import random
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


def channel_prob(out_c: str, in_a: str) -> Fraction:
    if out_c == in_a:
        return Fraction(1, 1) - EPS
    return EPS / Fraction(Q - 1, 1)


def m_cc(s: str, c: str, d: int) -> int:
    L = len(s)
    d %= L
    return sum(1 for j in range(L) if s[j] == c and s[(j + d) % L] == c)


def m_xy(s: str, x: str, y: str, d: int) -> int:
    L = len(s)
    d %= L
    return sum(1 for j in range(L) if s[j] == x and s[(j + d) % L] == y)


def pair_type_counts(s: str, c: str, d: int) -> tuple[int, int, int, int]:
    # (n_cc, n_c_notc, n_notc_c, n_notc_notc)
    L = len(s)
    d %= L
    ncc = ncn = nnc = nnn = 0
    for j in range(L):
        a = s[j] == c
        b = s[(j + d) % L] == c
        if a and b:
            ncc += 1
        elif a and not b:
            ncn += 1
        elif (not a) and b:
            nnc += 1
        else:
            nnn += 1
    return (ncc, ncn, nnc, nnn)


def EN_cY(s: str, c: str, d: int) -> Fraction:
    # E[N_c^Y(d) | S=s] = sum_j f_c(S_j) f_c(S_{j+d})
    L = len(s)
    d %= L
    total = Fraction(0, 1)
    for j in range(L):
        total += channel_prob(c, s[j]) * channel_prob(c, s[(j + d) % L])
    return total


def EN_xyY(s: str, x: str, y: str, d: int) -> Fraction:
    # E[N_{x,y}^Y(d) | S=s] = sum_j f_x(S_j) f_y(S_{j+d})
    L = len(s)
    d %= L
    total = Fraction(0, 1)
    for j in range(L):
        total += channel_prob(x, s[j]) * channel_prob(y, s[(j + d) % L])
    return total


def rotation_classes(L: int):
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


def noisy_read(rng: random.Random, s: str) -> str:
    out = []
    for c in s:
        if rng.random() < float(EPS):
            others = [x for x in ALPH if x != c]
            out.append(rng.choice(others))
        else:
            out.append(c)
    return "".join(out)


def N_cY(y: str, c: str, d: int) -> int:
    L = len(y)
    d %= L
    return sum(1 for j in range(L) if y[j] == c and y[(j + d) % L] == c)


def N_xyY(y: str, x: str, ysym: str, d: int) -> int:
    L = len(y)
    d %= L
    return sum(1 for j in range(L) if y[j] == x and y[(j + d) % L] == ysym)


def main() -> int:
    mutate = mutate_active()
    C = Checker(mutate)
    mt = "binary-projection same AA" if mutate else None

    # Lemma 1: binary projection of symmetric channel
    for c in ALPH:
        for a in ALPH:
            val = channel_prob(c, a)
            name = f"binary-projection same {c}{a}" if a == c else f"binary-projection diff {c}{a}"
            C(name, val == (Fraction(19, 20) if a == c else Fraction(1, 60)), mt)

    # Lemma 2: same-symbol pair-type counts for hL7 family
    for L in (16, 32, 64):
        reps = rotation_classes(L)
        C(f"family size L={L}", len(reps) == 6)
        for pi, w in reps:
            C(f"balanced L={L}", hist(w) == (L // 4, L // 4, L // 4, L // 4))
            C(f"D_eff L={L}", D_eff(w) == 3 * L // 4)
        # not rotations
        words = [w for _, w in reps]
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                C(f"not-rotation L={L} {i}{j}", not is_rotation(words[i], words[j]))

        for d in range(1, L):
            expected_mcc = (L // 4) if (d % 4 == 0) else 0
            for c in ALPH:
                for _, w in reps:
                    m = m_cc(w, c, d)
                    C(f"m_cc uniform L={L} d={d} c={c}", m == expected_mcc)
                    pt = pair_type_counts(w, c, d)
                    # n_c = L/4
                    exp_pt = (
                        expected_mcc,
                        L // 4 - expected_mcc,
                        L // 4 - expected_mcc,
                        L - 2 * (L // 4) + expected_mcc,
                    )
                    C(f"pair-type L={L} d={d} c={c}", pt == exp_pt)

    # Proposition 3: expectation identity for same-symbol labeled counts
    for L in (16, 32):
        reps = rotation_classes(L)
        # pick reference
        _, w0 = reps[0]
        for d in [1, 2, 3, 4, 5, 7, L // 2, L - 1]:
            for c in ALPH:
                e0 = EN_cY(w0, c, d)
                for _, w in reps[1:]:
                    C(f"EN_cY identical L={L} d={d} c={c}", EN_cY(w, c, d) == e0)
        # also all c give same expectation within a genome (by symmetry)
        for _, w in reps[:2]:
            for d in [1, 3, 4]:
                vals = [EN_cY(w, c, d) for c in ALPH]
                C(f"EN_cY symbol-symmetric L={L} d={d}", len(set(vals)) == 1)

    # Distributional identity argument support: binary projection of genome is
    # a rotated indicator; check that projection string is a rotation.
    for L in (16, 32):
        reps = rotation_classes(L)
        for c in ALPH:
            projections = []
            for _, w in reps:
                proj = "".join("1" if x == c else "0" for x in w)
                projections.append(proj)
            # all projections are rotations of one period-4 indicator
            ref = projections[0]
            for p in projections[1:]:
                C(f"projection-rotation L={L} c={c}", is_rotation(ref, p))
        # also different c give rotations
        _, w0 = reps[0]
        refA = "".join("1" if x == "A" else "0" for x in w0)
        for c in ALPH[1:]:
            pc = "".join("1" if x == c else "0" for x in w0)
            C(f"projection-rotation-across-c L={L} c={c}", is_rotation(refA, pc))

    # Boundary: cross-symbol labeled pair counts distinguish the family
    L = 16
    s_id = ("ACGT") * 4
    s_swap = ("CAGT") * 4  # swap A,C in cycle => different rotation class
    C("swap not rotation", not is_rotation(s_id, s_swap))
    C("swap same profile", full_profile(s_id) == full_profile(s_swap))
    # but cross-symbol expectation differs
    e_ac_id = EN_xyY(s_id, "A", "C", 1)
    e_ac_swap = EN_xyY(s_swap, "A", "C", 1)
    C("cross-symbol differs A->C d=1", e_ac_id != e_ac_swap)
    # explicit values (nice to pin)
    # For s_id: A->C happens at 4 positions (A at 0,4,8,12 followed by C)
    # so E = 4*f_A(A)*f_C(C) + 4*f_A(C)*f_C(G) + 4*f_A(G)*f_C(T) + 4*f_A(T)*f_C(A)
    e_ac_id_manual = (
        4 * channel_prob("A", "A") * channel_prob("C", "C")
        + 4 * channel_prob("A", "C") * channel_prob("C", "G")
        + 4 * channel_prob("A", "G") * channel_prob("C", "T")
        + 4 * channel_prob("A", "T") * channel_prob("C", "A")
    )
    C("cross-symbol manual A->C id", e_ac_id == e_ac_id_manual)
    # For s_swap=(C,A,G,T)^4: positions 0->C,1->A,2->G,3->T
    # A appears at 1,5,9,13 followed by G; C at 0,4,8,12 followed by A; G by T; T by C
    e_ac_swap_manual = (
        4 * channel_prob("A", "C") * channel_prob("C", "A")
        + 4 * channel_prob("A", "A") * channel_prob("C", "G")
        + 4 * channel_prob("A", "G") * channel_prob("C", "T")
        + 4 * channel_prob("A", "T") * channel_prob("C", "C")
    )
    C("cross-symbol manual A->C swap", e_ac_swap == e_ac_swap_manual)
    C("cross-symbol witness values differ", e_ac_id_manual != e_ac_swap_manual)

    # Also show a permutation-invariant cross-symbol summary? sum_c N_{c, succ(c)} not fixed.
    # But the total all-pairs sum_c,c' N_{c,c'}(d)=L always.

    # Monte Carlo sanity
    rng = random.Random(5061802)
    # same-symbol marginal should be close across family members
    def sample_mean_Nc(s: str, c: str, d: int, n: int, seed: int) -> float:
        rr = random.Random(seed)
        acc = 0
        for _ in range(n):
            R = rr.randrange(len(s))
            y = noisy_read(rr, rot(s, R))
            acc += N_cY(y, c, d)
        return acc / n

    m_id = sample_mean_Nc(s_id, "A", 1, 4000, 1)
    m_sw = sample_mean_Nc(s_swap, "A", 1, 4000, 2)
    # they should be close (same marginal law)
    C("monte-carlo same-symbol close", abs(m_id - m_sw) < 0.5)

    # cross-symbol should be separated in mean
    def sample_mean_Nxy(s: str, x: str, y: str, d: int, n: int, seed: int) -> float:
        rr = random.Random(seed)
        acc = 0
        for _ in range(n):
            R = rr.randrange(len(s))
            yy = noisy_read(rr, rot(s, R))
            acc += N_xyY(yy, x, y, d)
        return acc / n

    mxy_id = sample_mean_Nxy(s_id, "A", "C", 1, 4000, 3)
    mxy_sw = sample_mean_Nxy(s_swap, "A", "C", 1, 4000, 4)
    # these should differ by about (e_ac_id - e_ac_swap) in expectation
    C("monte-carlo cross-symbol separated", abs(mxy_id - mxy_sw) > 0.5)

    if not C.ok:
        print("verify_506_spread_nearperiodic_hL8: FAILED")
        return 1
    print("verify_506_spread_nearperiodic_hL8: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
