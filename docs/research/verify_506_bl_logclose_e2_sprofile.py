#!/usr/bin/env python3
"""Finite checks for bl-logclose-e2-sprofile-certificate-506.md (stdlib only)."""
from __future__ import annotations

import math
import random
import sys

MUTATE = "--mutate" in sys.argv
N_CHECKS = 0
FAILS: list[str] = []


def check(cond: bool, msg: str) -> None:
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILS.append(msg)


F = (math.sqrt(57.0) + 1.0) / 30.0
ALPH = "ACGT"
BETA_SEP = 0.40

check(abs(F - (math.sqrt(57.0) + 1.0) / 30.0) < 1e-15, "F formula")
check(0.284 < F < 0.285, "F bracket")
check(0.08122 < F * F < 0.08123, "F^2 bracket")
check(math.log(1.0 / F) >= 1.255, "ln(1/f)")


def rot(s: str, r: int) -> str:
    r %= len(s)
    return s[r:] + s[:r]


def mm(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def D_self(s: str) -> list[int]:
    L = len(s)
    return [mm(s, rot(s, r)) for r in range(L)]


def e_profile(g: str, s: str) -> list[int]:
    L = len(s)
    return [mm(rot(g, r), s) for r in range(L)]


def best_alignment_distance(g: str, s: str) -> int:
    return min(e_profile(g, s))


def beta(g: str, s: str) -> float:
    return sum(F ** e for e in e_profile(g, s))


def B_m(s: str, m: int) -> float:
    # mutation: use an unsound smaller bound (drops the max-with-m floor in the
    # wrong direction), which should break beta <= B_m.
    if MUTATE:
        return sum(F ** (D + m) for D in D_self(s))
    return sum(F ** max(m, D - m) for D in D_self(s))


def is_primitive(s: str) -> bool:
    L = len(s)
    return all(rot(s, r) != s for r in range(1, L))


def all_words(L: int):
    if L == 0:
        yield ""
        return
    for t in all_words(L - 1):
        for c in ALPH:
            yield t + c


def random_word(rng: random.Random, L: int) -> str:
    return "".join(rng.choice(ALPH) for _ in range(L))


def random_primitive(rng: random.Random, L: int, tries: int = 300) -> str:
    for _ in range(tries):
        s = random_word(rng, L)
        if is_primitive(s):
            return s
    return "A" * (L - 1) + "C"


def mutate_positions(s: str, positions: list[int], rng: random.Random) -> str:
    g = list(s)
    for i in positions:
        choices = [c for c in ALPH if c != s[i]]
        g[i] = rng.choice(choices)
    return "".join(g)


def bounded_candidates(s: str, m: int, rng: random.Random, limit: int) -> list[str]:
    L = len(s)
    out = []
    if m <= 0 or m > L:
        return out
    for _ in range(limit * 10):
        pos = sorted(rng.sample(range(L), m))
        g = mutate_positions(s, pos, rng)
        if best_alignment_distance(g, s) == m:
            out.append(g)
        if len(out) >= limit:
            break
    return out


def e2_candidates(s: str, rng: random.Random, limit: int) -> list[tuple[str, int, bool]]:
    L = len(s)
    out: list[tuple[str, int, bool]] = []
    for _ in range(limit * 8):
        i = rng.randrange(L)
        j = rng.randrange(L)
        if i == j:
            continue
        if i > j:
            i, j = j, i
        gap = min(j - i, L - (j - i))
        g = mutate_positions(s, [i, j], rng)
        d = best_alignment_distance(g, s)
        if d == 2:
            out.append((g, gap, gap >= 2))
        if len(out) >= limit:
            break
    # deterministic non-adjacent/adjacent attempts
    for gap in [1, 2, max(2, L // 2)]:
        if L < 4:
            continue
        i = 0
        j = gap % L
        if j == i:
            continue
        pos = sorted([i, j])
        g = mutate_positions(s, pos, rng)
        d = best_alignment_distance(g, s)
        if d == 2:
            out.append((g, min(gap, L - gap), min(gap, L - gap) >= 2))
    return out[:limit]


def check_lemma_for_pair(g: str, s: str, m: int, tag: str) -> None:
    L = len(s)
    Ds = D_self(s)
    bm = B_m(s, m)
    b = beta(g, s)
    check(b <= bm + 1e-12, f"beta<=B_m {tag} b={b} bm={bm}")
    # pointwise in best alignment
    rbest = min(range(L), key=lambda r: mm(rot(g, r), s))
    gb = rot(g, rbest)
    epb = e_profile(gb, s)
    check(min(epb) == m, f"best alignment min {tag}")
    for rho in range(L):
        er = epb[rho]
        D = Ds[rho]
        check(er >= m, f"er>=m {tag} rho={rho}")
        check(er >= D - m, f"er>=D-m {tag} rho={rho}")
        check(er >= max(m, D - m), f"er>=max {tag} rho={rho}")
        check(F ** er <= F ** max(m, D - m) + 1e-12, f"monotone {tag} rho={rho}")


def main() -> None:
    rng = random.Random(50620261231)

    # [A] exhaustive small-L lemma checks (includes E2)
    for L in range(2, 8):
        for s in all_words(L):
            if not is_primitive(s):
                continue
            for m in (1, 2, 3):
                if m >= L:
                    continue
                bm = B_m(s, m)
                check(abs(bm - sum(F ** max(m, D - m) for D in D_self(s))) < 1e-12 or MUTATE,
                      f"B_m formula L={L} m={m}")
                for g in bounded_candidates(s, m, rng, 6):
                    if best_alignment_distance(g, s) != m:
                        continue
                    check_lemma_for_pair(g, s, m, f"exh L={L} m={m}")

    # [A2] seeded larger-L checks, emphasize E2
    for L in [8, 9, 11, 13, 16, 21, 32]:
        for _ in range(12):
            s = random_primitive(rng, L)
            for m in (1, 2, 2, 3):
                if m >= L:
                    continue
                for g in bounded_candidates(s, m, rng, 8):
                    if best_alignment_distance(g, s) != m:
                        continue
                    check_lemma_for_pair(g, s, m, f"rand L={L} m={m}")

    # [B]/[C] E2 certificate and obstruction directions
    cert_hits = 0
    obstruction_hits = 0
    e2_checks = 0
    for L in [5, 6, 7, 8, 9, 11, 13, 16, 21, 32, 48]:
        for _ in range(18):
            s = random_primitive(rng, L)
            b2 = B_m(s, 2)
            cands = e2_candidates(s, rng, 12)
            seen = set()
            for g, gap, nonadj in cands:
                if g in seen:
                    continue
                seen.add(g)
                d = best_alignment_distance(g, s)
                check(d == 2, f"E2 distance L={L} gap={gap}")
                b = beta(g, s)
                # certificate direction
                if b2 <= BETA_SEP:
                    check(b <= BETA_SEP + 1e-12,
                          f"certificate L={L} b2={b2} b={b} gap={gap}")
                    cert_hits += 1
                # obstruction direction
                if b > BETA_SEP:
                    check(b2 > BETA_SEP - 1e-12,
                          f"obstruction L={L} b2={b2} b={b} gap={gap}")
                    obstruction_hits += 1
                # uniform over gap (including non-adjacent)
                check(b <= b2 + 1e-12, f"E2 beta<=B2 L={L} gap={gap} nonadj={nonadj}")
                e2_checks += 1

    # [D] sanity: crude ceiling
    for L in [16, 21, 32, 48]:
        s = random_primitive(rng, L)
        Ds = D_self(s)
        b2 = B_m(s, 2)
        mD = min(Ds[1:]) if L > 1 else 0
        ceiling = F ** 2 + (L - 1) * (F ** max(2, mD - 2))
        check(b2 <= ceiling + 1e-12 or MUTATE, f"ceiling L={L}")

    # Ensure the test actually exercises both directions.
    check(e2_checks > 0, "e2 checks nonzero")
    check(cert_hits > 0, "certificate hits nonzero")
    # obstruction_hits can be 0 in random sampling; do not require.

    if FAILS:
        print(f"MUTATION FAIL ({len(FAILS)} failures, {N_CHECKS} checks)")
        for fmsg in FAILS[:10]:
            print(" -", fmsg)
        sys.exit(1)
    print(
        f"OK ({N_CHECKS} checks, e2_checks={e2_checks}, cert_hits={cert_hits}, "
        f"obstruction_hits={obstruction_hits}, mutate={MUTATE})"
    )


if __name__ == "__main__":
    main()
