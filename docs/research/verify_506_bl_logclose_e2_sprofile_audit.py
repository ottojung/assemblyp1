#!/usr/bin/env python3
"""Independent audit verifier for bl-logclose-e2-sprofile-certificate-506.md.

Checks the Lemma/Proposition claims directly (stdlib only, no import of the
original verifier). --mutate breaks the B_m lower-bound direction and must exit 1.
"""
from __future__ import annotations

import math
import random
import sys

MUTATE = "--mutate" in sys.argv
N = 0
FAILS: list[str] = []


def check(cond: bool, msg: str) -> None:
    global N
    N += 1
    if not cond:
        FAILS.append(msg)


F = (math.sqrt(57.0) + 1.0) / 30.0
ALPH = "ACGT"
BETA_SEP = 0.40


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


def d_best(g: str, s: str) -> int:
    return min(e_profile(g, s))


def beta(g: str, s: str) -> float:
    return sum(F ** e for e in e_profile(g, s))


def B_m(s: str, m: int) -> float:
    if MUTATE:
        # Unsound: uses D+m, making B_m too small (breaks beta <= B_m).
        return sum(F ** (D + m) for D in D_self(s))
    return sum(F ** max(m, D - m) for D in D_self(s))


def is_primitive(s: str) -> bool:
    L = len(s)
    return all(rot(s, r) != s for r in range(1, L))


def random_word(rng: random.Random, L: int) -> str:
    return "".join(rng.choice(ALPH) for _ in range(L))


def random_primitive(rng: random.Random, L: int) -> str:
    for _ in range(500):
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


def sample_distance_m(s: str, m: int, rng: random.Random, limit: int) -> list[str]:
    L = len(s)
    out = []
    for _ in range(limit * 20):
        if m > L:
            break
        pos = sorted(rng.sample(range(L), m))
        g = mutate_positions(s, pos, rng)
        if d_best(g, s) == m:
            out.append(g)
        if len(out) >= limit:
            break
    return out


def audit_pair(g: str, s: str, m: int, tag: str) -> None:
    L = len(s)
    Ds = D_self(s)
    ep = e_profile(g, s)
    # pointwise identity/inequality in every alignment
    for rho in range(L):
        er = ep[rho]
        check(er >= 0, f"nonnegative {tag}")
        # triangle: D_S(rho) <= e_rho(g,S) + mm(g,S)
        check(Ds[rho] <= er + mm(g, s), f"triangle {tag} rho={rho}")
    # best-alignment normalization
    d = min(ep)
    check(d == m, f"d==m {tag}")
    rbest = min(range(L), key=lambda r: ep[r])
    gb = rot(g, rbest)
    epb = e_profile(gb, s)
    check(min(epb) == m, f"best min {tag}")
    check(mm(gb, s) == m, f"best mm {tag}")
    for rho in range(L):
        er = epb[rho]
        D = Ds[rho]
        check(er >= m, f"er>=m {tag} rho={rho}")
        check(er >= D - m, f"er>=D-m {tag} rho={rho} D={D} er={er}")
        check(F ** er <= F ** max(m, D - m) + 1e-12, f"mono {tag} rho={rho}")
    b = beta(gb, s)
    bm = B_m(s, m)
    check(b <= bm + 1e-12, f"beta<=B_m {tag} b={b} bm={bm}")


def main() -> None:
    rng = random.Random(20261231)

    # constants
    check(abs(F - (math.sqrt(57.0) + 1.0) / 30.0) < 1e-15, "F value")
    check(0.08122 < F * F < 0.08123, "F^2")
    check(math.log(1.0 / F) >= 1.255, "ln(1/f)")

    # hand-crafted E2: identity best alignment
    s = "AAAACAAAACAA"  # length 12, primitive
    check(is_primitive(s), "crafted primitive")
    g = list(s)
    g[1] = "C"  # was A
    g[7] = "G"  # was A
    g = "".join(g)
    check(d_best(g, s) == 2, "crafted d==2")
    audit_pair(g, s, 2, "crafted-E2")

    # hand-crafted: best alignment is NOT identity
    s2 = "AAACAAACAAAC"  # periodic-ish structure, L=12
    g2 = mutate_positions(s2, [0, 5], random.Random(7))
    d2 = d_best(g2, s2)
    check(1 <= d2 <= 2, "crafted2 distance")
    # find which alignment is best
    ep2 = e_profile(g2, s2)
    rbest2 = min(range(len(s2)), key=lambda r: ep2[r])
    # It's enough that our audit checks work regardless of which is best.
    audit_pair(rot(g2, rbest2), s2, d2, "crafted-nonid")

    # crafted obstruction-style S: highly periodic S makes B_2 large
    s3 = "A" * 11 + "C"  # near-constant, many small D_S(rho)? actually D_S(1)=2
    check(is_primitive(s3), "s3 primitive")
    Ds3 = D_self(s3)
    B2_s3 = B_m(s3, 2)
    # D_S(1)=2 so term f^{max(2,0)}=f^2, many shifts give small D_S
    check(Ds3[1] == 2, "s3 D_S(1)")
    check(B2_s3 > BETA_SEP, "s3 obstruction B2>0.40")
    # any real E2 rival must still satisfy beta <= B2
    for g3 in sample_distance_m(s3, 2, rng, 10):
        audit_pair(g3, s3, 2, "s3-E2")
        check(beta(g3, s3) <= B2_s3 + 1e-12, "s3 beta<=B2")

    # exhaustive small L
    e2_count = 0
    cert_count = 0
    obst_count = 0
    for L in range(2, 8):
        # enumerate all words
        words = [""]
        for _ in range(L):
            words = [w + c for w in words for c in ALPH]
        for sW in words:
            if not is_primitive(sW):
                continue
            Ds = D_self(sW)
            check(Ds[0] == 0, f"D0 L={L}")
            for r in range(1, L):
                check(Ds[r] >= 2, f"primitive D>=2 L={L} r={r}")
            for m in (1, 2, 3):
                if m >= L:
                    continue
                bm = B_m(sW, m)
                # formula identity
                bm2 = sum(F ** max(m, D - m) for D in Ds)
                if not MUTATE:
                    check(abs(bm - bm2) < 1e-12, f"B_m formula L={L} m={m}")
                for gW in sample_distance_m(sW, m, rng, 4):
                    audit_pair(gW, sW, m, f"exh L={L} m={m}")
                    if m == 2:
                        e2_count += 1
                        b = beta(gW, sW)
                        b2 = B_m(sW, 2)
                        if b2 <= BETA_SEP:
                            check(b <= BETA_SEP + 1e-12, f"cert exh L={L}")
                            cert_count += 1
                        if b > BETA_SEP:
                            check(b2 > BETA_SEP - 1e-12, f"obst exh L={L}")
                            obst_count += 1

    # sampled larger L
    for L in [8, 11, 13, 17, 32]:
        for _ in range(10):
            sW = random_primitive(rng, L)
            for m in (2, 3):
                for gW in sample_distance_m(sW, m, rng, 5):
                    audit_pair(gW, sW, m, f"rand L={L} m={m}")
                    if m == 2:
                        e2_count += 1
                        b = beta(gW, sW)
                        b2 = B_m(sW, 2)
                        if b2 <= BETA_SEP:
                            check(b <= BETA_SEP + 1e-12, f"cert rand L={L}")
                            cert_count += 1
                        if b > BETA_SEP:
                            check(b2 > BETA_SEP - 1e-12, f"obst rand L={L}")
                            obst_count += 1

    check(e2_count > 0, "e2_count>0")
    check(cert_count > 0, "cert_count>0")
    check(obst_count > 0, "obst_count>0")

    if FAILS:
        label = "MUTATION FAIL" if MUTATE else "FAIL"
        print(f"{label} ({len(FAILS)} failures, {N} checks)")
        for msg in FAILS[:12]:
            print(" -", msg)
        sys.exit(1)
    print(f"OK ({N} checks, e2_count={e2_count}, cert_count={cert_count}, obst_count={obst_count}, mutate={MUTATE})")


if __name__ == "__main__":
    main()
