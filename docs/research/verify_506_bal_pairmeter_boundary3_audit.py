#!/usr/bin/env python3
"""Independent audit checks for bal-pairmeter-boundary3-506.md (#506, M2).

Standard library only. Runs from docs/research/ (or any cwd) by resolving
paths relative to this file.

  python3 -I docs/research/verify_506_bal_pairmeter_boundary3_audit.py [--mutate]

Exits 0 on PASS, 1 on failure / detected mutations, 2 if a mutation is missed.
"""
from __future__ import annotations

import os
import re
import sys
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LETTERS = "ACGT"
S_MAIN = "AAAAACAACAAC"
P_MAIN = "AAAC"
H_MAIN = len(S_MAIN)
P_LEN = len(P_MAIN)


def cyc_counts(S: str, r: int) -> Counter[str]:
    h = len(S)
    return Counter((S + S)[i:i + r] for i in range(h))


def pinf_counts(P: str, r: int) -> Counter[str]:
    p = len(P)
    Pinf = P * ((r + p) // p + 2)
    return Counter(Pinf[phi:phi + r] for phi in range(p))


def all_rmers(r: int) -> list[str]:
    return ["".join(t) for t in product(LETTERS, repeat=r)]


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and b in (a + a)


def is_primitive_word(s: str) -> bool:
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def deltas(S: str, P: str, r: int) -> dict[str, tuple[int, int, int]]:
    h = len(S)
    p = len(P)
    fs = cyc_counts(S, r)
    fp = pinf_counts(P, r)
    out: dict[str, tuple[int, int, int]] = {}
    for q in sorted(set(fs) | set(fp)):
        fq = fs.get(q, 0)
        nq = fp.get(q, 0)
        out[q] = (fq, nq, p * fq - nq * h)
    return out


def m_r(p: int, L: int, r: int) -> int:
    return p * ((L - r + 1) // p)


def spatial_V(S: str, q: str, p: int, m: int) -> float:
    h = len(S)
    r = len(q)
    f = cyc_counts(S, r).get(q, 0)
    total = 0.0
    for s in range(h):
        cnt = sum(1 for c in range(m) if (S + S)[s + c:s + c + r] == q)
        d = cnt / m - f / h
        total += d * d
    return total / h


# [A] source note/verifier present and scoped
blk = "A"
note_path = os.path.join(HERE, "bal-pairmeter-boundary3-506.md")
ver_path = os.path.join(HERE, "verify_506_bal_pairmeter_boundary3.py")
note = open(note_path, encoding="utf-8").read()
ver = open(ver_path, encoding="utf-8").read()
for needle in [
    "not audited, not Lean-checked",
    "No new theorem beyond the small structural lemma stated here",
    "no milestone claim",
    "no Lean claim",
    "epsilon=1/20",
    "No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2",
    "not sample-concentration/budget certificates",
]:
    ok(blk, needle in note, f"scope marker present: {needle}")
ok(blk, "research/506-s51-bal-pairmeter-boundary3-20261231" in note,
    "note records branch")
ok(blk, "origin/optimal-noisy" in note, "note records base")
ok(blk, "MUTATION" in ver and "sys.exit(1)" in ver, "verifier has mutate/exit pattern")
ok(blk, "def main()" in ver, "verifier has main")

if MUT:
    ok(blk, False, "MUT: block A")


# [B] independent witness parameters / rr_analysis
blk = "B"
S, P = S_MAIN, P_MAIN
h, p = len(S), len(P)
ok(blk, S == "AAAAACAACAAC", "S pinned")
ok(blk, P == "AAAC", "P pinned")
ok(blk, h == 12 and p == 4, "h,p pinned")
ok(blk, is_primitive_word(S), "S primitive")
ok(blk, is_primitive_word(P), "P primitive")
ok(blk, not is_primitive_word(P * (h // p)), "pure repetition non-primitive")
ok(blk, not is_rotation(S, P * (h // p)), "S not rotation of pure repetition")
# max contiguous P-run
T2 = S + S
maxr = 0
for y in range(len(S)):
    for phi in range(len(P)):
        rrun = 0
        while rrun < len(S) and T2[y + rrun] == P[(phi + rrun) % len(P)]:
            rrun += 1
        if rrun > maxr:
            maxr = rrun
ok(blk, maxr == 6, f"max P-run == 6 (got {maxr})")
for L in [8, 9]:
    info = VPR.rr_analysis(S, L, VPR.p_high(L), VPR.kS(h, L), need_c506=True)
    for k in ["member", "gap", "dom", "r1", "r2", "r5", "r6", "r7", "c506"]:
        ok(blk, info.get(k) is True, f"L={L}: {k} True")
    ok(blk, info.get("J") == 1, f"L={L}: J==1")
    ok(blk, info.get("gcd_nc") == 1, f"L={L}: gcd_nc==1")

if MUT:
    ok(blk, False, "MUT: block B")


# [C] independent delta / route recomputation
blk = "C"
# r=2 all zero
for q in [a + b for a in LETTERS for b in LETTERS]:
    fq = cyc_counts(S, 2).get(q, 0)
    nq = pinf_counts(P, 2).get(q, 0)
    ok(blk, p * fq - nq * h == 0, f"r=2 {q} delta zero")
# r=3 all zero
for q in all_rmers(3):
    fq = cyc_counts(S, 3).get(q, 0)
    nq = pinf_counts(P, 3).get(q, 0)
    ok(blk, p * fq - nq * h == 0, f"r=3 {q} delta zero")
# r=4 exact pattern
ds4 = deltas(S, P, 4)
expected = {
    "AAAA": (2, 0, 8),
    "AAAC": (1, 1, -8),
    "AACA": (3, 1, 0),
    "ACAA": (3, 1, 0),
    "CAAA": (1, 1, -8),
    "CAAC": (2, 0, 8),
}
for q, want in expected.items():
    ok(blk, ds4[q] == want, f"r=4 {q} == {want} got {ds4[q]}")
nonzero = [q for q, (_, _, d) in ds4.items() if d != 0]
zero = [q for q, (_, _, d) in ds4.items() if d == 0]
ok(blk, sorted(nonzero) == ["AAAA", "AAAC", "CAAA", "CAAC"], f"r=4 nonzero set {sorted(nonzero)}")
ok(blk, "AACA" in zero and "ACAA" in zero, "r=4 balanced AACA/ACAA")
# route conditions at L=8
m4 = m_r(p, 8, 4)
ok(blk, m4 == 4, "m_4 at L=8 is 4")
for q in ["AAAA", "CAAC"]:
    fq, nq, dq = ds4[q]
    V = spatial_V(S, q, p, m4)
    ok(blk, nq == 0 and fq >= 1 and dq == p * fq, f"{q} route-A shape")
    ok(blk, V <= fq * fq / (h * m4) + 1e-12, f"{q} route-A V bound")
for q in ["AAAC", "CAAA"]:
    fq, nq, dq = ds4[q]
    V = spatial_V(S, q, p, m4)
    ok(blk, nq != 0 and dq != 0, f"{q} route-D shape")
    ok(blk, m4 * V <= dq * dq + 1e-12, f"{q} route-D margin")
# L=9 same margin conditions
m4_9 = m_r(p, 9, 4)
ok(blk, m4_9 == 4, "m_4 at L=9 is 4")
for q in ["AAAA", "AAAC", "CAAA", "CAAC"]:
    fq, nq, dq = ds4[q]
    V = spatial_V(S, q, p, m4_9)
    if nq == 0:
        ok(blk, V <= fq * fq / (h * m4_9) + 1e-12, f"L=9 {q} route-A V bound")
    else:
        ok(blk, m4_9 * V <= dq * dq + 1e-12, f"L=9 {q} route-D margin")

if MUT:
    ok(blk, False, "MUT: block C")

# [D] Lemma B3 finite checks + mean-identity spot checks
blk = "D"
# profile identity on main witness
for r in (2, 3, 4):
    ds = deltas(S_MAIN, P_MAIN, r)
    pure = P_MAIN * (H_MAIN // P_LEN)
    fs = cyc_counts(S_MAIN, r)
    fpure = cyc_counts(pure, r)
    all_zero = all(d == 0 for (_, _, d) in ds.values())
    same_profile = (fs == fpure)
    ok(blk, all_zero == same_profile, f"r={r}: all-delta-zero iff same profile")
    if r < P_LEN:
        ok(blk, all_zero, f"r={r}<p all zero")
    else:
        ok(blk, not all_zero, f"r={r}>=p has nonzero")

# exhaustive small-family purity implication (p=4,h=8,r=4)
P0 = "AAAC"
pure0 = P0 * 2
pure_profile0 = cyc_counts(pure0, 4)
count_eq = 0
for t in product(LETTERS, repeat=8):
    s = "".join(t)
    if cyc_counts(s, 4) == pure_profile0:
        count_eq += 1
        ok(blk, is_rotation(s, pure0), f"p=4,h=8 profile-equal implies rotation: {s}")
ok(blk, count_eq == 4, f"exactly 4 rotations share pure 4-gram profile (got {count_eq})")

# negative control r<p
Sneg = "AAAACAAC"
ok(blk, not is_rotation(Sneg, pure0), "r<p control non-pure")
ok(blk, cyc_counts(Sneg, 2) == cyc_counts(pure0, 2), "r<p control same 2-gram profile")
ok(blk, cyc_counts(Sneg, 3) == cyc_counts(pure0, 3), "r<p control same 3-gram profile")
ok(blk, cyc_counts(Sneg, 4) != cyc_counts(pure0, 4), "r<p control different 4-gram profile")

# mean identity (exhaustive, small selected cases)
# epsilon=1/20 symmetric substitution
def K(y: str, x: str) -> float:
    return (19 / 20) if y == x else (1 / 60)

def M(w: str, y: str) -> float:
    return (59 / 56) if w == y else (-1 / 56)

S, P, L = S_MAIN, P_MAIN, 8
h, p = len(S), len(P)
allY = list(product(LETTERS, repeat=L))
for r, qs in [(2, ["AA", "AC"]), (3, ["AAA", "ACA"]), (4, ["AAAA", "AAAC", "AACA"])]:
    m = m_r(p, L, r)
    fs = cyc_counts(S, r)
    for q in qs:
        fq = fs.get(q, 0)
        mean = 0.0
        for s in range(h):
            x = (S + S)[s:s + L]
            for Y in allY:
                prob = 1.0 / h
                for c in range(L):
                    prob *= K(Y[c], x[c])
                z = 0.0
                for cidx in range(m):
                    g = 1.0
                    for i in range(r):
                        g *= M(q[i], Y[cidx + i])
                    z += g
                mean += prob * (z / m)
        ok(blk, abs(mean - fq / h) < 1e-9, f"r={r} q={q} E[Z]={mean} == {fq}/{h}")

# L=7 spot check
L7 = 7
allY7 = list(product(LETTERS, repeat=L7))
m47 = m_r(p, L7, 4)
fs4 = cyc_counts(S, 4)
for q in ["AAAA", "AACA"]:
    fq = fs4.get(q, 0)
    mean = 0.0
    for s in range(h):
        x = (S + S)[s:s + L7]
        for Y in allY7:
            prob = 1.0 / h
            for c in range(L7):
                prob *= K(Y[c], x[c])
            z = 0.0
            for cidx in range(m47):
                g = 1.0
                for i in range(4):
                    g *= M(q[i], Y[cidx + i])
                z += g
            mean += prob * (z / m47)
    ok(blk, abs(mean - fq / h) < 1e-9, f"L=7 r=4 q={q} E[Z]={mean} == {fq}/{h}")

if MUT:
    ok(blk, False, "MUT: block D")


# [E] local link targets resolve / note references
blk = "E"
links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', note)
for link in links:
    if link.startswith("http") or link.startswith("#"):
        continue
    target = link.split("#")[0]
    if not target:
        continue
    path = os.path.join(HERE, target)
    ok(blk, os.path.exists(path), f"link target exists: {target}")
for needle in [
    "joint-input-linear-goal-506.md",
    "bal-meter-506.md",
    "verify_506_periodic_run_counts.py",
    "bal-pair-balance-obstruction-506.md",
    "balanced-highp-period2-506.md",
    "xreprm-remaining-506.md",
]:
    ok(blk, needle in note, f"note references {needle}")
# boundary2 is referenced in text but disclosed as not on origin/optimal-noisy
ok(blk, "bal-pairmeter-boundary2-506" in note, "boundary2 referenced")
ok(blk, "not on `origin/optimal-noisy`" in note, "boundary2 provenance disclosed")

if MUT:
    ok(blk, False, "MUT: block E")


def main() -> None:
    if MUT:
        if BAD:
            print(f"MUTATION: {len(BAD)} failures induced (expected >=1)")
            sys.exit(1)
        print("MUTATION: no failure induced")
        sys.exit(2)

    if BAD:
        for b, what in BAD:
            print(f"FAIL [{b}] {what}")
        print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")


if __name__ == "__main__":
    main()
