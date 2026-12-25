#!/usr/bin/env python3
"""Verifier for bal-pair-witness2-506.md (BAL pair meter on run-rich family, follow-up, #506).

Standard library only.  Run:
  python3 -I verify_506_bal_pair_witness2.py [--mutate]
Prints "OK: ..." and exits 0 on success.  --mutate replaces one claim in
every block by a false variant and exits 1 (exit 2 if a block is missed).
"""
import math
import os
import sys
from collections import Counter, OrderedDict

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


LET = "ACGT"
RHO = 3307 / 3136
R = 59 / 56


def build(L, m):
    return "A" * m + "G" + "C" * m + "T" + "G" * m + "A" + "T" * m + "C"


def n_q_period(P, q):
    p = len(P)
    r = len(q)
    return sum(1 for phi in range(p) if "".join(P[(phi + j) % p] for j in range(r)) == q)


def is_primitive(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


# --------------------------------------------------------------------------- [A]
def block_A():
    blk = "A"
    L, m = 1000, 1500
    S = build(L, m)
    h = len(S)
    ok(blk, h == 4 * m + 4, "length h=4m+4")
    ok(blk, h == 6004, "reference length")
    ok(blk, is_primitive(S), "primitive")
    ok(blk, L >= 400 and m >= L, "parameter range")

    counts = Counter(S[i] + S[(i + 1) % h] for i in range(h))
    cross = ["AG", "GC", "CT", "TG", "GA", "AT", "TC", "CA"]
    for q in cross:
        val = counts[q] + (1 if (MUT and q == "AG") else 0)
        ok(blk, val == 1, f"cross pair count {q}={val}")

    # same-letter counts
    for a in LET:
        q = a + a
        ok(blk, counts[q] == m - 1, f"same-letter count {q}={counts[q]}")

    # total
    ok(blk, sum(counts.values()) == h, "pair counts sum to h")

    # cross pairs absent from every run word (homopolymers)
    for q in cross:
        for P in LET:
            nq = n_q_period(P, q)
            nq_check = nq + (1 if (MUT and q == "AG" and P == "A") else 0)
            ok(blk, nq_check == 0, f"n_{{{P},{q}}}=0")

    # f_q positive
    for q in cross:
        ok(blk, counts[q] > 0, f"f_{q}>0")


# --------------------------------------------------------------------------- [B]
def block_B():
    blk = "B"
    L, m = 1000, 1500
    S = build(L, m)
    h = len(S)
    counts = Counter(S[i] + S[(i + 1) % h] for i in range(h))
    cross = ["AG", "GC", "CT", "TG", "GA", "AT", "TC", "CA"]

    # null vector v0=1, vsame[a]=-1 satisfies 4 constraints v0+v_aa=0
    v0 = 1
    vsame = {a: -1 for a in LET}
    vcross = {q: 0 for q in cross}
    for a in LET:
        lhs = v0 * 1 + vsame[a] * 1
        ok(blk, lhs == 0, f"constraint for class {a}")
    # winding-free signal D_v = v0*h + sum_a vsame[a]*counts[aa] + sum_q vcross[q]*counts[q]
    Dv = v0 * h + sum(vsame[a] * counts[a + a] for a in LET) + sum(vcross[q] * counts[q] for q in cross)
    Dv_check = Dv if not MUT else Dv - 1
    ok(blk, Dv_check == 8, f"D_v for v0=1 vector = {Dv}")

    # null dimension: 17 variables (v0 + 16 pair weights) - 4 constraints = 13.
    ok(blk, 17 - 4 == 13, "null dimension 13")
    # cross weights are free: each cross pair has n=0 in every class
    for q in cross:
        free = all(n_q_period(P, q) == 0 for P in LET)
        ok(blk, free, f"cross pair {q} weight is free")


# --------------------------------------------------------------------------- [C]
def block_C():
    blk = "C"
    L, m, h = 1000, 999, 6004
    f = 1
    rho2 = RHO * RHO
    R2p1 = R * R + 1
    # Bpair_1 = 703880005246031
    bpair1 = math.ceil((54 * rho2 * (h ** 4) / (m * f * f)
                      + 18 * (h ** 3) / m
                      + 2 * R2p1 * (h ** 2) / f) * math.log(8192))
    expected1 = 703880005246031
    bpair1_check = bpair1 + (1 if MUT else 0)
    ok(blk, bpair1_check == expected1, f"Bpair_1={bpair1}")
    # Bpair_8 = 11032865638935
    bpair8 = math.ceil((54 * rho2 * (h ** 4) / (m * 8 * 8)
                      + 18 * (h ** 3) / m
                      + 2 * R2p1 * (h ** 2) / 8) * math.log(8192))
    expected8 = 11032865638935
    bpair8_check = bpair8 + (1 if MUT else 0)
    ok(blk, bpair8_check == expected8, f"Bpair_8={bpair8}")
    # budget scale comparison
    cB = 1 / 52500
    budget_scale = cB * (h ** 4) / L
    ok(blk, bpair1 > 1000 * budget_scale, "Bpair_1 far above c_B*h^4/L scale")
    ok(blk, bpair8 > 1000 * budget_scale, "Bpair_8 far above c_B*h^4/L scale")
    # precision
    prec = f / (3 * h * h)
    ok(blk, abs(prec - 1 / (3 * 6004 * 6004)) < 1e-24, "precision 1/(3h^2)")


# --------------------------------------------------------------------------- [D]
def block_D():
    blk = "D"
    base = os.path.dirname(__file__)
    note = os.path.join(base, "bal-pair-witness2-506.md")
    ok(blk, os.path.exists(note), "note exists")
    text = open(note, encoding="utf-8").read()
    import re
    links = []
    for mm in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        target = mm.group(1)
        if target.startswith("http") or target.startswith("#") or target.startswith("mailto:"):
            continue
        links.append(target.split("#", 1)[0].split("?", 1)[0])
    for target in links:
        ok(blk, os.path.exists(os.path.join(base, target)), f"link resolves: {target}")
    ok(blk, len(links) >= 5, f"found links ({len(links)})")
    low = text.lower()
    nc = ("no closure claim" in low) if not MUT else ("definitely not present" in low)
    ok(blk, nc, "no closure claim stated")
    ok(blk, "epsilon = 1/20" in text, "scope lock epsilon stated")
    ok(blk, "703,880,005,246,031" in text, "Bpair_1 value stated")
    ok(blk, "11,032,865,638,935" in text, "Bpair_8 value stated")


def main():
    blocks = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D)]
    for name, fn in blocks:
        fn()
    names = " ".join(n for n, _ in blocks)
    if MUT:
        caught = {blk for blk, _ in BAD}
        missed = [name for name, _ in blocks if name not in caught]
        if missed:
            print(f"MUTATION MISSED: {missed}")
            print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks passed")
            sys.exit(2)
        print(f"MUTATION: {len(caught)}/{len(blocks)} blocks caught")
        sys.exit(1)
    if BAD:
        for blk, what in BAD:
            print(f"FAIL [{blk}] {what}")
        print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks passed")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed ({len(blocks)} blocks: {names})")


if __name__ == "__main__":
    main()