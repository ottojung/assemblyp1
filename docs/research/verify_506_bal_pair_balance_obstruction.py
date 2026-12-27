#!/usr/bin/env python3
"""Finite checks for bal-pair-balance-obstruction-506.md (#506, M2).

Standard library only.  Verifies the explicit balanced-pair non-pure J=1
algebraic obstruction witness, the simple-cycle generalization of BAL-OB on
finite instances, the splicing mechanism, and the HIGH-P non-simple-cycle
connection.  No closure claim.
"""
from __future__ import annotations

import os
import re
import sys
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_highp_witness as VHP  # noqa: E402
import verify_506_periodic_run_counts as VPR  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD: list[tuple[str, str]] = []


def ok(blk: str, cond: bool, what: str) -> None:
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


def pairs(s: str):
    h = len(s)
    return [s[i] + s[(i + 1) % h] for i in range(h)]


def pair_counts(s: str):
    return Counter(pairs(s))


def delta_q(S: str, P: str):
    h = len(S)
    p = len(P)
    f = pair_counts(S)
    n = pair_counts(P)
    keys = sorted(set(f) | set(n))
    return {q: p * f.get(q, 0) - n.get(q, 0) * h for q in keys}


def is_rotation(a: str, b: str) -> bool:
    return len(a) == len(b) and b in (a + a)


def is_primitive_cycle(s: str) -> bool:
    h = len(s)
    for d in range(1, h):
        if h % d == 0 and all(s[i] == s[i % d] for i in range(h)):
            return False
    return True


def simple_cycle(P: str) -> bool:
    return len(set(P)) == len(P)


# ---------------------------------------------------------------------------
# Block A: explicit balanced-pair non-pure witness
# ---------------------------------------------------------------------------
blk = "A"
P = "ABAC"
S = "ABABACAC"
h = len(S)
p = len(P)
ok(blk, h == 8 and p == 4, "witness sizes h=8, p=4")
ok(blk, VPR.is_prim(P), "P=ABAC primitive")
ok(blk, VPR.is_prim(S), "S=ABABACAC primitive")
ok(blk, not simple_cycle(P), "P not a simple cycle (A appears twice)")
ok(blk, not is_rotation(S, P * 2), "S not a rotation of P^2")
ok(blk, S != P * 2, "S != P^2")
fS = pair_counts(S)
fP2 = pair_counts(P * 2)
nP = pair_counts(P)
ok(blk, fS == fP2 == Counter({"AB": 2, "BA": 2, "AC": 2, "CA": 2}), "S and P^2 pair counts match")
ok(blk, nP == Counter({"AB": 1, "BA": 1, "AC": 1, "CA": 1}), "P pair counts")
d = delta_q(S, P)
ok(blk, set(d.keys()) == {"AB", "BA", "AC", "CA"}, "delta_q keys")
ok(blk, all(v == 0 for v in d.values()), "all delta_q == 0")
ok(blk, pairs(S) == ["AB", "BA", "AB", "BA", "AC", "CA", "AC", "CA"], "S trace")
ok(blk, pairs(P * 2) == ["AB", "BA", "AC", "CA", "AB", "BA", "AC", "CA"], "P^2 trace")
if MUT:
    ok(blk, is_rotation(S, P * 2), "MUT: S would be rotation of P^2")

# ---------------------------------------------------------------------------
# Block B: simple-cycle generalization (BAL-OB shape) finite instances
# ---------------------------------------------------------------------------
blk = "B"


def is_pure(S: str, P: str) -> bool:
    k = len(S) // len(P)
    return len(S) % len(P) == 0 and is_rotation(S, P * k)


# p=2, P=AC
P2 = "AC"
for k in range(1, 6):
    Sk = P2 * k
    ok(blk, all(v == 0 for v in delta_q(Sk, P2).values()), f"p=2 pure k={k} delta_q==0")
    ok(blk, is_pure(Sk, P2), f"p=2 pure k={k}")
for k in range(1, 6):
    hh = 2 * k
    seen = 0
    for bits in product("AC", repeat=hh):
        Sw = "".join(bits)
        f = pair_counts(Sw)
        if f.get("AA", 0) == 0 and f.get("CC", 0) == 0:
            ok(blk, is_pure(Sw, P2), f"p=2 no-AA/CC implies pure k={k}")
            seen += 1
    ok(blk, seen == 2, f"p=2 exactly 2 alternations k={k}")

# p=3, P=ABC
P3 = "ABC"
for k in range(1, 5):
    Sk = P3 * k
    ok(blk, all(v == 0 for v in delta_q(Sk, P3).values()), f"p=3 pure k={k} delta_q==0")
for k in range(1, 4):
    hh = 3 * k
    for bits in product("ABC", repeat=hh):
        Sw = "".join(bits)
        f = pair_counts(Sw)
        if set(f.keys()).issubset({"AB", "BC", "CA"}):
            ok(blk, is_pure(Sw, P3), f"p=3 only-cycle-pairs implies pure k={k}")

# p=4, P=ABCD
P4 = "ABCD"
for k in range(1, 4):
    Sk = P4 * k
    ok(blk, all(v == 0 for v in delta_q(Sk, P4).values()), f"p=4 pure k={k} delta_q==0")
    ok(blk, is_pure(Sk, P4), f"p=4 pure k={k}")
if MUT:
    ok(blk, is_pure("AACC", "AC"), "MUT: AACC would be pure AC")

# ---------------------------------------------------------------------------
# Block C: splicing mechanism
# ---------------------------------------------------------------------------
blk = "C"
P = "ABAC"
nP = pair_counts(P)
outA = sum(v for q, v in nP.items() if q[0] == "A")
inA = sum(v for q, v in nP.items() if q[1] == "A")
ok(blk, outA == 2 and inA == 2, "A has in/out degree 2 in P")
S_pure = "ABACABAC"
S_splice = "ABABACAC"
ok(blk, pair_counts(S_pure) == pair_counts(S_splice), "pure/splice same pair multiset")
ok(blk, all(v == 0 for v in delta_q(S_pure, P).values()), "pure delta_q==0")
ok(blk, all(v == 0 for v in delta_q(S_splice, P).values()), "splice delta_q==0")
ok(blk, is_rotation(S_pure, P * 2), "pure is P^2")
ok(blk, not is_rotation(S_splice, P * 2), "splice not P^2")
ok(blk, pairs(S_pure) == ["AB", "BA", "AC", "CA", "AB", "BA", "AC", "CA"], "pure trace")
ok(blk, pairs(S_splice) == ["AB", "BA", "AB", "BA", "AC", "CA", "AC", "CA"], "splice trace")
# balanced but non-pure means route D has no signal
ok(blk, delta_q(S_splice, P)["AB"] == 0 and delta_q(S_splice, P)["AC"] == 0, "route D signal zero on splice")
if MUT:
    ok(blk, is_rotation(S_splice, P * 2), "MUT: splice would be pure")

# ---------------------------------------------------------------------------
# Block D: HIGH-P mechanism connection
# ---------------------------------------------------------------------------
blk = "D"
S_hp, P_hp, _base = VHP.make_highp()
ok(blk, len(P_hp) == 300, "HIGH-P |P|=300")
ok(blk, len(S_hp) == 5100, "HIGH-P |S|=5100")
ok(blk, VPR.is_prim(P_hp), "HIGH-P P primitive")
counts = Counter(P_hp)
ok(blk, set(counts.keys()) <= set("ACGT"), "HIGH-P P over ACGT")
ok(blk, len(counts) == 4, "HIGH-P P uses all 4 letters")
ok(blk, min(counts.values()) > 1, "every letter appears >1")
ok(blk, not simple_cycle(P_hp), "HIGH-P P is not a simple cycle")
nP_hp = pair_counts(P_hp)
for letter in "ACGT":
    outd = sum(v for q, v in nP_hp.items() if q[0] == letter)
    ind = sum(v for q, v in nP_hp.items() if q[1] == letter)
    ok(blk, outd == ind, f"HIGH-P in/out degree equal at {letter}")
    ok(blk, outd >= 2, f"HIGH-P out-degree >=2 at {letter}")
# mechanism only: does not construct a balanced non-pure HIGH-P witness
if MUT:
    ok(blk, simple_cycle(P_hp), "MUT: HIGH-P P would be simple cycle")

# ---------------------------------------------------------------------------
# Block E: link targets
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pair-balance-obstruction-506.md")
text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", text)
missing = []
for link in links:
    if link.startswith("http"):
        continue
    target = os.path.normpath(os.path.join(HERE, link))
    if not os.path.exists(target):
        missing.append(link)
ok(blk, os.path.exists(note), "note exists")
ok(blk, not missing, f"missing links: {missing}")
if MUT:
    ok(blk, False, "MUT: links")

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D", "E"]
    if bad_blocks == sorted(expected) and len(BAD) == len(expected):
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (5 blocks: A B C D E)" % N_OK[0])
