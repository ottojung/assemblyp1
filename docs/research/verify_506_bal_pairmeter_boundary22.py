#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary22-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary22.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAAAAAAAAACAAAAAAAAAAC, P=AAAAAAAAAAAC (p=12,h=24) is
      primitive, non-pure, and S has the same cyclic r-gram profile as P^(h/p)
      for r=2..11 but not for r=12.
  [B] Fail-closed boundary for r=2..11: all contiguous r-gram deltas are zero
      (all 2^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=11 on this witness.
  [C] r=12=p is not blind: explicit route-A and route-D 12-gram deltas exist,
      some 12-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h: exhaustive symbol-pair
      unbiasedness identity for all x,q in Sigma under epsilon=1/20, plus
      exhaustive combinatorial start-window identity for r=2..12 at the smallest
      valid L (p=12 => 4^L >= 4^13, so direct channel enumeration omitted).
  [E] Local link targets of the note resolve; no closure claim markers.

No closure claim, no milestone claim, no Lean claim, no label upgrades.

Mutations: --mutate makes one block fail and exits 1.
"""
import os
import sys
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))

LETTERS = "AC"
ALL4 = "ACGT"
RCHAN = 59 / 56

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def Mchan(w, y):
    return (59 / 56) if w == y else (-1 / 56)

S = "AAAAAAAAAAAACAAAAAAAAAAC"  # A^12 C A^10 C
P = "AAAAAAAAAAAC"              # A^11 C
H = len(S)
PP = len(P)

def is_prim(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True

def rotations(s):
    return {s[i:] + s[:i] for i in range(len(s))}

def cyc_counts(word, r):
    n = len(word)
    return Counter((word + word)[i:i + r] for i in range(n))

def all_rmers(r, alphabet=LETTERS):
    return [''.join(t) for t in product(alphabet, repeat=r)]

def phase_counts(Pword, r):
    p = len(Pword)
    Pinf = Pword * ((p + r) // p + 2)
    return Counter(Pinf[phi:phi + r] for phi in range(p))

def deltas(Sword, Pword, r):
    h = len(Sword); p = len(Pword)
    fs = cyc_counts(Sword, r)
    np = phase_counts(Pword, r)
    keys = sorted(set(fs) | set(np))
    out = {}
    for q in keys:
        fq = fs.get(q, 0); nq = np.get(q, 0)
        out[q] = (fq, nq, p * fq - nq * h)
    return out

def m_r(p, L, r):
    return p * ((L - r + 1) // p)

def spatial_V(Sword, q, p, m):
    h = len(Sword); r = len(q)
    f = cyc_counts(Sword, r).get(q, 0)
    total = 0.0
    for s in range(h):
        cntq = sum(1 for c in range(m) if (Sword + Sword)[s + c:s + c + r] == q)
        d = cntq / m - f / h
        total += d * d
    return total / h

# ---------------------------------------------------------------------------
# [A] Witness structure
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, H == 24 and PP == 12, "h=24,p=12")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2..11
for r in range(2, 12):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 12-gram profile
ok(blk, cyc_counts(S, 12) != cyc_counts(P + P, 12), "different 12-gram profile")
# non-letter-balanced
ok(blk, S.count('A') == 22 and S.count('C') == 2, "non-letter-balanced A=22,C=2")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2..11 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
expected_profiles = {
    2: {"AA": (20, 10), "AC": (2, 1), "CA": (2, 1)},
    3: {"AAA": (18, 9), "AAC": (2, 1), "ACA": (2, 1), "CAA": (2, 1)},
    4: {"AAAA": (16, 8), "AAAC": (2, 1), "AACA": (2, 1), "ACAA": (2, 1), "CAAA": (2, 1)},
    5: {"AAAAA": (14, 7), "AAAAC": (2, 1), "AAACA": (2, 1), "AACAA": (2, 1), "ACAAA": (2, 1), "CAAAA": (2, 1)},
    6: {"AAAAAA": (12, 6), "AAAAAC": (2, 1), "AAAACA": (2, 1), "AAACAA": (2, 1), "AACAAA": (2, 1), "ACAAAA": (2, 1), "CAAAAA": (2, 1)},
    7: {"AAAAAAA": (10, 5), "AAAAAAC": (2, 1), "AAAAACA": (2, 1), "AAAACAA": (2, 1), "AAACAAA": (2, 1), "AACAAAA": (2, 1), "ACAAAAA": (2, 1), "CAAAAAA": (2, 1)},
    8: {"AAAAAAAA": (8, 4), "AAAAAAAC": (2, 1), "AAAAAACA": (2, 1), "AAAAACAA": (2, 1), "AAAACAAA": (2, 1), "AAACAAAA": (2, 1), "AACAAAAA": (2, 1), "ACAAAAAA": (2, 1), "CAAAAAAA": (2, 1)},
    9: {"AAAAAAAAA": (6, 3), "AAAAAAAAC": (2, 1), "AAAAAAACA": (2, 1), "AAAAAACAA": (2, 1), "AAAAACAAA": (2, 1), "AAAACAAAA": (2, 1), "AAACAAAAA": (2, 1), "AACAAAAAA": (2, 1), "ACAAAAAAA": (2, 1), "CAAAAAAAA": (2, 1)},
    10: {"AAAAAAAAAA": (4, 2), "AAAAAAAAAC": (2, 1), "AAAAAAAACA": (2, 1), "AAAAAAACAA": (2, 1), "AAAAAACAAA": (2, 1), "AAAAACAAAA": (2, 1), "AAAACAAAAA": (2, 1), "AAACAAAAAA": (2, 1), "AACAAAAAAA": (2, 1), "ACAAAAAAAA": (2, 1), "CAAAAAAAAA": (2, 1)},
    11: {"AAAAAAAAAAA": (2, 1), "AAAAAAAAAAC": (2, 1), "AAAAAAAAACA": (2, 1), "AAAAAAAACAA": (2, 1), "AAAAAAACAAA": (2, 1), "AAAAAACAAAA": (2, 1), "AAAAACAAAAA": (2, 1), "AAAACAAAAAA": (2, 1), "AAACAAAAAAA": (2, 1), "AACAAAAAAAA": (2, 1), "ACAAAAAAAAA": (2, 1), "CAAAAAAAAAA": (2, 1)},
}
for r in range(2, 12):
    ds = deltas(S, P, r)
    # every occurring r-gram has delta 0
    for q, (fq, nq, dq) in ds.items():
        ok(blk, dq == 0, f"r={r} delta {q} == 0 (fq={fq},nq={nq})")
        ok(blk, PP * fq == nq * H, f"r={r} profile identity {q}")
    # check all 2^r possible r-grams over {A,C}
    for q in all_rmers(r, LETTERS):
        fq = cyc_counts(S, r).get(q, 0)
        nq = phase_counts(P, r).get(q, 0)
        dq = PP * fq - nq * H
        ok(blk, dq == 0, f"r={r} all-grams delta zero for {q}")
        # route-A impossible when delta zero
        if nq == 0 and fq >= 1:
            ok(blk, False, f"r={r} unexpected route-A {q}")
    # no route-D / route-A certificate
    certs = [q for q in all_rmers(r, LETTERS) if PP * cyc_counts(S, r).get(q, 0) - phase_counts(P, r).get(q, 0) * H != 0]
    ok(blk, certs == [], f"r={r} no cert r-grams")
    # pinned occurring profile
    prof = expected_profiles[r]
    fs = cyc_counts(S, r); np = phase_counts(P, r)
    occ = {q: (fs.get(q, 0), np.get(q, 0)) for q in sorted(set(fs) | set(np)) if fs.get(q, 0) > 0 or np.get(q, 0) > 0}
    ok(blk, occ == prof, f"r={r} occurring profile pinned")
if MUT:
    q = "AAAAAAAAAAA"
    ok(blk, PP * cyc_counts(S, 11).get(q, 0) - phase_counts(P, 11).get(q, 0) * H != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=12=p is not blind (route-A / route-D exist)
# ---------------------------------------------------------------------------
blk = "C"
r = 12
ds12 = deltas(S, P, r)
expected = {
    "AAAAAAAAAAAA": (1, 0, 12),
    "AAAAAAAAAAAC": (1, 1, -12),
    "AAAAAAAAAACA": (2, 1, 0),
    "AAAAAAAAACAA": (2, 1, 0),
    "AAAAAAAACAAA": (2, 1, 0),
    "AAAAAAACAAAA": (2, 1, 0),
    "AAAAAACAAAAA": (2, 1, 0),
    "AAAAACAAAAAA": (2, 1, 0),
    "AAAACAAAAAAA": (2, 1, 0),
    "AAACAAAAAAAA": (2, 1, 0),
    "AACAAAAAAAAA": (2, 1, 0),
    "ACAAAAAAAAAA": (2, 1, 0),
    "CAAAAAAAAAAA": (1, 1, -12),
    "CAAAAAAAAAAC": (1, 0, 12),
}
# exact values
for q, (fq, nq, dq) in expected.items():
    got = ds12.get(q, (0, 0, 0))
    ok(blk, got == (fq, nq, dq), f"r=12 {q} == {(fq,nq,dq)} got {got}")
# no other occurring 12-grams
for q, (fq, nq, dq) in ds12.items():
    if fq > 0 or nq > 0:
        ok(blk, q in expected, f"r=12 no unexpected occurring 12-gram {q}")
# check all 2^12 12-grams over {A,C}
for q in all_rmers(12, LETTERS):
    if q not in expected:
        fq = cyc_counts(S, 12).get(q, 0)
        nq = phase_counts(P, 12).get(q, 0)
        ok(blk, fq == 0 and nq == 0, f"r=12 absent {q} has zero counts")

routeA = [(q, v) for q, v in expected.items() if v[1] == 0 and v[0] >= 1]
routeD = [(q, v) for q, v in expected.items() if v[1] != 0 and v[2] != 0]
balanced = [(q, v) for q, v in expected.items() if v[2] == 0]
ok(blk, len(routeA) == 2, f"two route-A 12-grams: {routeA}")
ok(blk, len(routeD) == 2, f"two route-D 12-grams: {routeD}")
ok(blk, len(balanced) == 10, f"ten balanced 12-grams: {balanced}")

# margin conditions (algebraic/variance conditions, not sample budget)
L23 = 23
m12 = m_r(PP, L23, 12)
ok(blk, m12 == 12, "m_12 == 12 for L=23,p=12")
for q, (fq, nq, dq) in expected.items():
    V = spatial_V(S, q, PP, m12)
    if dq != 0 and nq != 0:
        ok(blk, m12 * V <= dq * dq + 1e-12, f"route-D margin for {q}")
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (H * m12) + 1e-12, f"route-A V bound for {q}")
        ok(blk, dq == PP * fq, f"route-A delta==p*fq for {q}")
    if dq == 0:
        ok(blk, not (nq == 0 and fq >= 1), f"balanced {q} not route-A")
# specific margin values (deterministic)
V_aaaaaaaaaaaa = spatial_V(S, "AAAAAAAAAAAA", PP, m12)
V_aaaaaaaaaaac = spatial_V(S, "AAAAAAAAAAAC", PP, m12)
V_aaaaaaaaaaca = spatial_V(S, "AAAAAAAAAACA", PP, m12)
ok(blk, abs(V_aaaaaaaaaaaa - 1/576) < 1e-12, f"V(AAAAAAAAAAAA,L=23)={V_aaaaaaaaaaaa}")
ok(blk, abs(V_aaaaaaaaaaac - 1/576) < 1e-12, f"V(AAAAAAAAAAAC,L=23)={V_aaaaaaaaaaac}")
ok(blk, abs(V_aaaaaaaaaaca - 1/1728) < 1e-12, f"V(AAAAAAAAAACA,L=23)={V_aaaaaaaaaaca}")
if MUT:
    ok(blk, expected["AAAAAAAAAAAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity
# ---------------------------------------------------------------------------
blk = "D"

# (i) Exhaustive symbol-pair unbiasedness identity:
# sum_{y in Sigma} K(y|x) M(q|y) = 1[q==x] for all x,q in Sigma.
for x in ALL4:
    for q in ALL4:
        s = sum(K(y, x) * Mchan(q, y) for y in ALL4)
        target = 1.0 if q == x else 0.0
        ok(blk, abs(s - target) < 1e-12, f"unbiasedness x={x} q={q} sum={s}")

# (ii) Exhaustive combinatorial start-window identity:
# (1/h) sum_s (1/m_r) sum_{c<m_r} 1[(S^inf)[s+c,s+c+r)==q] = f_q/h
# For p=12 the smallest valid L gives 4^L >= 4^13, so direct channel
# enumeration is omitted (same reasoning as boundary18 for r>=3) and
# the mean identity is covered by (i)+(ii) together with Lemma PM.
cases = [
    (2, 13, "AA"),
    (2, 13, "AC"),
    (2, 13, "CC"),
    (3, 14, "AAA"),
    (3, 14, "AAC"),
    (3, 14, "CCC"),
    (4, 15, "AAAA"),
    (4, 15, "AAAC"),
    (4, 15, "AACA"),
    (5, 16, "AAAAA"),
    (5, 16, "AAAAC"),
    (5, 16, "AAACA"),
    (6, 17, "AAAAAA"),
    (6, 17, "AAAAAAC"),
    (6, 17, "AAAACA"),
    (7, 18, "AAAAAAA"),
    (7, 18, "AAAAAAC"),
    (7, 18, "AAAAAACA"),
    (8, 19, "AAAAAAAA"),
    (8, 19, "AAAAAAAC"),
    (8, 19, "AAAAAACA"),
    (9, 20, "AAAAAAAAA"),
    (9, 20, "AAAAAAAAAC"),
    (9, 20, "AAAAAAAACA"),
    (10, 21, "AAAAAAAAAA"),
    (10, 21, "AAAAAAAAAC"),
    (10, 21, "AAAAAAAACA"),
    (11, 22, "AAAAAAAAAAA"),
    (11, 22, "AAAAAAAAAAC"),
    (11, 22, "AAAAAAAAAACA"),
    (12, 23, "AAAAAAAAAAAA"),
    (12, 23, "AAAAAAAAAAAC"),
    (12, 23, "AAAAAAAAAACA"),
    (12, 23, "CAAAAAAAAAAA"),
    (12, 23, "CAAAAAAAAAAC"),
    (12, 23, "CCCCCCCCCCCC"),
]
for r, L, q in cases:
    m = m_r(PP, L, r)
    ok(blk, m > 0, f"m_r positive r={r},L={L}")
    fq = cyc_counts(S, r).get(q, 0)
    # combinatorial identity
    total = 0.0
    for s in range(H):
        cntq = sum(1 for c in range(m) if (S + S)[s + c:s + c + r] == q)
        total += cntq / m
    lhs = total / H
    ok(blk, abs(lhs - fq / H) < 1e-12, f"comb identity r={r},L={L},q={q}: {lhs} vs {fq/H}")
if MUT:
    # break unbiasedness
    s = sum(K(y, "A") * Mchan("A", y) for y in ALL4)
    ok(blk, abs(s - 0.0) < 1e-12, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links and no-closure markers
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary22-506.md")
ok(blk, os.path.exists(note), "note exists")
if os.path.exists(note):
    txt = open(note, encoding="utf-8").read()
    for marker in [
        "No closure claim for milestone 2",
        "No Lean proof",
        "not a budget-feasible M2 certificate",
        "fail-closed obstruction",
    ]:
        ok(blk, marker in txt, f"marker: {marker}")
    # local links
    targets = [
        "bal-pairmeter-boundary3-506.md",
        "bal-pairmeter-boundary15-506.md",
        "bal-pairmeter-boundary16-506.md",
        "bal-pairmeter-boundary17-506.md",
        "bal-pairmeter-boundary18-506.md",
        "bal-pairmeter-boundary19-506.md",
        "bal-pairmeter-boundary20-506.md",
        "bal-pairmeter-boundary21-506.md",
        "bal-meter-506.md",
        "bal-pair-balance-obstruction-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary22.py",
    ]
    for t in targets:
        ok(blk, os.path.exists(os.path.join(HERE, t)), f"link target exists: {t}")
        ok(blk, t in txt, f"link mentioned in note: {t}")
if MUT:
    ok(blk, False, "MUT: E")

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
if BAD:
    for blk, what in BAD:
        print(f"FAIL [{blk}] {what}")
    print(f"FAILED: {len(BAD)} failures out of {N_OK[0]} checks")
    sys.exit(1)
else:
    print(f"OK: {N_OK[0]} checks passed (A-E)")
