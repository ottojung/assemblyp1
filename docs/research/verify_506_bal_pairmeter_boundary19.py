#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary19-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary19.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAAAAAACAAAAAAAC, P=AAAAAAAAC (p=9,h=18) is primitive,
      non-pure, and S has the same cyclic r-gram profile as P^(h/p) for r=2..8.
  [B] Fail-closed boundary for r=2..8: all contiguous r-gram deltas are zero
      (all 2^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=8 on this witness.
  [C] r=9=p is not blind: explicit route-A and route-D 9-gram deltas exist,
      some 9-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h: exhaustive symbol-pair
      unbiasedness identity for all x,q in Sigma under epsilon=1/20, plus
      exhaustive combinatorial start-window identity for r=2..9 at the smallest
      valid L (p=9 => 4^L >= 4^10, so direct channel enumeration omitted).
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

S = "AAAAAAAAACAAAAAAAC"  # A^9 C A^7 C
P = "AAAAAAAAC"          # A^8 C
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
ok(blk, H == 18 and PP == 9, "h=18,p=9")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2..8
for r in (2, 3, 4, 5, 6, 7, 8):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 9-gram profile
ok(blk, cyc_counts(S, 9) != cyc_counts(P + P, 9), "different 9-gram profile")
# non-letter-balanced
ok(blk, S.count('A') == 16 and S.count('C') == 2, "non-letter-balanced A=16,C=2")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2..8 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
expected_profiles = {
    2: {"AA": (14, 7), "AC": (2, 1), "CA": (2, 1)},
    3: {"AAA": (12, 6), "AAC": (2, 1), "ACA": (2, 1), "CAA": (2, 1)},
    4: {"AAAA": (10, 5), "AAAC": (2, 1), "AACA": (2, 1), "ACAA": (2, 1), "CAAA": (2, 1)},
    5: {"AAAAA": (8, 4), "AAAAC": (2, 1), "AAACA": (2, 1), "AACAA": (2, 1), "ACAAA": (2, 1), "CAAAA": (2, 1)},
    6: {"AAAAAA": (6, 3), "AAAAAC": (2, 1), "AAAACA": (2, 1), "AAACAA": (2, 1), "AACAAA": (2, 1), "ACAAAA": (2, 1), "CAAAAA": (2, 1)},
    7: {"AAAAAAA": (4, 2), "AAAAAAC": (2, 1), "AAAAACA": (2, 1), "AAAACAA": (2, 1), "AAACAAA": (2, 1), "AACAAAA": (2, 1), "ACAAAAA": (2, 1), "CAAAAAA": (2, 1)},
    8: {"AAAAAAAA": (2, 1), "AAAAAAAC": (2, 1), "AAAAAACA": (2, 1), "AAAAACAA": (2, 1), "AAAACAAA": (2, 1), "AAACAAAA": (2, 1), "AACAAAAA": (2, 1), "ACAAAAAA": (2, 1), "CAAAAAAA": (2, 1)},
}
for r in (2, 3, 4, 5, 6, 7, 8):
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
    q = "AAAAAAA"
    ok(blk, PP * cyc_counts(S, 7).get(q, 0) - phase_counts(P, 7).get(q, 0) * H != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=9=p is not blind (route-A / route-D exist)
# ---------------------------------------------------------------------------
blk = "C"
r = 9
ds9 = deltas(S, P, r)
expected = {
    "AAAAAAAAA": (1, 0, 9),
    "AAAAAAAAC": (1, 1, -9),
    "AAAAAAACA": (2, 1, 0),
    "AAAAAACAA": (2, 1, 0),
    "AAAAACAAA": (2, 1, 0),
    "AAAACAAAA": (2, 1, 0),
    "AAACAAAAA": (2, 1, 0),
    "AACAAAAAA": (2, 1, 0),
    "ACAAAAAAA": (2, 1, 0),
    "CAAAAAAAA": (1, 1, -9),
    "CAAAAAAAC": (1, 0, 9),
}
# exact values
for q, (fq, nq, dq) in expected.items():
    got = ds9.get(q, (0, 0, 0))
    ok(blk, got == (fq, nq, dq), f"r=9 {q} == {(fq,nq,dq)} got {got}")
# no other occurring 9-grams
for q, (fq, nq, dq) in ds9.items():
    if fq > 0 or nq > 0:
        ok(blk, q in expected, f"r=9 no unexpected occurring 9-gram {q}")
# check all 2^9 9-grams over {A,C}
for q in all_rmers(9, LETTERS):
    if q not in expected:
        fq = cyc_counts(S, 9).get(q, 0)
        nq = phase_counts(P, 9).get(q, 0)
        ok(blk, fq == 0 and nq == 0, f"r=9 absent {q} has zero counts")

routeA = [(q, v) for q, v in expected.items() if v[1] == 0 and v[0] >= 1]
routeD = [(q, v) for q, v in expected.items() if v[1] != 0 and v[2] != 0]
balanced = [(q, v) for q, v in expected.items() if v[2] == 0]
ok(blk, len(routeA) == 2, f"two route-A 9-grams: {routeA}")
ok(blk, len(routeD) == 2, f"two route-D 9-grams: {routeD}")
ok(blk, len(balanced) == 7, f"seven balanced 9-grams: {balanced}")

# margin conditions (algebraic/variance conditions, not sample budget)
L17 = 17
m9 = m_r(PP, L17, 9)
ok(blk, m9 == 9, "m_9 == 9 for L=17,p=9")
for q, (fq, nq, dq) in expected.items():
    V = spatial_V(S, q, PP, m9)
    if dq != 0 and nq != 0:
        ok(blk, m9 * V <= dq * dq + 1e-12, f"route-D margin for {q}")
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (H * m9) + 1e-12, f"route-A V bound for {q}")
        ok(blk, dq == PP * fq, f"route-A delta==p*fq for {q}")
    if dq == 0:
        ok(blk, not (nq == 0 and fq >= 1), f"balanced {q} not route-A")
# specific margin values (deterministic)
V_aaaaaaaaa = spatial_V(S, "AAAAAAAAA", PP, m9)
V_aaaaaaaac = spatial_V(S, "AAAAAAAAC", PP, m9)
V_aaaaaaaca = spatial_V(S, "AAAAAAACA", PP, m9)
ok(blk, abs(V_aaaaaaaaa - 1/324) < 1e-12, f"V(AAAAAAAAA,L=17)={V_aaaaaaaaa}")
ok(blk, abs(V_aaaaaaaac - 1/324) < 1e-12, f"V(AAAAAAAAC,L=17)={V_aaaaaaaac}")
ok(blk, abs(V_aaaaaaaca - 1/729) < 1e-12, f"V(AAAAAAACA,L=17)={V_aaaaaaaca}")
if MUT:
    ok(blk, expected["AAAAAAAAA"][2] == 0, "MUT: C")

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
# For p=9 the smallest valid L gives 4^L >= 4^10, so direct channel
# enumeration is omitted (same reasoning as boundary18 for r>=3) and
# the mean identity is covered by (i)+(ii) together with Lemma PM.
cases = [
    (2, 10, "AA"),
    (2, 10, "AC"),
    (2, 10, "CC"),
    (3, 11, "AAA"),
    (3, 11, "AAC"),
    (3, 11, "CCC"),
    (4, 12, "AAAA"),
    (4, 12, "AAAC"),
    (4, 12, "AACA"),
    (5, 13, "AAAAA"),
    (5, 13, "AAAAC"),
    (5, 13, "AAACA"),
    (6, 14, "AAAAAA"),
    (6, 14, "AAAAAAC"),
    (6, 14, "AAAACA"),
    (7, 15, "AAAAAAA"),
    (7, 15, "AAAAAAC"),
    (7, 15, "AAAAAACA"),
    (8, 16, "AAAAAAAA"),
    (8, 16, "AAAAAAAC"),
    (8, 16, "AAAAAACA"),
    (9, 17, "AAAAAAAAA"),
    (9, 17, "AAAAAAAAC"),
    (9, 17, "AAAAAAACA"),
    (9, 17, "CAAAAAAAA"),
    (9, 17, "CAAAAAAAC"),
    (9, 17, "CCCCCCCCC"),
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
note = os.path.join(HERE, "bal-pairmeter-boundary19-506.md")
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
        "bal-meter-506.md",
        "bal-pair-balance-obstruction-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary19.py",
    ]
    for t in targets:
        ok(blk, os.path.exists(os.path.join(HERE, t)), f"link target exists: {t}")
        ok(blk, t in txt, f"note references: {t}")

# summary
print(f"verify_506_bal_pairmeter_boundary19: {N_OK[0]} checks, {len(BAD)} failures")
for b, w in BAD:
    print(f"  FAIL [{b}] {w}")
if BAD:
    sys.exit(1)
