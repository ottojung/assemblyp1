#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary17-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary17.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAAAACAAAAAC, P=AAAAAAC (p=7,h=14) is primitive, non-pure,
      and S has the same cyclic r-gram profile as P^(h/p) for r=2,3,4,5,6.
  [B] Fail-closed boundary for r=2,3,4,5,6: all contiguous r-gram deltas are zero
      (all 4^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=6 on this witness.
  [C] r=7=p is not blind: explicit route-A and route-D 7-gram deltas exist,
      some 7-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h: exhaustive channel/start/read
      enumeration for selected r=2,3 cases, plus exhaustive symbol-pair
      unbiasedness identity and exhaustive combinatorial start-window identity
      for r=4,5,6,7.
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

S = "AAAAAAACAAAAAC"
P = "AAAAAAC"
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
ok(blk, H == 14 and PP == 7, "h=14,p=7")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2,3,4,5,6
for r in (2, 3, 4, 5, 6):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 7-gram profile
ok(blk, cyc_counts(S, 7) != cyc_counts(P + P, 7), "different 7-gram profile")
# non-letter-balanced
ok(blk, S.count('A') == 12 and S.count('C') == 2, "non-letter-balanced A=12,C=2")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2,3,4,5,6 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
expected_profiles = {
    2: {"AA": (10, 5), "AC": (2, 1), "CA": (2, 1)},
    3: {"AAA": (8, 4), "AAC": (2, 1), "ACA": (2, 1), "CAA": (2, 1)},
    4: {"AAAA": (6, 3), "AAAC": (2, 1), "AACA": (2, 1), "ACAA": (2, 1), "CAAA": (2, 1)},
    5: {"AAAAA": (4, 2), "AAAAC": (2, 1), "AAACA": (2, 1), "AACAA": (2, 1), "ACAAA": (2, 1), "CAAAA": (2, 1)},
    6: {"AAAAAA": (2, 1), "AAAAAC": (2, 1), "AAAACA": (2, 1), "AAACAA": (2, 1), "AACAAA": (2, 1), "ACAAAA": (2, 1), "CAAAAA": (2, 1)},
}
for r in (2, 3, 4, 5, 6):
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
    q = "AAAAA"
    ok(blk, PP * cyc_counts(S, 5).get(q, 0) - phase_counts(P, 5).get(q, 0) * H != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=7=p is not blind (route-A / route-D exist)
# ---------------------------------------------------------------------------
blk = "C"
r = 7
ds7 = deltas(S, P, r)
expected = {
    "AAAAAAA": (1, 0, 7),
    "AAAAAAC": (1, 1, -7),
    "AAAAACA": (2, 1, 0),
    "AAAACAA": (2, 1, 0),
    "AAACAAA": (2, 1, 0),
    "AACAAAA": (2, 1, 0),
    "ACAAAAA": (2, 1, 0),
    "CAAAAAA": (1, 1, -7),
    "CAAAAAC": (1, 0, 7),
}
# exact values
for q, (fq, nq, dq) in expected.items():
    got = ds7.get(q, (0, 0, 0))
    ok(blk, got == (fq, nq, dq), f"r=7 {q} == {(fq,nq,dq)} got {got}")
# no other occurring 7-grams
for q, (fq, nq, dq) in ds7.items():
    if fq > 0 or nq > 0:
        ok(blk, q in expected, f"r=7 no unexpected occurring 7-gram {q}")
# check all 2^7 7-grams over {A,C}
for q in all_rmers(7, LETTERS):
    if q not in expected:
        fq = cyc_counts(S, 7).get(q, 0)
        nq = phase_counts(P, 7).get(q, 0)
        ok(blk, fq == 0 and nq == 0, f"r=7 absent {q} has zero counts")

routeA = [(q, v) for q, v in expected.items() if v[1] == 0 and v[0] >= 1]
routeD = [(q, v) for q, v in expected.items() if v[1] != 0 and v[2] != 0]
balanced = [(q, v) for q, v in expected.items() if v[2] == 0]
ok(blk, len(routeA) == 2, f"two route-A 7-grams: {routeA}")
ok(blk, len(routeD) == 2, f"two route-D 7-grams: {routeD}")
ok(blk, len(balanced) == 5, f"five balanced 7-grams: {balanced}")

# margin conditions (algebraic/variance conditions, not sample budget)
L13 = 13
m7 = m_r(PP, L13, 7)
ok(blk, m7 == 7, "m_7 == 7 for L=13,p=7")
for q, (fq, nq, dq) in expected.items():
    V = spatial_V(S, q, PP, m7)
    if dq != 0 and nq != 0:
        ok(blk, m7 * V <= dq * dq + 1e-12, f"route-D margin for {q}")
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (H * m7) + 1e-12, f"route-A V bound for {q}")
        ok(blk, dq == PP * fq, f"route-A delta==p*fq for {q}")
    if dq == 0:
        ok(blk, not (nq == 0 and fq >= 1), f"balanced {q} not route-A")
# specific margin values (deterministic)
V_aaaaaaa = spatial_V(S, "AAAAAAA", PP, m7)
V_aaaaaac = spatial_V(S, "AAAAAAC", PP, m7)
V_aaaaaca = spatial_V(S, "AAAAACA", PP, m7)
ok(blk, abs(V_aaaaaaa - 1/196) < 1e-12, f"V(AAAAAAA,L=13)={V_aaaaaaa}")
ok(blk, abs(V_aaaaaac - 1/196) < 1e-12, f"V(AAAAAAC,L=13)={V_aaaaaac}")
ok(blk, abs(V_aaaaaca - 1/343) < 1e-12, f"V(AAAAACA,L=13)={V_aaaaaca}")
if MUT:
    ok(blk, expected["AAAAAAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity
# ---------------------------------------------------------------------------
blk = "D"

def exhaustive_mean(Sword, Pword, r, L, q):
    h = len(Sword); p = len(Pword)
    m = m_r(p, L, r)
    if m <= 0:
        raise ValueError("m_r must be positive")
    fq = cyc_counts(Sword, r).get(q, 0)
    total = 0.0
    allY = list(product(ALL4, repeat=L))
    Mloc = Mchan
    Kloc = K
    for s in range(h):
        x = (Sword + Sword)[s:s + L]
        invh = 1.0 / h
        for Y in allY:
            prob = invh
            for c in range(L):
                prob *= Kloc(Y[c], x[c])
            z = 0.0
            for cpos in range(m):
                gg = 1.0
                for i in range(r):
                    gg *= Mloc(q[i], Y[cpos + i])
                z += gg
            total += prob * z / m
    return total, fq / h

# (i) Exhaustive channel/start/read enumeration for small cases
cases = [
    (2, 8, "AA"),
    (2, 8, "AC"),
    (2, 8, "CC"),
    (3, 9, "AAA"),
    (3, 9, "AAC"),
]
for rcase, Lcase, q in cases:
    got, want = exhaustive_mean(S, P, rcase, Lcase, q)
    ok(blk, abs(got - want) < 1e-10, f"mean identity r={rcase},L={Lcase},q={q}: {got} vs {want}")

# (ii) Exhaustive symbol-pair unbiasedness identity (channel algebra)
for x in ALL4:
    for qsym in ALL4:
        lhs = sum(K(y, x) * Mchan(qsym, y) for y in ALL4)
        rhs = 1.0 if qsym == x else 0.0
        ok(blk, abs(lhs - rhs) < 1e-12, f"unbiasedness x={x},q={qsym}")

# (ii cont.) Exhaustive combinatorial start-window identity for r=4,5,6,7
comb_cases = [
    (4, 10, "AAAA"),
    (4, 10, "AAAC"),
    (4, 10, "CCCC"),
    (5, 11, "AAAAA"),
    (5, 11, "AAACA"),
    (5, 11, "CCCCC"),
    (6, 12, "AAAAAA"),
    (6, 12, "AAAACA"),
    (6, 12, "CCCCCC"),
    (7, 13, "AAAAAAA"),
    (7, 13, "AAAAACA"),
    (7, 13, "CAAAAAC"),
    (7, 13, "CCCCCCC"),
]
for rcase, Lcase, q in comb_cases:
    m = m_r(PP, Lcase, rcase)
    fq = cyc_counts(S, rcase).get(q, 0)
    total = 0.0
    for s in range(H):
        cntq = sum(1 for c in range(m) if (S + S)[s + c:s + c + rcase] == q)
        total += cntq / m
    got = total / H
    want = fq / H
    ok(blk, abs(got - want) < 1e-12, f"comb identity r={rcase},L={Lcase},q={q}: {got} vs {want}")

if MUT:
    ok(blk, abs(exhaustive_mean(S, P, 2, 8, "AA")[0] - 0.12345) < 1e-10, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links and no-closure markers
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary17-506.md")
text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
for ref in [
    "bal-meter-506.md",
    "bal-pairmeter-boundary3-506.md",
    "bal-pairmeter-boundary15-506.md",
    "bal-pairmeter-boundary16-506.md",
    "bal-pair-balance-obstruction-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_bal_pairmeter_boundary17.py",
]:
    ok(blk, ref in text, f"note references {ref}")
    target = os.path.join(HERE, ref)
    ok(blk, os.path.exists(target), f"local target exists: {ref}")
# no closure claim markers
lower = text.lower()
for bad in ["closes milestone 2", "closes m2", "lean-checked proof", "general lower bound"]:
    ok(blk, bad not in lower, f"no closure marker: {bad}")
ok(blk, "No closure claim for milestone 2" in text or "no closure claim" in lower, "has no-closure statement")
ok(blk, "epsilon = 1/20" in text or "epsilon=1/20" in text, "states epsilon=1/20")
if MUT:
    ok(blk, "closes milestone 2" in lower, "MUT: E")

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
print(f"BAL pair-meter boundary17 verifier: {N_OK[0]} checks, {len(BAD)} failures")
for blk, what in BAD:
    print(f"  FAIL [{blk}] {what}")
if MUT:
    caught = len(set(b for b, _ in BAD))
    print(f"MUTATION: {caught} blocks caught" if caught == 5 else f"MUTATION: {caught}/5 blocks caught")
    sys.exit(1 if caught == 5 else 2)
if BAD:
    sys.exit(1)
print("BAL pair-meter boundary17 verifier: PASS")
