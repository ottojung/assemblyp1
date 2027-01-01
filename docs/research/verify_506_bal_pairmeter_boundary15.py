#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary15-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary15.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAACAAAC, P=AAAAC (p=5,h=10) is primitive, non-pure,
      and S has the same cyclic r-gram profile as P^(h/p) for r=2,3,4.
  [B] Fail-closed boundary for r=2,3,4: all contiguous r-gram deltas are zero
      (all 4^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=4 on this witness.
  [C] r=5=p is not blind: explicit route-A and route-D 5-gram deltas exist,
      some 5-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h for selected r,L,q by exhaustive
      enumeration over all starts and all 4^L reads under epsilon=1/20.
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
RHO = 3307 / 3136
RCHAN = 59 / 56

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def Mchan(w, y):
    return (59 / 56) if w == y else (-1 / 56)

S = "AAAAACAAAC"
P = "AAAAC"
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
ok(blk, H == 10 and PP == 5, "h=10,p=5")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2,3,4
for r in (2, 3, 4):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 5-gram profile
ok(blk, cyc_counts(S, 5) != cyc_counts(P + P, 5), "different 5-gram profile")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2,3,4 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
for r in (2, 3, 4):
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
if MUT:
    # pretend r=4 has a cert
    q = "AAAA"
    ok(blk, PP * cyc_counts(S, 4).get(q, 0) - phase_counts(P, 4).get(q, 0) * H != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=5=p is not blind (route-A / route-D exist)
# ---------------------------------------------------------------------------
blk = "C"
r = 5
ds5 = deltas(S, P, r)
expected = {
    "AAAAA": (1, 0, 5),
    "AAAAC": (1, 1, -5),
    "AAACA": (2, 1, 0),
    "AACAA": (2, 1, 0),
    "ACAAA": (2, 1, 0),
    "CAAAA": (1, 1, -5),
    "CAAAC": (1, 0, 5),
}
# exact values
for q, (fq, nq, dq) in expected.items():
    got = ds5.get(q, (0, 0, 0))
    ok(blk, got == (fq, nq, dq), f"r=5 {q} == {(fq,nq,dq)} got {got}")
# no other occurring 5-grams
for q, (fq, nq, dq) in ds5.items():
    if fq > 0 or nq > 0:
        ok(blk, q in expected, f"r=5 no unexpected occurring 5-gram {q}")
# check all 32 5-grams
for q in all_rmers(5, LETTERS):
    if q not in expected:
        fq = cyc_counts(S, 5).get(q, 0)
        nq = phase_counts(P, 5).get(q, 0)
        ok(blk, fq == 0 and nq == 0, f"r=5 absent {q} has zero counts")

routeA = [(q, v) for q, v in expected.items() if v[1] == 0 and v[0] >= 1]
routeD = [(q, v) for q, v in expected.items() if v[1] != 0 and v[2] != 0]
balanced = [(q, v) for q, v in expected.items() if v[2] == 0]
ok(blk, len(routeA) == 2, f"two route-A 5-grams: {routeA}")
ok(blk, len(routeD) == 2, f"two route-D 5-grams: {routeD}")
ok(blk, len(balanced) == 3, f"three balanced 5-grams: {balanced}")

# margin conditions (algebraic/variance conditions, not sample budget)
L9 = 9
m5 = m_r(PP, L9, 5)
ok(blk, m5 == 5, "m_5 == 5 for L=9,p=5")
for q, (fq, nq, dq) in expected.items():
    V = spatial_V(S, q, PP, m5)
    if dq != 0 and nq != 0:
        ok(blk, m5 * V <= dq * dq + 1e-12, f"route-D margin for {q}")
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (H * m5) + 1e-12, f"route-A V bound for {q}")
        ok(blk, dq == PP * fq, f"route-A delta==p*fq for {q}")
    if dq == 0:
        # balanced: no route D, no route A unless absent-from-P present
        ok(blk, not (nq == 0 and fq >= 1), f"balanced {q} not route-A")
# specific margin values (deterministic)
V_aaaaa = spatial_V(S, "AAAAA", PP, m5)
V_aaaac = spatial_V(S, "AAAAC", PP, m5)
V_aaaca = spatial_V(S, "AAACA", PP, m5)
ok(blk, abs(V_aaaaa - 0.01) < 1e-9, f"V(AAAAA,L=9)={V_aaaaa}")
ok(blk, abs(V_aaaac - 0.01) < 1e-9, f"V(AAAAC,L=9)={V_aaaac}")
ok(blk, abs(V_aaaca - 0.008) < 1e-9, f"V(AAACA,L=9)={V_aaaca}")
if MUT:
    ok(blk, expected["AAAAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity by exhaustive channel enumeration
# ---------------------------------------------------------------------------
blk = "D"

def exhaustive_mean(Sword, Pword, r, L, q):
    h = len(Sword); p = len(Pword)
    m = m_r(p, L, r)
    if m <= 0:
        raise ValueError("m_r must be positive")
    fq = cyc_counts(Sword, r).get(q, 0)
    # enumerate all reads
    total = 0.0
    allY = list(product(ALL4, repeat=L))
    for s in range(h):
        x = (Sword + Sword)[s:s + L]
        for Y in allY:
            prob = 1.0 / h
            for c in range(L):
                prob *= K(Y[c], x[c])
            z = 0.0
            for cpos in range(m):
                g = 1.0
                for i in range(r):
                    g *= Mchan(q[i], Y[cpos + i])
                z += g
            z /= m
            total += prob * z
    return total, fq / h

# selected cases: small L so exhaustive is cheap
cases = [
    (2, 6, "AA"),
    (2, 6, "AC"),
    (3, 7, "AAA"),
    (3, 7, "AAC"),
    (4, 8, "AAAA"),
    (4, 8, "AAAC"),
    (5, 9, "AAAAA"),
    (5, 9, "AAACA"),
]
for r, L, q in cases:
    mean, target = exhaustive_mean(S, P, r, L, q)
    ok(blk, abs(mean - target) < 1e-9, f"mean identity r={r} L={L} q={q}: {mean} vs {target}")
# also check a zero-count case
mean0, target0 = exhaustive_mean(S, P, 2, 6, "CC")
ok(blk, abs(mean0 - target0) < 1e-9 and abs(target0) < 1e-12, f"mean identity zero case CC: {mean0}")
if MUT:
    mean_bad, _ = exhaustive_mean(S, P, 2, 6, "AA")
    ok(blk, abs(mean_bad - 0.12345) < 1e-9, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links and no-closure markers
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary15-506.md")
text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
for ref in [
    "bal-meter-506.md",
    "bal-pairmeter-boundary3-506.md",
    "bal-pair-balance-obstruction-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_bal_pairmeter_boundary15.py",
]:
    ok(blk, ref in text, f"note references {ref}")
    # local target exists (for md/py files in docs/research)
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
print(f"BAL pair-meter boundary15 verifier: {N_OK[0]} checks, {len(BAD)} failures")
for blk, what in BAD:
    print(f"  FAIL [{blk}] {what}")
if MUT:
    caught = len(BAD)
    print(f"MUTATION: {caught} blocks caught" if caught == 5 else f"MUTATION: {caught}/5 blocks caught")
    # In mutate mode, failing checks are expected (we injected failures).
    # Exit 1 to indicate mutation mode was exercised; the caller expects exit 1 when caught.
    sys.exit(1 if caught == 5 else 2)
if BAD:
    sys.exit(1)
print("BAL pair-meter boundary15 verifier: PASS")
