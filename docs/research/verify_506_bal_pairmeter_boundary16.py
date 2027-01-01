#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary16-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary16.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAAACAAAAC, P=AAAAAC (p=6,h=12) is primitive, non-pure,
      and S has the same cyclic r-gram profile as P^(h/p) for r=2,3,4,5.
  [B] Fail-closed boundary for r=2,3,4,5: all contiguous r-gram deltas are zero
      (all 4^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=5 on this witness.
  [C] r=6=p is not blind: explicit route-A and route-D 6-gram deltas exist,
      some 6-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h: exhaustive channel/start/read
      enumeration for selected r=2,3,4 cases, plus exhaustive symbol-pair
      unbiasedness identity and exhaustive combinatorial start-window identity
      for r=5,6.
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

S = "AAAAAACAAAAC"
P = "AAAAAC"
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
ok(blk, H == 12 and PP == 6, "h=12,p=6")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2,3,4,5
for r in (2, 3, 4, 5):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 6-gram profile
ok(blk, cyc_counts(S, 6) != cyc_counts(P + P, 6), "different 6-gram profile")
# non-letter-balanced
ok(blk, S.count('A') == 10 and S.count('C') == 2, "non-letter-balanced A=10,C=2")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2,3,4,5 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
expected_profiles = {
    2: {"AA": (8, 4), "AC": (2, 1), "CA": (2, 1)},
    3: {"AAA": (6, 3), "AAC": (2, 1), "ACA": (2, 1), "CAA": (2, 1)},
    4: {"AAAA": (4, 2), "AAAC": (2, 1), "AACA": (2, 1), "ACAA": (2, 1), "CAAA": (2, 1)},
    5: {"AAAAA": (2, 1), "AAAAC": (2, 1), "AAACA": (2, 1), "AACAA": (2, 1), "ACAAA": (2, 1), "CAAAA": (2, 1)},
}
for r in (2, 3, 4, 5):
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
    q = "AAAA"
    ok(blk, PP * cyc_counts(S, 4).get(q, 0) - phase_counts(P, 4).get(q, 0) * H != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=6=p is not blind (route-A / route-D exist)
# ---------------------------------------------------------------------------
blk = "C"
r = 6
ds6 = deltas(S, P, r)
expected = {
    "AAAAAA": (1, 0, 6),
    "AAAAAC": (1, 1, -6),
    "AAAACA": (2, 1, 0),
    "AAACAA": (2, 1, 0),
    "AACAAA": (2, 1, 0),
    "ACAAAA": (2, 1, 0),
    "CAAAAA": (1, 1, -6),
    "CAAAAC": (1, 0, 6),
}
# exact values
for q, (fq, nq, dq) in expected.items():
    got = ds6.get(q, (0, 0, 0))
    ok(blk, got == (fq, nq, dq), f"r=6 {q} == {(fq,nq,dq)} got {got}")
# no other occurring 6-grams
for q, (fq, nq, dq) in ds6.items():
    if fq > 0 or nq > 0:
        ok(blk, q in expected, f"r=6 no unexpected occurring 6-gram {q}")
# check all 2^6 6-grams over {A,C}
for q in all_rmers(6, LETTERS):
    if q not in expected:
        fq = cyc_counts(S, 6).get(q, 0)
        nq = phase_counts(P, 6).get(q, 0)
        ok(blk, fq == 0 and nq == 0, f"r=6 absent {q} has zero counts")

routeA = [(q, v) for q, v in expected.items() if v[1] == 0 and v[0] >= 1]
routeD = [(q, v) for q, v in expected.items() if v[1] != 0 and v[2] != 0]
balanced = [(q, v) for q, v in expected.items() if v[2] == 0]
ok(blk, len(routeA) == 2, f"two route-A 6-grams: {routeA}")
ok(blk, len(routeD) == 2, f"two route-D 6-grams: {routeD}")
ok(blk, len(balanced) == 4, f"four balanced 6-grams: {balanced}")

# margin conditions (algebraic/variance conditions, not sample budget)
L11 = 11
m6 = m_r(PP, L11, 6)
ok(blk, m6 == 6, "m_6 == 6 for L=11,p=6")
for q, (fq, nq, dq) in expected.items():
    V = spatial_V(S, q, PP, m6)
    if dq != 0 and nq != 0:
        ok(blk, m6 * V <= dq * dq + 1e-12, f"route-D margin for {q}")
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (H * m6) + 1e-12, f"route-A V bound for {q}")
        ok(blk, dq == PP * fq, f"route-A delta==p*fq for {q}")
    if dq == 0:
        ok(blk, not (nq == 0 and fq >= 1), f"balanced {q} not route-A")
# specific margin values (deterministic)
V_aaaaaa = spatial_V(S, "AAAAAA", PP, m6)
V_aaaaac = spatial_V(S, "AAAAAC", PP, m6)
V_aaaaca = spatial_V(S, "AAAACA", PP, m6)
ok(blk, abs(V_aaaaaa - 1/144) < 1e-12, f"V(AAAAAA,L=11)={V_aaaaaa}")
ok(blk, abs(V_aaaaac - 1/144) < 1e-12, f"V(AAAAAC,L=11)={V_aaaaac}")
ok(blk, abs(V_aaaaca - 1/216) < 1e-12, f"V(AAAACA,L=11)={V_aaaaca}")
if MUT:
    ok(blk, expected["AAAAAA"][2] == 0, "MUT: C")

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
    # precompute M and K lookups as local vars for speed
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
                g = 1.0
                # product over r positions
                yc = Y[cpos]
                # unrolled-ish loop
                gg = 1.0
                for i in range(r):
                    gg *= Mloc(q[i], Y[cpos + i])
                z += gg
            total += prob * z / m
    return total, fq / h

# (i) Exhaustive channel/start/read enumeration for small cases
cases = [
    (2, 7, "AA"),
    (2, 7, "AC"),
    (2, 7, "CC"),
    (3, 8, "AAA"),
    (3, 8, "AAC"),
    (4, 9, "AAAA"),
]
for r, L, q in cases:
    mean, target = exhaustive_mean(S, P, r, L, q)
    ok(blk, abs(mean - target) < 1e-9, f"exhaustive mean r={r} L={L} q={q}: {mean} vs {target}")

# (ii) Exhaustive symbol-pair unbiasedness identity
for x in ALL4:
    for qsym in ALL4:
        ssum = sum(K(y, x) * Mchan(qsym, y) for y in ALL4)
        expected = 1.0 if qsym == x else 0.0
        ok(blk, abs(ssum - expected) < 1e-12, f"unbiasedness K*M x={x} q={qsym} = {ssum}")

# combinatorial start-window identity for r=5,6
comb_cases = [
    (5, 10, "AAAAA"),
    (5, 10, "AAACA"),
    (6, 11, "AAAAAA"),
    (6, 11, "AAAACA"),
    (6, 11, "CAAAAC"),
]
for r, L, q in comb_cases:
    m = m_r(PP, L, r)
    ok(blk, m > 0, f"m_r positive r={r} L={L}")
    fq = cyc_counts(S, r).get(q, 0)
    total = 0
    for s in range(H):
        for c in range(m):
            if (S + S)[s + c:s + c + r] == q:
                total += 1
    comb_mean = total / (H * m)
    ok(blk, abs(comb_mean - fq / H) < 1e-12, f"combinatorial mean r={r} L={L} q={q}: {comb_mean} vs {fq/H}")
if MUT:
    # break unbiasedness
    ok(blk, abs(sum(K(y, 'A') * Mchan('A', y) for y in ALL4) - 0.0) < 1e-12, "MUT: D")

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

# (i) exhaustive channel/start/read enumeration for small-r cases
cases = [
    (2, 7, "AA"),
    (2, 7, "AC"),
    (2, 7, "CC"),
    (3, 8, "AAA"),
    (3, 8, "AAC"),
    (4, 9, "AAAA"),
]
for r, L, q in cases:
    mean, target = exhaustive_mean(S, P, r, L, q)
    ok(blk, abs(mean - target) < 1e-9, f"mean identity r={r} L={L} q={q}: {mean} vs {target}")

# (ii) unbiasedness identity for all symbol pairs
for x in ALL4:
    for qsym in ALL4:
        ssum = sum(K(y, x) * Mchan(qsym, y) for y in ALL4)
        target = 1.0 if qsym == x else 0.0
        ok(blk, abs(ssum - target) < 1e-12, f"unbiasedness M*K at x={x},q={qsym}: {ssum}")

# combinatorial start-window identity for r=5,6
comb_cases = [
    (5, 10, "AAAAA"),
    (5, 10, "AAACA"),
    (6, 11, "AAAAAA"),
    (6, 11, "AAAACA"),
    (6, 11, "CAAAAC"),
]
for r, L, q in comb_cases:
    h = len(S); p = len(P); m = m_r(p, L, r)
    fq = cyc_counts(S, r).get(q, 0)
    total = 0.0
    for s in range(h):
        x = (S + S)[s:s + L]
        cnt = sum(1 for c in range(m) if x[c:c + r] == q)
        total += cnt / m
    mean = total / h
    ok(blk, abs(mean - fq / h) < 1e-12, f"combinatorial mean r={r} L={L} q={q}: {mean} vs {fq/h}")
if MUT:
    mean_bad, _ = exhaustive_mean(S, P, 2, 7, "AA")
    ok(blk, abs(mean_bad - 0.12345) < 1e-9, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links and no-closure markers
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary16-506.md")
text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
for ref in [
    "bal-meter-506.md",
    "bal-pairmeter-boundary3-506.md",
    "bal-pairmeter-boundary15-506.md",
    "bal-pair-balance-obstruction-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_bal_pairmeter_boundary16.py",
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
print(f"BAL pair-meter boundary16 verifier: {N_OK[0]} checks, {len(BAD)} failures")
for blk, what in BAD:
    print(f"  FAIL [{blk}] {what}")
if MUT:
    caught = len(set(b for b, _ in BAD))
    print(f"MUTATION: {caught} blocks caught" if caught == 5 else f"MUTATION: {caught}/5 blocks caught")
    # In mutate mode, failing checks are expected (we injected failures).
    # Exit 1 to indicate mutation mode was exercised; the caller expects exit 1 when caught.
    sys.exit(1 if caught == 5 else 2)
if BAD:
    sys.exit(1)
print("BAL pair-meter boundary16 verifier: PASS")
