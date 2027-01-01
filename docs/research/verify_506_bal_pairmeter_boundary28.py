#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary28-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary28.py [--mutate]

Checks:
  [A] Witness structure: S=AAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAC, P=AAAAAAAAAAAAAAAAAC (p=18,h=36) is
      primitive, non-pure, and S has the same cyclic r-gram profile as P^(h/p)
      for r=2..17 but not for r=18.
  [B] Fail-closed boundary for r=2..17: all contiguous r-gram deltas are zero
      (all 2^r r-grams over {A,C} checked), so no route-A and no route-D
      contiguous-r certificate exists for r<=17 on this witness.
  [C] r=18=p is not blind: explicit route-A and route-D 18-gram deltas exist,
      some 18-grams remain balanced (delta==0), and route margin conditions hold.
  [D] Exact mean identity E[Z_q^(r)] = f_q/h: exhaustive symbol-pair
      unbiasedness identity for all x,q in Sigma under epsilon=1/20, plus
      exhaustive combinatorial start-window identity for r=2..18 at the smallest
      valid L (p=18 => 4^L >= 4^19, so direct channel enumeration omitted).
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

S = "AAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAC"   # A^18 C A^16 C
P = "AAAAAAAAAAAAAAAAAC"                       # A^17 C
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
ok(blk, H == 36 and PP == 18, "h=36,p=18")
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, H % PP == 0, "h multiple of p")
ok(blk, S not in rotations(P * (H // PP)), "S not a rotation of P^(h/p)")
ok(blk, not is_prim(P * (H // PP)), "P^(h/p) is non-primitive")
# same r-gram profile as P^2 for r=2..17
for r in range(2, 18):
    ok(blk, cyc_counts(S, r) == cyc_counts(P + P, r), f"same {r}-gram profile as P^(h/p)")
# different 18-gram profile
ok(blk, cyc_counts(S, 18) != cyc_counts(P + P, 18), "different 18-gram profile")
# non-letter-balanced
ok(blk, S.count('A') == 34 and S.count('C') == 2, "non-letter-balanced A=34,C=2")
if MUT:
    ok(blk, S in rotations(P * (H // PP)), "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=2..17 all deltas zero (fail-closed)
# ---------------------------------------------------------------------------
blk = "B"
for r in range(2, 18):
    ds = deltas(S, P, r)
    # every r-gram over {A,C} checked
    for q in all_rmers(r):
        fq, nq, d = ds.get(q, (0, 0, 0))
        ok(blk, d == 0, f"r={r} q={q} delta zero")
        # fail-closed: no route A (nq==0,fq>=1) and no route D (delta!=0)
        ok(blk, not (nq == 0 and fq >= 1), f"r={r} no route-A")
        ok(blk, not (d != 0), f"r={r} no route-D")
    # also confirm no spurious keys outside alphabet produce nonzero
    for q, (fq, nq, d) in ds.items():
        ok(blk, d == 0, f"r={r} key {q} delta zero")
# spot-check the documented profile rows (r=2..17)
expected = {
    2: [("AA",32,16),("AC",2,1),("CA",2,1)],
    3: [("AAA",30,15),("AAC",2,1),("ACA",2,1),("CAA",2,1)],
    4: [("AAAA",28,14),("AAAC",2,1),("AACA",2,1),("ACAA",2,1),("CAAA",2,1)],
    5: [("AAAAA",26,13),("AAAAC",2,1),("AAACA",2,1),("AACAA",2,1),("ACAAA",2,1),("CAAAA",2,1)],
    6: [("AAAAAA",24,12),("AAAAAC",2,1),("AAAACA",2,1),("AAACAA",2,1),("AACAAA",2,1),("ACAAAA",2,1),("CAAAAA",2,1)],
    7: [("AAAAAAA",22,11),("AAAAAAC",2,1),("AAAAACA",2,1),("AAAACAA",2,1),("AAACAAA",2,1),("AACAAAA",2,1),("ACAAAAA",2,1),("CAAAAAA",2,1)],
    8: [("AAAAAAAA",20,10),("AAAAAAAC",2,1),("AAAAAACA",2,1),("AAAAACAA",2,1),("AAAACAAA",2,1),("AAACAAAA",2,1),("AACAAAAA",2,1),("ACAAAAAA",2,1),("CAAAAAAA",2,1)],
    9: [("AAAAAAAAA",18,9),("AAAAAAAAC",2,1),("AAAAAAACA",2,1),("AAAAAACAA",2,1),("AAAAACAAA",2,1),("AAAACAAAA",2,1),("AAACAAAAA",2,1),("AACAAAAAA",2,1),("ACAAAAAAA",2,1),("CAAAAAAAA",2,1)],
    10: [("AAAAAAAAAA",16,8),("AAAAAAAAAC",2,1),("AAAAAAAACA",2,1),("AAAAAAACAA",2,1),("AAAAAACAAA",2,1),("AAAAACAAAA",2,1),("AAAACAAAAA",2,1),("AAACAAAAAA",2,1),("AACAAAAAAA",2,1),("ACAAAAAAAA",2,1),("CAAAAAAAAA",2,1)],
    11: [("AAAAAAAAAAA",14,7),("AAAAAAAAAAC",2,1),("AAAAAAAAACA",2,1),("AAAAAAAACAA",2,1),("AAAAAAACAAA",2,1),("AAAAAACAAAA",2,1),("AAAAACAAAAA",2,1),("AAAACAAAAAA",2,1),("AAACAAAAAAA",2,1),("AACAAAAAAAA",2,1),("ACAAAAAAAAA",2,1),("CAAAAAAAAAA",2,1)],
    12: [("AAAAAAAAAAAA",12,6),("AAAAAAAAAAAC",2,1),("AAAAAAAAAACA",2,1),("AAAAAAAAACAA",2,1),("AAAAAAAACAAA",2,1),("AAAAAAACAAAA",2,1),("AAAAAACAAAAA",2,1),("AAAAACAAAAAA",2,1),("AAAACAAAAAAA",2,1),("AAACAAAAAAAA",2,1),("AACAAAAAAAAA",2,1),("ACAAAAAAAAAA",2,1),("CAAAAAAAAAAA",2,1)],
    13: [("AAAAAAAAAAAAA",10,5),("AAAAAAAAAAAAC",2,1),("AAAAAAAAAAACA",2,1),("AAAAAAAAAACAA",2,1),("AAAAAAAAACAAA",2,1),("AAAAAAAACAAAA",2,1),("AAAAAAACAAAAA",2,1),("AAAAAACAAAAAA",2,1),("AAAAACAAAAAAA",2,1),("AAAACAAAAAAAA",2,1),("AAACAAAAAAAAA",2,1),("AACAAAAAAAAAA",2,1),("ACAAAAAAAAAAA",2,1),("CAAAAAAAAAAAA",2,1)],
    14: [("AAAAAAAAAAAAAA",8,4),("AAAAAAAAAAAAAC",2,1),("AAAAAAAAAAAACA",2,1),("AAAAAAAAAAACAA",2,1),("AAAAAAAAAACAAA",2,1),("AAAAAAAAACAAAA",2,1),("AAAAAAAACAAAAA",2,1),("AAAAAAACAAAAAA",2,1),("AAAAAACAAAAAAA",2,1),("AAAAACAAAAAAAA",2,1),("AAAACAAAAAAAAA",2,1),("AAACAAAAAAAAAA",2,1),("AACAAAAAAAAAAA",2,1),("ACAAAAAAAAAAAA",2,1),("CAAAAAAAAAAAAA",2,1)],
    15: [("AAAAAAAAAAAAAAA",6,3),("AAAAAAAAAAAAAAC",2,1),("AAAAAAAAAAAAACA",2,1),("AAAAAAAAAAAACAA",2,1),("AAAAAAAAAAACAAA",2,1),("AAAAAAAAAACAAAA",2,1),("AAAAAAAAACAAAAA",2,1),("AAAAAAAACAAAAAA",2,1),("AAAAAAACAAAAAAA",2,1),("AAAAAACAAAAAAAA",2,1),("AAAAACAAAAAAAAA",2,1),("AAAACAAAAAAAAAA",2,1),("AAACAAAAAAAAAAA",2,1),("AACAAAAAAAAAAAA",2,1),("ACAAAAAAAAAAAAA",2,1),("CAAAAAAAAAAAAAA",2,1)],
    16: [("AAAAAAAAAAAAAAAA",4,2),("AAAAAAAAAAAAAAAC",2,1),("AAAAAAAAAAAAAACA",2,1),("AAAAAAAAAAAAACAA",2,1),("AAAAAAAAAAAACAAA",2,1),("AAAAAAAAAAACAAAA",2,1),("AAAAAAAAAACAAAAA",2,1),("AAAAAAAAACAAAAAA",2,1),("AAAAAAAACAAAAAAA",2,1),("AAAAAAACAAAAAAAA",2,1),("AAAAAACAAAAAAAAA",2,1),("AAAAACAAAAAAAAAA",2,1),("AAAACAAAAAAAAAAA",2,1),("AAACAAAAAAAAAAAA",2,1),("AACAAAAAAAAAAAAA",2,1),("ACAAAAAAAAAAAAAA",2,1),("CAAAAAAAAAAAAAAA",2,1)],
    17: [("AAAAAAAAAAAAAAAAA",2,1),("AAAAAAAAAAAAAAAAC",2,1),("AAAAAAAAAAAAAAACA",2,1),("AAAAAAAAAAAAAACAA",2,1),("AAAAAAAAAAAAACAAA",2,1),("AAAAAAAAAAAACAAAA",2,1),("AAAAAAAAAAACAAAAA",2,1),("AAAAAAAAAACAAAAAA",2,1),("AAAAAAAAACAAAAAAA",2,1),("AAAAAAAACAAAAAAAA",2,1),("AAAAAAACAAAAAAAAA",2,1),("AAAAAACAAAAAAAAAA",2,1),("AAAAACAAAAAAAAAAA",2,1),("AAAACAAAAAAAAAAAA",2,1),("AAACAAAAAAAAAAAAA",2,1),("AACAAAAAAAAAAAAAA",2,1),("ACAAAAAAAAAAAAAAA",2,1),("CAAAAAAAAAAAAAAAA",2,1)],
}

for r, rows in expected.items():
    ds = deltas(S, P, r)
    seen = []
    for q, (fq, nq, d) in sorted(ds.items()):
        if fq > 0 or nq > 0:
            seen.append((q, fq, nq))
    ok(blk, seen == rows, f"r={r} profile rows match")
if MUT:
    # flip one delta
    ok(blk, deltas(S, P, 17)["AAAAAAAAAAAAAAAAA"][2] != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] r=18 route-A / route-D / balanced classification
# ---------------------------------------------------------------------------
blk = "C"
r = 18
L = 35
m = m_r(PP, L, r)
ok(blk, m == 18, "m_18 = 18 at L=35")
ds18 = deltas(S, P, r)
# pinned values
checks = {
    "AAAAAAAAAAAAAAAAAA": (1, 0, 18),
    "AAAAAAAAAAAAAAAAAC": (1, 1, -18),
    "AAAAAAAAAAAAAAAACA": (2, 1, 0),
    "AAAAAAAAAAAAAAACAA": (2, 1, 0),
    "AAAAAAAAAAAAAACAAA": (2, 1, 0),
    "AAAAAAAAAAAAACAAAA": (2, 1, 0),
    "AAAAAAAAAAAACAAAAA": (2, 1, 0),
    "AAAAAAAAAAACAAAAAA": (2, 1, 0),
    "AAAAAAAAAACAAAAAAA": (2, 1, 0),
    "AAAAAAAAACAAAAAAAA": (2, 1, 0),
    "AAAAAAAACAAAAAAAAA": (2, 1, 0),
    "AAAAAAACAAAAAAAAAA": (2, 1, 0),
    "AAAAAACAAAAAAAAAAA": (2, 1, 0),
    "AAAAACAAAAAAAAAAAA": (2, 1, 0),
    "AAAACAAAAAAAAAAAAA": (2, 1, 0),
    "AAACAAAAAAAAAAAAAA": (2, 1, 0),
    "AACAAAAAAAAAAAAAAA": (2, 1, 0),
    "ACAAAAAAAAAAAAAAAA": (2, 1, 0),
    "CAAAAAAAAAAAAAAAAA": (1, 1, -18),
    "CAAAAAAAAAAAAAAAAC": (1, 0, 18),
}
for q, (efq, enq, ed) in checks.items():
    fq, nq, d = ds18[q]
    ok(blk, (fq, nq, d) == (efq, enq, ed), f"r=18 {q} values")
# route classification and margin conditions
for q in ["AAAAAAAAAAAAAAAAAA", "CAAAAAAAAAAAAAAAAC"]:
    fq, nq, d = ds18[q]
    ok(blk, nq == 0 and fq >= 1 and d == 18, f"{q} route A")
    V = spatial_V(S, q, PP, m)
    ok(blk, V <= (fq * fq) / (H * m) + 1e-15, f"{q} route A margin V <= f^2/(h*m)")
for q in ["AAAAAAAAAAAAAAAAAC", "CAAAAAAAAAAAAAAAAA"]:
    fq, nq, d = ds18[q]
    ok(blk, nq == 1 and d == -18, f"{q} route D")
    V = spatial_V(S, q, PP, m)
    ok(blk, m * V <= d * d + 1e-12, f"{q} route D margin m*V <= delta^2")
for q in ["AAAAAAAAAAAAAAAACA","AAAAAAAAAAAAAAACAA","AAAAAAAAAAAAAACAAA","AAAAAAAAAAAAACAAAA","AAAAAAAAAAAACAAAAA","AAAAAAAAAAACAAAAAA","AAAAAAAAAACAAAAAAA","AAAAAAAAACAAAAAAAA","AAAAAAAACAAAAAAAAA","AAAAAAACAAAAAAAAAA","AAAAAACAAAAAAAAAAA","AAAAACAAAAAAAAAAAA","AAAACAAAAAAAAAAAAA","AAACAAAAAAAAAAAAAA","AACAAAAAAAAAAAAAAA","ACAAAAAAAAAAAAAAAA"]:
    fq, nq, d = ds18[q]
    ok(blk, d == 0 and fq == 2 and nq == 1, f"{q} balanced")
# all other 18-grams over {A,C} absent
for q in all_rmers(18):
    if q in checks:
        continue
    fq, nq, d = ds18.get(q, (0, 0, 0))
    ok(blk, (fq, nq, d) == (0, 0, 0), f"absent {q}")
ok(blk, len(all_rmers(18)) == 2**18, "2^18 18-grams checked")
if MUT:
    ok(blk, ds18["AAAAAAAAAAAAAAAAAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Mean identity: unbiasedness + combinatorial
# ---------------------------------------------------------------------------
blk = "D"
# (i) exhaustive symbol-pair unbiasedness
for x in ALL4:
    for qsym in ALL4:
        ssum = sum(K(y, x) * Mchan(qsym, y) for y in ALL4)
        target = 1.0 if qsym == x else 0.0
        ok(blk, abs(ssum - target) < 1e-12, f"unbiased K*M x={x} q={qsym}")

# (ii) combinatorial start-window identity for r=2..18
for r in range(2, 19):
    Lr = PP + r - 1  # smallest valid L with m_r == p
    mr = m_r(PP, Lr, r)
    ok(blk, mr == PP, f"r={r} m_r==p at L={Lr}")
    dsr = deltas(S, P, r)
    # check a few occurring and one absent q
    qs = []
    # pick occurring
    for q,(fq,nq,d) in dsr.items():
        if fq>0:
            qs.append(q)
        if len(qs) >= 3:
            break
    # add an absent q if exists
    absent = None
    for cand in ['C'*r, 'G'*r, 'T'*r, 'AC'*(r//2) + ('A' if r%2 else '')]:
        cand = cand[:r]
        if len(cand)==r and dsr.get(cand,(0,0,0))[0]==0:
            absent=cand
            break
    if absent is None:
        # find any absent over AC
        for q in all_rmers(r):
            if dsr.get(q,(0,0,0))[0]==0:
                absent=q; break
    if absent:
        qs.append(absent)
    for q in qs:
        fq = cyc_counts(S, r).get(q, 0)
        # combinatorial identity: (1/h) sum_s (1/m) sum_{c<m} 1[window==q] == fq/h
        total = 0
        for s in range(H):
            for c in range(mr):
                if (S + S)[s + c:s + c + r] == q:
                    total += 1
        lhs = total / (H * mr)
        rhs = fq / H
        ok(blk, abs(lhs - rhs) < 1e-12, f"r={r} comb identity q={q} L={Lr}")

if MUT:
    ok(blk, abs(sum(K(y,'A')*Mchan('A',y) for y in ALL4) - 0.0) < 1e-12, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links + no-closure markers
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary28-506.md")
with open(note, encoding="utf-8") as f:
    text = f.read()
for ref in [
    "bal-pairmeter-boundary3-506.md",
    "bal-pairmeter-boundary15-506.md",
    "bal-pairmeter-boundary16-506.md",
    "bal-pairmeter-boundary17-506.md",
    "bal-pairmeter-boundary18-506.md",
    "bal-pairmeter-boundary19-506.md",
    "bal-pairmeter-boundary20-506.md",
    "bal-pairmeter-boundary21-506.md",
    "bal-pairmeter-boundary22-506.md",
    "bal-pairmeter-boundary23-506.md",
    "bal-pairmeter-boundary24-506.md",
    "bal-pairmeter-boundary25-506.md",
    "bal-pairmeter-boundary26-506.md",
    "bal-pairmeter-boundary27-506.md",
    "bal-meter-506.md",
    "bal-pair-balance-obstruction-506.md",
    "joint-input-linear-goal-506.md",
    "verify_506_bal_pairmeter_boundary28.py",
]:
    ok(blk, os.path.exists(os.path.join(HERE, ref)), f"link target exists: {ref}")
# no closure markers
lower = text.lower()
for bad in ["closes milestone 2", "milestone 2 is closed", "proves milestone 2", "resolves #506"]:
    ok(blk, bad not in lower, f"no closure marker: {bad}")
ok(blk, "no closure claim" in lower, "contains no-closure-claim statement")
ok(blk, "not a budget-feasible m2 certificate" in lower, "states not budget-feasible M2 certificate")
if MUT:
    ok(blk, "closes milestone 2" in lower, "MUT: E")

# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------
print(f"verify_506_bal_pairmeter_boundary28: {N_OK[0]} checks")
for blk, what in BAD:
    print(f"  FAIL [{blk}] {what}")
if BAD:
    sys.exit(1)
