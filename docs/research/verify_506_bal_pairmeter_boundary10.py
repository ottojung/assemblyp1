#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary10-506.md (#506, M2, epsilon=1/20).

Standard library only. Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary10.py [--mutate]

Checks:
  [A] Non-simple balanced witness S=ABABACAC, P=ABAC (p=4,h=8) is primitive,
      non-pure, non-simple, with all 16 pair deltas zero and no route-A pair.
  [B] Contiguous 4-gram (r=4=p) meter is not blind: explicit route-A 4-grams
      and route-D 4-grams with margin conditions; no balanced 4-gram.
  [C] Boundary: r=2 (<p) all-zero fail-closed; r=3 first nonzero; r=4 (>=p)
      no balanced gram.
  [D] Exact mean identity E[Z_q^(r)]=f_q/h for selected r=2,3,4 cases by
      exhaustive enumeration over all starts and all 4^7 observed reads.
  [E] Local link targets of the note resolve.

No closure claim, no milestone claim, no Lean claim.
"""
import os
import re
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

LETTERS = "ABCD"
ALPH = "ABCD"
RHO = 3307 / 3136
R = 59 / 56

S = "ABABACAC"
P = "ABAC"
h = len(S)
p = len(P)
L = 7

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def M(w, y):
    return (59 / 56) if w == y else (-1 / 56)

def cyc_counts(word, r):
    n = len(word)
    return Counter((word + word)[i:i + r] for i in range(n))

def phase_counts(P, r):
    pp = len(P)
    n = Counter()
    Pinf = P * ((r + pp) // pp + 2)
    for phi in range(pp):
        n[Pinf[phi:phi + r]] += 1
    return n

def all_rmers(r):
    return [''.join(t) for t in product(ALPH, repeat=r)]

def is_primitive_word(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True

def m_r(pp, Ll, r):
    return pp * ((Ll - r + 1) // pp)

def spatial_V(S, q, m):
    hh = len(S); r = len(q)
    f = cyc_counts(S, r).get(q, 0)
    total = 0.0
    for s in range(hh):
        cnt = sum(1 for c in range(m) if (S + S)[s + c:s + c + r] == q)
        d = cnt / m - f / hh
        total += d * d
    return total / hh

def deltas_for(S, P, r):
    fs = cyc_counts(S, r)
    fp = phase_counts(P, r)
    hh = len(S); pp = len(P)
    out = {}
    for q in sorted(set(fs) | set(fp)):
        fq = fs.get(q, 0); nq = fp.get(q, 0)
        out[q] = (fq, nq, pp * fq - nq * hh)
    return out, fs, fp

# ---------------------------------------------------------------------------
# [A] Witness construction
# ---------------------------------------------------------------------------
blk = "A"
res2 = deltas_for(S, P, 2)
d2 = res2[0]; fs2 = res2[1]; fp2 = res2[2]

nonzero_pairs = [q for q, (fq, nq, dd) in d2.items() if dd != 0]
ok(blk, len(nonzero_pairs) == 0, "all 16 pair deltas zero")
route_a_pairs = [q for q, (fq, nq, dd) in d2.items() if nq == 0 and fq >= 1]
ok(blk, len(route_a_pairs) == 0, "no route-A pair")
route_d_pairs = [q for q, (fq, nq, dd) in d2.items() if nq != 0 and dd != 0]
ok(blk, len(route_d_pairs) == 0, "no route-D pair")
ok(blk, is_primitive_word(S), "S primitive")
pure = P * (h // p)
rots = {pure[i:] + pure[:i] for i in range(len(pure))}
ok(blk, S not in rots, "S non-pure")
ok(blk, len(set(P)) != len(P), "P non-simple")
ok(blk, h % p == 0 and h >= L, "h multiple of p and h>=L")

if MUT:
    ok(blk, len(nonzero_pairs) != 0, "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=4=p certified 4-grams
# ---------------------------------------------------------------------------
blk = "B"
res4 = deltas_for(S, P, 4)
d4 = res4[0]
nonzero_4 = sorted(q for q, (fq, nq, dd) in d4.items() if dd != 0)
all_4 = sorted(d4.keys())
ok(blk, len(nonzero_4) == len(all_4) and len(all_4) == 8, "all 8 occurring 4-grams have nonzero delta")
balanced_4 = [q for q, (fq, nq, dd) in d4.items() if dd == 0]
ok(blk, len(balanced_4) == 0, "no balanced 4-gram")

m4 = m_r(p, L, 4)
ok(blk, m4 == 4, f"m_4={m4}")

# route A: n=0, f>=1
route_a_4 = sorted(q for q, (fq, nq, dd) in d4.items() if nq == 0 and fq >= 1)
expected_ra = sorted(["ABAB", "ACAC", "BABA", "CACA"])
ok(blk, route_a_4 == expected_ra, f"route-A 4-grams {route_a_4}")
for q in expected_ra:
    fq, nq, dd = d4[q]
    V = spatial_V(S, q, m4)
    ok(blk, nq == 0 and fq >= 1, f"{q} route-A eligibility")
    ok(blk, dd == p * fq, f"{q} delta={dd}")
    ok(blk, V <= fq * fq / (h * m4) + 1e-12, f"{q} route-A variance condition V={V}")

# route D: n!=0, delta!=0
route_d_4 = sorted(q for q, (fq, nq, dd) in d4.items() if nq != 0 and dd != 0)
expected_rd = sorted(["ABAC", "ACAB", "BACA", "CABA"])
ok(blk, route_d_4 == expected_rd, f"route-D 4-grams {route_d_4}")
for q in expected_rd:
    fq, nq, dd = d4[q]
    V = spatial_V(S, q, m4)
    ok(blk, nq != 0, f"{q} route-D eligibility")
    ok(blk, abs(dd) > 0, f"{q} nonzero delta")
    ok(blk, m4 * V <= dd * dd + 1e-9, f"{q} route-D variance condition")

if MUT:
    ok(blk, len(nonzero_4) == 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] Boundary: r=2 fail-closed, r=3 first nonzero, r=4 no balanced
# ---------------------------------------------------------------------------
blk = "C"
res3 = deltas_for(S, P, 3)
d3 = res3[0]
nonzero_3 = [q for q, (fq, nq, dd) in d3.items() if dd != 0]
ok(blk, m_r(p, L, 2) >= 1 and m_r(p, L, 3) >= 1 and m_r(p, L, 4) >= 1, "m_r positive")
ok(blk, len(nonzero_pairs) == 0, "r=2 (<p) all deltas zero (fail-closed)")
ok(blk, len(nonzero_3) > 0, "r=3 first nonzero delta")
ok(blk, len(nonzero_4) == len(all_4), "r=4 (>=p) no balanced gram")
ok(blk, any(dd != 0 for (fq, nq, dd) in d3.values()), "r=3 nonzero exists")
ok(blk, S not in rots, "non-pure despite r=2 all-zero")

if MUT:
    ok(blk, len(nonzero_3) == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity by exhaustive channel enumeration (L=7)
# ---------------------------------------------------------------------------
blk = "D"
allY = list(product(ALPH, repeat=L))

def mean_identity(r, q):
    m = m_r(p, L, r)
    fs = cyc_counts(S, r)
    fq = fs.get(q, 0)
    total = 0.0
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
            total += prob * (z / m)
    return total, fq / h

cases = [(2, "AB"), (3, "ABA"), (4, "ABAB"), (4, "ABAC")]
for r, q in cases:
    mean, target = mean_identity(r, q)
    ok(blk, abs(mean - target) < 1e-9, f"r={r} q={q} E[Z]={mean} == {target}")

if MUT:
    ok(blk, False, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local link targets
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary10-506.md")
text = open(note, encoding="utf-8").read() if os.path.exists(note) else ""
links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
for link in links:
    if link.startswith("http") or link.startswith("#"):
        continue
    target = link.split("#")[0]
    if not target:
        continue
    path = os.path.join(HERE, target)
    ok(blk, os.path.exists(path), f"link target exists: {target}")

for needle in ["joint-input-linear-goal-506.md", "bal-meter-506.md", "bal-pair-balance-obstruction-506.md"]:
    ok(blk, needle in text, f"note references {needle}")

if MUT:
    ok(blk, False, "MUT: E")


def main():
    if MUT:
        if BAD:
            print(f"MUTATION: {len(BAD)} failures induced (expected >=1)")
            sys.exit(1)
        else:
            print("MUTATION: no failure induced")
            sys.exit(2)

    if BAD:
        for b, what in BAD:
            print(f"FAIL [{b}] {what}")
        print(f"FAILED: {len(BAD)} failures, {N_OK[0]} checks")
        sys.exit(1)
    print(f"OK: {N_OK[0]} checks passed (5 blocks: A B C D E)")


if __name__ == "__main__":
    raise SystemExit(main())
