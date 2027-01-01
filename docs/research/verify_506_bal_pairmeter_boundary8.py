#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary8-506.md (#506, M2, epsilon=1/20).

Standard library only. Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary8.py [--mutate]

Checks:
  [A] Non-simple balanced witness S=ACAAAC, P=ACA (p=3,h=6) is primitive,
      non-pure, non-simple, with all 16 pair deltas zero and no route-A pair.
  [B] Contiguous-triple (r=3=p) meter is not blind: explicit route-A triples
      AAA, CAC and route-D triples CAA, AAC, with margin conditions; ACA balanced.
  [C] Boundary: r=2 (<p) all-zero is possible (fail-closed); r=3 (>=p) has
      nonzero deltas (Lemma B3 structural boundary).
  [D] Exact mean identity E[Z_q^(r)]=f_q/h for selected r=2,3 cases by
      exhaustive enumeration over all starts and all 4^5 observed reads.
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

LETTERS = "ACGT"
RHO = 3307 / 3136
R = 59 / 56

S = "ACAAAC"
P = "ACA"
h = len(S)
p = len(P)
L = 5

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def M(w, y):
    return (59 / 56) if w == y else (-1 / 56)

def cyc_counts(word, r):
    n = len(word)
    return Counter((word + word)[i:i + r] for i in range(n))

def pinf_counts(P, r):
    pp = len(P)
    n = Counter()
    Pinf = P * ((r + pp) // pp + 2)
    for phi in range(pp):
        n[Pinf[phi:phi + r]] += 1
    return n

def all_rmers(r):
    return [''.join(t) for t in product(LETTERS, repeat=r)]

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
    fp = pinf_counts(P, r)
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
fs2, fp2 = None, None
d2, fs2, fp2 = None, None, None
d2map = None
# pair deltas
d2, fs2, fp2 = deltas_for(S, P, 2)[0], deltas_for(S, P, 2)[1], deltas_for(S, P, 2)[2]
# careful: deltas_for returns (out, fs, fp)
res2 = deltas_for(S, P, 2)
d2 = res2[0]; fs2 = res2[1]; fp2 = res2[2]

nonzero_pairs = [q for q, (fq, nq, dd) in d2.items() if dd != 0]
ok(blk, len(nonzero_pairs) == 0, "all 16 pair deltas zero")
route_a_pairs = [q for q, (fq, nq, dd) in d2.items() if nq == 0 and fq >= 1]
ok(blk, len(route_a_pairs) == 0, "no route-A pair")
ok(blk, is_primitive_word(S), "S primitive")
pure = P * (h // p)
rots = {pure[i:] + pure[:i] for i in range(len(pure))}
ok(blk, S not in rots, "S non-pure")
ok(blk, len(set(P)) != len(P), "P non-simple")
ok(blk, h % p == 0 and h >= L, "h multiple of p and h>=L")

if MUT:
    ok(blk, len(nonzero_pairs) != 0, "MUT: A")

# ---------------------------------------------------------------------------
# [B] r=3=p certified triples
# ---------------------------------------------------------------------------
blk = "B"
res3 = deltas_for(S, P, 3)
d3 = res3[0]
nonzero_triples = sorted(q for q, (fq, nq, dd) in d3.items() if dd != 0)
expected_nonzero = sorted(["AAA", "CAC", "CAA", "AAC"])
ok(blk, nonzero_triples == expected_nonzero, f"nonzero triples {nonzero_triples} == {expected_nonzero}")

m3 = m_r(p, L, 3)
# route A: AAA, CAC (n=0, f>=1)
for q in ["AAA", "CAC"]:
    fq, nq, dd = d3[q]
    V = spatial_V(S, q, m3)
    ok(blk, nq == 0 and fq >= 1, f"{q} route-A eligibility")
    ok(blk, dd == p * fq, f"{q} delta={dd}")
    ok(blk, V <= fq * fq / (h * m3) + 1e-12, f"{q} route-A variance condition")
# route D: CAA, AAC (n!=0, delta!=0)
for q in ["CAA", "AAC"]:
    fq, nq, dd = d3[q]
    V = spatial_V(S, q, m3)
    ok(blk, nq != 0, f"{q} route-D eligibility")
    ok(blk, abs(dd) > 0, f"{q} nonzero delta")
    ok(blk, m3 * V <= dd * dd + 1e-9, f"{q} route-D variance condition")
# balanced triple ACA
fq, nq, dd = d3["ACA"]
ok(blk, dd == 0, "ACA balanced (delta=0)")

if MUT:
    ok(blk, len(nonzero_triples) == 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] Boundary: r=2 fail-closed, r=3 (>=p) has nonzero
# ---------------------------------------------------------------------------
blk = "C"
ok(blk, m_r(p, L, 2) >= 1 and m_r(p, L, 3) >= 1, "m_r positive")
ok(blk, len(nonzero_pairs) == 0, "r=2 (<p) all deltas zero possible")
ok(blk, len(nonzero_triples) > 0, "r=3 (>=p) has nonzero delta")
# r=p purity consequence: at least one nonzero delta at r=p
ok(blk, any(dd != 0 for (fq, nq, dd) in d3.values()), "r=p nonzero exists")
# r=2 is below p, so all-zero does not imply pure (witness is non-pure)
ok(blk, S not in rots, "non-pure despite r=2 all-zero")

if MUT:
    ok(blk, len(nonzero_triples) == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity by exhaustive channel enumeration (L=5)
# ---------------------------------------------------------------------------
blk = "D"
allY = list(product(LETTERS, repeat=L))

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

for r, qs in [(2, ["AA", "AC"]), (3, ["AAA", "CAC", "CAA", "AAC", "ACA"])]:
    for q in qs:
        mean, target = mean_identity(r, q)
        ok(blk, abs(mean - target) < 1e-9, f"r={r} q={q} E[Z]={mean} == {target}")

if MUT:
    ok(blk, False, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local link targets
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary8-506.md")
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
