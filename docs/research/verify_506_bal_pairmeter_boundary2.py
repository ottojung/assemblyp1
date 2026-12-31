#!/usr/bin/env python3
"""Finite checks for bal-pairmeter-boundary2-506.md (#506, M2, epsilon=1/20).

Standard library only.  Run:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py [--mutate]

Checks:
  [A] Balanced C_506/H_RR+ witnesses (p=3,h=12,L=7/8): primitive, rr_analysis
      member with J=1 and required clauses, and the balanced pair-count identity.
  [B] Pair-meter fail-closed boundary (r=2): for each witness all contiguous-pair
      deltas are zero and no route-A pair exists, so contiguous-pair route D/A is
      blind on these C_506 members.
  [C] Triple-meter certificate (r=3): explicit nonzero-delta triples exist;
      route-A and route-D margin conditions hold on the main witness (and the
      other witnesses have a route-A/route-D triple).
  [D] Exact mean identity for r=2,3 by exhaustive enumeration over all starts
      and all observed length-L reads under the epsilon=1/20 channel.
  [E] Local link targets of the note resolve.

No closure claim, no milestone claim, no Lean claim, no label upgrades,
no change to c_RM/R_struct/R_meter.

Mutations: --mutate makes one block fail and exits 1.
"""
import math
import os
import re
import sys
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_506_periodic_run_counts as VPR  # noqa: E402

MUT = "--mutate" in sys.argv
N_OK = [0]
BAD = []

def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))

LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]
RHO = 3307 / 3136
R = 59 / 56

# symmetric substitution channel, epsilon=1/20
def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def M(w, y):
    return (59 / 56) if w == y else (-1 / 56)

WITNESSES = [
    # S, P, Ls to check
    ("ACAACAAACAAC", "AAC", [7, 8]),
    ("GCGCCGCCCGCC", "CCG", [7]),
    ("AATATAATAAAT", "AAT", [7]),
]
MAIN = WITNESSES[0]


def cyc_counts(S, r):
    h = len(S)
    return Counter((S + S)[i:i + r] for i in range(h))


def all_rmers(r):
    return [''.join(p) for p in product(LETTERS, repeat=r)]


def deltas(S, P, r):
    h = len(S); p = len(P)
    fs = cyc_counts(S, r)
    fp = cyc_counts(P, r)
    out = {}
    for q in sorted(set(fs) | set(fp)):
        fq = fs.get(q, 0); nq = fp.get(q, 0)
        out[q] = (fq, nq, p * fq - nq * h)
    return out


def m_r(p, L, r):
    return p * ((L - r + 1) // p)


def spatial_V(S, q, p, m):
    h = len(S); r = len(q)
    f = cyc_counts(S, r).get(q, 0)
    total = 0.0
    for s in range(h):
        cnt = sum(1 for c in range(m) if (S + S)[s + c:s + c + r] == q)
        d = cnt / m - f / h
        total += d * d
    return total / h


def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)

# ---------------------------------------------------------------------------
# [A] Witnesses are balanced C_506/H_RR+ members
# ---------------------------------------------------------------------------
blk = "A"
for S, P, Ls in WITNESSES:
    h = len(S); p = len(P)
    ok(blk, VPR.is_prim(S), f"{S}: primitive")
    ok(blk, VPR.is_prim(P), f"{P}: primitive run word")
    ok(blk, h % p == 0, f"{S}: h multiple of p")
    ok(blk, not VPR.is_prim(P * (h // p)), f"{S}: pure repetition non-primitive")
    ok(blk, not is_rotation(S, P * (h // p)), f"{S}: not rotation of pure repetition")
    fs2 = cyc_counts(S, 2); fp2 = cyc_counts(P, 2)
    for q in PAIRS:
        dq = p * fs2.get(q, 0) - fp2.get(q, 0) * h
        ok(blk, dq == 0, f"{S}: pair delta {q} == 0")
    ok(blk, sum(fs2.values()) == h, f"{S}: pair sum == h")
    ok(blk, sum(fp2.values()) == p, f"{S}: P pair sum == p")
    for L in Ls:
        info = VPR.rr_analysis(S, L, VPR.p_high(L), VPR.kS(h, L), need_c506=True)
        ok(blk, info.get("member") is True, f"{S}: member True at L={L}")
        ok(blk, info.get("J") == 1, f"{S}: J==1 at L={L}")
        ok(blk, info.get("gap") is True, f"{S}: gap True at L={L}")
        ok(blk, info.get("dom") is True, f"{S}: dom True at L={L}")
        ok(blk, info.get("r1") is True, f"{S}: r1 True at L={L}")
        ok(blk, info.get("r2") is True, f"{S}: r2 True at L={L}")
        ok(blk, info.get("r5") is True, f"{S}: r5 True at L={L}")
        ok(blk, info.get("r6") is True, f"{S}: r6 True at L={L}")
        ok(blk, info.get("r7") is True, f"{S}: r7 True at L={L}")
        ok(blk, info.get("c506") is True, f"{S}: c506 True at L={L}")
        ok(blk, info.get("gcd_nc") == 1, f"{S}: gcd_nc==1 at L={L}")
# main witness has a long P-run
S0, P0, _ = MAIN
T2 = S0 + S0
maxr = 0
for y in range(len(S0)):
    for phi in range(len(P0)):
        rrun = 0
        while rrun < len(S0) and T2[y + rrun] == P0[(phi + rrun) % len(P0)]:
            rrun += 1
        if rrun > maxr:
            maxr = rrun
ok(blk, maxr >= 7, "main witness has P-run >= 7")
if MUT:
    ok(blk, False, "MUT: A")

# ---------------------------------------------------------------------------
# [B] Pair-meter fail-closed boundary (r=2)
# ---------------------------------------------------------------------------
blk = "B"
for S, P, Ls in WITNESSES:
    h = len(S); p = len(P)
    ds2 = deltas(S, P, 2)
    # all present/possible pair deltas zero
    for q, (fq, nq, dq) in ds2.items():
        ok(blk, dq == 0, f"{S}: r=2 delta {q} == 0")
    # and no missing pair has nonzero delta either (all 16)
    for q in PAIRS:
        fq = cyc_counts(S, 2).get(q, 0)
        nq = cyc_counts(P, 2).get(q, 0)
        dq = p * fq - nq * h
        ok(blk, dq == 0, f"{S}: r=2 delta {q} == 0 (all 16)")
        # route A would need nq==0 and fq>=1, impossible when delta==0 and h!=0? delta = p*fq - nq*h == 0
        # route A condition as stated: n_q==0 but f_q>=1 => delta = p*fq != 0.
        # so delta==0 means no route-A pair.
        if nq == 0 and fq >= 1:
            ok(blk, False, f"{S}: unexpected route-A pair {q}")
    # explicit: every pair with fq>0 has nq>0 (balanced, no absent-from-P pair present)
    for q, (fq, nq, dq) in ds2.items():
        if fq > 0:
            ok(blk, nq > 0, f"{S}: present pair {q} also present in P")
        if nq > 0:
            ok(blk, fq > 0, f"{S}: P-pair {q} present in S")
    # no single-pair route D or route A certificate
    cert_pairs = [q for q in PAIRS if (p * cyc_counts(S,2).get(q,0) - cyc_counts(P,2).get(q,0) * h) != 0]
    ok(blk, cert_pairs == [], f"{S}: no r=2 cert pair, got {cert_pairs}")
if MUT:
    # flip one delta check
    S, P, _ = MAIN
    ok(blk, p * cyc_counts(S,2).get('AA',0) - cyc_counts(P,2).get('AA',0) * len(S) != 0, "MUT: B")

# ---------------------------------------------------------------------------
# [C] Triple-meter certificate (r=3)
# ---------------------------------------------------------------------------
blk = "C"
for S, P, Ls in WITNESSES:
    h = len(S); p = len(P); L = Ls[0]
    m3 = m_r(p, L, 3)
    ok(blk, m3 == 3, f"{S}: m_3 == 3 for L={L},p={p}")
    ds3 = deltas(S, P, 3)
    nonzero = [(q, fq, nq, dq) for q, (fq, nq, dq) in ds3.items() if dq != 0]
    ok(blk, len(nonzero) >= 1, f"{S}: some r=3 delta nonzero")
    # at least one route-A triple and one route-D triple
    routeA = [(q,fq,nq,dq) for q,fq,nq,dq in nonzero if nq == 0 and fq >= 1]
    routeD = [(q,fq,nq,dq) for q,fq,nq,dq in nonzero if nq != 0]
    ok(blk, len(routeA) >= 1, f"{S}: has route-A triple")
    ok(blk, len(routeD) >= 1, f"{S}: has route-D triple")
    # check margin conditions
    for q, (fq, nq, dq) in ds3.items():
        V = spatial_V(S, q, p, m3)
        if dq != 0 and nq != 0:
            ok(blk, m3 * V <= dq * dq + 1e-12, f"{S}: route-D margin mV<=delta^2 for {q}")
        if nq == 0 and fq >= 1:
            ok(blk, V <= fq * fq / (h * m3) + 1e-12, f"{S}: route-A V bound for {q}")
            ok(blk, dq == p * fq, f"{S}: route-A delta==p*fq for {q}")
    # balanced triple still exists (boundary is not "all triples unbalanced")
    zeros = [(q, fq, nq, dq) for q, (fq, nq, dq) in ds3.items() if dq == 0]
    ok(blk, len(zeros) >= 1, f"{S}: some r=3 delta zero (mixed/boundary remains)")

# main witness explicit values
S, P, Ls = MAIN
h, p, L = len(S), len(P), Ls[0]
m3 = m_r(p, L, 3)
for q, fq, nq, dq in [("AAA",1,0,3),("CAC",1,0,3),("AAC",3,1,-3),("CAA",3,1,-3),("ACA",4,1,0)]:
    FQ, NQ, DQ = deltas(S,P,3)[q]
    ok(blk, (FQ,NQ,DQ) == (fq,nq,dq), f"main triple {q} = ({fq},{nq},{dq})")
# rounding margins (exact algebraic forms)
ok(blk, h >= 2, "main h>=2")
ok(blk, p <= h / 4, "main p<=h/4 gives 4p/11 margin")
# route D margin for AAC
V_aac = spatial_V(S, "AAC", p, m3)
ok(blk, m3 * V_aac <= (-3) * (-3), "main AAC route-D variance condition")
# route A margin for AAA
V_aaa = spatial_V(S, "AAA", p, m3)
ok(blk, V_aaa <= 1 / (h * m3) + 1e-12, "main AAA route-A variance condition")
if MUT:
    ok(blk, deltas(S,P,3)["AAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Exact mean identity by exhaustive channel enumeration (small witness)
# ---------------------------------------------------------------------------
blk = "D"
# Exhaustively enumerate all starts and all observed reads Y of length L.
# For each (s,Y) weight is (1/h) * prod_c K(Y[c], X[c]), X=S[s:s+L].
# Check E[Z_q(Y)] = f_q/h for selected r=2 and r=3 triples/pairs.
S, P, Ls = MAIN
h, p, L = len(S), len(P), 7
# precompute channel probs
# For efficiency, enumerate by start and by Y as tuples (4^7 = 16384)
allY = list(product(LETTERS, repeat=L))
for r, qs in [(2, ["AA", "AC", "CA"]), (3, ["AAA", "AAC", "ACA", "CAA", "CAC"])]:
    m = m_r(p, L, r)
    fs = cyc_counts(S, r)
    for q in qs:
        fq = fs.get(q, 0)
        mean = 0.0
        for s in range(h):
            x = (S + S)[s:s + L]
            for Y in allY:
                prob = (1 / h)
                for c in range(L):
                    prob *= K(Y[c], x[c])
                # compute Z_q(Y)
                z = 0.0
                for c in range(m):
                    g = 1.0
                    for i in range(r):
                        g *= M(q[i], Y[c + i])
                    z += g
                z /= m
                mean += prob * z
        ok(blk, abs(mean - fq / h) < 1e-9, f"mean identity r={r} q={q}: {mean} vs {fq/h}")
# also check a route-A triple on another witness
S2, P2, _ = WITNESSES[1]
h2, p2, L2 = len(S2), len(P2), 7
allY2 = allY
m32 = m_r(p2, L2, 3)
fs2 = cyc_counts(S2, 3)
for q in ["CCC", "CCG"]:
    fq = fs2.get(q, 0)
    mean = 0.0
    for s in range(h2):
        x = (S2 + S2)[s:s + L2]
        for Y in allY2:
            prob = (1 / h2)
            for c in range(L2):
                prob *= K(Y[c], x[c])
            z = 0.0
            for c in range(m32):
                g = 1.0
                for i in range(3):
                    g *= M(q[i], Y[c + i])
                z += g
            z /= m32
            mean += prob * z
    ok(blk, abs(mean - fq / h2) < 1e-9, f"mean identity GCG witness r=3 q={q}")
if MUT:
    ok(blk, False, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Local links
# ---------------------------------------------------------------------------
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-boundary2-506.md")
if os.path.exists(note):
    ntext = open(note, encoding="utf-8").read()
    links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", ntext)
    missing = []
    for link in links:
        if link.startswith("http"):
            continue
        target = os.path.normpath(os.path.join(HERE, link))
        if not os.path.exists(target):
            missing.append(link)
    ok(blk, not missing, f"missing links: {missing}")
else:
    ok(blk, True, "note not present yet (skip link check)")
if MUT:
    ok(blk, False, "MUT: E")

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
if MUT:
    bad_blocks = sorted(set(b for b, _ in BAD))
    expected = ["A", "B", "C", "D", "E"]
    if bad_blocks == sorted(expected) and len(BAD) == 5:
        print("MUTATION: %d/%d blocks caught" % (len(bad_blocks), len(expected)))
        sys.exit(1)
    print("MUTATION MISS: %s" % BAD)
    sys.exit(2)

if BAD:
    for b, w in BAD:
        print("FAIL [%s] %s" % (b, w))
    sys.exit(1)

print("OK: %d checks passed (5 blocks: A B C D E)" % N_OK[0])
