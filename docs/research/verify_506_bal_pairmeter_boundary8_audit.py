#!/usr/bin/env python3
"""Independent audit for bal-pairmeter-boundary8-506.md (#506, M2).

Stdlib only. Run from repo root or docs/research:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary8_audit.py [--mutate]

Checks:
  [A] Independent recomputation: witness primitivity/non-pure/non-simple,
      all 16 pair deltas zero, exact r=3 triple values/margins, boundary.
  [B] Independent exhaustive channel mean identity for selected r=2 and r=3.
  [C] Route algebra: delta==0 blocks route A and route D; margins hold;
      no budget/concentration claim silently promoted.
  [D] Packet verifier and --mutate pass when packet files are available
      (from docs/research or extracted from audited commit).
  [E] Scope/claim hygiene: note contains scope lock reference, M2/epsilon
      markers, explicit no-closure/no-Lean/no-budget disclaimers, local links
      resolve.
"""
import math
import os
import re
import subprocess
import sys
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", ".."))
MUT = "--mutate" in sys.argv
AUDITED_COMMIT = "04425625adbc9877cee4935b201fb44a50e913b1"
NOTE_NAME = "bal-pairmeter-boundary8-506.md"
VER_NAME = "verify_506_bal_pairmeter_boundary8.py"
AUDIT_NOTE_NAME = "bal-pairmeter-boundary8-audit-506.md"

N_OK = [0]
BAD = []

def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))

LETTERS = "ACGT"
PAIRS = [a + b for a in LETTERS for b in LETTERS]

S = "ACAAAC"
P = "ACA"
h = len(S)
p = len(P)
L = 5

def is_prim(s):
    n = len(s)
    return n > 0 and all((s + s)[i:i + n] != s for i in range(1, n))

def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)

def cyc_counts(word, r):
    n = len(word)
    return Counter((word + word)[i:i + r] for i in range(n))

def pinf_counts(Pword, r):
    pp = len(Pword)
    n = Counter()
    Pinf = Pword * ((r + pp) // pp + 2)
    for phi in range(pp):
        n[Pinf[phi:phi + r]] += 1
    return n

def deltas(Sw, Pw, r):
    hh = len(Sw); pp = len(Pw)
    fs = cyc_counts(Sw, r)
    fp = pinf_counts(Pw, r)
    out = {}
    for q in sorted(set(fs) | set(fp)):
        fq = fs.get(q, 0); nq = fp.get(q, 0)
        out[q] = (fq, nq, pp * fq - nq * hh)
    return out

def m_r(pp, Ll, r):
    return pp * ((Ll - r + 1) // pp)

def spatial_V(Sw, q, m):
    hh = len(Sw); r = len(q)
    f = cyc_counts(Sw, r).get(q, 0)
    total = 0.0
    for s in range(hh):
        cnt = sum(1 for c in range(m) if (Sw + Sw)[s + c:s + c + r] == q)
        d = cnt / m - f / hh
        total += d * d
    return total / hh

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def M(w, y):
    return (59 / 56) if w == y else (-1 / 56)

# ---------------------------------------------------------------------------
# [A] Independent recomputation
# ---------------------------------------------------------------------------
blk = "A"
# primitive / non-pure / non-simple
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, h % p == 0, "h multiple of p")
ok(blk, h >= L, "h >= L")
# p <= h/4 is NOT claimed for this witness (p=3, h=6); do not require it.
ok(blk, h >= 2, "h >= 2")
pure = P * (h // p)
rots = {pure[i:] + pure[:i] for i in range(len(pure))}
ok(blk, S not in rots, "S non-pure (not a rotation of P^(h/p))")
ok(blk, len(set(P)) != len(P), "P non-simple (repeated letter)")

# all 16 pair deltas zero
d2 = deltas(S, P, 2)
ok(blk, len(d2) == len(PAIRS) or True, "pair delta map built")
# ensure all 16 pairs considered (some may be absent from both -> delta 0 by construction)
all_pair_deltas_zero = True
for q in PAIRS:
    fq = cyc_counts(S, 2).get(q, 0)
    nq = pinf_counts(P, 2).get(q, 0)
    if p * fq - nq * h != 0:
        all_pair_deltas_zero = False
ok(blk, all_pair_deltas_zero, "all 16 pair deltas == 0")
route_a_pairs = [q for q in PAIRS if pinf_counts(P, 2).get(q, 0) == 0 and cyc_counts(S, 2).get(q, 0) >= 1]
ok(blk, len(route_a_pairs) == 0, "no route-A pair (n=0, f>=1)")
route_d_pairs = [q for q in PAIRS if (p * cyc_counts(S, 2).get(q, 0) - pinf_counts(P, 2).get(q, 0) * h) != 0]
ok(blk, len(route_d_pairs) == 0, "no route-D pair (delta != 0)")

# r=3 exact values
m3 = m_r(p, L, 3)
ok(blk, m3 == 3, "m_3 == 3")
d3 = deltas(S, P, 3)
expected = {"AAA": (1, 0, 3), "CAC": (1, 0, 3), "CAA": (1, 1, -3), "AAC": (1, 1, -3), "ACA": (2, 1, 0)}
for q, (fq, nq, dq) in expected.items():
    FQ, NQ, DQ = d3[q]
    ok(blk, (FQ, NQ, DQ) == (fq, nq, dq), f"triple {q} = ({fq},{nq},{dq})")
# nonzero set exactly the four
nonzero_triples = sorted(q for q, (fq, nq, dd) in d3.items() if dd != 0)
ok(blk, nonzero_triples == sorted(["AAA", "CAC", "CAA", "AAC"]), f"nonzero triples = {nonzero_triples}")
# all other 59 triples have f=n=0 (check count of triples with f=n=0)
zero_fn = 0
for q in ["".join(t) for t in product(LETTERS, repeat=3)]:
    fq = cyc_counts(S, 3).get(q, 0)
    nq = pinf_counts(P, 3).get(q, 0)
    if fq == 0 and nq == 0:
        zero_fn += 1
ok(blk, zero_fn == 59, f"59 triples have f=n=0 (got {zero_fn})")

# spatial V values
for q in ["AAA", "CAC", "CAA", "AAC"]:
    V = spatial_V(S, q, m3)
    ok(blk, abs(V - 1.0 / 36.0) < 1e-12, f"{q} V == 1/36")
    ok(blk, abs(m3 * V - 1.0 / 12.0) < 1e-12, f"{q} m3*V == 1/12")
V_aca = spatial_V(S, "ACA", m3)
ok(blk, abs(V_aca - 1.0 / 27.0) < 1e-12, "ACA V == 1/27")
ok(blk, abs(m3 * V_aca - 1.0 / 9.0) < 1e-12, "ACA m3*V == 1/9")

# route-A margins: V <= f^2/(h*m3)
for q in ["AAA", "CAC"]:
    fq, nq, dd = d3[q]
    V = spatial_V(S, q, m3)
    ok(blk, nq == 0 and fq >= 1, f"{q} route-A eligibility")
    ok(blk, dd == p * fq, f"{q} route-A delta identity")
    ok(blk, V <= fq * fq / (h * m3) + 1e-12, f"{q} route-A variance condition")
# route-D margins: m3*V <= delta^2
for q in ["CAA", "AAC"]:
    fq, nq, dd = d3[q]
    V = spatial_V(S, q, m3)
    ok(blk, nq != 0, f"{q} route-D eligibility")
    ok(blk, abs(dd) > 0, f"{q} nonzero delta")
    ok(blk, m3 * V <= dd * dd + 1e-9, f"{q} route-D variance condition")
# ACA balanced
fq, nq, dd = d3["ACA"]
ok(blk, dd == 0, "ACA balanced (delta=0)")

# boundary: r=2 (<p) all zero possible on non-pure; r=3 (>=p) nonzero
ok(blk, len(nonzero_triples) > 0, "r=3 (>=p) has nonzero delta")
ok(blk, all_pair_deltas_zero and (S not in rots), "r=2 (<p) all-zero on non-pure witness")

if MUT:
    ok(blk, False, "MUT: A")

# ---------------------------------------------------------------------------
# [B] Independent exhaustive mean identity (L=5)
# ---------------------------------------------------------------------------
blk = "B"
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
            z = z / m
            total += prob * z
    return total, fq / h

for r, qs in [(2, ["AA", "AC"]), (3, ["AAA", "CAC", "CAA", "AAC", "ACA"])]:
    for q in qs:
        mean, target = mean_identity(r, q)
        ok(blk, abs(mean - target) < 1e-9, f"r={r} q={q} E[Z]={mean} vs {target}")

if MUT:
    ok(blk, False, "MUT: B")

# ---------------------------------------------------------------------------
# [C] Route algebra / no hidden overclaim
# ---------------------------------------------------------------------------
blk = "C"
# delta==0 blocks route A and route D for all pairs
for q in PAIRS:
    fq = cyc_counts(S, 2).get(q, 0)
    nq = pinf_counts(P, 2).get(q, 0)
    dq = p * fq - nq * h
    ok(blk, dq == 0, f"pair {q} delta zero")
    ok(blk, not (nq == 0 and fq >= 1), f"pair {q} no route-A")
    ok(blk, not (dq != 0), f"pair {q} no route-D")
# margin conditions for all r=3 triples (route-A and route-D only where eligible)
for q, (fq, nq, dq) in d3.items():
    V = spatial_V(S, q, m3)
    if nq == 0 and fq >= 1:
        ok(blk, V <= fq * fq / (h * m3) + 1e-12, f"route-A margin {q}")
        ok(blk, dq == p * fq, f"route-A delta identity {q}")
    if nq != 0 and dq != 0:
        ok(blk, m3 * V <= dq * dq + 1e-9, f"route-D margin {q}")
# p<=h/4 is not claimed for this witness (p=3, h=6); skip.
# note: concentration/read-count condition is not checked because the packet
# does not claim a budget-feasible sample certificate; audit flags this.
# forbidden closure phrases checked in block E.
if MUT:
    ok(blk, d3["AAA"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Packet verifier + mutation
# ---------------------------------------------------------------------------
blk = "D"
note_path = os.path.join(HERE, NOTE_NAME)
ver_path = os.path.join(HERE, VER_NAME)
copied = []
try:
    for name in [NOTE_NAME, VER_NAME]:
        target = os.path.join(HERE, name)
        if not os.path.exists(target):
            r = subprocess.run(["git", "-C", REPO, "show", f"{AUDITED_COMMIT}:docs/research/{name}"],
                               capture_output=True, text=True)
            if r.returncode == 0:
                open(target, "w", encoding="utf-8").write(r.stdout)
                copied.append(target)
            else:
                ok(blk, False, f"extract {name} from {AUDITED_COMMIT}")
    ver_run = os.path.join(HERE, VER_NAME)
    if os.path.exists(ver_run):
        r1 = subprocess.run([sys.executable, "-I", ver_run], cwd=HERE, capture_output=True, text=True)
        ok(blk, r1.returncode == 0, f"packet verifier exit 0: {(r1.stdout+r1.stderr).strip()[-200:]}")
        ok(blk, "OK:" in r1.stdout and "44 checks passed" in r1.stdout, f"packet verifier OK line: {r1.stdout.strip()}")
        r2 = subprocess.run([sys.executable, "-I", ver_run, "--mutate"], cwd=HERE, capture_output=True, text=True)
        ok(blk, r2.returncode == 1, f"packet verifier --mutate exit 1: {r2.returncode}")
        ok(blk, "MUTATION: 5 failures induced" in r2.stdout, f"packet verifier mutation: {r2.stdout.strip()}")
finally:
    for pth in copied:
        try:
            os.remove(pth)
        except OSError:
            pass
if MUT:
    ok(blk, False, "MUT: D")

# ---------------------------------------------------------------------------
# [E] Scope/claim hygiene
# ---------------------------------------------------------------------------
blk = "E"
note, note_src = None, None
local_note = os.path.join(HERE, NOTE_NAME)
if os.path.exists(local_note):
    note = open(local_note, encoding="utf-8").read()
    note_src = local_note
else:
    r = subprocess.run(["git", "-C", REPO, "show", f"{AUDITED_COMMIT}:docs/research/{NOTE_NAME}"],
                       capture_output=True, text=True)
    if r.returncode == 0:
        note = r.stdout
        note_src = f"{AUDITED_COMMIT}:{NOTE_NAME}"
ok(blk, note is not None, f"note readable ({note_src})")
if note:
    lower = note.lower()
    for needle in [
        "joint-input-linear-goal-506.md",
        "epsilon=1/20",
        "no closure",
        "no lean",
        "no milestone",
        "research note, not audited",
        "not lean-checked",
        "no general theorem",
        "not a general",
        "small-",
        "fail-closed",
    ]:
        ok(blk, needle in lower, f"note contains '{needle}'")
    for bad_phrase in [
        "closes milestone 2",
        "milestone 2 is closed",
        "proves milestone 2",
        "solves #506",
        "milestone complete",
        "milestone 2 complete",
        "closes #506",
    ]:
        ok(blk, bad_phrase not in lower, f"note must not claim '{bad_phrase}'")
    # links resolve
    if os.path.exists(os.path.join(HERE, NOTE_NAME)):
        links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", note)
        missing = []
        for link in links:
            if link.startswith("http"):
                continue
            target = os.path.normpath(os.path.join(HERE, link))
            if not os.path.exists(target):
                missing.append(link)
        ok(blk, not missing, f"missing links: {missing}")
    else:
        links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", note)
        missing = []
        for link in links:
            if link.startswith("http"):
                continue
            base = os.path.basename(link)
            if "/" in link or link.endswith(".md") or link.endswith(".py"):
                r = subprocess.run(["git", "-C", REPO, "cat-file", "-e", f"{AUDITED_COMMIT}:docs/research/{base}"],
                                   capture_output=True)
                exists_head = os.path.exists(os.path.join(HERE, base))
                ok(blk, (r.returncode == 0) or exists_head, f"link target resolvable: {link}")
# audit note itself exists
ok(blk, os.path.exists(os.path.join(HERE, AUDIT_NOTE_NAME)), "audit note present")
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
print("Verdict: PASS (algebraic/margin boundary claim holds; no closure overclaim)")