#!/usr/bin/env python3
"""Independent audit for bal-pairmeter-boundary2-506.md (#506, M2).

Stdlib only. Run from repo root or docs/research:
  python3 -I docs/research/verify_506_bal_pairmeter_boundary2_audit.py [--mutate]

Checks:
  [A] Independent recomputation: witness primitivity/non-pure, pair-balance
      (all 16 pair deltas zero), and exact triple values/margins for the
      main witness; boundary pattern for the other witnesses.
  [B] Independent exhaustive channel mean identity for selected r=2 and r=3
      cases (main witness) and r=3 for second witness.
  [C] Route algebra: delta==0 blocks route A and route D; route-A/route-D
      algebraic margin conditions hold where claimed; p<=h/4 holds for
      witnesses; no budget/concentration claim is silently promoted.
  [D] Packet verifier and --mutate pass when packet files are available
      (from docs/research or extracted from audited commit).
  [E] Scope/claim hygiene: note contains scope lock reference, M2/epsilon
      markers, explicit no-closure/no-Lean/no-budget-feasible-main-regime
      disclaimers, and local links resolve.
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
AUDITED_COMMIT = "038ce8894d6a9e5b6e091163bca19208829ab356"
NOTE_NAME = "bal-pairmeter-boundary2-506.md"
VER_NAME = "verify_506_bal_pairmeter_boundary2.py"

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

WITNESSES = [
    ("ACAACAAACAAC", "AAC", [7, 8]),
    ("GCGCCGCCCGCC", "CCG", [7]),
    ("AATATAATAAAT", "AAT", [7]),
]
MAIN = WITNESSES[0]

def is_prim(s):
    n = len(s)
    return n > 0 and all((s + s)[i:i + n] != s for i in range(1, n))

def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)

def cyc_counts(S, r):
    h = len(S)
    return Counter((S + S)[i:i + r] for i in range(h))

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

def K(y, x):
    return (19 / 20) if y == x else (1 / 60)

def M(w, y):
    return (59 / 56) if w == y else (-1 / 56)

def read_note():
    # Prefer local packet note if present, else extract from audited commit.
    local = os.path.join(HERE, NOTE_NAME)
    if os.path.exists(local):
        return open(local, encoding="utf-8").read(), local
    r = subprocess.run(["git", "-C", REPO, "show", f"{AUDITED_COMMIT}:{os.path.join('docs','research',NOTE_NAME)}"],
                       capture_output=True, text=True)
    if r.returncode == 0:
        return r.stdout, f"{AUDITED_COMMIT}:{NOTE_NAME}"
    return None, None

# ---------------------------------------------------------------------------
# [A] Independent recomputation
# ---------------------------------------------------------------------------
blk = "A"
for S, P, Ls in WITNESSES:
    h = len(S); p = len(P)
    ok(blk, is_prim(S), f"{S}: primitive")
    ok(blk, is_prim(P), f"{P}: primitive")
    ok(blk, h % p == 0, f"{S}: h multiple of p")
    ok(blk, not is_prim(P * (h // p)), f"{S}: pure repetition not primitive")
    ok(blk, not is_rotation(S, P * (h // p)), f"{S}: not rotation of pure repetition")
    for q in PAIRS:
        fq = cyc_counts(S, 2).get(q, 0)
        nq = cyc_counts(P, 2).get(q, 0)
        ok(blk, p * fq - nq * h == 0, f"{S}: pair delta {q} == 0")
# main witness explicit triple values
S, P, Ls = MAIN
h, p, L = len(S), len(P), Ls[0]
m3 = m_r(p, L, 3)
ok(blk, m3 == 3, "main m_3 == 3")
for q, fq, nq, dq in [("AAA",1,0,3),("CAC",1,0,3),("AAC",3,1,-3),("CAA",3,1,-3),("ACA",4,1,0)]:
    FQ, NQ, DQ = deltas(S,P,3)[q]
    ok(blk, (FQ, NQ, DQ) == (fq, nq, dq), f"main {q} = ({fq},{nq},{dq})")
    V = spatial_V(S, q, p, m3)
    if dq == 0:
        ok(blk, abs(V - 1/54) < 1e-12, f"main {q} V==1/54")
    else:
        ok(blk, abs(V - 1/48) < 1e-12, f"main {q} V==1/48")
        ok(blk, abs(m3 * V - 0.0625) < 1e-12, f"main {q} mV==0.0625")
# other witnesses boundary pattern
for S, P, Ls in WITNESSES[1:]:
    h = len(S); p = len(P); L = Ls[0]; m3 = m_r(p, L, 3)
    ds3 = deltas(S, P, 3)
    nonzero = [(q,fq,nq,dq) for q,(fq,nq,dq) in ds3.items() if dq != 0]
    zeros = [(q,fq,nq,dq) for q,(fq,nq,dq) in ds3.items() if dq == 0]
    routeA = [x for x in nonzero if x[2] == 0 and x[1] >= 1]
    routeD = [x for x in nonzero if x[2] != 0]
    ok(blk, len(routeA) >= 1, f"{S[:6]} has route-A triple")
    ok(blk, len(routeD) >= 1, f"{S[:6]} has route-D triple")
    ok(blk, len(zeros) >= 1, f"{S[:6]} has balanced triple")
# explicit examples named in note
for S,P,q,vals in [
    ("GCGCCGCCCGCC","CCG","CCC",(1,0,3)),
    ("GCGCCGCCCGCC","CCG","CCG",(3,1,-3)),
    ("AATATAATAAAT","AAT","AAA",(1,0,3)),
    ("AATATAATAAAT","AAT","AAT",(3,1,-3)),
]:
    ok(blk, deltas(S,P,3)[q] == vals, f"example {S[:4]} {q}={vals}")
if MUT:
    ok(blk, False, "MUT: A")

# ---------------------------------------------------------------------------
# [B] Independent exhaustive mean identity
# ---------------------------------------------------------------------------
blk = "B"
S, P, Ls = MAIN
h, p, L = len(S), len(P), 7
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
                z = 0.0
                for c in range(m):
                    g = 1.0
                    for i in range(r):
                        g *= M(q[i], Y[c + i])
                    z += g
                z /= m
                mean += prob * z
        ok(blk, abs(mean - fq / h) < 1e-9, f"mean r={r} {q}: {mean} vs {fq/h}")
# second witness sample
S2, P2, _ = WITNESSES[1]
h2, p2, L2 = len(S2), len(P2), 7
m32 = m_r(p2, L2, 3)
fs2 = cyc_counts(S2, 3)
for q in ["CCC", "CCG"]:
    fq = fs2.get(q, 0)
    mean = 0.0
    for s in range(h2):
        x = (S2 + S2)[s:s + L2]
        for Y in allY:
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
    ok(blk, abs(mean - fq / h2) < 1e-9, f"mean GCG r=3 {q}")
if MUT:
    ok(blk, False, "MUT: B")

# ---------------------------------------------------------------------------
# [C] Route algebra / no hidden overclaim in margins
# ---------------------------------------------------------------------------
blk = "C"
# delta==0 means no route A and no route D
for S,P,Ls in WITNESSES:
    h=len(S); p=len(P)
    for q in PAIRS:
        fq=cyc_counts(S,2).get(q,0); nq=cyc_counts(P,2).get(q,0); dq=p*fq-nq*h
        ok(blk, dq == 0, f"{S[:4]} pair {q} delta zero")
        # route A impossible
        ok(blk, not (nq == 0 and fq >= 1), f"{S[:4]} no route-A pair {q}")
        # route D impossible
        ok(blk, not (dq != 0), f"{S[:4]} no route-D pair {q}")
# p<=h/4 holds for all witnesses (route D prerequisite in Lemma PM)
for S,P,_ in WITNESSES:
    h=len(S); p=len(P)
    ok(blk, p <= h/4, f"{S[:4]} p<=h/4")
    ok(blk, h >= 2, f"{S[:4]} h>=2")
# margin conditions as stated
for S,P,Ls in WITNESSES:
    h=len(S); p=len(P); L=Ls[0]; m3=m_r(p,L,3)
    for q,(fq,nq,dq) in deltas(S,P,3).items():
        V = spatial_V(S,q,p,m3)
        if dq != 0 and nq != 0:
            ok(blk, m3*V <= dq*dq + 1e-12, f"{S[:4]} route-D margin {q}")
        if nq == 0 and fq >= 1:
            ok(blk, V <= fq*fq/(h*m3) + 1e-12, f"{S[:4]} route-A margin {q}")
            ok(blk, dq == p*fq, f"{S[:4]} route-A delta identity {q}")
# note: concentration/read-count condition is not checked here because the
# packet does not claim a budget-feasible sample certificate; audit flags this.
if MUT:
    ok(blk, deltas(MAIN[0],MAIN[1],3)["AAC"][2] == 0, "MUT: C")

# ---------------------------------------------------------------------------
# [D] Packet verifier + mutation
# ---------------------------------------------------------------------------
blk = "D"
note_path = os.path.join(HERE, NOTE_NAME)
ver_path = os.path.join(HERE, VER_NAME)
copied = []
try:
    # Ensure packet files are present in HERE (docs/research) so link checks resolve.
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
        ok(blk, "OK:" in r1.stdout and "245 checks passed" in r1.stdout, f"packet verifier OK line: {r1.stdout.strip()}")
        r2 = subprocess.run([sys.executable, "-I", ver_run, "--mutate"], cwd=HERE, capture_output=True, text=True)
        ok(blk, r2.returncode == 1, f"packet verifier --mutate exit 1: {r2.returncode}")
        ok(blk, "MUTATION: 5/5 blocks caught" in r2.stdout, f"packet verifier mutation: {r2.stdout.strip()}")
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
note, note_src = read_note()
ok(blk, note is not None, f"note readable ({note_src})")
if note:
    lower = note.lower()
    for needle in [
        "joint-input-linear-goal-506.md",
        "epsilon=1/20",
        "no closure",
        "no lean",
        "no budget-feasible m2 certificate for the main regime",
        "no general theorem",
        "small-l",
        "research note, not audited, not lean-checked",
    ]:
        ok(blk, needle in lower, f"note contains '{needle}'")
    # no forbidden closure claims
    for bad_phrase in [
        "closes milestone 2",
        "milestone 2 is closed",
        "proves milestone 2",
        "solves #506",
    ]:
        ok(blk, bad_phrase not in lower, f"note must not claim '{bad_phrase}'")
    # links resolve (when note is local)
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
        # check links against commit tree names
        links = re.findall(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)", note)
        missing = []
        for link in links:
            if link.startswith("http"):
                continue
            base = os.path.basename(link)
            # only check local research links
            if "/" in link or link.endswith('.md') or link.endswith('.py'):
                r = subprocess.run(["git", "-C", REPO, "cat-file", "-e", f"{AUDITED_COMMIT}:docs/research/{base}"],
                                   capture_output=True)
                # also allow files that exist on current HEAD
                exists_head = os.path.exists(os.path.join(HERE, base))
                ok(blk, (r.returncode == 0) or exists_head, f"link target resolvable: {link}")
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
