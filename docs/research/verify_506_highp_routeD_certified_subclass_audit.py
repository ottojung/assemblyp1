#!/usr/bin/env python3
"""Audit verifier for highp-routeD-certified-subclass-506.md (#506, M2).

Standard library only.  Independent audit checks for commit eb0bed603
(source worktree /mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup_506).
Checks:
  [A] target note/verifier exist (local or source worktree) and target verifier passes;
  [B] target verifier --mutate reports 5/5 blocks caught (target convention: exit 0);
  [C] independent numeric recomputation of key claims (params, witness CC row,
      Bbound table/budget, pure-periodic balanced complement);
  [D] audit note exists, contains PASS verdict, and local links resolve.
With --mutate: injects one failing condition per block and exits 1.
"""
import math
import os
import re
import subprocess
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup_506/docs/research"
MUT = "--mutate" in sys.argv
BAD = []
N = [0]


def ok(blk, cond, what):
    N[0] += 1
    if not cond:
        BAD.append((blk, what))


def find(name):
    local = os.path.join(HERE, name)
    if os.path.exists(local):
        return local
    src = os.path.join(SOURCE, name)
    if os.path.exists(src):
        return src
    return local


TARGET_NOTE = find("highp-routeD-certified-subclass-506.md")
TARGET_VER = find("verify_506_highp_routeD_certified_subclass.py")
AUDIT_NOTE = os.path.join(HERE, "highp-routeD-certified-subclass-506-audit.md")

# Block A: target files exist and target verifier passes
blk = "A"
ok(blk, os.path.exists(TARGET_NOTE), "target note exists")
ok(blk, os.path.exists(TARGET_VER), "target verifier exists")
if MUT:
    ok(blk, False, "MUTATION A")
else:
    r = subprocess.run([sys.executable, "-I", TARGET_VER], capture_output=True, text=True)
    ok(blk, r.returncode == 0, "target verifier passes")
    ok(blk, "OK: 71 checks passed (5 blocks: A B C D E)" in (r.stdout + r.stderr), "target verifier expected summary")

# Block B: target verifier --mutate catches 5/5 blocks
blk = "B"
if MUT:
    ok(blk, False, "MUTATION B")
else:
    r = subprocess.run([sys.executable, "-I", TARGET_VER, "--mutate"], capture_output=True, text=True)
    out = r.stdout + r.stderr
    ok(blk, r.returncode == 0, "target verifier --mutate exits 0 (target convention)")
    ok(blk, "MUTATION OK: caught 5/5 blocks: A B C D E" in out, "target mutate caught 5/5 blocks")

# Block C: independent numeric recomputation
blk = "C"
# import witness construction from source (or local)
src_dir = os.path.dirname(TARGET_VER)
sys.path.insert(0, src_dir)
import verify_506_highp_witness as VHP  # noqa: E402

S, Pword, _base = VHP.make_highp()
L = 1000
h = len(S)
p = len(Pword)
m = p * ((L - 1) // p)
ok(blk, (h, p, m) == (5100, 300, 900), "HIGH-P params h,p,m")

LETTERS = "ACGT"
RHO = F(3307, 3136)
R = F(59, 56)
LN8192 = math.log(8192)


def pair_stats(S, Pword):
    pairs = {}
    for a in LETTERS:
        for b in LETTERS:
            q = a + b
            occ = [1 if (S[i] + S[(i + 1) % len(S)]) == q else 0 for i in range(len(S))]
            fq = sum(occ)
            ssum = sum(occ[i] for i in range(m))
            cnts = [0] * len(S)
            cnts[0] = ssum
            for s in range(1, len(S)):
                ssum -= occ[s - 1]
                ssum += occ[(s + m - 1) % len(S)]
                cnts[s] = ssum
            mu = fq / len(S)
            Vq = sum((cnts[s] / m - mu) ** 2 for s in range(len(S))) / len(S)
            nq = sum(1 for i in range(len(Pword)) if (Pword[i] + Pword[(i + 1) % len(Pword)]) == q)
            dq = len(Pword) * fq - nq * len(S)
            pairs[q] = (fq, nq, dq, Vq)
    return pairs


stats = pair_stats(S, Pword)
fq, nq, dq, Vq = stats["CC"]
ok(blk, (fq, nq, dq) == (347, 29, -43800), "CC counts/delta")
ok(blk, abs(Vq - 0.00018003670952767423) < 1e-15, "CC Vq")
ok(blk, m * Vq <= dq * dq, "CC route-D variance condition")


def bbound(Delta, Vmax):
    return math.ceil(
        (
            54 * float(RHO * RHO) * h**4 / (m * Delta * Delta)
            + 18 * Vmax * h**4 / (Delta * Delta)
            + 2 * (float(R * R) + 1) * h**2 / Delta
        )
        * LN8192
    )


ok(blk, bbound(43800, Vq) == 244896, "B_D(CC) == 244896")
BUDGET = float(F(1, 52500) * h**4 / L)
ok(blk, abs(BUDGET - 12886097.142857144) < 1e-3, "budget value")
rows = [
    (43800, 0.001, 291795, True),
    (43800, 0.01, 806569, True),
    (20000, 0.001, 1340627, True),
    (20000, 0.01, 3809533, True),
    (10000, 0.001, 5263600, True),
    (10000, 0.0002, 4385767, True),
    (5000, 0.0002, 17345253, False),
]
for D, Vmax, expected, under in rows:
    got = bbound(D, Vmax)
    ok(blk, got == expected and (got <= BUDGET) == under, f"table row {D},{Vmax}")

# pure-periodic balanced complement
S_pure = (Pword * ((h // p) + 2))[:h]
pure = pair_stats(S_pure, Pword)
ok(blk, all(pure[q][2] == 0 for q in pure), "pure periodic all delta_q == 0")
ok(blk, all(pure[q][1] > 0 for q in pure), "pure periodic all pairs present in run word")
ok(blk, all(S_pure[i] == Pword[i % p] for i in range(h)), "pure periodic identity")

if MUT:
    ok(blk, bbound(5000, 0.0002) <= BUDGET, "MUTATION C")

# Block D: audit note verdict and links
blk = "D"
ok(blk, os.path.exists(AUDIT_NOTE), "audit note exists")
text = open(AUDIT_NOTE, encoding="utf-8").read() if os.path.exists(AUDIT_NOTE) else ""
ok(blk, "PASS (no repairs needed)" in text, "audit verdict PASS present")
ok(blk, "eb0bed603" in text, "audit names target commit")
ok(blk, "No M2 closure claim" in text, "audit states no M2 closure claim")
MARKDOWN_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for m in MARKDOWN_LINK.finditer(text):
    raw = m.group(1).strip()
    if not raw or raw.startswith("#") or raw.startswith(("http://", "https://", "mailto:")):
        continue
    target = raw.split("#", 1)[0].split("?", 1)[0]
    if not target:
        continue
    resolved = os.path.normpath(os.path.join(HERE, target))
    # links in audit note resolve either locally or in source
    resolved_src = os.path.normpath(os.path.join(SOURCE, target))
    ok(blk, os.path.exists(resolved) or os.path.exists(resolved_src), "link resolves: " + target)

if MUT:
    ok(blk, os.path.exists(os.path.join(HERE, "no-such-file-506.md")), "MUTATION D")

# Report
if MUT:
    blocks = ["A", "B", "C", "D"]
    caught = [b for b in blocks if any(bb == b for bb, _ in BAD)]
    missed = [b for b in blocks if b not in caught]
    if missed:
        print(f"MUTATION FAIL: missed blocks {missed}")
        sys.exit(1)
    print(f"MUTATION OK: caught {len(caught)}/4 blocks: {' '.join(caught)}")
    sys.exit(1)

if BAD:
    for blk, what in BAD:
        print(f"FAIL [{blk}] {what}")
    print(f"FAILED: {len(BAD)} failures, {N[0]} checks")
    sys.exit(1)
print(f"OK: {N[0]} checks passed (4 blocks: A B C D)")
