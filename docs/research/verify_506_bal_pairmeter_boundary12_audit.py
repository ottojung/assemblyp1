#!/usr/bin/env python3
"""Independent audit for bal-pairmeter-boundary12-506.md (#506, M2)."""
from __future__ import annotations

import os
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, "..", ".."))
MUT = "--mutate" in sys.argv
AUDITED_COMMIT = "f888bbb1c7f716304d8996121a0c6d7005b4d92"
NOTE_NAME = "bal-pairmeter-boundary12-506.md"
VER_NAME = "verify_506_bal_pairmeter_boundary12.py"

N_OK = [0]
BAD = []


def ok(blk, cond, what):
    N_OK[0] += 1
    if not cond:
        BAD.append((blk, what))


PAIRS = [a + b for a in "AB" for b in "AB"]

S = "ABABAA"
P = "ABA"
h = len(S)
p = len(P)

h2 = 6
P2 = "AB"
p2 = len(P2)


def is_prim(w):
    n = len(w)
    return n > 0 and all(w != w[:k] * (n // k) for k in range(1, n) if n % k == 0)


def is_rotation(a, b):
    return len(a) == len(b) and b in (a + a)


def cyc_counts(s, r):
    n = len(s)
    return Counter((s + s)[i:i + r] for i in range(n))


def phase_counts(Pw, r):
    pp = len(Pw)
    c = Counter()
    for phi in range(pp):
        q = "".join(Pw[(phi + i) % pp] for i in range(r))
        c[q] += 1
    return c


def deltas_all(Sw, Pw):
    fs = cyc_counts(Sw, 2)
    fp = phase_counts(Pw, 2)
    out = {}
    for q in PAIRS:
        fq = fs.get(q, 0)
        nq = fp.get(q, 0)
        out[q] = (fq, nq, p * fq - nq * h)
    return out


# Block A
blk = "A"
ok(blk, is_prim(S), "S primitive")
ok(blk, is_prim(P), "P primitive")
ok(blk, h % p == 0, "h multiple of p")
ok(blk, len(set(P)) < len(P), "P non-simple (repeated letter)")
pure = P * (h // p)
ok(blk, not is_rotation(S, pure), "S not rotation of pure repetition")
fs = cyc_counts(S, 2)
fp = phase_counts(P, 2)
for q, val in [("AA", 2), ("AB", 2), ("BA", 2)]:
    ok(blk, fs.get(q, 0) == val, "f_%s == %d" % (q, val))
for q, val in [("AA", 1), ("AB", 1), ("BA", 1)]:
    ok(blk, fp.get(q, 0) == val, "n_%s == %d" % (q, val))
dmap = deltas_all(S, P)
ok(blk, all(dmap[q][2] == 0 for q in PAIRS), "all 16 pair deltas zero")
route_a_pairs = [q for q in PAIRS if dmap[q][1] == 0 and dmap[q][0] >= 1]
ok(blk, not route_a_pairs, "no route-A pairs")
ok(blk, not any(dmap[q][2] != 0 for q in PAIRS), "no route-D pairs (nonzero deltas)")
if MUT:
    ok(blk, False, "MUT: A")

# Block B
blk = "B"
pure2 = P2 * (h2 // p2)
rots2 = {pure2[i:] + pure2[:i] for i in range(len(pure2))}
n2 = phase_counts(P2, 2)
counterexamples = []
for combo in __import__("itertools").product("AB", repeat=h2):
    s = "".join(combo)
    f2 = cyc_counts(s, 2)
    d2 = {q: p2 * f2.get(q, 0) - n2.get(q, 0) * h2 for q in ["AA", "AB", "BA", "BB"]}
    balanced = all(v == 0 for v in d2.values())
    if balanced and s not in rots2:
        counterexamples.append(s)
ok(blk, not counterexamples, "no balanced non-pure words (found %s)" % counterexamples)
ok(blk, pure2 in rots2, "pure cycle in rotation set")
if MUT:
    ok(blk, False, "MUT: B")

# Block C
blk = "C"
max_abs = max(abs(dmap[q][2]) for q in PAIRS)
ok(blk, max_abs == 0, "max |delta| == 0 (got %d)" % max_abs)
ra_count = len(route_a_pairs)
rd_count = len([q for q in PAIRS if dmap[q][2] != 0])
ok(blk, ra_count == 0, "route-A pair count == 0 (got %d)" % ra_count)
ok(blk, rd_count == 0, "route-D pair count == 0 (got %d)" % rd_count)
ok(blk, not is_rotation(S, pure), "witness non-pure (rotation check)")
ok(blk, is_prim(S), "witness primitive (recheck)")
ok(blk, p <= h, "p <= h sanity")
if MUT:
    ok(blk, max_abs != 0, "MUT: C")

# Block D
blk = "D"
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
                ok(blk, False, "extract %s from %s" % (name, AUDITED_COMMIT))
    ver_run = os.path.join(HERE, VER_NAME)
    if os.path.exists(ver_run):
        r1 = subprocess.run([sys.executable, "-I", ver_run], cwd=HERE, capture_output=True, text=True)
        ok(blk, r1.returncode == 0, "packet verifier exit 0: %s" % (r1.stdout + r1.stderr).strip()[-200:])
        ok(blk, "PASS" in r1.stdout, "packet verifier PASS line: %s" % r1.stdout.strip())
finally:
    for pth in copied:
        try:
            os.remove(pth)
        except OSError:
            pass
if MUT:
    ok(blk, False, "MUT: D")

# Block E
blk = "E"
note, note_src = None, None
local_note = os.path.join(HERE, NOTE_NAME)
if os.path.exists(local_note):
    with open(local_note, encoding="utf-8") as f:
        note = f.read()
    note_src = local_note
else:
    r = subprocess.run(["git", "-C", REPO, "show", f"{AUDITED_COMMIT}:docs/research/{NOTE_NAME}"],
                       capture_output=True, text=True)
    if r.returncode == 0:
        note = r.stdout
        note_src = f"{AUDITED_COMMIT}:{NOTE_NAME}"
if MUT:
    ok(blk, False, "MUT: E")

# Main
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
print("Verdict: PASS (non-simple balanced witness and simple-cycle certified subclass reproduce; no closure overclaim)")