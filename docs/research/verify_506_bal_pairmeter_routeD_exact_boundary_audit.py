#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-routeD-exact-boundary-506.md (#506 M2).

Standard library only. Checks:
  [A] referenced files exist
  [B] audited source verifier passes
  [C] audited source verifier --mutate exits 1
  [D] independent recomputation of constants / boundary values
  [E] audit note verdict + local links resolve
  [F] independent BAL-AC family identities
  [G] research-docs integrity check passes
--mutate injects failures in every block and must exit 1.
"""

import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

MUT = "--mutate" in sys.argv
BAD = []
N = [0]


def ok(blk, cond, what):
    N[0] += 1
    if not cond:
        BAD.append((blk, what))


# Block A: referenced files exist
blk = "A"
refs = [
    "bal-pairmeter-routeD-exact-boundary-506.md",
    "bal-pairmeter-routeD-exact-boundary-506-audit.md",
    "verify_506_bal_pairmeter_routeD_exact_boundary.py",
    "verify_506_bal_pairmeter_routeD_exact_boundary_audit.py",
    "bal-meter-506.md",
    "bal-combined-pair-budget-506.md",
    "medium-and-dominant-runs-506.md",
    "xreprm-remaining-506.md",
    "joint-input-linear-goal-506.md",
]
for r in refs:
    ok(blk, os.path.exists(os.path.join(HERE, r)), "file exists: " + r)

# Block B: audited source verifier passes
blk = "B"
src = os.path.join(HERE, "verify_506_bal_pairmeter_routeD_exact_boundary.py")
if MUT:
    ok(blk, False, "MUTATION B")
else:
    r = subprocess.run([sys.executable, "-I", src], capture_output=True, text=True)
    ok(blk, r.returncode == 0, "source verifier passes")

# Block C: audited source verifier --mutate exits 1
blk = "C"
if MUT:
    ok(blk, False, "MUTATION C")
else:
    r = subprocess.run([sys.executable, "-I", src, "--mutate"], capture_output=True, text=True)
    ok(blk, r.returncode == 1, "source verifier --mutate exits 1")

# Block D: independent recomputation
blk = "D"
rho = 3307 / 3136
R = 59 / 56
c_B = 1 / 52500
ln8192 = math.log(8192)
L = 1000
p = 2
m = p * ((L - 1) // p)
H_floor = 18 * ln8192 * L / (m * c_B)
H_D = 9 * L * ln8192 / (2 * m * c_B)
ok(blk, m == 998, "m=998")
ok(blk, abs(H_D - H_floor / 4.0) < 1e-6, "H_D = H_floor/4")
ok(blk, abs(H_D - 2133094.4672291903) < 1e-6, "H_D numeric")

def D_of(h):
    return c_B * h ** 4 / (L * ln8192) - (9.0 / 2.0) * h ** 3 / m

def A_of(h):
    return (27.0 / 2.0) * rho ** 2 * h ** 4 / m

def B_of(h):
    return (R ** 2 + 1) * h ** 2

def t_star_of(h):
    d = D_of(h)
    if d <= 0:
        raise ValueError("D<=0")
    a = A_of(h)
    b = B_of(h)
    root = (b + math.sqrt(b * b + 4 * a * d)) / (2 * d)
    return math.ceil(root)

# floor boundary
ok(blk, D_of(2_133_094) <= 0, "D<=0 just below floor")
ok(blk, D_of(2_133_096) > 0, "D>0 just above floor")
# boundary-tight witness
h = 10_000_000
ok(blk, t_star_of(h) == 3008, "t_star(10^7)=3008")
# t=3007 fails, 3008 passes (original inequality)
def holds_ineq(h, t):
    return A_of(h) / (t * t) + B_of(h) / t <= D_of(h)
ok(blk, holds_ineq(h, 3008), "t=3008 passes")
ok(blk, not holds_ineq(h, 3007), "t=3007 fails")
# quadratic equivalence at boundary
def holds_quad(h, t):
    return D_of(h) * t * t - B_of(h) * t - A_of(h) >= 0
ok(blk, holds_quad(h, 3008) == holds_ineq(h, 3008), "quad/ineq agree at 3008")
ok(blk, holds_quad(h, 3007) == holds_ineq(h, 3007), "quad/ineq agree at 3007")
# just above floor empty
h3 = 2_133_096
w3 = h3 // 2
ts3 = t_star_of(h3)
ok(blk, ts3 == 3_147_107, "t_star(just above floor)=3147107")
ok(blk, ts3 > w3 - 1, "empty BAL-AC range just above floor")
# 2*H_D nonempty
h2 = 4_266_190
ok(blk, h2 >= 2 * H_D, "h2 >= 2*H_D")
ts2 = t_star_of(h2)
ok(blk, ts2 <= h2 // 2 - 1, "nonempty at 2*H_D")
# spatial condition automatic: h>=1/4
ok(blk, 10_000_000 >= 1 / 4, "spatial condition automatic")

# Block E: audit note verdict + local links
blk = "E"
note = os.path.join(HERE, "bal-pairmeter-routeD-exact-boundary-506-audit.md")
text = open(note, encoding="utf-8").read()
ok(blk, "PASS" in text, "audit verdict PASS present")
MARKDOWN_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for mm in MARKDOWN_LINK.finditer(text):
    raw = mm.group(1).strip()
    if not raw or raw.startswith("#"):
        continue
    if raw.startswith(("http://", "https://", "mailto:")):
        continue
    target = raw.split("#", 1)[0].split("?", 1)[0]
    if not target:
        continue
    resolved = os.path.normpath(os.path.join(HERE, target))
    ok(blk, os.path.exists(resolved), "link resolves: " + target)

# Block F: independent BAL-AC family identities
blk = "F"


def bal_ac(w, t):
    if not (w >= 2 and 1 <= t <= w - 1):
        raise ValueError("params out of range")
    return ("A" * (t + 1)) + ("C" * (t + 1)) + (("AC") * (w - t - 1))


def cyclic_pair_counts(word):
    out = {}
    n = len(word)
    for i in range(n):
        q = (word[i], word[(i + 1) % n])
        out[q] = out.get(q, 0) + 1
    return out


def is_primitive(word):
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word == word[d:] + word[:d]:
            return False
    return True


for w, t in [(2, 1), (5, 2), (100, 37), (2500, 13)]:
    s = bal_ac(w, t)
    h = 2 * w
    ok(blk, len(s) == h, f"length {w},{t}")
    ok(blk, is_primitive(s), f"primitive {w},{t}")
    ok(blk, s.count("A") == w and s.count("C") == w, f"letter counts {w},{t}")
    pc = cyclic_pair_counts(s)
    ok(blk, (pc.get(("A", "A"), 0), pc.get(("C", "C"), 0),
             pc.get(("A", "C"), 0), pc.get(("C", "A"), 0)) == (t, t, w - t, w - t),
        f"pair counts {w},{t}")

# Block G: research-docs integrity
blk = "G"
if MUT:
    ok(blk, False, "MUTATION G")
else:
    r = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "check-research-docs.py")],
                       capture_output=True, text=True, cwd=ROOT)
    ok(blk, r.returncode == 0, "check-research-docs.py passes")

# Mutation injection
if MUT:
    ok("A", False, "MUTATION A")
    ok("D", False, "MUTATION D")
    ok("E", os.path.exists(os.path.join(HERE, "no-such-file.md")), "MUTATION E")
    ok("F", False, "MUTATION F")
    ok("G", False, "MUTATION G")

if BAD:
    for blk, what in BAD:
        print("FAIL [" + blk + "] " + what, file=sys.stderr)
    print("FAIL: " + str(len(BAD)) + " check(s) failed", file=sys.stderr)
    sys.exit(1)

print("OK: " + str(N[0]) + " checks passed (blocks A B C D E F G)")
sys.exit(0)
