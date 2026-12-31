#!/usr/bin/env python3
"""Independent audit verifier for bal-pairmeter-highp-reduction-506.md
(#506 M2, exactly epsilon=1/20).

Standard library only; deterministic. Blocks:
  A: target files exist; cited external notes are absent on optimal-noisy;
     target note is an obvious draft.
  B: merged notes contradict the target's HIGH-P/pure-periodic description,
     and contain no M_highP/P_res/P_BAL residual vocabulary.
  C: independent exact arithmetic for the channel, HIGH-P witness parameters
     and pair-meter evaluation cost.
  D: target verifier run behavior outputs, and audit note structure/links.

--mutate flips one check in every block and exits 1.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

TARGET_DIR = (
    "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/"
    "blbalanced_bal_followup17_506/docs/research"
)
TARGET_NOTE = os.path.join(TARGET_DIR, "bal-pairmeter-highp-reduction-506.md")
TARGET_VERIFIER = os.path.join(TARGET_DIR, "verify_506_bal_pairmeter_highp_reduction.py")
AUDIT_NOTE = os.path.join(HERE, "bal-pairmeter-highp-reduction-audit506-506.md")

MUT = "--mutate" in sys.argv
BAD: list[tuple[str, str]] = []
N = [0]


def ok(block: str, cond: bool, what: str) -> None:
    N[0] += 1
    if not cond:
        BAD.append((block, what))


def read(path: str) -> str:
    with open(path, encoding="utf-8") as fh:
        return fh.read()


# ---------------------------------------------------------------------------
# Block A: target existence / cited-file absence / draft markers
# ---------------------------------------------------------------------------
blk = "A"
ok(blk, os.path.isfile(TARGET_NOTE), "target note exists at external path")
ok(blk, os.path.isfile(TARGET_VERIFIER), "target verifier exists at external path")

target_text = read(TARGET_NOTE) if os.path.isfile(TARGET_NOTE) else ""
ok(blk, "... (shortened for brevity)" in target_text, "target note has placeholder text")
ok(blk, target_text.count("## Claim") == 2, "target note has duplicate ## Claim heading")
ok(blk, "No M2 closure claimed" in target_text, "target note declares no M2 closure")

for missing in [
    "highp-pure-periodic-exclusion-506.md",
    "verify_506_highp_pure_periodic_exclusion.py",
    "bal-pairmeter-certified-subclass-obstruction-506.md",
    "verify_506_bal_pairmeter_certified_subclass_obstruction.py",
]:
    ok(
        blk,
        not os.path.exists(os.path.join(HERE, missing)),
        "cited merged file absent: " + missing,
    )

doc_names = os.listdir(HERE)
pairmeter_merged = [
    name
    for name in doc_names
    if name.endswith(".md")
    and "pairmeter" in name.lower()
    and not name.startswith("bal-pairmeter-highp-reduction-audit506")
]
ok(
    blk,
    not pairmeter_merged,
    "no merged pairmeter-* note filename exists on optimal-noisy",
)

# ---------------------------------------------------------------------------
# Block B: merged definitions and absence of residual vocabulary
# ---------------------------------------------------------------------------
blk = "B"
highp_witness = read(os.path.join(HERE, "highp-witness-506.md"))
ok(
    blk,
    "planted periodic stretch" in highp_witness,
    "highp-witness defines HIGH-P via a planted periodic stretch",
)
ok(
    blk,
    "p_R(L) < 300 <= p_high(L)" in highp_witness,
    "highp-witness places planted period 300 in high-period range",
)
ok(blk, "P` primitive | yes" in highp_witness or "primitive" in highp_witness,
   "highp-witness records primitivity")

bal_highp = read(os.path.join(HERE, "bal-highp-506.md"))
ok(
    blk,
    "planted periodic stretch of period `300`" in bal_highp,
    "bal-highp defines HIGH-P as planted period-300 stretch in random base",
)

bhw = read(os.path.join(HERE, "balanced-highp-witness-506.md"))
ok(
    blk,
    "pure repetition is non-primitive" in bhw,
    "balanced-highp-witness Lemma BHP-2: pure repetition non-primitive",
)
ok(
    blk,
    "`P^17` is non-primitive and therefore not in `C_506`" in bhw,
    "balanced-highp-witness excludes HIGH-P pure repetition P^17 from C_506",
)

bhp = read(os.path.join(HERE, "balanced-highp-period-506.md"))
ok(
    blk,
    "Pure repetition `P^17` is non-primitive" in bhp
    and "not a `C_506` witness" in bhp,
    "balanced-highp-period excludes P^17 as C_506 witness",
)

bmp = read(os.path.join(HERE, "bal-meter-pair-506.md"))
ok(blk, "O(m) = O(L)" in bmp, "bal-meter-pair proves O(L) meter evaluation")
ok(blk, "O(nL)" in bmp, "bal-meter-pair proves O(nL) total meter evaluation")
ok(
    blk,
    "does not by itself give an XREP-RM branch or any closure claim" in bmp,
    "bal-meter-pair disclaims closure",
)

residual_terms = ["M_highP", "P_res", "P_BAL"]
for term in residual_terms:
    hits = []
    for name in sorted(os.listdir(HERE)):
        if not name.endswith(".md"):
            continue
        if name == "bal-pairmeter-highp-reduction-audit506-506.md":
            continue
        if term in read(os.path.join(HERE, name)):
            hits.append(name)
    ok(blk, not hits, "no merged doc mentions " + term)

# ---------------------------------------------------------------------------
# Block C: independent exact arithmetic
# ---------------------------------------------------------------------------
blk = "C"
eps = Fraction(1, 20)
K_match, K_mis = Fraction(19, 20), Fraction(1, 60)
M_match, M_mis = Fraction(59, 56), Fraction(-1, 56)
ok(blk, 3 * K_mis == eps, "channel off-diagonals total to epsilon=1/20")

for x in "ACGT":
    for w in "ACGT":
        total = Fraction(0)
        for y in "ACGT":
            total += (K_match if y == x else K_mis) * (
                M_match if y == w else M_mis
            )
        ok(
            blk,
            total == (1 if x == w else 0),
            f"inverse channel unbiasedness {x},{w}",
        )

rho = K_match * M_match**2 + 3 * K_mis * M_mis**2
ok(blk, rho == Fraction(3307, 3136), "rho = 3307/3136")

L, p, h = 1000, 300, 5100
m = p * ((L - 1) // p)
ok(blk, m == 900, "HIGH-P pair-meter m = 900")
ok(blk, m <= L - 1, "m <= L-1")
p_r = (L - 1 - (L // 2)) // 2
p_high = (L - 1) // 2
ok(blk, p_r == 249, "p_R(1000) = 249")
ok(blk, p_high == 499, "p_high(1000) = 499")
ok(blk, p_r < p <= p_high, "planted period 300 lies in high-period range")
ok(blk, Fraction(h, p) == 17 and h == 17 * p, "HIGH-P multiplicity h/p = 17")
ok(blk, 17 >= 2 and p < h, "P^17 has a shorter period 300 < 5100")

# m <= L-1 for a spread of parameters (cost linearity check)
for LL in (2, 3, 10, 100, 1000, 5100):
    for pp in range(1, LL):
        if pp * ((LL - 1) // pp) > LL - 1:
            ok(blk, False, f"m <= L-1 violated at L={LL}, p={pp}")
            break
    else:
        ok(blk, True, f"m <= L-1 at L={LL}")

# ---------------------------------------------------------------------------
# Block D: target verifier runs and audit note structure/links
# ---------------------------------------------------------------------------
blk = "D"
normal = subprocess.run(
    [sys.executable, TARGET_VERIFIER],
    capture_output=True,
    text=True,
    timeout=30,
)
ok(blk, normal.returncode == 0, "target verifier normal exit 0")
ok(
    blk,
    "OK: BAL pair-meter HIGH-P reduction verifier passed" in normal.stdout,
    "target verifier normal OK text",
)
ok(blk, normal.stderr == "", "target verifier normal stderr empty")

mutated = subprocess.run(
    [sys.executable, TARGET_VERIFIER, "--mutate"],
    capture_output=True,
    text=True,
    timeout=30,
)
ok(blk, mutated.returncode == 1, "target verifier --mutate exit 1")
ok(blk, mutated.stdout == "" and mutated.stderr == "",
   "target verifier --mutate has empty stdout and stderr")

verifier_src = read(TARGET_VERIFIER)
ok(blk, "check(False," in verifier_src, "target --mutate hardcodes check(False, ...)")
ok(blk, "[B]" not in verifier_src and "mutated bound" not in verifier_src,
   "target verifier has no [B]/mutated bound text")
ok(
    blk,
    "MUTATE = \"--mutate\" in sys.argv" in verifier_src,
    "target verifier has --mutate mode",
)

ok(blk, os.path.isfile(AUDIT_NOTE), "audit note exists")
audit_text = read(AUDIT_NOTE) if os.path.isfile(AUDIT_NOTE) else ""
ok(blk, "Verdict: FAIL" in audit_text, "audit note records FAIL verdict")
for status in ("proved", "numerical", "judgement", "false", "unstated-assumption"):
    ok(blk, status in audit_text, "audit note uses status " + status)
ok(blk, "exit code: 0" in audit_text and "exit code: 1" in audit_text,
   "audit note records exact exit codes")
ok(blk, "stdout empty; stderr empty" in audit_text,
   "audit note records empty --mutate streams")
ok(blk, "FAIL: [B] mutated bound" in audit_text,
   "audit note records the false [B] output claim")
for field in (
    "Question.",
    "Result.",
    "Epistemic class.",
    "Assumptions.",
    "Evidence.",
    "Failed approaches.",
    "Recommended next packet.",
    "Branch and commit.",
):
    ok(blk, field in audit_text, "audit ledger field present: " + field)
ok(
    blk,
    "research/506-s51-bal-followup17-audit-20261231" in audit_text,
    "audit note records branch name",
)
ok(
    blk,
    "8915e1e12a2dd5078d3d6ade153885ae18f19a9e" in audit_text,
    "audit note records base commit",
)

LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
for match in LINK.finditer(audit_text):
    raw = match.group(1).strip()
    if not raw or raw.startswith("#"):
        continue
    if raw.startswith(("http://", "https://", "mailto:")):
        continue
    target = raw.split("#", 1)[0].split("?", 1)[0]
    if not target:
        continue
    resolved = os.path.normpath(os.path.join(HERE, target))
    ok(blk, os.path.exists(resolved), "audit note link resolves: " + target)
    try:
        common = os.path.commonpath([resolved, ROOT])
        ok(blk, common == ROOT, "audit note link stays in repo: " + target)
    except ValueError:
        ok(blk, False, "audit note link path error: " + target)

# Mutation mode: make one check fail in each block.
if MUT:
    for block in ("A", "B", "C", "D"):
        ok(block, False, "MUTATION " + block)

if BAD:
    for block, what in BAD:
        print(f"FAIL [{block}] {what}", file=sys.stderr)
    print(f"FAIL: {len(BAD)} check(s) failed", file=sys.stderr)
    sys.exit(1)

print(f"OK: {N[0]} checks passed (blocks A B C D)")
sys.exit(0)
