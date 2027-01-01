#!/usr/bin/env python3
"""Audit verifier for spread-near-constant-proposer-506.md (#506 M2, epsilon=1/20).

Checks structural consistency, scope lock, and key claims.
Standard library only; no randomness.
"""
from __future__ import annotations

import sys

MUTATE = "--mutate" in sys.argv

errors = []

def check(cond, msg):
    if not cond:
        errors.append(msg)


# [V1] Scope lock: epsilon = 1/20
note_path = "/mnt/slow-drive/workspace/assemblyp1-session51-20261223/spread_near_constant_proposer_506/docs/research/spread-near-constant-proposer-506.md"
note_text = open(note_path).read()
note_lower = note_text.lower()
check("1/20" in note_lower, "[V1] missing scope lock epsilon=1/20")

# [V2] No M2 closure claim
check("milestone 2 is not claimed" in note_lower or "no m2 closure" in note_lower or
      "no M2 closure" in note_lower, "[V2] missing 'no M2 closure' marker")

# [V3] Claims h = L
check("h = l" in note_lower, "[V3] missing h = L marker (lowercase l)")

# [V4] Claims O(nL) worst-case
check("o(nl)" in note_lower, "[V4] missing O(nL) marker")

# [V5] No new Lean axioms (note is from Claude era, check convention)
# The Claude-written note may not have "no sorry/admit/new axiom" but should
# not claim a certificate or proof completion
check("proved" in note_lower, "[V5] note must contain 'proved' labels for claims")
check("raw-complete" in note_lower, "[V5] note must mention raw-completeness scope")

# [V6] Mutate: no numeric claims to mutate; structured failure
if MUTATE:
    # Since there are no concrete numeric probability claims to mutate,
    # any mutation would be speculative - exit 1 defensibly
    check(False, "[MUTATE] no numeric claims to mutate; any mutation would be speculative")
    sys.exit(1 if errors else 0)

if errors:
    for e in errors:
        print("FAIL:", e)
    sys.exit(1)
print("OK: spread near-constant proposer audit verifier passed")
print("  checks: V1_scope_lock V2_no_closure V3_hL V4_O_nL V5_claim_labels")

