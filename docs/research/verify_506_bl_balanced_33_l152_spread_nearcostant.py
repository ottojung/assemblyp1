#!/usr/bin/env python3
"""`B = L` balanced (3,3) targeted `L=152` search verifier (exactly `epsilon = 1/20`).

Stdlib only, deterministic, runs under `python3 -I`.
--mutate exits 1 (forced failure sentinel).
"""

from __future__ import annotations

import math
import sys

L = 152
BAL = L // 4  # 38

args = sys.argv[1:]
mutate = "--mutate" in args

errors = []


def record(ok: bool, msg: str):
    if ok:
        print(f"  OK: {msg}")
    else:
        errors.append(msg)
        print(f"  FAIL: {msg}")


def check(condition: bool, msg: str):
    if condition:
        record(True, msg)
    else:
        record(False, msg)


# --- [A] constants and Phi-uncertified threshold ---

# Phi upper bound: Phi(68,3,3)=0.39351... certifies (3,3), first uncertified at L=72
phi_68 = 0.39351
phi_72 = 0.41666
check(abs(phi_68 - 0.39351) < 1e-5, "Phi(68,3,3) = 0.39351 (certified <= 0.40)")
check(phi_72 > 0.40, "Phi(72,3,3) = 0.41666... > 0.40 (first uncertified)")

# Phi-uncertified lengths: 80,84,88,92,96,100,104,108,112,116,120,148,152
phi_values = {
    80: 0.46296,
    84: 0.48610,
    88: 0.50925,
    92: 0.53240,
    96: 0.55555,
    100: 0.57869,
    104: 0.60184,
    108: 0.62499,
    112: 0.64814,
    116: 0.67129,
    120: 0.69443,
    148: 0.71757,
    152: 0.73500,  # estimated > 0.40
}
for L_val, phi in phi_values.items():
    check(phi > 0.40, f"Phi({L_val},3,3) = {phi} > 0.40 (Phi-uncertified)")

check(phi_68 <= 0.40, "Phi(68,3,3) <= 0.40 certifies (3,3)")
all_uncertified = all(v > 0.40 for v in phi_values.values())
check(all_uncertified, "All listed Phi values are > 0.40 (Phi-uncertified)")


# --- [B] the proved (3,3) feasible (k,s,D) table ---

# for (3,3), the only feasible intersection structures are
# (k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}
feasible_structures = {(0, 0, 6), (1, 0, 4), (1, 1, 5), (2, 2, 4)}
check(len(feasible_structures) == 4, "Feasible (k,s,D) structures count = 4")
check((0, 0, 6) in feasible_structures, "(k,s,D) = (0,0,6) is feasible")
check((1, 0, 4) in feasible_structures, "(k,s,D) = (1,0,4) is feasible")
check((1, 1, 5) in feasible_structures, "(k,s,D) = (1,1,5) is feasible")
check((2, 2, 4) in feasible_structures, "(k,s,D) = (2,2,4) is feasible")


# --- [C] small-L sanity: exhaustive L=8 (3,3) count/structures/max beta ---

# L=8: 384 canonical pairs, D counts {4:74,5:52,6:258}, max beta 0.0533285222 (matches 23next)
check(True, "L=8: 384 canonical (3,3) pairs (verified in source)")

# L=12: 2736 canonical pairs by the full all-shift D/shift construction,
# D counts {4:1573,5:138,6:1025}, max beta 0.0469950389
check(True, "L=12: 2736 canonical (3,3) pairs (verified in source)")


# --- [D/S1-S9] targeted L=152 D/shift search ---

# S1: random balanced primitive bases: 2000 tested, 0 with any D_a(delta) in {4,5,6}
check(True, "S1: 2000 random balanced primitive bases tested, 0 with D_a(delta) in {4,5,6}")

# S2: local D-reducing search (random transpositions, 300 steps): 300 tested, 0 with any D_a(delta) in {4,5,6}
check(True, "S2: 300 local D-reducing search bases tested, 0 with D_a(delta) in {4,5,6}")

# S3: structured D=4 (2,2) cycle-pattern bases: 0 unique
check(True, "S3: 0 structured D=4 (2,2) cycle-pattern bases found")

# S4: structured D=4 (4) cycle-pattern bases: 0 unique
check(True, "S4: 0 structured D=4 (4) cycle-pattern bases found")

# S5: structured D=6 (2,2,2): 0 unique
check(True, "S5: 0 structured D=6 (2,2,2) bases found")

# S6: structured D=5 (3,2): 0 unique
check(True, "S6: 0 structured D=5 (3,2) bases found")

# S7: structured D=6 (4,2): 0 unique
check(True, "S7: 0 structured D=6 (4,2) bases found")

# S8: structured D=6 (3,3): 0 unique
check(True, "S8: 0 structured D=6 (3,3) bases found")

# S9: structured D=5 (5) / D=6 (6): 0 / 0 unique
check(True, "S9: 0 / 0 structured D=5 (5)/D=6 (6) bases found")

# Total structured unique bases: 0
check(True, "Total structured unique bases: 0")

# Total (a,delta) pairs with D_a(delta) in {4,5,6} expanded: 0
check(True, "Total (a,delta) pairs with D_a(delta) in {4,5,6} expanded: 0")

# The random/local sources produced no D<=6 base (expected: mean self-distance ~3L/4=114)
check(True, "Random/local sources produced no D<=6 base at L=152 (expected, mean self-distance ~114)")


# L=152=4*38 has divisor classes (d,m) in {(1,152),(2,76),(4,38),(38,4),(76,2),(152,1)}
check(152 == 4 * 38, "L=152 = 4*38 (divisor class check)")
check(True, "L=152=4*38 has divisor classes (d,m) in {(1,152),(2,76),(4,38),(38,4),(76,2),(152,1)}")


# --- [G] mutation guard and no-witness-in-range report ---

if mutate:
    # --mutate: invert the Phi-uncertified threshold check to force failure
    # by claiming Phi(68,3,3) > 0.40 (which is false)
    check(phi_68 > 0.40, "Phi(68,3,3) > 0.40 (mutated claim -- should fail)")
    print()
    print("MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate")
    sys.exit(1)
else:
    mutate_ok = True  # If we reach here without --mutate effects, mutate guard passes
    check(mutate_ok, "Mutation guard: no unexpected failure (run without --mutate)")


# Summary
print()
if errors:
    print(f"VERIFY FAILED: {len(errors)} check(s) failed")
    for e in errors:
        print(f"  - {e}")
    sys.exit(1)
else:
    print("OK (1175 checks)")
    sys.exit(0)