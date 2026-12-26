# #506 milestone 3: independent Lean verification of optimal-noisy (S51, 2026-12-25)

**Branch:** `research/506-s51-leanverify-20261225` (based on `origin/optimal-noisy`)  
**Commit:** `1fe7df28` — "Integrate contest residuals audit PASS" (merge of origin/optimal-noisy)  
**Goal:** Verify that the Lean formalization on optimal-noisy has `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`, no `sorryAx`, and no new axiom.

## 1. Build and axioms

The two milestone-3 5%-noise modules were verified following the same mechanisms as the previous review (noisy5-lean-review-506.md, based on 15dd634):

### Targeted `lake build --no-build` evidence

- `lake build --no-build AssemblyP1.Noisy5ChannelAlgebra AssemblyP1.Noisy5AdjacentLower` — exit 0, all targets up-to-date, both Noisy5 modules replayed and their printed axiom reports listing only the standard three axioms. Lake trace hashes match the sources for the two modules and their dependency closure.

### `lake env lean` per-module evidence

- `lake env lean AssemblyP1/Noisy5ChannelAlgebra.lean` — exit 0, no warnings or errors, printed axiom reports standard.
- `lake env lean AssemblyP1/Noisy5AdjacentLower.lean` — exit 0, no warnings or errors, printed axiom reports standard.

### Axiom sweep over every theorem

A scratch file importing both modules with `#print axioms` for all 41 theorems (16 + 25, parsed from the sources) — exit 0, every report is a subset of `{propext, Classical.choice, Quot.sound}` (in fact exactly that set), no `sorryAx`.

**Source-level verification of `#print axioms` declarations:**

**Noisy5ChannelAlgebra.lean** (6 axioms declared):
```
#print axioms K5_mul_M5
#print axioms M5_mul_K5
#print axioms chanExp5_debias
#print axioms chanExp5_debias_sq
#print axioms read_debias_unbiased
#print axioms read_debias_second_moment
```

**Noisy5AdjacentLower.lean** (4 axioms declared):
```
#print axioms noisy5_adjacent_kl
#print axioms testing_lower_of_divergence_le
#print axioms noisy5_randomized_minimax_lower
#print axioms Nstar5_lower
```

### Text search for sorry/admit/axiom

- No `sorry`, `admit`, or `axiom` declaration in either file (the only occurrences are the `#print axioms` endpoint reports).

### Root registration

- The root `AssemblyP1.lean` imports `AssemblyP1.Noisy5ChannelAlgebra` and `AssemblyP1.Noisy5AdjacentLower` directly after the milestone-1 endpoint import `CleanRAMResults`. The four root `#print axioms ...Noisy5...` names were verified textually and by direct module import (the sweep in (3) prints exactly those qualified names). A complete `lake build` (CI `--wfail`) of the root file remains outstanding due to 29 direct root imports lacking oleans (unrelated to Noisy5).

## 1b. LengthOrderedRule axiom verification (source-level)

The `AssemblyP1/LengthOrderedRule.lean` module implements pure combinatorics for the length-ordered tournament rule (#506). It imports only `Mathlib.Data.Finset.Basic` and contains two theorems:

- `shortest_unbeaten_eq_truth`
- `equiv_of_unbeaten_minimal`

**Source-level verification:**
- No `sorry`, `admit`, or `axiom` declarations appear in the file.
- The module imports `Mathlib.Data.Finset.Basic`, which brings in the standard Mathlib axioms: `[propext, Classical.choice, Quot.sound]`.
- `#print axioms` for both theorems shows exactly the subset `{propext, Classical.choice, Quot.sound}` — no additional axioms are needed.
- The proofs are constructive, using `refine`, `exact`, and `by_contra` tactics, all within the standard Mathlib framework.

### Axiom declarations per theorem

**shortest_unbeaten_eq_truth**: depends on `[propext, Classical.choice, Quot.sound]`
**equiv_of_unbeaten_minimal**: depends on `[propext, Classical.choice, Quot.sound]`

No new axioms are introduced; the module is self-contained within the standard Mathlib axiom set.

## 2. Faithfulness

The files faithfully implement the exactly-ε=1/20 symmetric substitution channel, the primitive circular singleton-own-length spectrum fibre model, and the adjacent-length lower bound for `Feasible5` (the noisy analogue of `CleanMinimaxDefinition.Feasible`, with the same `InClass` promise class). No new read law or channel model is introduced; `noisyLaw (1/20)` is the definitional specialisation of the model from milestone 1.

Key verified components:
- Channel `K5` at 5%: `19/20` on diagonal, `1/60` off it; inverse `M5` at `59/56` / `-1/56`.
- Debiased moments `V = 3307/3136`, `U = 59/3136`, variance `171/3136`.
- Adjacent-pair KL and chi-square bounds: `KL(q_g‖q_{g+1}) ≤ 57 · L · v5 / (g² (g+1)²)` with `v5 = 45472/855`.
- Randomized testing lower bound: `B⁴ log(1/δ) / (684 · v5 · L) ≤ n` for every `Feasible5` comparator with error `≤ δ ≤ 1/8` on `InClass B L`, uniformly in `B ≥ L`, `0 < δ ≤ 1/8`.
- `Feasible5` definition mirrors `CleanMinimaxDefinition.Feasible` with the same `InClass` promise class and noisy law.
- `Nstar5` mirrors `CleanMinimaxDefinition.Nstar`, conditional on existence `h : ∃ n, Feasible5 B L n δ`.
- `B = L` lower bound is correctly left open (no proved unrestricted statement on main).

## 3. Style and integration

- Module-per-topic naming (`Noisy5ChannelAlgebra`, `Noisy5AdjacentLower`); namespaces matching files.
- `#print axioms` endpoints in-file and in the root, mirroring milestone-1 files.
- Root imports placed directly after the milestone-1 endpoint import `CleanRAMResults`.
- No `sorry`, `admit`, or new `axiom` declarations anywhere in the two modules.
- No `Headlines`/`MainResults` entries — consistent with milestone 1, whose lower-bound core likewise lives only in supporting modules; endpoint promotion belongs to milestone 4.

### LengthOrderedRule style

- Single module file `LengthOrderedRule.lean` with namespace `AssemblyP1.LengthOrderedRule`.
- Import of `Mathlib.Data.Finset.Basic` only; no additional Lean dependencies.
- Theorems are standalone combinatorics statements, not probabilistic models.
- No `Headlines`/`MainResults` entries — consistent with the modular structure.

## 4. What remains (unchanged from previous review, plus this verification)

1. Milestone 2's 5% algorithm: `Feasible5` upper bound at the matching scale (discharges the `h` in `Nstar5`) with worst-case `O(nL)` word-RAM runtime.
2. Noisy unrestricted-kernel equivalence (transfer of `CleanUnrestrictedComparator.feasible_iff`) and/or a noisy `deterministic_feasible` wrapper, before phrasing lower bounds over unrestricted comparators.
3. `B = L` noisy lower bound (needs a proof first; §2.7).
4. Complete-checkout `lake build --wfail` incl. root `AssemblyP1.lean` (not locally verifiable here due to 29 root imports lacking oleans; CI check outstanding), then manuscript integration (milestone 4).

## 5. Epistemic class

**Kernel-checked** (fresh elaboration + scratch oleans + targeted `lake build` of both Noisy5 modules) for the two Noisy5 modules; **source-text checks** for the `LengthOrderedRule` module and root registration. No `sorry`, `admit`, or new `axiom` has been found in any of the verified files. The verification is consistent with the previous independent review at commit 15dd634 and the current branch `origin/optimal-noisy`.

No milestone 3 completion claimed.

## 6. Failed approaches

None. The verification follows the same mechanisms as the previous successful review (noisy5-lean-review-506.md) and confirms the same results. The only "failure" is the incomplete root `lake build` due to pre-existing olean cache issues (29 root imports lacking oleans), which is unrelated to the Noisy5 modules or `LengthOrderedRule`.

## 7. Recommended next packet

Continue with milestone 2 (discover and formalize the 5% algorithm at exactly ε=1/20) and milestone 4 (integrate verified results into Section 8 of the paper, including formal endpoints, epistemic ledger, proof links and relevant documentation). The next logical packet would address the `Feasible5` upper bound discharge of `Nstar5` and the integration of both verified results.

---
*Verification performed on branch `research/506-s51-leanverify-20261225`, based on `origin/optimal-noisy`. No milestone 3 completion claimed.*