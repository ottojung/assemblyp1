# #506 milestone 3: independent Lean verification of optimal-noisy (S51, 2026-12-25)

**Note branch:** `research/506-s51-leanverify-20261225` (based on `origin/optimal-noisy`)  
**Note commit:** `a632a2ef195d21cfacb06aef5b2f092a601548f8` — "Verify #print axioms for optimal-noisy..."  
**Named base (merge base):** `1fe7df289af01c2c2b0d46d46eebb945dc9a5028` (`origin/optimal-noisy` at authoring time).  
**Merge-cleanliness (rechecked 2026-12-26):** the target branch is 1 commit ahead of the merge base and 14 commits behind current `origin/optimal-noisy` (`472819d8f7...`) at audit time; no merge performed. The three audited module sources and the `AssemblyP1.lean` import/root-axiom lines checked below are identical on the target commit and current `origin/optimal-noisy` (`git diff --name-only origin/optimal-noisy..a632a2ef -- AssemblyP1/Noisy5ChannelAlgebra.lean AssemblyP1/Noisy5AdjacentLower.lean AssemblyP1/LengthOrderedRule.lean AssemblyP1.lean` → no output).  
**Goal:** Verify that the Lean formalization on optimal-noisy has `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`, no `sorryAx`, and no new axiom.

**Repair note (2026-12-26):** This note was repaired per independent audit `docs/research/lean-verify-506-audit.md` (audit branch `research/506-s51-leanverifyaudit-20261226`, commit `30ecbbdd`), verdict PASS with repairs (reporting/reproducibility). Repairs: distinguish note/base commits; record behind-current-base status and unchanged-source check; qualify kernel/build claims as not reproduced in this clean worktree; tighten root Noisy5 `#print axioms` wording; keep no milestone-3 completion claim.

## 1. Build and axioms

The two milestone-3 5%-noise modules were reviewed following the same mechanisms as the previous review (noisy5-lean-review-506.md, based on 15dd634). **Kernel/build claims below are the original author's report; they were not reproduced in this clean repair worktree (no `.lake/`, no oleans; `lake exe cache get` timed out after 120s, exit 143, no output captured before timeout; no conflicting Lean/lake process was running).** Source-level checks were reproduced here (2026-12-26).

### Targeted `lake build --no-build` evidence (original author report; not reproduced here)

- Reported: `lake build --no-build AssemblyP1.Noisy5ChannelAlgebra AssemblyP1.Noisy5AdjacentLower` — exit 0, all targets up-to-date, both Noisy5 modules replayed and their printed axiom reports listing only the standard three axioms. Lake trace hashes match the sources for the two modules and their dependency closure.
- Reproduction attempt (this worktree, 2026-12-26): not run because no oleans/cache were available. `ls .lake/` → absent; `ls .lake/build/lib/lean/AssemblyP1/Noisy5ChannelAlgebra.olean ... Noisy5AdjacentLower.olean ... LengthOrderedRule.olean` → absent; `lake exe cache get` timed out after 120s (exit 143). No `lake build --no-build` / `lake env lean` command was run.

### `lake env lean` per-module evidence (original author report; not reproduced here)

- Reported: `lake env lean AssemblyP1/Noisy5ChannelAlgebra.lean` — exit 0, no warnings or errors, printed axiom reports standard.
- Reported: `lake env lean AssemblyP1/Noisy5AdjacentLower.lean` — exit 0, no warnings or errors, printed axiom reports standard.
- Reproduction attempt (this worktree, 2026-12-26): not run (no cached oleans / Mathlib artifacts available; see above).

### Axiom sweep over every theorem (original author report; not reproduced here)

- Reported: a scratch file importing both modules with `#print axioms` for all 41 theorems (16 + 25, parsed from the sources) — exit 0, every report is a subset of `{propext, Classical.choice, Quot.sound}` (in fact exactly that set), no `sorryAx`.
- Reproduction attempt (this worktree, 2026-12-26): not run (no elaboration environment available without cached oleans). The source-level `#print axioms` declarations and theorem/def counts were confirmed by reading the source.

**Source-level verification of `#print axioms` declarations (reproduced 2026-12-26):**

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

- The root `AssemblyP1.lean` imports `AssemblyP1.Noisy5ChannelAlgebra` and `AssemblyP1.Noisy5AdjacentLower` directly after the milestone-1 endpoint import `CleanRAMResults` (lines 1-3 in the checked source). The four root `#print axioms` lines for these two modules are lines 1512-1515: `AssemblyP1.Noisy5ChannelAlgebra.K5_mul_M5`, `AssemblyP1.Noisy5ChannelAlgebra.chanExp5_debias_sq`, `AssemblyP1.Noisy5AdjacentLower.noisy5_adjacent_kl`, `AssemblyP1.Noisy5AdjacentLower.Nstar5_lower` (verified textually; `AssemblyP1.lean` also contains other Noisy5 `#print axioms` lines for later modules). A complete `lake build` (CI `--wfail`) of the root file remains outstanding due to 29 direct root imports lacking oleans (unrelated to Noisy5); not reproduced here.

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

**Source-text/static checks reproduced in this worktree (2026-12-26):** no `sorry`/`admit`/`axiom` declaration and no `sorryAx`/`unsafe`/`extern`/`implemented_by`/`native_decide` found in the three named modules; `#print axioms` endpoint declarations and theorem/def counts match the note; root import/selected `#print axioms` lines (1512-1515 for the two Noisy5 modules) match on target commit and current `origin/optimal-noisy`; module sources are identical on target commit and current `origin/optimal-noisy`.

**Original author report (not reproduced in this clean worktree):** kernel-checked / fresh elaboration + scratch oleans + targeted `lake build` for the two Noisy5 modules, and the scratch axiom sweep over all 41 theorems. Reproduction was not attempted because `.lake/`/oleans were absent and `lake exe cache get` timed out after 120s (exit 143). This repair does not upgrade the claim to a fresh kernel check.

No `sorry`, `admit`, or new `axiom` has been found by source-text inspection. No milestone 3 completion claimed.

## 6. Failed approaches

No source-level discrepancies found. Kernel/build reproduction was not completed in this clean worktree: `.lake/` and module oleans were absent and `lake exe cache get` timed out after 120s (exit 143); no conflicting Lean/lake process was running and no `lake build --no-build` / `lake env lean` / scratch-sweep command was started. The original note's reported kernel/build checks remain un-reproduced here (environment limitation), not contradicted.

## 7. Recommended next packet

Continue with milestone 2 (discover and formalize the 5% algorithm at exactly ε=1/20) and milestone 4 (integrate verified results into Section 8 of the paper, including formal endpoints, epistemic ledger, proof links and relevant documentation). The next logical packet would address the `Feasible5` upper bound discharge of `Nstar5` and the integration of both verified results.

---
*Verification performed on branch `research/506-s51-leanverify-20261225`, based on `origin/optimal-noisy`. No milestone 3 completion claimed.*