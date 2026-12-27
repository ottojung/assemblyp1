# Audit: m3lopcombine-506 (6ff09d81)

Packet: independent audit of `origin/research/506-s51-m3lopcombine-20261226`
at `6ff09d816a3ace16868f3bd3b3e25736c3ef59f1` ("Add LO-P product-read
soundness discharge lemma").

Scope lock: #506 milestone 2 only (epsilon=1/20, primitive circular singleton
own-length L-spectrum fibre truths of unknown length h>=L>=2, branching
allowed, n iid uniform-start oriented reads of common length L, estimator gets
neither h nor B). No other noise rates; no general lower bounds; no milestone
completion claim.

## Files audited

Commit touches exactly 3 files:
- `AssemblyP1/LeanM3LOPFinite506.lean` (modified)
- `docs/research/leanm3lopfinite-productsound-506.md` (added)
- `PACKET-506-s51-m3lopcombine-20261226-ledger.md` (added)

## Code/claim audit: PASS

- `prodBeats qLaw Q n y g1 g2` matches the stated definition:
  `Q * ∏ i : Fin n, qLaw g2 (y i) ≤ ∏ i : Fin n, qLaw g1 (y i)`.
- `soundness_mass_of_subpmf` matches the stated claim. It unfolds `prodBeats`
  and applies `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf` with
  `p := qLaw S`, `q := qLaw g'`, `hp := hqLaw_nonneg S`,
  `hq := hqLaw_nonneg g'`, `hS_mass`, `hg'_mass`, `n`, `Q`, `hQ`. The
  hypotheses/quantifiers are exactly those needed by `lr_markov_pi_subpmf`
  (nonnegative laws, truth is a pmf, rival is a sub-pmf, `Q > 0`).
- `lop_second_half_finite_product_sound` matches the stated claim. It
  instantiates `lop_second_half_finite` with `beats := prodBeats qLaw Q n`,
  `p := fun y => ∏ i : Fin n, qLaw S (y i))`, discharges
  `hp` by `Finset.prod_nonneg (fun i _ => hqLaw_nonneg S (y i))`, and
  discharges the per-rival soundness hypothesis by
  `soundness_mass_of_subpmf ... (hqLaw_mass g' hg')`. Completeness and budget
  remain explicit caller hypotheses; no completeness/Chernoff discharge is
  claimed.
- No `sorry`, no `admit`, no `axiom` in the changed Lean file
  (`grep` over the commit's file: no matches).
- `#print axioms` lines are present for all three theorems
  (`lop_second_half_finite`, `soundness_mass_of_subpmf`,
  `lop_second_half_finite_product_sound`). By inspection the new proofs use
  only standard Lean/Mathlib tactics and delegate to
  `lr_markov_pi_subpmf`; the claimed axiom footprint
  `[propext, Classical.choice, Quot.sound]` is consistent with code structure
  but was not independently rebuilt in this worktree (see build).
- Scope/claim discipline: PASS. No noisy DNA read-model instantiation, no
  completeness discharge, no O(nL) claim, no milestone 2/3 completion claim,
  no other noise rates, no general lower bound. Note and ledger state the same
  limits.

## Build / axiom verification: BLOCKED (environment)

Targeted build was attempted in this worktree on the commit's
`AssemblyP1/LeanM3LOPFinite506.lean`:

- `lake exe cache get` hung with no output and was terminated after 300s;
  `leantar` is present on PATH
  (`/home/lubko/.janise-bin/e7ffa83c764cdd5a/item/toolchains/leanprover--lean4---v4.34.0/bin/leantar`).
- `.lake/packages/mathlib` is present but contains only `Cache/*` oleans, not
  Mathlib library oleans.
- `lake env lean -o /tmp/opencode/LeanM3LOPFinite506.olean AssemblyP1/LeanM3LOPFinite506.lean`
  failed immediately because local dependency oleans (and Mathlib oleans) are
  not built in this worktree.

This is an environment/cache limitation, not a code defect observed by this
audit. The commit note reports a successful targeted `lean` compilation against
cached Mathlib oleans in a local built worktree. Independent rebuild is
recommended on a machine/worktree with Mathlib cache available.

## Docs check: PASS

`python3 scripts/check-research-docs.py` passed on the audit branch
(origin/optimal-noisy base).

## Merge-clean vs origin/optimal-noisy: FAIL (stale branch head) / PATCH-CLEAN

- The commit's own change is a clean 3-file extension.
- `AssemblyP1/LeanM3LOPFinite506.lean` on current `origin/optimal-noisy` is
  identical to the commit's parent version (diff empty). A cherry-pick of
  `6ff09d81` onto current `origin/optimal-noisy` is therefore patch-clean.
- However the branch head `6ff09d81` is based on merge-base
  `329c25f7b9c608a50b997f47b2bf45654a36a849`, behind current
  `origin/optimal-noisy` (which includes merges 626-630). The tree diff
  `origin/optimal-noisy..6ff09d81` would delete 10 files present on current
  origin/optimal-noisy (`docs/research/506-proof-hygiene-km-lemma-m-506.md`,
  `docs/research/bl-logclose-profile-506.md`,
  `docs/research/o3-variant-column-coverage-constraint-506.md`,
  `docs/research/spread-anchor-verify-component-506.md`,
  `docs/research/two-multirun-meter-cert-506.md`, and their 5 verify scripts).
  Merging the branch head as-is would revert those files; the commit must be
  cherry-picked/rebased onto current `origin/optimal-noisy` before integration.

## Verdict

- Lean claims match stated lemma: **PASS**.
- No sorry/admit/axiom: **PASS**.
- Scope lock / no overclaim: **PASS**.
- Targeted build / #print axioms independently confirmed: **BLOCKED (environment)**.
- `check-research-docs.py`: **PASS**.
- Merge-clean vs origin/optimal-noisy: **FAIL for branch head (stale), PASS for cherry-pick of the commit**.

Overall: **PASS with repairs** (rebase/cherry-pick onto current
`origin/optimal-noisy` before integration; rebuild in a Mathlib-cached
worktree to independently confirm axiom footprint).

## Ledger

- Question: Audit commit `6ff09d81` on
  `origin/research/506-s51-m3lopcombine-20261226` for Lean claim match,
  no sorry/admit/axiom, scope lock, build/axiom check, docs check, and
  merge-cleanliness against `origin/optimal-noisy`.
- Result: Code/claim audit PASS. Build independently blocked by missing
  Mathlib cache in this worktree; no code defect found. Branch head is stale
  relative to current `origin/optimal-noisy` and would delete 10 newer files
  if merged as-is; the commit itself cherry-picks cleanly.
- Epistemic class: code inspection + local command evidence (grep, git diff,
  docs check, build attempt logs). Not a kernel-checked rebuild.
- Assumptions: Audit limited to the three changed files and their stated
  dependencies; no noisy-DNA instantiation was required or claimed.
- Evidence: `git show --name-status 6ff09d81`; source inspection of
  `AssemblyP1/LeanM3LOPFinite506.lean` and
  `AssemblyP1/LikelihoodRatioMarkov.lean`; no-match grep for
  `sorry`/`admit`/`axiom`; `python3 scripts/check-research-docs.py` PASS;
  `git merge-base`/diff showing stale branch head; failed `lake env lean`
  attempt due missing oleans.
- Failed approaches: `lake exe cache get` hung with no output (killed after
  300s); no local Mathlib oleans available for direct `lean` build.
- Recommended next packet: Rebase/cherry-pick `6ff09d81` onto current
  `origin/optimal-noisy`, rebuild target module in a Mathlib-cached worktree,
  confirm `#print axioms` output, then integrate.
- Branch/commit: `research/506-s51-m3lopcombineaudit-20261226` / (this commit).
