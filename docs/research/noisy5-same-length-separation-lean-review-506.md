# Independent Lean review of the same-length separation formalization (#506 milestone 3)

Status: **independent review**, session 49, on branch
`research/506-s49-lsreview-20261211`. The reviewer did not write the reviewed
code. Reviewed source, fetched from
`origin/research/506-s49-leansep-20261211` at `5943c68e` (base `13743a11`):

* `AssemblyP1/Noisy5SameLengthSeparation.lean` (1226 lines),
* its registration in `AssemblyP1.lean`,
* `docs/research/noisy5-same-length-separation-lean-506.md` with
  `docs/research/verify_506_noisy5_same_length_separation_lean.py`.

The audited analytical source is on `origin/optimal-noisy`:
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with its
independent audit [nstar6-audit-506.md](nstar6-audit-506.md), together with the
earlier reviewed 5% Lean files (`Noisy5ChannelAlgebra`, the read-law
definitions, `CleanBoundaryL.InClass`). The merge target is the current
`optimal-noisy` tip `6f9405f3`.

Scope is the #506 lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and is not
changed here: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. This
review proves no algorithm, no upper bound, no runtime statement and no
milestone completion.

Finite verifier (independent code; it imports neither the shipped verifier nor
any research-branch file):

    python3 docs/research/verify_506_noisy5_same_length_separation_lean_review.py

It ends with `0 failures`.

## Verdict summary

| # | Item | Verdict |
| --- | --- | --- |
| 1 | Build, no `sorry`/`admit`/new axiom, axiom output | **PASS** |
| 2 | Statement fidelity to the audited note, no hidden weakening | **PASS** |
| 3 | Order-1 marginal hypothesis: extra assumption or discharged by `k* >= 2`? | **PASS** (not extra beyond the audited `m >= 2` statement; implied by `k* >= 2`; not a remaining gap) |
| 4 | Merge safety into `origin/optimal-noisy` and targeted build on its tip | **PASS** |

No repair to the reviewed Lean, note or verifier is required for the four
items. One optional documentation update is recorded in §2.6.

## 1. Build and axioms (item 1)

Environment: Lake 5.0.0 / Lean `leanprover/lean4:v4.34.0`, `.lake/build`
symlinked to the shared `/home/lubko/leanbuild-s49` build and `.lake/packages`
to the shared package cache, in the reviewer worktree. Only targeted builds
were run; no root or full build was run.

This Lake version does not support the packet's `--old` flag, so the targeted
commands were:

1. `lake build AssemblyP1.Noisy5SameLengthSeparation` on a tree containing the
   reviewed commit merged into `6f9405f3`: **exit 0**,
   `Build completed successfully (9208 jobs)`, about 21 s. Warnings only
   (deprecated `if_pos`/`if_neg`/`Set.mem_setOf_eq`, unused variable/simp
   arguments, a `haveI` style hint); no errors.
2. `lake env lean AssemblyP1/Noisy5SameLengthSeparation.lean`: **exit 0**, no
   errors, the same warnings only.

`grep` over the module finds no `sorry`, no `admit` and no `axiom`
declaration. Importing the module and printing the axioms of all nine main
endpoints gives exactly the standard three, with no new axiom:

    support_ge_pow:              propext, Classical.choice, Quot.sound
    tensorK_collapse:            propext, Classical.choice, Quot.sound
    marginalAlong_transform:     propext, Classical.choice, Quot.sound
    mass_ge_of_integer:          propext, Classical.choice, Quot.sound
    kl_ge_of_first_marginal:     propext, Classical.choice, Quot.sound
    kl_ge_of_first_marginal_sq:  propext, Classical.choice, Quot.sound
    kl_ge_LB:                    propext, Classical.choice, Quot.sound
    marginal_readLaw_grid:       propext, Classical.choice, Quot.sound
    same_length_class_kl_ge:     propext, Classical.choice, Quot.sound

This also settles the reviewed note's open parenthesis that the axiom set was
"to be confirmed ... by the integrator": it is confirmed here by direct import,
without a root build.

## 2. Statement fidelity (item 2)

### 2.1 Model and definitions reused, not redefined

* `baseChannel ε x y = if x = y then 1-ε else ε/3`
  (`AssemblyP1/NoisyReadModel.lean`), so at `ε = 1/20` the diagonal is `19/20`
  and the off-diagonal is `1/60`, matching the audited note. The module proves
  `baseChannel (1/20) a b = lambda5 * [a=b] + (1-lambda5)/4` with
  `lambda5 = 14/15`; this is the note's `K = lambda I + (1-lambda) Pi`.
* `readLaw S L = circularReadPMF S L`
  (`AssemblyP1/ResearchPopulation.lean`), whose definition is the
  **uniform-start oriented circular** window law
  (`AssemblyP1/FiniteReadRecoveryGenome.lean`: every start `t : Fin S.len`
  contributes `1/S.len`, multiplicities counted). This is the benchmark's read
  law, not a re-oriented or non-uniform variant.
* `noisy5Law S L = noisyLaw (1/20) S L = transform (1/20) (readLaw S L)`
  (`AssemblyP1/Noisy5AdjacentLower.lean`), the 5% product channel applied to
  that law.
* `divergence p q = ∑ w, scalarKL (p w) (q w)` with
  `scalarKL x p = x (log x - log p) - x + p`
  (`AssemblyP1/EmpiricalDivergence.lean`); for pmfs this is the ordinary KL
  divergence in nats. The second argument is positive in the application, so
  Pinsker applies.

### 2.2 Endpoint-by-endpoint correspondence

| Audited note (nstar6) | Lean endpoint | Reviewer verdict |
| --- | --- | --- |
| Lemma 1: support `>= 2^m` | `support_ge_pow` | matches; `LineZero` is the order-`m-1` line-sum form |
| Lemma 2: `K^{tensor m} D_J = lambda^m D_J` | `tensorK_collapse`, `marginalAlong_transform`, `lineZero_marginalAlong_of_lower` | matches in ordered-coordinate form |
| first non-zero order `m` | `exists_first_marginal` | matches the note's minimum over coordinate sets |
| Lemma 3: `||D_J||_1 >= 2^m/h` | `mass_ge_of_integer` + `marginal_readLaw_grid` | matches |
| Theorem: `KL >= (1/2)(4 lambda^2)^m/h^2` | `kl_ge_of_first_marginal` | matches |
| `m >= 2` form: `8 lambda^4/h^2` | `kl_ge_of_first_marginal_sq` | matches |
| Corollary: `8 lambda^4 L/B^4` | `kl_ge_LB`, `same_length_class_kl_ge` | matches |

The endpoint `same_length_class_kl_ge` has exactly the audited hypotheses:

* `(hL : 2 ≤ L)`;
* `CleanBoundaryL.InClass B L S` and `InClass B L T`, where
  `InClass B L S = S.IsPrimitive ∧ L ≤ S.len ∧ S.len ≤ B ∧
  spectrumFibreCard S L = 1` (primitive, singleton own-length `L`-spectrum
  fibre, unknown length `h` with `L ≤ h ≤ B`);
* `(hlen : S.len = T.len)` (equal lengths);
* `(hrot : ¬ IsRotation T S)` (distinct, non-rotation truths);
* `(hcomp : ∀ e : Fin 1 → Fin L, Function.Injective e →
  marginalAlong e (fun u => readLaw S L u - readLaw T L u) = 0)`, i.e. every
  order-1 marginal of the clean difference vanishes;

and concludes
`8 * lambda5^4 * L / B^4 ≤ divergence (noisy5Law S L) (noisy5Law T L)`.

Two apparent differences from the note's prose are not weakenings:

1. The note's Corollary says "with different read laws"; the Lean statement
   instead assumes non-rotation and derives different read laws from the
   singleton fibre via `SingletonLengthSeparation.equal_law_rotation`. This is
   the same upgrade the note's class hypotheses are for, and it is not hidden.
2. The note's Corollary says `k* >= 3`; the Lean statement uses the order-1
   vanishing directly (item 3 below).

`marginal_readLaw_grid` has `(hlen : S.len = T.len)` and returns
`∃ z : ℤ, ... = z / S.len`, exactly the common-length `(1/h)ℤ` grid of the
note's Lemma 3. `kl_ge_LB` carries `2 ≤ m`, `2 ≤ L`, `L ≤ h`, `h ≤ B` and the
`L/B^4` conclusion; all are discharged in `same_length_class_kl_ge`
(`2 ≤ m` from total mass zero plus the order-1 hypothesis, `L ≤ h` and `h ≤ B`
from `InClass`, `h = S.len > 0` from the genome).

### 2.3 No vacuous hypotheses

The finite verifier exhibits a simultaneous witness at `L = B = h = 3`:
`S = ACG`, `T = AGC`. Both are primitive, have `3 ≤ len ≤ 3`, and have
singleton own-length 3-spectrum fibre (enumerating all 64 length-3 words and
their rotation classes); they have equal one-letter composition, are not
rotations, and every order-1 marginal of `D` vanishes. The order-2 marginals
lie on the `(1/h)ℤ` grid, and the exact read laws give
`KL(noisy S || noisy T) = 6.130995...`, which clears both
`8 lambda^4 L/B^4 = 0.224840...` and `8 lambda^4/h^2 = 0.674520...`.
So the endpoint's hypotheses are satisfiable and its conclusion is
non-trivial on that witness.

### 2.4 No wrong KL and no hidden weakening found

The divergence is the project's standard finite KL, over the full oriented
read universe `(Fin L → DNA)`, between the two 5% noisy laws. The proof route
uses Pinsker on the full noisy laws plus `l1` contraction of the marginal
(`l1_marginalAlong_le`) instead of the note's data-processing-then-Pinsker on
the marginals; both give the same lower bound, and the `l1` contraction is a
valid substitute. The support, collapse and mass lemmas are if anything stated
slightly more generally than the note (no total-mass hypothesis is needed for
the collapse; `LineZero` suffices), which cannot weaken the conclusion.

### 2.5 Minor coverage note (not a repair)

The general Theorem's `m = 1` case, `KL >= 2 lambda^2/h^2`, is not an endpoint:
the class endpoint assumes order-1 vanishing, so it only covers `m >= 2`. The
audited note's Corollary does not claim the `k* = 1` case either, so this is
not a divergence from the audited statement. If the milestone-3 assembly
later needs `k* = 1` pairs, that is a separate formalization.

### 2.6 Optional documentation update

The reviewed note §5 says the axiom set is to be confirmed on a root build by
the integrator. Since this review confirmed it by direct import (§1), the
sentence could be updated to say so. This is documentation only; nothing in
the Lean or the verifier needs to change.

## 3. The order-1 marginal hypothesis (item 3)

**Not an extra assumption beyond the audited `m >= 2` statement.** The audited
Theorem itself does not assume it: `KL >= (1/2)(4 lambda^2)^m/h^2` holds for
every `m >= 1`. The audited `8 lambda^4` Corollary assumes equal one-letter
composition, which is exactly the Lean hypothesis `hcomp`. The audit
(nstar6-audit §6, verdict 5) records that `k* >= 2` already implies equal
one-letter composition, so `k* >= 3` in the note is sufficient but not sharp.

Hence `hcomp` is **discharged by `k* >= 2`** at the caller level, and it is
**not a remaining gap** for the `k* >= 2` (hence `k* >= 3`) pairs. The Lean
module does not define `k*`; it takes the equivalent order-1 condition
explicitly. The only case not covered by the endpoint is `k* = 1`, which is
also not covered by the audited Corollary (see §2.5).

## 4. Merge safety into `origin/optimal-noisy` (item 4)

The reviewed commit `5943c68e` was merged (without committing) into the
current `optimal-noisy` tip `6f9405f3` in the reviewer worktree:

* `git merge --no-commit --no-ff 5943c68e`: **clean**, no conflict.
  `AssemblyP1.lean` auto-merged; the module, note and shipped verifier are
  added.
* On that merged tree, `lake build AssemblyP1.Noisy5SameLengthSeparation`
  succeeded (§1), so the module builds against the current tip, not only
  against its own base `13743a11`.
* `python3 docs/research/verify_506_noisy5_same_length_separation_lean.py`:
  `0 failures`.
* `python3 scripts/check-research-docs.py`: `research documentation integrity
  checks passed`.

The merge was then aborted; the reviewed branch was not edited. This review
branch contains only this note and its verifier.

## 5. What this review does not do

* It does not re-prove the Lean theorems; it checks their statements against
  the audited note, their axiom footprint and their build.
* It does not run a root or full build (per the packet), so it does not
  independently check the whole `AssemblyP1.lean` import graph; the targeted
  module build and the merge test are the requested evidence.
* It does not decide the cross-length question, does not give an upper bound
  or optimal constant, and does not claim any milestone completion.

## Ledger

* **Question.** Independently review the same-length separation Lean
  formalization at `5943c68e`: build/axioms, statement fidelity to the audited
  nstar6 note, the status of the order-1 marginal hypothesis, and merge safety
  into `optimal-noisy`.
* **Result.** All four items PASS. The module builds, has no
  `sorry`/`admit`/new axiom, and all nine main endpoints depend only on
  `propext`, `Classical.choice` and `Quot.sound`. The statements match the
  audited note with the same hypotheses (`eps = 1/20`, `2 ≤ L ≤ h ≤ B`, equal
  lengths, in-class, non-rotation, order-1 vanishing) and no hidden weakening.
  The order-1 hypothesis is exactly the audited `m >= 2` condition and is
  implied by `k* >= 2`; it is not a remaining gap. The reviewed commit merges
  cleanly into `6f9405f3` and the module builds there.
* **Epistemic class.** Independent code/statement review plus targeted
  kernel-checked build and finite corroboration; no new mathematical proof.
* **Assumptions.** The #506 scope lock; the shared Lean build cache; the
  audited nstar6 note as the analytical source.
* **Evidence.** Targeted build and single-file elaboration (exit 0);
  `#print axioms` output (standard three only); the independent verifier
  `verify_506_noisy5_same_length_separation_lean_review.py` (`0 failures`);
  clean merge into `6f9405f3`; shipped verifier and docs check passing.
* **Failed approaches.** None needed; no claim failed. The only environment
  deviation is that Lake 5.0.0 does not accept the packet's `--old` flag, so
  the plain targeted module build was used.
* **Recommended next packet.** Integrate the module into the milestone-3
  lower-bound assembly, and (only if `k* = 1` pairs are needed) formalize the
  `m = 1` endpoint `2 lambda^2/h^2`. The same-length optimal constant and a
  matching upper bound remain open.
* **Branch and commit.** `research/506-s49-lsreview-20261211`; commit recorded
  in the branch history. The reviewed branch was not edited.
