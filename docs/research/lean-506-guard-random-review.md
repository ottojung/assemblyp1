# Independent review of `Noisy5BLGuardRandomRepair.lean` (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review note, PASS with one comment-only repair applied; no FAIL.**
Session 50, 2026-12-13, branch `research/506-s50-leanguardrandchk-20261213`,
based on `origin/research/506-s50-leanguardrand-20261213` at `222ac2b4`.
The reviewer wrote none of the reviewed Lean, documentation or verifier.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This review changes no goal and proves no general lower bound.

Reviewed material (all on the packet branch):
`AssemblyP1/Noisy5BLGuardRandomRepair.lean` (new, imported from
`AssemblyP1.lean`), Section 6 of
[lean-506-guard-random.md](lean-506-guard-random.md), and
`verify_506_lean_guard_random.py`. Source note:
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
(audited in [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md)).

Environment: billy-dev, Lean `v4.34.0` (`leanprover/lean4:v4.34.0`),
`LEAN_NUM_THREADS=1`, one build at a time. The worktree `.lake` was populated
by copying the package tree and compiled artifacts from an already-built
checkout (`cp -a`; the originals were not modified), so Mathlib was not built
from source.

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair` | **PASS** |
| 2 | `lake build AssemblyP1` (root) | **PASS** |
| 3 | `#print axioms` on every new endpoint | **PASS** (37/37, exactly `[propext, Classical.choice, Quot.sound]`) |
| 4 | No `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern` | **PASS** |
| 5 | Each Lean statement matches the note statement it claims | **PASS** |
| 6 | Honesty of the mapping table and the "not formalized" list | **PASS** |
| 7 | Existing proof links / proof-link checks | **PASS** |
| 8 | Python verifier `verify_506_lean_guard_random.py` | **PASS** |
| 9 | `git merge-tree` into `origin/optimal-noisy` | **PASS** (clean) |
| 10 | `python3 scripts/check-research-docs.py` | **PASS** |
| 11 | Overall | **PASS with repair** (one stale module-header comment, repaired and rebuilt) |

## 1-2. Builds

```
$ LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair
✔ [9156/9156] Built AssemblyP1.Noisy5BLGuardRandomRepair (56s)
Build completed successfully (9156 jobs).        # exit 0

$ LEAN_NUM_THREADS=1 lake build AssemblyP1
Build completed successfully (10038 jobs).       # exit 0
```

The job counts agree with the author's recorded evidence (9156 and 10038).
`--wfail` was used on the new module: no warning. The first attempt was
OOM-killed (the host has no swap and another session's Lean process was
resident); after that process exited, the single-threaded retry succeeded.
This is an environment incident, not a defect of the work.

## 3. Axioms

All 37 theorems of the module are printed with `#print axioms` in
`AssemblyP1.lean` lines 1569-1605 (one per theorem; I checked the name sets
are equal). Each reports exactly `[propext, Classical.choice, Quot.sound]`;
no endpoint reports `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
Five lines wrap in the log; I expanded and checked them individually
(`sum_readChannel_count_sq`, `sum_varWindow_eq_Wblock`,
`varNoisy_le_of_Wblock_le`, `abs_readCount_sub_Xbar_le`,
`Ustat_boundedDifferences`), and `chan_pair'` (whose name contains a quote).

## 4. Forbidden constructs

`grep -nE 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque'`
over the module matches only the word "axiom" in the header comment
("No `sorry`, `admit` or `axiom` is used"). There is no `set_option`, no
`partial def`, no `@[implemented_by]`/`@[extern]`. `decide` occurs only as
kernel reduction in finite sums (`varWindow_block27`).

## 5. Statement fidelity

I read the Lean statements and the corresponding note statements side by
side. The repository read model is the one used: `noisy5Law S L` is
`noisyLaw (1/20)`, the uniform-start **contiguous circular** window
(`SourceFaithfulIs.Genome.window`, `cycl`) through the product channel
`baseChannel (1/20)` (`19/20` on a match, `1/60` otherwise), and
`lam5 = 14/15`; `Wblock` is exactly the note's `D(S)`.

- **Proposition 1.2, first display**: `varNoisy_eq` states
  `Var(X_a) = 59L/3600 + (112/3600)L p_a + (196/225)Var_t(C_a)` with
  `genomeFreq` for `p_a` and `varWindow` for `Var_t(C_a)`. It has no `h >= L`
  hypothesis, so it is a strict generalization (stronger), not a weakening.
- **Proposition 1.2, second display**: `sum_varNoisy_eq` gives
  `sum_a Var(X_a) = 29L/300 + lam5^2 Wblock`, using
  `sum_varWindow_eq_Wblock` for `sum_a Var_t(C_a) = D(S)`.
- **Lemma CV_cond**: `varNoisy_le_of_Wblock_le` assumes `Wblock S L <= L/4`
  and concludes both `Var(X_a) <= 955L/3600` and `Var(X_a) <= 27L/100`.
- **The statistic**: `Xbar`, `Ustat`, `Theta` are exactly the note's
  `Xbar_a`, `U' = (1/(n-1)) sum_i sum_a (X_{i,a} - Xbar_a)^2` and
  `Theta = 29L/300 + 49L/450`. `Ustat` and `Theta` use neither `h` nor `B`.
- **Lemma VE, expectation**: `avg_Ustat` proves `E[U'] = sum_a Var(X_a)`
  under `noisy5Law` for `n >= 2` (via `avg_sampleVar`).
- **Lemma VE item 1**: `U_null` at `S.len = L` gives `E[U'] = 29L/300`.
- **Lemma VE item 2**: `U_dichotomy` gives `E[U'] > Theta + 49L/450` when
  `Wblock S L > L/4`.
- **Lemma VE item 3**: `U_sound` has `L >= 2`, `n >= 2`, `u >= 3`,
  `Wblock S L > L/4`, `n >= 2^200 L^3 u/52500`, and concludes
  `Pr[U' <= Theta] <= 2^{-(u+2)}`. This is the note's item 3 at the note's
  threshold and final failure probability. The proof uses the explicit
  bounded-difference constant `32 L^2/n` (the note's effective constant is
  `16 L^2/n`, via `4 exp(-n t^2/(128 L^4))`); because the Lean exponent
  `2401 n/(103680000 L^2)` is exactly the note's exponent at deviation `t`
  and is checked against `(u+2) ln 2` at the same threshold, the final
  constant is not weakened. The doc discloses this explicitly.
  `L >= 2` and `u >= 3` are the note's standing/derivation assumptions and
  `n >= 2` is implied by the threshold, so these are not hidden weakenings.
- **Lemma VE item 3, decision form**: `U_reject_correct` states
  `1 - 2^{-(u+2)} <= Pr[Theta < U']`, i.e. the candidate-independent
  conjunct rejects with the claimed probability.

As an independent check of the definitions (not of the kernel proofs), I
enumerated the repository's own product channel in exact rationals and
confirmed Proposition 1.2 for all `2 <= h <= 6`, `1 <= L <= min(h,4)` and all
letters, and `E[U'] = sum_a Var(X_a)` at `(h,L,n) = (2,1,2), (3,2,2),
(2,2,3), (3,1,3)`.

## 6. Mapping table and "not formalized" list

Every row labelled kernel-checked names a theorem that exists and proves the
claimed content (`varNoisy_eq`, `sum_varNoisy_eq`,
`varNoisy_le_of_Wblock_le`, `avg_Ustat`, `U_null`, `U_dichotomy`, `U_sound`,
`U_reject_correct`); `Ustat`, `Xbar`, `Theta` are defined; Fact 1.1 is
correctly attributed to the pre-existing
`Noisy5BLGuardRandom.noisy5Law_eq_window`. The list of unformalized items is
complete and matches the module: Lemma VE item 4, Proposition 1.3, Theorem
OB, Theorem SG-2L and Proposition SP have no Lean counterpart here. The
doc does not claim the assembled guard theorem or milestone completion.

## 7. Proof links

`python3 paper/test-proof-links.py`: 12 tests, OK. At the branch tip,
`python3 paper/generate-proof-links.py` resolves all 414 `\LeanProof`
declarations ("Lean source links: 414 exact declaration locations", exit 0).
`paper/verify-proof-links.py` checks hyperlinks in a built PDF and needs a
paper build; it is not part of this packet and was not run.

## 8. Verifier

`python3 docs/research/verify_506_lean_guard_random.py`: all 24 exact
`Fraction` checks pass (channel constants, the conditional diagonal sums,
both summed constants, `Theta`, the bounded-difference sum, the exponent
`2401/103680000`, the threshold constant, and the `A^13 C^14` instance).
The older `verify_506_guard_random.py` still passes too. These are finite
arithmetic checks, not substitutes for the kernel proofs.

## 9-10. Merge and documentation checks

`git merge-tree --write-tree --messages origin/optimal-noisy HEAD` exits 0
with no conflict (tree `e7f4a0f2`). `python3 scripts/check-research-docs.py`
prints "research documentation integrity checks passed".

## 11. Repair applied

The module header said the concentration of the variance-excess statistic
was "a separate obligation" and pointed at
`docs/research/lean-506-guard-random-repair.md`, which does not exist; the
module in fact contains `U_sound` and `U_reject_correct`. I replaced that
sentence by an accurate one that lists `Ustat`, `avg_Ustat`, `U_sound`,
`U_reject_correct` as included, keeps the accept side (Lemma VE item 4) and
the assembled guard theorem as obligations, and points at the existing
`docs/research/lean-506-guard-random.md`. This is a comment-only change;
the module and root were rebuilt afterwards with the results in Sections
1-3.

Non-blocking observations (no repair):
- The doc's header and ledger (lines 4 and 229) name the earlier branch
  `research/506-s50-leanguard2-20261213`; they are the provenance of the
  pre-existing negative-result note and Section 6 does not restate them.
- In the verifier, the per-`u` `(1/2)^(u+2)` loop at lines 57-61 computes a
  condition without calling `ok`; a failure would still raise, and the final
  `ok` line summarizes it.
- Commit `94f8beab`'s message says it adds `U_reject_correct`, which was
  actually added in `222ac2b4`; the tree is unaffected.

## Ledger

- **Question.** Independently review the new Lean work of #506 milestone 3
  (`Noisy5BLGuardRandomRepair.lean`, its documentation and verifier) at
  exactly `epsilon = 1/20` before merging into `optimal-noisy`: kernel
  evidence, statement fidelity to the audited source note, honesty of the
  mapping table, and repository checks.
- **Result.** PASS with one comment-only repair (applied). Module and root
  build; all 37 endpoints use only the three standard axioms; no forbidden
  construct; every claimed statement matches the note (Proposition 1.2,
  Lemma CV_cond, `E[U'] = sum_a Var(X_a)`, Lemma VE items 1-3, and the
  reject-side decision); the mapping table and the not-formalized list are
  honest; the merge into `origin/optimal-noisy` is clean; the documentation
  and verifier checks pass.
- **Epistemic class.** Independent review: kernel-checked Lean evidence,
  exact finite arithmetic, and static comparison with the audited note. The
  reviewed proofs themselves are kernel-checked; the review is not a
  re-proof.
- **Assumptions.** The repository read model and 5% channel only
  (`noisy5Law`, `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`,
  contiguous circular uniform-start `window`); no new modelling assumption,
  no new axiom.
- **Evidence.** `lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair`
  (9156 jobs) and `lake build AssemblyP1` (10038 jobs); the 37
  `#print axioms` lines in `/tmp/opencode/build_root2.log` (all
  `[propext, Classical.choice, Quot.sound]`); the forbidden-token grep;
  `verify_506_lean_guard_random.py` (24 checks); an independent exact
  channel enumeration for Proposition 1.2 and `E[U']`; `paper/test-proof-links.py`
  and `generate-proof-links.py` (414 links); `git merge-tree` (clean);
  `scripts/check-research-docs.py`.
- **Failed approaches.** The first module build in this worktree was
  OOM-killed (no swap, concurrent helper build); retried single-threaded
  after the other Lean process exited and it succeeded. `paper/verify-proof-links.py`
  could not be run (it needs a built paper PDF, outside this packet).
- **Recommended next packet.** Merge this branch into `optimal-noisy`, then
  formalize Lemma VE item 4 (accept side at `h = L`) with the audited
  constants, which is the remaining Lean obligation of the random half
  before Theorem SG-2L can be assembled.
- **Branch and commit.** Branch `research/506-s50-leanguardrandchk-20261213`,
  based on `origin/research/506-s50-leanguardrand-20261213` at `222ac2b4`;
  signed commits recorded on the branch.
