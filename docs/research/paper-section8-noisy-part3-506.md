# Paper Section 8 part 3: formalized word-RAM guard at `epsilon = 1/20` (#506, M4)

Status: research note; **paper draft extension**, not a closure claim.
Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete by this note. It records the third subsection now present in
`paper/sections/08-algorithmic-complexity.tex`
(`\subsection{Formalized word-RAM guard at \varepsilon=1/20, B=L}`,
label `subsec:noisy-formal-guard`) and the kernel-checked theorem
`thm:noisy-formal-guard`, with their Lean links and non-claims. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## 1. What was added

- A third subsection appended to `paper/sections/08-algorithmic-complexity.tex`,
  after the conditional theorem and Lean endpoint index subsections.
- Theorem `thm:noisy-formal-guard` states the kernel-checked word-RAM guard
  at `B = L`: for `L >= 2`, `0 < delta < 1/8` and
  `n >= 2^205 sampleSize L delta`, the guard runs in at most
  `803843 (n L + 1)` steps and returns the guard decision bit, with the
  design sample size at most `15000 * 10^8 N*(L, L, delta)` and the
  `u`-indexed design at most `2^200 * 15000 * 10^8 N*(L, L, 2^-u)`.
- A matching ledger row `thm-noisy-formal-guard` (status `kernel`) with the
  new Lean links.
- Explicit non-claims (Section 4 below).

## 2. Lean links used in the subsection

Kernel-checked declarations:

- `Noisy5BLGuardCapstone.e43_guardSampleSize_general` (runtime capstone at
  `B = L`, general `delta`);
- `Noisy5BLGuardSampleSize.sampleSize_le_const_mul_Nstar5` (sample
  competitiveness of the explicit design);
- `Noisy5BLGuardSampleSize.guardSample_le_const_mul_Nstar5` (the
  `u`-indexed design);
- `Noisy5BLGuardSampleSize.feasible5_sampleSize` (explicit feasible sample
  size);
- `Noisy5BLGuardSampleSize.exists_feasible5` (existence at `B = L`).

The earlier noisy endpoints remain in force:
`LengthOrderedRule.shortest_unbeaten_eq_truth`,
`LengthOrderedRule.equiv_of_unbeaten_minimal`,
`LengthOrderedErrorBound.good_imp_truth`,
`LengthOrderedErrorBound.error_le_sum`,
`LikelihoodRatioMarkov.lr_markov`,
`MainResults.noisy_maximum_likelihood_optimal`,
`MainResults.noisy_maximum_likelihood_optimal_randomized`,
`Headlines.noisy_maximum_likelihood_optimal`,
`Headlines.noisy_maximum_likelihood_optimal_randomized`, and the clean
baseline endpoints.

## 3. Paper build

`paper/build.sh` completes with no fatal error and produces
`paper/main.pdf`. `scripts/verify_506_paper_section8.py`,
`scripts/verify_506_paper_section8_part2.py` and
`scripts/verify_506_paper_section8_part3.py` must pass, together with
`scripts/check-research-docs.py`.

## 4. What this extension does not claim

- No claim that milestone 2 (list completeness) is closed: `U_a` and `U_b`
  remain nonempty, with named members (SPREAD2 in `U_a` at `h = L`;
  SHADOW, SAMECTX, BAL, TWO, O2, HIGH-P numerically at `2L <= h < K`).
- No claim that milestone 3 is complete: the formal guard is only at
  `B = L`; the `B > L` feasible sample size and the full statistical
  optimality statement remain open.
- No general lower bound; no equality or improvement of the noisy constant
  relative to the clean one.
- No promotion of finite computations to proofs beyond what the cited notes
  state.

## Ledger

**Question.** Add a precisely stated formal word-RAM guard subsection to paper
Section 8 on optimal-noisy at `epsilon = 1/20`, with links to Lean
statements, without a closure claim.

**Result.** A third subsection
`\subsection{Formalized word-RAM guard at \varepsilon=1/20, B=L}` with a
kernel-checked theorem `thm:noisy-formal-guard` and a matching ledger row
is now in `paper/sections/08-algorithmic-complexity.tex`.

**Epistemic class.** [proved] for the kernel-checked guard runtime and
sample-competitiveness statements cited; [imported] for the surrounding
conditional optimality statements, constants and open sets; [judgement] for
the section structure. Not a new mathematical result and not a closure of
milestones 2--4.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(`epsilon = 1/20` only, unknown length, singleton fibre, branching,
length-blind, `O(nL)`). The guard is formalized only at `B = L`; M2
remains conditional (Theorem M2-C).

**Evidence.** Extended subsection in
`paper/sections/08-algorithmic-complexity.tex`; ledger row
`thm-noisy-formal-guard`; verifier
`scripts/verify_506_paper_section8_part3.py`;
`scripts/verify_506_paper_section8.py`;
`scripts/verify_506_paper_section8_part2.py`;
`scripts/check-research-docs.py`.

**Inputs note.** `HANDOVER.md` and `docs/research/proofhygiene3-506.md` were
named as packet inputs but were not present in this worktree/target context;
no content was invented for them (recorded as not provided).

**Failed approaches / not done.** Full Section 8 closure, `B > L`
formalization, noisy algorithm formalization beyond the guard, and closure of
`U_a`/`U_b` are out of scope and not claimed.

**Recommended next packet.** Continue M2 residual work and the `B > L`
feasible sample size, then expand these subsections into the full Section 8
once M2 is stated as one theorem.

**Branch and commit.** Repair branch
`research/506-s51-papersec8part3repair-20261226` (based on target
`research/506-s51-papersec8part3-20261225` at `54d3c4b5`, itself on the
optimal-noisy lineage). Independent audit:
`docs/research/paper-section8-noisy-part3-506-review.md` at `fefed8ae`
(`research/506-s51-papersec8part3audit-20261226`). Commit and push recorded
after verification.
