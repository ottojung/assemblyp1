# Paper Section 8 part 2: Lean endpoint index for the noisy result (#506, M4)

Status: research note; **paper draft extension**, not a closure claim.
Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete by this note. It records the second subsection now present in
`paper/sections/08-algorithmic-complexity.tex`
(`\subsection{Lean endpoints and proof links for the noisy result}`,
label `subsec:noisy-lean-endpoints`), which extends the conditional theorem
`thm:noisy-linear-optimal-conditional` of
[paper-section8-noisy-draft-506.md](paper-section8-noisy-draft-506.md) with an
explicit Lean endpoint table. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## 1. What was added

- A second subsection appended to `paper/sections/08-algorithmic-complexity.tex`,
  after the conditional theorem subsection, listing the Lean declarations
  currently available for the noisy route and its clean contrast in a table
  (`tab:noisy-lean-endpoints`).
- Merged declarations are linked with `\LeanProof{...}{...}`; pending
  modules (`leantc`, `leanunit`) are named as targets only and are not
  linked.
- A closing paragraph restates that raw completeness, fast-contest
  admissibility and residual nonemptiness remain audited obligations, so the
  theorem stays conditional.

## 2. Lean links used in the subsection

Kernel-checked merged endpoints (table rows):

- `LengthOrderedRule.shortest_unbeaten_eq_truth`,
  `LengthOrderedRule.equiv_of_unbeaten_minimal`,
  `LengthOrderedErrorBound.good_imp_truth`,
  `LengthOrderedErrorBound.error_le_sum`,
  `LikelihoodRatioMarkov.lr_markov`,
  `MainResults.noisy_maximum_likelihood_optimal`,
  `MainResults.noisy_maximum_likelihood_optimal_randomized`,
  `Headlines.noisy_maximum_likelihood_optimal`,
  `Headlines.noisy_maximum_likelihood_optimal_randomized`,
  `CleanRAMResults.clean_length_blind_linear_competitive`,
  `CleanRAMResults.clean_minimax_sample_bounds`,
  `CleanRAMMinimax.threshold_eq`,
  `CleanRAMMinimax.boundary_one`,
  `CleanRAMMinimax.minimax_bounds`,
  `CleanRAMMinimax.competitive_minimum`,
  `CleanRAMMinimax.uniform_clean_machine`.

Pending (not linked, not merged into `origin/optimal-noisy` at this base):
`leantc` error-bound module and `leanunit` spectrum-of-a-power module.

## 3. Paper build

`paper/build.sh` (via Guix) is expected to complete with no fatal error and
to produce `paper/main.pdf`. `scripts/verify_506_paper_section8.py` and
`scripts/verify_506_paper_section8_part2.py` must both pass, together with
`scripts/check-research-docs.py`.

## 4. What this extension does not claim

- No claim that milestone 2 (list completeness) is closed: `U_a` and `U_b`
  remain nonempty, with named members (SPREAD2 in `U_a` at `h = L`;
  SHADOW, SAMECTX, BAL, TWO, O2, HIGH-P numerically at `2L <= h < K`).
- No claim that milestone 3 (Lean formalization of the noisy algorithm) is
  complete: only the combinatorial core and noisy ML optimality statements
  are formalized.
- No general lower bound; no equality or improvement of the noisy constant
  relative to the clean one.
- No promotion of finite computations to proofs beyond what the cited notes
  state.

## Ledger

**Question.** Add a precisely stated Lean endpoint index subsection to paper
Section 8 on optimal-noisy at `epsilon = 1/20`, with links to Lean
statements, without a closure claim.

**Result.** A second subsection
`\subsection{Lean endpoints and proof links for the noisy result}` with a
table of kernel-checked and pending Lean declarations is now in
`paper/sections/08-algorithmic-complexity.tex`, with a matching verifier
`scripts/verify_506_paper_section8_part2.py`.

**Epistemic class.** [imported] for theorem statements, constants and open
sets from the cited merged notes; [proved] only for the combinatorial core
(`LengthOrderedRule`, `LengthOrderedErrorBound`) and noisy ML optimality
already in Lean; [judgement] for the section structure and table grouping.
Not a new result and not Lean-checked as such.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(`epsilon = 1/20` only, unknown length, singleton fibre, branching,
length-blind, `O(nL)`). M2 remains conditional (Theorem M2-C). M3 covers
only the combinatorial core and noisy ML optimality.

**Evidence.** Extended subsection in
`paper/sections/08-algorithmic-complexity.tex`; verifier
`scripts/verify_506_paper_section8_part2.py`;
`scripts/verify_506_paper_section8.py`;
`scripts/check-research-docs.py` (passes).

**Failed approaches / not done.** Full Section 8 closure, noisy algorithm
formalization (milestone 3) and closure of `U_a`/`U_b` are out of scope and
not claimed.

**Recommended next packet.** Continue M2 residual work and pending Lean
pieces, then expand these subsections into the full Section 8 once M2 is
stated as one theorem.

**Branch and commit.** `research/506-s51-papersec8part2-20261225` (based on
`origin/optimal-noisy`); commit and push recorded after verification.
