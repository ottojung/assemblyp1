# Paper Section 8 draft: noisy optimal reconstruction at `epsilon = 1/20` (#506, M4)

Status: research note; **draft subsection in the paper**, not a closure claim.
Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete by this note. It records the subsection now present in
`paper/sections/08-algorithmic-complexity.tex`
(`\subsection{Input-linear optimal reconstruction at \varepsilon=1/20
substitution noise}`, label `subsec:noisy-linear-optimal`) and the conditional
theorem `thm:noisy-linear-optimal-conditional`, with their Lean links and
non-claims. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## 1. What was drafted

- Subsection appended to `paper/sections/08-algorithmic-complexity.tex`,
  after the clean minimax result, as the noisy counterpart (not a replacement).
- Conditional theorem `thm:noisy-linear-optimal-conditional` stating the
  M2-C guarantee: for `L>=2`, `B>=L`, `0<delta<=1/8`, every primitive
  singleton-fibre truth `S` with `|S|<=B` and `S notin U_a cup U_b(n,delta)`,
  the length-ordered tournament over `F_min` (39 proposers) outputs a
  rotation of `S` with probability at least `1-delta`, worst-case `O(nL)`,
  length-blind inputs, constant `C >= 18*2^4140+1`.
- Clean-contrast paragraph and Lean endpoint lists.
- Explicit non-claims (Section 5 below).

## 2. Lean links used in the subsection

- Combinatorial core (kernel-checked):
  `LengthOrderedRule.shortest_unbeaten_eq_truth`,
  `LengthOrderedRule.equiv_of_unbeaten_minimal`,
  `LengthOrderedErrorBound.good_imp_truth`,
  `LengthOrderedErrorBound.error_le_sum`,
  `LikelihoodRatioMarkov.lr_markov`.
- Noisy ML optimality motivation (kernel-checked):
  `MainResults.noisy_maximum_likelihood_optimal`,
  `MainResults.noisy_maximum_likelihood_optimal_randomized`,
  `Headlines.noisy_maximum_likelihood_optimal`,
  `Headlines.noisy_maximum_likelihood_optimal_randomized`.
- Clean baseline endpoints:
  `CleanRAMResults.clean_length_blind_linear_competitive`,
  `CleanRAMResults.clean_minimax_sample_bounds`,
  `CleanRAMMinimax.threshold_eq`,
  `CleanRAMMinimax.boundary_one`,
  `CleanRAMMinimax.minimax_bounds`,
  `CleanRAMMinimax.competitive_minimum`,
  `CleanRAMMinimax.uniform_clean_machine`.

## 3. Ledger entries

`paper/sections/b-epistemic-ledger.tex` now contains two rows:
- `thm-clean-linear-baseline` (partial) for the clean input-linear baseline
  endpoints above.
- `thm-noisy-linear-optimal-conditional` (conditional) for the noisy
  conditional theorem, with the five combinatorial/Markov links plus the
  noisy ML optimality links.

## 4. Paper build

`paper/build.sh` (via Guix) completes with no fatal error and produces
`paper/main.pdf` (124 pages at the draft commit). `scripts/check-headlines.py`
reports all numbered results covered.

## 5. What this draft does not claim

- No claim that milestone 2 (list completeness) is closed: `U_a` and `U_b`
  remain nonempty, with named members (SPREAD2 in `U_a` at `h=L`; SHADOW,
  SAMECTX, BAL, TWO, O2, HIGH-P numerically at `2L <= h < K`).
- No claim that milestone 3 (Lean formalization of the noisy algorithm) is
  complete: only the combinatorial core and noisy ML optimality statements
  are formalized.
- No general lower bound; no equality or improvement of the noisy constant
  relative to the clean one.
- No promotion of finite computations to proofs beyond what the cited notes
  state.

## Ledger

**Question.** Draft one precisely stated subsection of paper Section 8 on
optimal-noisy at `epsilon = 1/20`, with Lean links, without a closure claim.

**Result.** A subsection and conditional theorem
`thm:noisy-linear-optimal-conditional` are now in
`paper/sections/08-algorithmic-complexity.tex`, with matching ledger rows and
Lean links; the paper builds.

**Epistemic class.** [imported] for theorem statements, constants and open
sets from the cited merged notes; [proved] only for the combinatorial core
(`LengthOrderedRule`, `LengthOrderedErrorBound`) and noisy ML optimality
already in Lean; [judgement] for the section structure. Not a new result and
not Lean-checked as such.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(`epsilon = 1/20` only, unknown length, singleton fibre, branching,
length-blind, `O(nL)`). M2 remains conditional (Theorem M2-C). M3 covers
only the combinatorial core and noisy ML optimality.

**Evidence.** Drafted subsection in
`paper/sections/08-algorithmic-complexity.tex`; ledger rows in
`paper/sections/b-epistemic-ledger.tex`; `paper/main.pdf` build; verifier
`scripts/verify_506_paper_section8.py`; `scripts/check-research-docs.py`
(passes); `scripts/check-headlines.py` (passes).

**Failed approaches / not done.** Full Section 8 closure, noisy algorithm
formalization (milestone 3) and closure of `U_a`/`U_b` are out of scope and
not claimed.

**Recommended next packet.** Continue M2 residual work and pending Lean
pieces, then expand this subsection into the full Section 8 once M2 is
stated as one theorem.

**Branch and commit.** `research/506-s51-papersec8-20261225` (based on
`origin/optimal-noisy`); commit and push recorded after verification.
EOF
echo done