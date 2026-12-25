# Paper Section 8 outline: optimal noisy at `epsilon = 1/20` (#506, M4)

Status: research note; **outline only**, not the full Section 8, and not a closure
claim. Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete by this note. It collects the agreed structure, the epsilon = 1/20
result to be presented, the Lean endpoints already available, and the merged
research notes that the full section must cite. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; no other noise rate).

## 0. Placement and role

- New Section 8 follows the clean algorithmic-complexity Section
  (`paper/sections/08-algorithmic-complexity.tex`) and the synthesis Section
  (`paper/sections/08-synthesis-and-open-questions.tex`): it presents the
  noisy counterpart of the clean minimax result, not a replacement of it.
- Title (working): "Input-linear optimal reconstruction at 5% substitution
  noise".
- The section is a *motivation + statement + proof links* layer. It does not
  reprove the combinatorial core; it links to the merged notes and to the
  Lean declarations listed below.
- It must keep the distinction made in the AGENTS.md research state: the
  clean and general Bayes proofs belong in Bayesian reconstruction, and the
  noisy proof follows the definition of the noisy read model; the
  finite-sample average ML optimality statements remain the statistical
  motivation, not a novelty claim. The independent 2016 question remains the
  central research contribution.

## 1. Setting (epsilon = 1/20)

- Primitive circular DNA genomes of unknown length `G >= L >= 2`, singleton
  own-length spectrum fibre, branching permitted.
- `n` oriented iid uniform-start reads of common length `L`.
- Estimator receives neither `G` nor `B` (length-blind).
- Channel: symmetric substitution at rate `epsilon = 1/20`.
- For each `B >= L` and `0 < delta <= 1/8`, `N*(B,L,delta)` is the
  unrestricted minimax sample requirement over the class with length at most
  `B`, allowing a randomized competitor that knows `B`.
- Target: one length-blind algorithm with
  `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
  for all sufficiently large sample sizes.
- Runtime target: worst-case word-RAM `O(nL)` for `n >= 1`
  (`O(nL + L)` including empty inputs), including preprocessing and output.

## 2. Clean contrast (milestone 1, for motivation only)

- Present the clean result as the `epsilon = 0` endpoint, with its Lean
  endpoints in
  [CleanRAMResults](../../AssemblyP1/CleanRAMResults.lean) (`clean_length_blind_linear_competitive`,
  `clean_minimax_sample_bounds`) and
  [CleanRAMMinimax](../../AssemblyP1/CleanRAMMinimax.lean)
  (`threshold_eq`, `boundary_one`, `minimax_bounds`, `competitive_minimum`,
  `uniform_clean_machine`).
- The clean result is the statistical baseline; the noisy result is the
  `epsilon = 1/20` extension. No claim that the noisy constant matches the
  clean one.

## 3. Noisy algorithm (outline)

- Route: head-to-head **length-ordered tournament** (shortest candidate that
  no longer-or-equal candidate strongly beats), over an explicit finite family
  of raw-complete proposers.
- Sources: [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
  (Theorem LO-P, Theorem LO-F, Proposition 5) and
  [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC).
- The family is the reduced family `F_min` of 39 proposers of
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  (Section 2.3), with `k = 46` merged / `k = 39` reduced; cite the audited
  table and containment lattice rather than re-listing proposers.
- Length-blindness comes from Lemma 2(c) of the length-ordered note
  (`N*(|S|) <= N*(B)`), not from a size estimate `B_hat` or from `X5(5)`.
- Fast contests are the admissible Type C / Type M items of the same note
  (Section 4.1); the ELL item appears in shifted Type M form (step 3b).

## 4. Statistical guarantee (conditional form, as currently proved)

- State Theorem M2-C of
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  (Section 5) in conditional form: for every `L >= 2`, `B >= L`,
  `0 < delta <= 1/8`, every `S in C_506(L)` with `|S| <= B` and
  `S notin U(a) cup U(b)(n,delta)`, the length-ordered tournament over
  `F_min` outputs a rotation of `S` with probability at least `1 - delta`,
  at worst-case `O(nL)` work, receiving only `n, L, delta` and the reads.
- `U(a)` (truths no branch lists) and `U(b)` (listed truths not resolved by
  the fast contests) are the open sets of Sections 3 and 4 of the map; they
  are nonempty-open candidates, not proved emptiness. In particular `SPREAD2`
  is a proved member of `U(a)` at `h = L`, and `SHADOW`, `SAMECTX`, `BAL`,
  `TWO`, `O2`, `HIGH-P` are numerical members at `2L <= h < K`.
- Constant `C >= 18 * 2^4140 + 1` (dominated by the `SHORT` proposer);
  `C_LO(39) = 6.825 x 10^14`. Exact leading constants are not required by
  the scope lock.
- Do **not** state that list completeness is closed or that the residual is
  empty. The residual is contained in the `B`-known residual (Proposition 5
  of the length-ordered note) and may be smaller; no truth in the difference
  is exhibited.

## 5. Formal Lean endpoints available now

| Module | Declaration | Status |
| --- | --- | --- |
| [MainResults](../../AssemblyP1/MainResults.lean) | `noisy_maximum_likelihood_optimal`, `noisy_maximum_likelihood_optimal_randomized` | merged: finite-sample average ML optimality at any valid rate, including `1/20` |
| [Headlines](../../AssemblyP1/Headlines.lean) | `noisy_maximum_likelihood_optimal`, `noisy_maximum_likelihood_optimal_randomized`, `noisy_population_version`, `noisy_population_unique_iff`, `noisy_decay_rate`, `noisy_failure_root`, `noisy_failure_base_lt_one`, `noisy_error_classification`, `noisy_nonidentifiability` | merged: noisy population recovery, identifiability and error classification |
| [LengthOrderedRule](../../AssemblyP1/LengthOrderedRule.lean) | `shortest_unbeaten_eq_truth`, `equiv_of_unbeaten_minimal` | merged: combinatorial core (Lemma 1) |
| [LengthOrderedErrorBound](../../AssemblyP1/LengthOrderedErrorBound.lean) | `good_imp_truth`, `error_le_sum` | merged: union-bound shape (Theorem LO-P) |
| [LikelihoodRatioMarkov](../../AssemblyP1/LikelihoodRatioMarkov.lean) | finite likelihood-ratio Markov lemma | merged |
| (pending) | leantc / error-bound module for the rule | not merged into `origin/optimal-noisy` at the base of this branch; cite only when merged |
| (pending) | leanunit (spectrum of a power) | not merged; cite only when merged |

- Axiom reports for the merged modules contain only `propext`, `Classical.choice`,
  and `Quot.sound` (as in the clean milestone). No `sorry`, `admit`, or new
  axiom is introduced for the noisy result.
- The full noisy algorithm and its runtime/statistical guarantees (milestone 3)
  are **not** yet formalized; Section 8 must mark this as open work, not as
  completed.

## 6. Proof links and merged notes to cite

- Scope and milestone plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- Family and open sets: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
  (audited; repairs R-V2-1..R-V2-10 applied and merged into
  `origin/optimal-noisy` (8222bdab); further repairs R-MV2R-1 and
  R-MV2-1 also applied).
- Tournament rule and fast contests:
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
  (audited, repairs R-LO-1..R-LO-10).
- Composition route: [tournament-composition-506.md](tournament-composition-506.md).
- Residual statements:
  [near-twin-residual-506.md](near-twin-residual-506.md),
  [residual-local-structure-506.md](residual-local-structure-506.md),
  [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md).
- Clean baseline: [clean-operational-minimax-506.md](clean-operational-minimax-506.md).
- Epistemic ledger: `paper/sections/b-epistemic-ledger.tex` (update with the
  noisy rows; do not upgrade conjectures to proofs).

## 7. What the full Section 8 must not say

- No claim that milestone 2 (list completeness) is closed: `U(a)` and `U(b)`
  remain open, with named members.
- No claim that milestone 3 (Lean formalization of the noisy algorithm) is
  complete: only the combinatorial core and the noisy ML optimality
  statements are formalized.
- No claim of general lower bounds or impossibility not actually proved.
- No claim that the noisy constant equals or improves on the clean one.
- No promotion of finite computations (`SPREAD2`, `SHADOW`, etc.) to proofs
  of nonemptiness beyond what the cited notes state.

## 8. Recommended next packets (for the full section)

1. Finish and merge the pending Lean pieces (leantc error bound, leanunit),
   then add their declarations to the endpoint table above.
2. Reconcile the residual statements to the `B := |S|`, `delta/(8k)` targets
   of R-LO-5 before quoting thresholds in the paper.
3. Once M2 is stated as one theorem, replace this outline by the full
   Section 8 text and update the epistemic ledger and `AssemblyP1/MainResults.lean`
   if new public endpoints are added.
4. Build the paper and run `paper/verify-proof-links.py` / `paper/test-proof-links.py`
   after the full text lands.

## Ledger

**Question:** What should Section 8 of the paper on optimal-noisy contain for the
`epsilon = 1/20` result, and which Lean statements and merged notes support it?

**Result:** An outline only: setting, clean contrast, length-ordered tournament
algorithm, conditional statistical guarantee with open sets `U(a)`, `U(b)`,
available Lean endpoints, citation list, and explicit non-claims. No closure
of milestones 2-4.

**Epistemic class:** [judgement] for the proposed section structure and
ordering; [imported] for all theorem statements, constants, open sets and
Lean endpoints, taken from the cited merged notes and Lean modules at the
base commit of this branch; [proved] only for the combinatorial core
(`LengthOrderedRule`, `LengthOrderedErrorBound`) and the noisy ML optimality
statements already in Lean. Not Lean-checked as a new result.

**Assumptions:** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (epsilon = 1/20
only, unknown length, singleton fibre, branching, length-blind, `O(nL)`).
M2 is in conditional form (Theorem M2-C). M3 covers only the combinatorial
core and noisy ML optimality, not the full noisy algorithm.

**Evidence:** merged notes
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md),
[length-ordered-tournament-506.md](length-ordered-tournament-506.md),
[tournament-composition-506.md](tournament-composition-506.md),
[clean-operational-minimax-506.md](clean-operational-minimax-506.md); Lean
modules `MainResults`, `Headlines`, `LengthOrderedRule`,
`LengthOrderedErrorBound`, `LikelihoodRatioMarkov`; paper sections
`08-algorithmic-complexity.tex`, `08-synthesis-and-open-questions.tex`,
`b-epistemic-ledger.tex`.

**Failed approaches / not done:** Full Section 8 text, noisy algorithm
formalization (milestone 3), and closure of `U(a)` / `U(b)` are out of scope
for this packet and are not claimed.

**Recommended next packet:** Finish the pending Lean pieces (leantc, leanunit)
and the residual-statement reconciliation, then draft the full Section 8 from
this outline.

**Branch and commit:** `research/506-s51-papersec8-20261225` (based on
`origin/optimal-noisy`); commit recorded after push.
