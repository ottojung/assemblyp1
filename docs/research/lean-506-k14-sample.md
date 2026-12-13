# Lean order-15 inversion: the corrected home-class characterisation and the `r = 15` sample bound (#506 milestone 3)

Status: **Lean formalization record.** Session 50, 2026-12-13, branch
`research/506-s50-leank14b-20261213`, based on `origin/optimal-noisy`
(`2943c0b7`) fast-forwarded to `origin/s50-integrate-128` (`21743dd1`), where
the order-15 inversion formalization is merged. Exactly `eps = 1/20`; no
other noise rate is considered. This is a Lean verification record, not a
new decoder and not a milestone completion.

Reviewed sources: [lean-506-k14-inversion.md](lean-506-k14-inversion.md) and
its independent review
[lean-506-k14-inversion-audit-506.md](lean-506-k14-inversion-audit-506.md),
which confirmed only `H_inv -> H_10` and `k* <= 15`, refuted the converse by
`0^15 1` at `L = 16`, and stated the corrected relation
`H_inv = (H_10 cap {k* <= 15}) cap {forced}` with the single-cycle clause
automatic. [x10-k14-506.md](x10-k14-506.md) is the source note.

No `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `implemented_by` is
introduced. `#print axioms` on every endpoint listed below reports only
`propext`, `Classical.choice` and `Quot.sound`.

## 1. The corrected characterisation is kernel-checked

In `AssemblyP1/X10K14Inversion.lean` (definitions unchanged):

* `forced_singleCycle`: for primitive `S`, if the `14 -> 15` successor map is
  forced then it is a single `L`-cycle. The proof shows the map is a
  permutation of the `14`-mer support (every node has an actual predecessor)
  and that the window sequence is its orbit, which is injective by
  primitivity (`window14_injective`, via the forced propagation of equal
  `14`-windows to a period).
* `HInv_iff`: `HInv S ↔ H10 S ∧ WindowsDistinct 15 S ∧ Forced S`, with no
  `15 <= L` hypothesis. This is the strongest correct form of the review's
  relation on the merged definitions.
* `HInv_iff_kStar`: at `15 <= L`, `HInv S ↔ H10 S ∧ kStar S <= 15 ∧ Forced S`,
  the audit's level form.
* The counterexample stays `levelFifteen_not_hInv` (the word `0^15 1` is in
  `H_10 cap {k* <= 15}` and not in `H_inv`), so the two directions together
  pin the exact relation.
* The cycle traversal as a function: `cycleWord` follows the forced map for
  `t < L` steps and outputs the first letter; `cycleWord_eq` proves it returns
  the truth exactly, and `hInv_cycleWord` records that on `H_inv` the `L`
  visited nodes are pairwise distinct and exhaust the `14`-mer support
  (`Fin L` is the whole step budget).

## 2. The `r = 15` sample-bound pieces

In the new module `AssemblyP1/X10K14Sample.lean`, at exactly `1/20`:

* Constants: `V15 = 225 alpha^30`, `B15 = alpha^15`,
  `C15 = 8 V15 + (8/3) B15` (the `r = 15` analogue of the merged `bernCB`),
  with positivity (`V15_pos`, `B15_pos`, `C15_pos`).
* Amplitude: `abs_Tstat15_le` (`|T_c| <= B15`) and
  `abs_centered_Tstat15_le` (`|T_c - D_15(S)_c / L| <= 2 B15`).
* Variance: `var_Tstat_channel_le_of_mul_bound` is the audited covariance
  argument with the final numerical step kept symbolic, so
  `var_Tstat_channel_le_r15` gives `Var(T_c) <= V_15/L` for one clean read at
  `r = 15` (the existing `var_Tstat_channel_le` covers only `r <= 9`), and
  `var_Tstat_noisy_le_r15` gives the same under `noisy5Law`.
* Bernstein tail: `per_query_tail15` gives, for every `15`-mer query `c`,
  `Pr[(n)/(2L) <= |sum_i (T_i - D/L)|] <= 2 exp(-n/(C_15 L))`
  (from the general `bernstein_two_sided`).
* Union bound: `card_mer15` (`4^15` DNA `15`-mers) and `bad15_le`, the union
  over all `4^15` coordinates.
* Gate: `est15_eq_of_good` (on the good event the rounded estimate is
  `D_15(S)_c`) and `gate15`: if
  `4^15 * 2 exp(-n/(C_15 L)) <= delta` then, with probability at least
  `1 - delta`, every one of the `4^15` rounded inverse-channel estimates
  equals the true `15`-mer count of `S`.
* Threshold forms: `C15_le` (`C15 <= 8628`), `C15_log_threshold_le`, and
  `gate15_of_threshold` / `gate15_of_Tinv`: at `u >= 3`, `n >= 9000 L (u+22)`
  and `log(1/delta) <= u log 2` suffice. This is the merged note's
  `T_inv(u,L)` gate form.

The estimator `est15` is `round (L * average over reads of the inverse
statistic)`, which is exactly the branch's step-3 inverted count after
`Noisy5BLStatistic.Tstat_consecutive_eq` and `Dcount_consecutive_eq`.

## 3. What remains

* The comparison with `N*` itself: the source note's Theorem I uses
  `T_inv(u,L) <= 10^18 N*(B,L,2^-u)`, which rests on the audited composition3
  bounds on `N*`. There is no Lean definition of the #506 `N*` in this
  repository, so that comparison is **not** re-proved here; only the
  arithmetic core `C15 * (log 2 + 15 log 4 + u log 2) <= 9000 (u+22)` is
  kernel-checked. The constant `C = 10^18` is therefore not formalized.
* The `O(nL)` runtime accounting of the decode traversal (`out_inv` step 4-5
  and `check_inv`): the traversal itself is now a kernel-checked function with
  an exact `L`-step budget (`cycleWord`, `hInv_cycleWord`), but the word-RAM
  cost model, the sparse certificate and the verifier are **not**
  formalized.
* Theorem I as a whole, and milestone completion, remain open.

## 4. Build and axiom record

* `lake build --wfail AssemblyP1.X10K14Inversion`,
  `lake build --wfail AssemblyP1.X10K14Sample`: pass.
* `lake build` of the `AssemblyP1` root: passes (`10037` jobs).
* `#print axioms` on all new endpoints: only `propext`,
  `Classical.choice`, `Quot.sound`.

## 5. Finite verifier

`python3 docs/research/verify_506_lean_k14_sample.py` (standard library and
`Fraction` only, exact arithmetic, instant):

```
[ok] [A] alpha^15 <= 2.19, alpha^30 <= 4.79, C_15 = 8619.579152 <= 8628
[ok] [B] threshold: intercept 187227.6 <= 198000, slope 6039.6 <= 9000
[ok] [C] 4*(2V + 2*(2B)*(1/2)/3) = 8V + (8/3)B
[ok] [D] 4^15 = 1073741824; 2*4^15*(delta/(2*4^15)) = delta exactly
OK: r = 15 sample-bound finite checks passed
```

The verifier checks the exact rational bounds used by `C15_le` and
`C15_log_threshold_le`, the symbolic Bernstein denominator identity, and the
union-bound arithmetic. It is evidence for the constants, not a proof: the
kernel-checked Lean theorems are the proof.

## Ledger

- **Question.** Extend the merged order-15 inversion formalization at exactly
  `eps = 1/20`: prove the corrected home-class characterisation and the
  `r = 15` sample-bound pieces (#506 milestone 3 packet).
- **Result.** Kernel-checked: (1) `HInv ↔ H10 ∧ WindowsDistinct 15 ∧ Forced`
  and, at `15 <= L`, `HInv ↔ H10 ∧ k* <= 15 ∧ Forced`, with the single-cycle
  clause automatic; (2) `V_15 = 225 alpha^30` variance for `r = 15`, the
  per-coordinate Bernstein tail `2 exp(-n/(C_15 L))`, the `4^15` union bound,
  and the gate `4^15 * 2 exp(-n/(C_15 L)) <= delta ->` all `4^15` rounded
  estimates equal `D_15(S)_c` with probability `>= 1 - delta`, plus the
  `T_inv` threshold form; (3) the cycle traversal as a function with an
  exact `L`-step budget. Not formalized: the `N*` comparison and the word-RAM
  runtime accounting.
- **Epistemic class.** Kernel-checked finite-dimensional statements (Lean 4,
  Mathlib) plus exact rational constant checks in a finite verifier. The
  `N*` comparison and the traversal runtime remain prose/open.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L`; single-strand oriented uniform-start reads; the merged
  definitions of `H_10`, `D_k`, `k*`, `H_inv`; Mathlib `v4.34.0`.
- **Evidence.** `AssemblyP1/X10K14Inversion.lean`,
  `AssemblyP1/X10K14Sample.lean`, the root build and `#print axioms` record,
  and `verify_506_lean_k14_sample.py`.
- **Failed approaches.** Reusing `var_Tstat_channel_le` at `r = 15`: it is
  stated for `r <= 9` with the `bernV9` constant. The fix is a general-`V`
  variant of the same covariance proof, not a new argument. Proving
  `H_inv = H_10 cap {k* <= 15}`: refuted (kept as the counterexample).
- **Recommended next packet.** (a) Instantiate the gate at the branch's
  `T_inv` and relate it to a Lean `N*` (or at least to `Nstar5` where a
  relation exists). (b) Formalize the `O(nL)` cycle traversal and its
  step-count bound. (c) Decide whether the `O(nL)` branch can decode a
  larger set than `H_inv`.
- **Branch and commit.** `research/506-s50-leank14b-20261213`, based on
  `origin/optimal-noisy` fast-forwarded to `21743dd1` (no merge into
  `main`, no GitHub post).
