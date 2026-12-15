# `(Q)` chain, items 1-4: `Qhat_j <= A_j`, block factorization, Chebyshev and the all-`u` binomial tail (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardQ4.lean`; items 1-4 of the `(Q)` chain are
formalized; `Qconj_tail` and the discharge of `hQ` are still open and are
NOT formalized.** Session 50, 2026-12-15, branch
`research/506-s50-leanq4-20261215`, based on
`origin/research/506-s50-leanq3chk-20261215` (`e533c7cb`) with
`origin/optimal-noisy` (`e41c997d`) merged in. Exactly `epsilon = 1/20`; no
other noise rate is considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q-506.md](lean-506-guard-q-506.md) (the `(Q)`
reduction and the lag identity),
[lean-506-guard-q2-506.md](lean-506-guard-q2-506.md) (the mean step),
[lean-506-guard-q3-506.md](lean-506-guard-q3-506.md) (the variance bound)
and its independent review
[lean-506-guard-q3-review.md](lean-506-guard-q3-review.md) (which supplied
the all-`u` argument for the binomial tail used in item 4).

## 0. Mapping table

| `(Q)` chain item | State | Lean endpoint (`AssemblyP1.Noisy5BLGuardQ4`) |
|---|---|---|
| (1) `Qhat_j <= A_j` over `qGroup` | **PROVED** (kernel-checked) | `Qhat_le_groupA`, from `groupQhat_le_groupA` and `sum_sq_sub_mean_le` |
| (2) block factorization, `E[(A_j - E Z*)^2] = Var(Z*)/m` | **PROVED** (kernel-checked) | `avgP_noisy_groupA_centered_sq`, from `avgP_groupAvg_centered_sq` and `groupAvg_sub_const` |
| (3) Chebyshev for one group, `Pr[A_j - E Z* > tau_Q] <= G_Q/(49(u+2))` | **PROVED** (kernel-checked, under `m != 0`, `n > 0`, `n <= 2 G_Q m`, `h = L`) | `avgP_bad_group_le`, plus `GQ_div_le_quarter` |
| (4) `C(G_Q,G_Q/2+1) q^(G_Q/2+1) <= 2^-(u+2)` for all `u >= 3` | **PROVED** (kernel-checked) | `binom_tail_le` |
| (5) `Qconj_tail` | **NOT FORMALIZED** | Section 5 |
| (6) discharge of `hQ` in `PsiUc_accept_large_rotate` | **NOT FORMALIZED** | Section 5 |

Every theorem of the module is printed with `#print axioms` in
`AssemblyP1.lean`; each reports only `[propext, Classical.choice,
Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`unsafe`, `opaque` or `extern` occurs in the module.

## 1. Item 1: `Qhat_j <= A_j`

For a group `s` of read indices, `groupQhat` is the within-group sample
variance summed over the four letters,

`Qhat(s) = (1/m) sum_{i in s} sum_a (X_{ia} - Xbar_a)^2`,

and `A_j` is the group average of the per-read statistic about the true mean,

`A(s) = (1/m) sum_{i in s} Z*_i`,   `Z*_i = sum_a (X_{ia} - mu_a)^2`,
`mu_a = mLetter S L a`, `m = |s|`.

The pointwise inequality is the elementary identity, for every centre `c`,

`sum_{i in s} (x_i - mean)^2 = sum_{i in s} (x_i - c)^2 - m (mean - c)^2
 <= sum_{i in s} (x_i - c)^2`,

applied letter by letter with `c = mu_a` and summed over `a`:

`groupQhat_le_groupA : groupQhat r s <= groupA S r s`,

`Qhat_le_groupA : Qhat u r j <= groupA S r (qGroup n (GQ u) j)`.

The card-zero case is handled separately, so no nonemptiness hypothesis is
needed. This is exactly the pointwise step `Qhat_j = A_j - corr_j`,
`corr_j >= 0`, of the predecessor note.

## 2. Item 2: block factorization

`groupAvg f r s = (1/m) sum_{i in s} f (r i)`, and for `c = E f`,

`groupAvg f r s - c = (1/m) sum_{i in s} (f (r i) - c)`.

Writing `u i w = if i in s then f w - c else 0`, the centred sum is a sum of
centred coordinate functions. The kernel-checked `avgP_sq_sum` of
`Noisy5BLGuardQ3` (product measure with possibly different coordinate laws)
then gives

`E[(groupAvg - c)^2] = (1/m^2) sum_{i in s} sum_w p w (f w - c)^2
 = (1/m) ((sum_w p w f w^2) - c^2)`,

which is `avgP_groupAvg_centered_sq`. With `p = noisy5Law S L`, `f = Z*`,
`c = 29L/300 = E Z*` (`expect_Zstar`), this is

`avgP_noisy_groupA_centered_sq :
 E[(A_j - 29L/300)^2] = (1/m) Var(Z*)`.

Since `E A_j = 29L/300`, the left side is the variance of `A_j`. This is the
block factorization for one group: the `m` reads of the group are independent
coordinates of the product measure. It is stronger than the per-coordinate
`avg_prod_subset` because the integrand is the square of a whole group sum.

## 3. Item 3: Chebyshev for one group

`avgP_indicator_le` is Markov's inequality for the product expectation:
for `Y >= 0` and `t > 0`, `E[1_{t <= Y}] <= E Y / t`. Applied with
`Y = (A_j - 29L/300)^2` and `t = tau_Q^2`, and using that
`A_j - 29L/300 > tau_Q` implies `tau_Q^2 <= (A_j - 29L/300)^2`, item 2
gives (for `m = |s| != 0`, `n > 0`, `n <= 2 G_Q m`)

`avgP_bad_group_le :
 Pr[A_j - 29L/300 > tau_Q]
 <= ((1/m) Var(Z*)) / tau_Q^2
 <= ((1/m) L^2/2) / (49 L^2 (u+2)/n)
 = n/(2 m 49 (u+2)) <= G_Q/(49(u+2))`,

using `varNoisy_Zstar_le` and `tauQ_sq`. `GQ_div_le_quarter` proves
`G_Q/(49(u+2)) <= 1/4` for `u >= 1` (indeed `4(6u+25) <= 49(u+2)` is
`2 <= 25u`).

## 4. Item 4: the binomial tail for every `u >= 3`

With `G = G_Q = 6u+25` odd and `k = G/2+1 = 3u+13`, `q = G/(49(u+2))`,
the proof is the all-`u` argument of the independent review, now
kernel-checked:

* `C(G,k) <= 2^G` (`Nat.choose_le_two_pow`);
* `q <= 43/245`, which is `245(6u+25) <= 43*49(u+2)`, i.e. `u >= 3`;
* `2^(6u+25) (43/245)^(3u+13) <= 2^-(u+2)`, because
  `2^(7u+27) <= (245/43)^(3u+13)`: this holds at `u = 3`
  (`2^48 <= (245/43)^22`) and propagates with `2^7 <= (245/43)^3`
  (both proved by `norm_num`), by induction on `u - 3`.

Hence `binom_tail_le`, for all `u >= 3`; this closes the finite range
`u = 3..500` of the earlier verifier.

## 5. What is NOT formalized: items 5 and 6

`Qconj_tail` and the discharge of `hQ` are not done. `Qconj` fails exactly
when at most `G_Q/2` groups satisfy `Qhat_j <= 29L/300 + tau_Q`; by item 1
this is contained in the event that at least `G_Q/2+1` groups have
`A_j > 29L/300 + tau_Q`. The remaining probabilistic input is the
**joint independence of the group events over disjoint `qGroup` blocks** of
the iid product measure, which would combine item 3 and item 4 into

`Pr[not Qconj] <= C(G_Q,G_Q/2+1) q^(G_Q/2+1) <= 2^-(u+2)`

(union bound over the `C(G_Q,G_Q/2+1)` subsets, each joint event factoring
as a product of one-group probabilities). The available `avgP_prod_subset`
handles only products of per-coordinate factors, and `eventProb_split`
handles two consecutive blocks, but no lemma in the repository yet
factorizes an event that is a conjunction over an arbitrary family of
disjoint consecutive blocks. That is the exact missing Lean lemma; it is
mathematically standard (the product measure on `Fin n -> W` is the product
over the blocks), not a conjectural step. Without it, the `hQ` discharge
(item 6) cannot be made unconditional.

`PsiUc_accept_large_rotate` therefore still takes `hQ` as a hypothesis. No
claim is made about the strong `(GUARD)` as a whole, Theorem SG-2L,
Theorem SG, Proposition SP, runtime, or any other noise rate.

## 6. Verification

Environment: `billy-dev`, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at
a time. `.lake` was copied from `/home/lubko/ap1-506/check` (`cp -a`; the
originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ4` -- success, 9162 jobs, no
  warnings.
* `lake build --wfail AssemblyP1` -- success, 10046 jobs, no warnings, with
  the `#print axioms` block for all 13 Q4 theorems in `AssemblyP1.lean`
  (lines 1886-1898); each reports only `[propext, Classical.choice,
  Quot.sound]`.
* Forbidden-construct grep over the module: clean.

## 7. Limitations

* Independent review: [lean-506-guard-q4-review.md](lean-506-guard-q4-review.md)
  (items 1-4 PASS; items 5-6 OPEN).
* Items 5-6 (independence over group blocks, `Qconj_tail`, `hQ` discharge)
  are not formalized.
* Item 3 is stated for a general group with the size hypothesis
  `n <= 2 G_Q m`; the proof that `qGroup` satisfies it is part of the
  unformalized item 5 assembly.
* The variance input is at `h = L` only, as required by the `(Q)` input.
* No claim about `(GUARD)`, Theorem SG, Proposition SP, runtime or any other
  noise rate.

## Ledger

- **Question.** Close the `(Q)` chain of #506 milestone 3 at exactly
  `epsilon = 1/20`: `Qhat_j <= A_j`, block factorization of the group
  average, Chebyshev per group, the binomial tail for all `u`, then
  `Qconj_tail` and the discharge of `hQ`.
- **Result.** Items 1-4 are kernel-checked in
  `AssemblyP1/Noisy5BLGuardQ4.lean`: `Qhat_le_groupA`,
  `avgP_noisy_groupA_centered_sq` (`E[(A_j - E Z*)^2] = Var(Z*)/m`),
  `avgP_bad_group_le` (`Pr <= G_Q/(49(u+2)) <= 1/4`) and `binom_tail_le`
  (all `u >= 3`). Items 5-6 are not formalized: the missing lemma is the
  factorization of a conjunction over disjoint `qGroup` blocks, after which
  the union bound and `eventProb_split` assembly remain.
- **Epistemic class.** Kernel-checked Lean for items 1-4; mathematical
  reduction (not formalized) for the remaining assembly; no finite
  computation is needed or claimed.
- **Assumptions.** The repository read model and 5% channel, `h = L`,
  `L >= 2` downstream, `u >= 3`, and the explicit hypotheses of each
  theorem (for item 3: `m != 0`, `n > 0`, `n <= 2 G_Q m`).
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ4.lean`; `lake build --wfail`
  for the module (9162 jobs) and the root (10046 jobs); the `#print axioms`
  block in `AssemblyP1.lean`.
- **Failed approaches.** None of items 1-4 failed. Item 5 was not attempted
  to completion: the repository lacks a block-factorization lemma for
  products over arbitrary disjoint coordinate sets, and building the
  `Fin n ≃ Sigma j, Fin (m j)` reindexing needed for it was not done in this
  packet.
- **Recommended next packet.** Prove the block-factorization lemma for
  `eventProb`/`avgP` over a consecutive partition (for example via
  `Fin (sum m) ≃ Sigma j, Fin (m j)` and `Finset.prod_univ_sum`), then
  assemble `Qconj_tail` with the union bound, and finally remove `hQ` from
  `PsiUc_accept_large_rotate`.
- **Branch and commit.** `research/506-s50-leanq4-20261215`, based on
  `origin/research/506-s50-leanq3chk-20261215` (`e533c7cb`) merged with
  `origin/optimal-noisy` (`e41c997d`).
