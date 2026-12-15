# `(Q)` chain, items 5-6: block independence, the union bound, `Qconj_tail` and the discharge of `hQ` (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardQ5.lean`**. The `(Q)` chain is closed: the
block-factorization (independence) lemma, the union bound, `Qconj_tail` and
an `hQ`-free form of the accept theorem are formalized. The original
`PsiUc_accept_large_rotate` (with `BQ` and `hQ`) is kept unchanged. No
milestone completion is claimed. Exactly `epsilon = 1/20`; no other noise
rate is considered. Independent review:
[lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md)
§Verdicts -- **PASS with repairs R1-R3**; the module is independently
audited (E40 `PROVED-AUDITED`).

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
reduction and the lag identity), [lean-506-guard-q2-506.md](lean-506-guard-q2-506.md)
(mean step), [lean-506-guard-q3-506.md](lean-506-guard-q3-506.md) (variance
bound) and [lean-506-guard-q4-506.md](lean-506-guard-q4-506.md) (items 1-4:
`Qhat_j <= A_j`, group second moment, Chebyshev and the all-`u` binomial
tail). Base: `origin/research/506-s50-leanq4-20261215` (`9566fd14`) with
`origin/optimal-noisy` merged in. Branch
`research/506-s50-leanq5-20261215`.

The sentence used by the gap map: The (Q) chain items 5-6 are now kernel-checked in Lean (PROVED, not yet independently audited).

## 0. Mapping table

| `(Q)` chain item | State | Lean endpoint (`AssemblyP1.Noisy5BLGuardQ5`) |
|---|---|---|
| (5a) block factorization over disjoint groups | **PROVED** (kernel-checked) | `avgP_mul_indep`, `avgP_prod_indep` |
| (5b) group arithmetic of `qGroup` | **PROVED** (kernel-checked) | `qGroup_card`, `sum_qGroup_card`, `disjoint_qGroup`, `qGroup_card_pos`, `qGroup_card_ge` |
| (5c) `not Qconj` forces `G_Q/2+1` bad groups | **PROVED** (kernel-checked) | `card_qBad_of_not_Qconj` |
| (5d) union bound `Pr[>= G_Q/2+1 bad] <= C(G_Q,G_Q/2+1) q^(G_Q/2+1)` | **PROVED** (kernel-checked) | `eventProb_card_qBad_le` |
| (5e) `Qconj_tail` | **PROVED** (kernel-checked) | `Qconj_tail`, `Qconj_accept` |
| (6) discharge of `hQ` | **PROVED** (kernel-checked corollary) | `PsiUc_accept_large_rotate_noQ`, from `PsiUc_accept_large_rotate` |

Every registered endpoint theorem of the module (12 of the 31 theorems) is
printed with `#print axioms` in `AssemblyP1.lean`; each reports only
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `extern` occurs in the module.

## 1. Item 5a: block factorization

The missing lemma of the Q4 note was a factorization of an event that is a
conjunction over an arbitrary family of disjoint consecutive blocks. The
module proves the general product-measure statement, for an arbitrary finite
family of coordinate sets:

* `DependsOnlyOn s f` means `f r = f r'` whenever `r` and `r'` agree on `s`.
* `avgP_mul_indep`: if `f` depends only on `s`, `g` only on `t`, `s` and `t`
  are disjoint, and every coordinate law `p i` is a pmf, then
  `E[f g] = E[f] E[g]`.
* `avgP_prod_indep`: for a finite `T` of indices, functions `f j` depending
  only on pairwise disjoint sets `s j`, `E[prod_{j in T} f j] = prod_{j in T} E[f j]`.

The proof of `avgP_mul_indep` is an induction on the number of coordinates
`n` using `avgP_succ` (split off coordinate `0` and integrate it). When `0`
lies in `s`, the function of the remaining coordinates keeps depending on the
shifted `s` while `g` becomes independent of the first coordinate; the
induction hypothesis applies to the shifted (still disjoint) sets, and the
first coordinate is summed with `sum (p 0) = 1`. The case `0` in `t` is the
symmetric one, and the case where neither meets `0` is immediate.
`avgP_prod_indep` inducts on `T` and applies `avgP_mul_indep` to `f a` and to
the product over `T \ {a}`, whose dependence set is the disjoint union of the
`s j` (`dependsOnlyOn_prod`).

This is the exact formal gap named in the Q4 note, in the general form
`E[prod] = prod E`; it is not specific to `qGroup`.

## 2. Item 5b: the arithmetic of `qGroup`

With `qStart n G j = j*n/G`, `qStop n G j = (j+1)*n/G` and
`qGroup n G j = {i : Fin n | qStart j <= i < qStop j}`:

* `qGroup_card` (for `j < G`): `|qGroup j| = qStop j - qStart j`;
* `qGroup_lt` and `disjoint_qGroup`: distinct groups are ordered and
  disjoint (consecutive intervals);
* `sum_qGroup_card`: `sum_j |qGroup j| = n` (telescoping, for `G > 0`);
* `qGroup_card_pos` and `qGroup_card_ge` (for `G <= n`): every group is
  nonempty and `n <= 2 G |qGroup j|`.

The last two are what `avgP_bad_group_le` needs; they are proved from
`floor(n/G) <= |qGroup j|`, which follows from
`Nat.div_add_div_le_add_div`, and `n = G*floor(n/G) + n % G`.

## 3. Items 5c-5d: the union bound

`qBad S u r j` is the event `29L/300 + tau_Q < A_j`, i.e. the group average
`A_j` of `Z*` exceeds the `(Q)` threshold. Since `Qhat_j <= A_j`
(`Qhat_le_groupA`), every group with `A_j <= t` is good, so
`card_qBad_of_not_Qconj`: `not Qconj` implies at least `G_Q/2+1` groups are
bad (using `G_Q = 6u+25` odd).

For the union bound, the indicator of `k <= #{j | qBad j}` (`k = G_Q/2+1`)
is at most the sum over all `k`-subsets `T` of the indicators of
`all j in T are bad` (if at least `k` groups are bad, choose `k` of them;
otherwise the left side is zero). Taking expectations:

* `avgP` of the sum is the sum of the `avgP` of each joint indicator
  (`avgP_sum`);
* each joint indicator is a product of the one-group indicators, so by
  `avgP_prod_indep` its expectation is the product of the one-group
  probabilities;
* each one-group probability is at most `q = G_Q/(49(u+2))` by
  `avgP_bad_group_le` under `m != 0`, `n > 0`, `n <= 2 G_Q m` (supplied by
  `qGroup_card_pos` and `qGroup_card_ge` from `G_Q <= n`);
* there are `C(G_Q, G_Q/2+1)` subsets, giving the claimed
  `C(G_Q, G_Q/2+1) q^(G_Q/2+1)`, which is at most `2^-(u+2)` by
  `binom_tail_le` for `u >= 3`.

This is `eventProb_card_qBad_le`, and hence `Qconj_tail`
(`Pr[not Qconj] <= 2^-(u+2)`) and `Qconj_accept`
(`1 - 2^-(u+2) <= Pr[Qconj]`), all at `h = L`.

## 4. Item 6: the discharge of `hQ`

`GQ_le_of_gate`: the gate `n >= 10^7 L (u + ceil(log2 L) + 3)` implies
`G_Q <= n`, since `G_Q = 6u+25 <= 10^7 (u+3)`. Therefore

`PsiUc_accept_large_rotate_noQ` is `PsiUc_accept_large_rotate` applied with
`BQ = (1/2)^(u+2)` and `hQ` supplied by `Qconj_accept`, under the remaining
hypotheses `18 <= L`, `2 <= n`, `3 <= u`, the two `n`-thresholds, `g` a
rotation of `S`, `gate L u n = true` and `primitiveOk g = true`. The conclusion
is the same accept bound with `(1/2)^(u+2)` in place of `BQ` and the original
`(1/2)^(u+2)` `(Q)` term kept:

`1 - (((2^-(u+2) + 2^-(u+2) + 2^-(u+3) + 2^-(u+2)) + 2^-(u+2))) <=
 Pr[Psi_U' accepts]`.

The original `PsiUc_accept_large_rotate` with `BQ` and `hQ` is unchanged (the
hQ-free form is an added corollary, not a replacement).

## 5. What is and is not formalized

Formalized (kernel-checked): the general product-measure block factorization,
the `qGroup` arithmetic above, the bad-group inclusion, the union bound, the
`(Q)` tail in both directions, and the `hQ`-free accept theorem.

Not formalized / not claimed here: the `(S)` conjunct (abstract `Sconj`), the
runtime analysis, the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
Proposition SP, any lower bound, any other noise rate, and milestone
completion. The `(Q)` chain is closed only under the stated hypotheses
(`h = L`, `u >= 3`, `G_Q <= n`, and the remaining hypotheses of
`PsiUc_accept_large_rotate`). Independent review of this note and module:
[lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md)
§Verdicts (PASS with repairs R1-R3).

## 6. Verification

Environment: `billy-dev`, Lean `v4.34.0`, `LEAN_NUM_THREADS=1/2`, one build at
a time. `.lake` was copied from `/home/lubko/ap1-506/check` (`cp -a`; the
originals were not modified), so Mathlib was not built from source.

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ5` -- success, 9163 jobs, no
  warnings.
* `lake build --wfail AssemblyP1` -- success, 10047 jobs, no warnings, with
  the `#print axioms` block for all 12 registered Q5 theorems in
  `AssemblyP1.lean`; each reports only `[propext, Classical.choice,
  Quot.sound]`.
* Forbidden-construct grep over the module: clean.
* `python3 scripts/check-research-docs.py` -- passes (see below).
* `python3 docs/research/verify_506_m2_gap_map.py` -- passes after the E40
  update.

## 7. Limitations

* Author's note; the module has been independently reviewed in
  [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md).
* The block factorization is proved for `avgP` (product measure); the
  `eventProb` form is used inside `eventProb_card_qBad_le` rather than as a
  separate endpoint.
* `sum_qGroup_card` is registered but not needed by the final bound.
* No claim about `(GUARD)`, Theorem SG, Proposition SP, runtime or any other
  noise rate.

## Ledger

- **Question.** Close the `(Q)` chain of #506 milestone 3 at exactly
  `epsilon = 1/20`: factorize the group events over disjoint `qGroup`
  blocks, prove the union bound, `Qconj_tail`, and discharge `hQ`.
- **Result.** All three are kernel-checked in
  `AssemblyP1/Noisy5BLGuardQ5.lean`: `avgP_prod_indep` (block
  factorization), `eventProb_card_qBad_le` (union bound), `Qconj_tail`
  and `Qconj_accept`, and `PsiUc_accept_large_rotate_noQ` (the `hQ`-free
  accept theorem); the original `PsiUc_accept_large_rotate` is kept
  unchanged.
- **Epistemic class.** Kernel-checked Lean; independently reviewed in
  [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md) (PASS
  with repairs R1-R3), where the numeric content is also checked by exact
  finite computation.
- **Assumptions.** The repository read model and 5% channel, `h = L`,
  `u >= 3`, `G_Q <= n` (from the gate in the final theorem), plus the
  remaining explicit hypotheses of `PsiUc_accept_large_rotate` (`18 <= L`,
  `2 <= n`, the two `n`-thresholds, `g` a rotation of `S`, gate and
  primitivity).
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ5.lean`; `lake build --wfail` for
  the module (9163 jobs) and the root (10047 jobs); the `#print axioms` block
  in `AssemblyP1.lean`; the verifiers listed in Section 6.
- **Failed approaches.** None of the target steps failed. Intermediate Lean
  proof issues (reindexing `Fin n` to `Sigma j, Fin (m j)`, dependent `if`
  rewrites) were avoided by proving independence as an induction on the
  coordinate count over `avgP`, without constructing a block equivalence.
- **Recommended next packet.** Independent Lean review of
  `Noisy5BLGuardQ5.lean`, then the remaining accept-side conjuncts (`(S)`)
  and the runtime statement.
- **Branch and commit.** `research/506-s50-leanq5-20261215`, based on
  `origin/research/506-s50-leanq4-20261215` (`9566fd14`) merged with
  `origin/optimal-noisy`.
