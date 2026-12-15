# The `(Q)` input at `h = L`: `Var(Z*) <= L^2/2` (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus a small kernel-checked Lean module (the mean step
and the one-position channel moments); the variance bound, the median step,
`Qconj_tail` and the discharge of `hQ` are NOT formalized.** Session 50,
2026-12-15, branch `research/506-s50-leanq2-20261215`, based on
`origin/research/506-s50-leanq-20261214` (at `3014e44`) with `origin/optimal-noisy`
merged in. Exactly `epsilon = 1/20`; no other noise rate is considered. No
milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output). This note changes no goal and
proves no general lower bound.

Predecessors: [lean-506-guard-q-506.md](lean-506-guard-q-506.md) (the lag
identity and the `(Q)` reduction), [lean-506-guard-conc-506.md](lean-506-guard-conc-506.md)
and its review [lean-506-guard-conc-review.md](lean-506-guard-conc-review.md);
the source note [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
and its audit [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md),
and [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md).

Companion finite verifier:
[verify_506_guard_q2_var.py](verify_506_guard_q2_var.py) (standard library and
`fractions.Fraction` only; exact arithmetic; no randomness; no floating point
in any decision).

## 0. Mapping table

| Source claim (`(Q)` input of `Psi_U'`) | State | Lean endpoint / location |
|---|---|---|
| `E[Z*] = 29L/300` at `h = L` | **PROVED** (kernel-checked) | `AssemblyP1.Noisy5BLGuardQ2.expect_Zstar` |
| one-position mean `E eta = 0` | **PROVED** | `Noisy5BLGuardQ2.sum_eta` |
| one-position square `E eta^2 = q(1-q)` | **PROVED** | `Noisy5BLGuardQ2.sum_eta_sq` |
| one-position cross `E eta_a eta_b = -q_a q_b` (`a != b`) | **PROVED** | `Noisy5BLGuardQ2.sum_eta_mul` |
| fourth moment `E eta^4 <= q(1-q)` | **PROVED** | `Noisy5BLGuardQ2.sum_eta_pow_four_le` |
| pairing lemma (four one-position factors) | **NOT FORMALIZED** | Section 2.3 |
| `Var(Z*) <= L^2/2` at `h = L` | **NOT FORMALIZED** (paper derivation with corrected constants, Section 2.2 repair; finitely verified) | Section 2 |
| `Var(A_j) = Var(Z*)/m` for a group | **NOT FORMALIZED** | Section 3 |
| median step with `C(G,G/2+1) q^(G/2+1) <= 2^-(u+2)` | **NOT FORMALIZED** | Section 3 |
| `Qconj_tail` | **NOT FORMALIZED** | Section 3 |
| discharge of `hQ` in `PsiUc_accept_large_rotate` | **NOT FORMALIZED** | Section 3 |

## 1. The read law at `h = L` and the exact constants

At `h = L` the truth is a circular word `S` of length `L`, a read start is
uniform in `Fin L`, and the clean window `W = S.window L t` is a rotation of
`S`. The product channel then replaces each letter independently with the
symmetric 5% channel `baseChannel (1/20)`, so for a fixed window

`q_{i a} = baseChannel (1/20) (W i) a = 1/60 + (14/15) * 1[W i = a]`.

Two exact identities used below (the second is the existing
`sum_varNoisy_self`):

* `sum_a q_{i a} (1 - q_{i a})` summed over positions equals `sum_a Var(X_a)`;
* `sum_a Var(X_a) = 29L/300` at `h = L`.

Writing `c_a` for the count of `a` in `S` and using `sum_i q_{i a} = L/60 + 14c_a/15`:

* `sigma_a := sum_i q_{i a}(1 - q_{i a}) = 59L/3600 + 7 c_a/225`, so
  `sigma_a <= 19L/400` and `sum_a sigma_a = 29L/300`;
* `m_{ab} := sum_i q_{i a} q_{i b} = L/3600 + 7(c_a+c_b)/450` for `a != b`, so
  `m_{ab} <= 19L/1200` and `sum_{a != b} m_{ab} = 29L/300`.

These are the constants quoted in [lean-506-guard-q-506.md](lean-506-guard-q-506.md)
Section 2.3, re-derived here; they match.

## 2. `Var(Z*) <= L^2/2` at `h = L`

### 2.1 Setup

`Z* = sum_a (X_a - mu_a)^2` with `X_a` the letter count of one read and
`mu_a = E X_a` (`= mLetter S L a`). With `eta_{i a} = 1[Y_i = a] - q_{i a}`,

`X_a - mu_a = S_a := sum_i eta_{i a}`,

and the `eta_{i .}` are independent over the `L` positions with, per position
(Section 1 of the Lean module),

`E eta_{i a} = 0`, `E eta_{i a} eta_{i b} = delta_{ab} q - q_a q_b`,
`E eta_{i a}^4 <= q(1-q)`.

Note that `q_{i .}` is the channel law *conditioned on the window*. At `h = L`,
`Z*` depends only on the read letter counts, whose law is unchanged by
permuting the window positions; hence the uniform-start mixture over the
rotations of `S` has the same law of `Z*` as any single fixed window, and the
fixed-window product-measure computation below is exact for the law of `Z*`.
(For the individual count variances this is the vanishing of `Wblock`,
`Wblock_eq_zero_of_len_eq`.)

### 2.2 The variance identity

`Var(Z*) = E[(sum_a S_a^2)^2] - (sum_a E S_a^2)^2 = sum_{a,b} (E[S_a^2 S_b^2] - sigma_a sigma_b)`.

Expanding `E[S_a^2 S_b^2] = sum_{i,j,k,l} E[eta_{i a} eta_{j a} eta_{k b} eta_{l b}]`
and keeping the index patterns in which every index occurs at least twice
(the others have mean zero), with
`M_i(a,b) = E[eta_{i a} eta_{i b}]`, `v_{i a} = E eta_{i a}^2`,
`K_i(a,b) = E[eta_{i a}^2 eta_{i b}^2] - v_{i a} v_{i b}` and
`M(a,b) = sum_i M_i(a,b)`:

`Var(Z*) = sum_{a,b} [ sum_i K_i(a,b) + 2 M(a,b)^2 - 2 sum_i M_i(a,b)^2 ]`
(per fixed window; exact at `h = L` by Section 2.1).

**Repair (independent review, `lean-506-guard-q2-review.md`).** The bound on
the `K` sum previously written here, `sum_i K_i <= L(29/300 + (29/300)^2)`, is
**false**, and with it the explicit estimate `Var(Z*) <= 0.106 L + 0.0217 L^2`
that followed. Exact per-position value (every window letter, by the symmetry
of the channel): `sum_{a,b} K_i(a,b) = 931/5625 ~= 0.16551`, against the claimed
`29/300 + (29/300)^2 = 9541/90000 ~= 0.10601`. Counterexample to the explicit
bound: `S = AA`, `L = 2`, `Var(Z*) = 7859/22500 ~= 0.34929 > 0.2988`
(decimal form; also violated at `L = 1, 3`, and in decimal form at `L = 4`).
The identity display above is correct (verified exactly, and by the standard
four-slot expansion); only the `K`-sum estimate was wrong.

Corrected constants: `sum_{a,b} sum_i K_i(a,b) = 931 L / 5625` exactly, so
dropping the negative term and using `sum_a sigma_a^2 <= (29L/300)^2`,
`sum_{a != b} m_{ab}^2 <= (19L/1200)(29L/300)` with `M(a,a) = sigma_a`,
`M(a,b) = -m_{ab}` (`a != b`):

`Var(Z*) <= 931 L / 5625 + 87 L^2 / 4000 <= L^2 / 2` for every `L >= 1`

(the last step is `931/5625 <= 1913/4000`). This is a **mathematical
derivation, not a Lean proof**; the pairing lemma of Section 2.3 is still not
formalized.

### 2.3 What is missing in Lean: the pairing lemma

The only genuinely hard step is the index classification above. Stated
concretely, for `u v : Fin L -> DNARead L -> R` with `E u_i = E v_i = 0` it is

`E[(sum_i u_i)^2 (sum_j v_j)^2] = sum_i E[u_i^2 v_i^2] + sum_{i != k} E u_i^2 E v_k^2 + 2 sum_{i != j} E[u_i v_i] E[u_j v_j]`.

Every other index pattern contains a singleton index and has mean zero. The
available library tools for this are `avg_prod_subset` (the product-measure
expectation over distinct coordinates) plus the case analysis over the four
slots; `sum_readChannel_mul_prod` handles the distinct-coordinate channel
expectations. The formalization is a bookkeeping proof over set partitions of
the four slots, followed by the sum reorganisation; it is **not** done here.

### 2.4 Finite verification (evidence, not proof)

`python3 docs/research/verify_506_guard_q2_var.py` enumerates the exact read
distribution at `h = L` for **every** genome `S` of length `L` and every read,
with `Fraction` arithmetic, and checks

* [A] `E[Z*] = 29L/300` exactly (every `S`, `L = 1..5`);
* [B] `Var(Z*) <= L^2/2` (every `S` over the full DNA alphabet, `L = 1..5`);
* [C] the same over binary `S in {A,C}^L`, `L = 1..6`.

The largest observed variance is `~0.1 L^2` (`0.1655, 0.3493, 0.5513, 0.7716,
1.0102, 1.2671` for `L = 1..6`, at `S = A^L`), far below `L^2/2` (largest ratio
`Var/L^2 = 0.0873` at `L = 2`, decreasing). Note (repair): the values at
`L = 2, 3` **exceed** the former explicit bound `0.106 L + 0.0217 L^2` of
Section 2.2, which is false; the bound verified here is `Var(Z*) <= L^2/2`.
This is a finite computation, not a proof of the general bound.

## 3. The median step, `Qconj_tail` and `hQ` (NOT FORMALIZED)

`Qconj u r` is the median test `G_Q/2 + 1 <= #{j : Qhat_j <= 29L/300 + tau_Q}`
with `G_Q = 6u+25` and `tau_Q^2 = 49 L^2 (u+2)/n` (`Noisy5BLGuardPsi.Qconj`).
The reduction of [lean-506-guard-q-506.md](lean-506-guard-q-506.md) Section 2.2 is:

* `Qhat_j <= A_j`, where `A_j` is the group average of `Z*` about the true mean
  `mu` (the group centring only decreases the mean square; the repo already has
  the mean-square form `Varhat_le_mean_sq`);
* `Var(A_j) = Var(Z*)/m` with `m = |group j| >= n/(2 G_Q)` (disjoint blocks of
  iid reads, hence independent);
* Chebyshev: `Pr[A_j - E Z* > tau_Q] <= G_Q/(49(u+2)) <= 1/4`, using
  `Var(Z*) <= L^2/2` and `4(6u+25) <= 49(u+2)` (`2 <= 25u`);
* median step: `Pr[#{bad j} >= G_Q/2+1] <= C(G_Q, G_Q/2+1) q^(G_Q/2+1) <= 2^-(u+2)`
  with `q = G_Q/(49(u+2))` (the `1/4` form is **not** enough at `u = 3`; this is
  why the verifier checks the sharper `q`).

This gives the accept-bound input `eventProb (noisy5Law S L) n (fun r => Qconj u r) >= 1 - 2^-(u+4)`
(hence `BQ = 2^-(u+3)` or `2^-(u+4)`), and would discharge `hQ` in
`PsiUc_accept_large_rotate`, leaving `(S)` (`Sconj`, vacuous at `L >= 18`), the
gate and primitivity, and the rotation hypothesis. **None of these steps is
formalized.** The remaining Lean work is: the group/product structure over
blocks, the binomial tail, `Qhat_j <= A_j`, and the final `eventProb` assembly.

## 4. What this packet added to Lean

`AssemblyP1/Noisy5BLGuardQ2.lean` (imported by `AssemblyP1.lean`):

* `Zstar` and `expect_Zstar` (`E Z* = 29L/300` at `h = L`) - the mean step;
* `eta` and its one-position channel moments `sum_eta`, `sum_eta_sq`,
  `sum_eta_mul`, `sum_eta_pow_four_le` - the per-position inputs of the
  pairing computation.

Every declaration is printed with `#print axioms` in `AssemblyP1.lean`; each
reports only `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe` occurs in the
module.

## 5. Failed approaches (kept for the record)

* Subadditivity over letters with the existing fourth-moment bound
  `expect_centered_fourth_le`: `Var(Z_a) <= L^2 sigma_a`, so
  `Var(Z*) <= (sum_a L sqrt(sigma_a))^2 = O(L^3)` - too weak.
* Bounded differences on `Z*` as a function of the `L` read positions
  (the repo's `BoundedDifferences` / `avgP_sq_sub_avgP_le`): the oscillation is
  `<= 2 sqrt(Z) + 4`, giving `Var <= O(L^2)` only for `L >= ~140` with a
  refined Efron-Stein estimate, and `O(L^3)` with the crude one.
* Letter-layer subadditivity `(sum_a sqrt(Var Z_a))^2` with the sharp per-letter
  variance needs the same quartic as Section 2.3.

## 6. Limitations

* Author's note; the Lean module has not been independently reviewed.
* `Var(Z*) <= L^2/2` is derived on paper (corrected constants, Section 2.2
  repair: the former explicit bound `0.106 L + 0.0217 L^2` is false) and
  finitely verified, **not** kernel-checked; the pairing lemma and the quartic
  sum are open Lean work.
* The median step, `Qconj_tail` and the discharge of `hQ` are not done;
  `PsiUc_accept_large_rotate` still takes `hQ`.
* No claim about the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
  Proposition SP, runtime, or any other noise rate.

## Ledger

- **Question.** Formalize the `(Q)` concentration input of `Psi_U'`
  (`Var(Z*) <= L^2/2`, the median step, `Qconj_tail`), so that
  `PsiUc_accept_large_rotate` no longer needs `hQ`.
- **Result.** `Var(Z*) <= L^2/2` is derived on paper with corrected exact
  constants (`931 L / 5625 + 87 L^2 / 4000`; the originally claimed explicit
  bound `0.106 L + 0.0217 L^2` is FALSE, e.g. `S = AA`, `L = 2`:
  `Var(Z*) = 7859/22500 > 0.2988` -- see the Section 2.2 repair), exactly
  verified for every genome at `L <= 5` (`L <= 6` binary), and is **not**
  formalized in Lean; the mean step `E Z* = 29L/300` and the one-position
  channel moments are kernel-checked. The median step, `Qconj_tail` and the
  `hQ` discharge are not done.
- **Epistemic class.** Kernel-checked Lean for the listed endpoints;
  mathematical derivation (paper proof with corrected constants; not
  kernel-checked) and finite exact verification for `Var(Z*) <= L^2/2`;
  nothing for the median step.
- **Assumptions.** The repository read model and 5% channel, `L >= 2`,
  `h = L` for the `(Q)` input, `u >= 3`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ2.lean`; `lake build --wfail AssemblyP1`
  (10044 jobs, success); the `#print axioms` block in `AssemblyP1.lean`;
  `python3 docs/research/verify_506_guard_q2_var.py` (all checks pass).
- **Failed approaches.** Section 5.
- **Recommended next packet.** Formalize the pairing lemma of Section 2.3
  (four-slot partition classification over `avg_prod_subset`), then the
  variance identity and `Var(Z*) <= L^2/2`; then the group/binomial median
  step, `Qhat_j <= A_j`, `Qconj_tail`, and the `hQ` discharge.
- **Branch and commit.** `research/506-s50-leanq2-20261215`, based on
  `origin/research/506-s50-leanq-20261214` (`3014e44`) merged with
  `origin/optimal-noisy`.
