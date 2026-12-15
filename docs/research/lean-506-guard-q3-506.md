# `Var(Z*) <= L^2/2` at `h = L`: corrected proof, exact verification, and kernel-checked formalization (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardQ3.lean`; the median step, `Qconj_tail` and the
discharge of `hQ` in `PsiUc_accept_large_rotate` are NOT formalized.**
Session 50, 2026-12-15, branch `research/506-s50-leanq3-20261215`, based on
`origin/research/506-s50-leanq2-20261215` (at `aff148e2`) with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion is claimed.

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
reduction),
[lean-506-guard-q2-506.md](lean-506-guard-q2-506.md) (the mean step and
one-position moments, kernel-checked; the false explicit bound),
[lean-506-guard-lag-review.md](lean-506-guard-lag-review.md) Section 8 (the
refutation of the explicit bound `0.106 L + 0.0217 L^2`).

Companion finite verifier:
[verify_506_guard_q3_var.py](verify_506_guard_q3_var.py) (standard library,
integer weights and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision).

## 0. Mapping table

| Source claim (`(Q)` input of `Psi_U'`) | State | Lean endpoint / location |
|---|---|---|
| `E[Z*] = 29L/300` at `h = L` | **PROVED** (kernel-checked, predecessor packet) | `AssemblyP1.Noisy5BLGuardQ2.expect_Zstar` |
| one-position moments of `eta` | **PROVED** (predecessor) | `Noisy5BLGuardQ2.sum_eta`, `sum_eta_sq`, `sum_eta_mul`, `sum_eta_pow_four_le` |
| four-slot pairing lemma over independent coordinates | **PROVED** (kernel-checked) | `Noisy5BLGuardQ3.avgP_pairing` |
| one-position moments in coordinate form (`etaCoord`) | **PROVED** | `Noisy5BLGuardQ3.sum_etaCoord`, `sum_etaCoord_sq`, `sum_etaCoord_mul` |
| summed fourth moment `kappa = 931/5625` per position | **PROVED** | `Noisy5BLGuardQ3.sum_ab_etaCoord` |
| `sum_{a,b} M_ab^2 <= 551 L^2/90000` | **PROVED** | `Noisy5BLGuardQ3.sum_MW_sq_le` |
| variance identity `Var_W(Z*) = kappa L + 2(sum M^2 - sum_i M_i^2)` | **PROVED** | `Noisy5BLGuardQ3.windowVar_Zstar_eq` |
| `Var(Z*) <= L^2/2` at `h = L` | **PROVED** (kernel-checked) | `Noisy5BLGuardQ3.varNoisy_Zstar_le` |
| median step with `C(G,G/2+1) q^(G/2+1) <= 2^-(u+2)` | **NOT FORMALIZED** | Section 3 |
| `Qconj_tail` / discharge of `hQ` | **NOT FORMALIZED** | Section 3 |

## 1. The corrected paper proof of `Var(Z*) <= L^2/2`

Fix `h = L`, a clean window `W` (a rotation of the whole genome, so every
window has letter counts `c_a`), and the per-position channel laws
`q_{ia} = baseChannel (1/20) (W i) a` (`19/20` at the clean letter, `1/60`
elsewhere). With `eta_{ia} = 1[Y_i = a] - q_{ia}` and `mu_a = sum_i q_{ia}`,
`X_a - mu_a = sum_i eta_{ia}`, and the `eta_{i.}` are independent over
positions with

`E eta_{ia} = 0`, `M_i(a,b) := E[eta_{ia} eta_{ib}] = delta_ab q - q_a q_b`,
`E eta_{ia}^4 = q_{ia}(1-q_{ia})[(1-q_{ia})^3 + q_{ia}^3]`.

The four-slot expansion (pairing lemma) gives, for centred independent
coordinate functions,

`E[(sum_i u_i)^2 (sum_j v_j)^2] = sum_i E[u_i^2 v_i^2] + (sum_i E u_i^2)(sum_j E v_j^2) - sum_i E u_i^2 E v_i^2 + 2(sum_i E u_i v_i)^2 - 2 sum_i (E u_i v_i)^2`,

and hence, with `M(a,b) = sum_i M_i(a,b)`, `sigma_a = M(a,a)`, `v_{ia} = M_i(a,a)`,

`Var(Z*) = sum_{a,b} [ sum_i K_i(a,b) + 2 M(a,b)^2 - 2 sum_i M_i(a,b)^2 ]`,

where `K_i(a,b) = E[eta_{ia}^2 eta_{ib}^2] - v_{ia} v_{ib}`. Summing `K_i`
over letters at one position: since `sum_a eta_a(x)^2 = 1 - 2 q_x + sum_a q_a^2`
pointwise, `sum_{a,b} E[eta_a^2 eta_b^2] = E[(1 - 2 q_X + s2)^2]` with
`s2 = sum_a q_a^2 = 271/300`, `s3 = sum_a q_a^3 = 15433/18000`, i.e.
`1 - 2 s2 + 4 s3 - 3 s2^2`; subtracting `(sum_a v_a)^2 = (1 - s2)^2 = (29/300)^2`
leaves the position-independent constant

`kappa = 4 s3 - 4 s2^2 = 931/5625 ≈ 0.16551`.

(The earlier note bounded `sum_i K_i` by `29/300 + (29/300)^2 ≈ 0.1060` per
position; the true value is `kappa + (29/300)^2 ≈ 0.17485`, which is why the
explicit bound `0.106 L + 0.0217 L^2` is false.)

Therefore

`Var(Z*) = kappa * L + 2 * (sum_{a,b} M(a,b)^2 - sum_{i,a,b} M_i(a,b)^2)`.

Dropping the negative term and bounding the `M` sum: `sigma_a <= 19L/400`
(each `q(1-q) <= 19/400`), `sum_a sigma_a = 29L/300`, so
`sum_a sigma_a^2 <= (19L/400)(29L/300) = 551 L^2/120000`; for `a != b`,
`m_{ab} := -M(a,b) <= 19L/1200` (each `q_{ia} q_{ib} <= 19/1200`) and
`sum_{b != a} m_{ab} = sigma_a` (since `sum_{b != a} q_{ib} = 1 - q_{ia}`), so
`sum_{a != b} m_{ab}^2 <= (19L/1200)(29L/300) = 551 L^2/360000`. In total

`sum_{a,b} M(a,b)^2 <= 551 L^2/90000`,

and

`Var(Z*) <= (931/5625) L + (551/45000) L^2 <= (7999/45000) L^2 <= L^2/2`

for every `L >= 1` (using `L <= L^2`). This is a complete paper proof; it is
formalized in Lean (Section 2) and checked exactly on small `L` under the
literal read law (Section 2.1).

**Downstream constant.** The Chebyshev step needs
`q := 2 c G_Q/(49(u+2)) <= 1/4` (since `Var(A_j) <= c L^2 / m` with
`m >= n/(2 G_Q)` and `tau_Q^2 = 49 L^2 (u+2)/n`; the factor `2` is from
`m >= n/(2 G_Q)`). At `c = 1/2`:
`4(6u+25) <= 49(u+2)` iff `2 <= 25u`, so `q <= 1/4` for all `u >= 1`, and
`C(G_Q, G_Q/2+1) q^(G_Q/2+1) <= 2^{-(u+2)}` is checked exactly for
`u = 3..500` in the verifier (see Section 3: this step is **not**
formalized, and `u > 500` is not checked here). The largest `c` keeping `q <= 1/4` for all `u >= 3` is
`49*5/(8*43) = 245/344 ≈ 0.712` (attained at `u = 3`), so `c = 1/2` has
margin; even `c = 0.7` would do. The proved bound `7999/45000 ≈ 0.1778`
is far inside this.

### 2.1 Exact finite verification (evidence, not proof)

`python3 docs/research/verify_506_guard_q3_var.py` enumerates the exact read
distribution at `h = L` under the literal law (uniform start, rotation
window, 5% product channel; integer weights `57/1` per letter over the common
denominator `L * 60^L`) and checks, with `Fraction` arithmetic:

* [A] `E[Z*] = 29L/300` for every DNA genome `S`, `L = 1..5`, and every binary
  genome, `L = 6`;
* [B] `Var(Z*) <= L^2/2` on the same families (direct enumeration);
* [C] the corrected identity `Var(Z*) = kappa L + 2 (sum M^2 - L theta)` with
  `kappa = 931/5625`, `theta = 137/30000`, recomputed from the exact
  one-position covariances;
* [D] `kappa L + 2 sum M^2 <= L^2/2` and `sum M^2 <= 551 L^2/90000` on the same
  families; plus the exact refutation `Var = 7859/22500 > 747/2500` of the old
  bound at `S = AA`, `L = 2`;
* [E] downstream arithmetic at `c = 1/2` for `u = 3..500`.

Maximum observed `Var(Z*)/L^2`: `931/5625` (`L = 1`), `7859/90000 ≈ 0.0873`
(`L = 2`, `S = AA`), `827/13500` (`L = 3`), `8681/180000` (`L = 4`),
`2273/56250` (`L = 5`), `9503/270000` (`L = 6`, binary). All checks pass.
This is finite evidence; the general bound is the Lean proof below.

## 2. What was formalized in Lean

`AssemblyP1/Noisy5BLGuardQ3.lean` (imported by `AssemblyP1.lean`):

* generic product expectations over independent coordinates with possibly
  different laws (`avgP_sum`, `avgP_prod_univ`, `avgP_prod_subset`,
  `avgP_coord`, `avgP_pair`, `avgP_sum_mean_zero`, `avgP_sq_sum`,
  `avgP_mul_sum`, `avgP_cons_mul`);
* **the four-slot pairing lemma** `avgP_pairing` (induction splitting off
  coordinate `0`; the nine-term expansion, with the three terms containing a
  single tail factor vanishing by centring);
* `etaCoord` and its one-position channel moments in coordinate form
  (`sum_etaCoord`, `sum_etaCoord_sq`, `sum_etaCoord_mul`), the channel power
  sums (`sum_baseChannel_pow`, `sum_baseChannel_sq`, `sum_baseChannel_cube`,
  `sum_baseChannel_mul_one_sub`), the pointwise identity
  (`sum_etaCoord_sq_apply`) and the summed fourth moment
  `sum_ab_etaCoord` (`kappa + (29/300)^2` per position);
* `sigmaW`, `mW`, `MW` and the bound `sum_MW_sq_le`
  (`sum_{a,b} M_ab^2 <= 551 L^2/90000`), via `sigmaW_le`, `sigmaW_sum`,
  `mW_le`, `sum_mW_erase`;
* the window identities (`windowMean_eq_avgP`, `sum_q_eq_mLetter`,
  `Zstar_eq_sum_etaCoord`, `windowMean_Zstar`), `Mi` and `sum_Mi`,
  `pairing_eta`, `avgP_Zw_sq`;
* **the variance identity** `windowVar_Zstar_eq` and the bound
  `windowVar_Zstar_le`, hence **`varNoisy_Zstar_le`**:
  `varNoisy S (Zstar S) <= (L:ℝ)^2/2` at `h = L`, via the existing
  `varNoisy_le_of_window` (every window mean is `29L/300`).

Every theorem is printed with `#print axioms` in `AssemblyP1.lean`; each
reports only `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`
occurs in the module.

Build evidence: `lake build --wfail AssemblyP1.Noisy5BLGuardQ3` (9161 jobs,
success, no warnings) and `lake build --wfail AssemblyP1` (10045 jobs,
success); the `#print axioms` log in the root build shows all 47 new
endpoints with only standard axioms.

## 3. What is still NOT formalized (step 4, optional)

The remaining `(Q)` chain is not done:

* `Qhat_j <= A_j` pointwise (`A_j` the group average of `Z*` about the true
  mean `29L/300`; the group centring only decreases the mean square — the
  per-letter form `Varhat_le_mean_sq` exists, but the group form over
  `qGroup` does not);
* `Var(A_j) = Var(Z*)/m` for a group of `m` iid reads over the tuple law
  (needs block factorization of `avg` over disjoint coordinate sets;
  `avg_prod_subset` handles per-coordinate factors only);
* Chebyshev `Pr[A_j - E Z* > tau_Q] <= G_Q/(49(u+2)) <= 1/4`;
* the median/binomial step
  `Pr[#{bad j} >= G_Q/2+1] <= C(G_Q,G_Q/2+1) q^(G_Q/2+1) <= 2^{-(u+2)}`
  (finite-range evidence in verifier check [E]; no Lean proof);
* `Qconj_tail` and the discharge of `hQ` in `PsiUc_accept_large_rotate`.

`PsiUc_accept_large_rotate` therefore still takes `hQ` as a hypothesis. The
variance input it needed is now kernel-checked: `varNoisy_Zstar_le`.

## 4. Failed approaches (kept for the record)

* The predecessor note's explicit bound `0.106 L + 0.0217 L^2`: **false**
  (`S = AA`, `L = 2`); the error was bounding `sum_i K_i` by
  `29/300 + (29/300)^2` instead of the true `kappa + (29/300)^2`.
* Bounded differences (`avgP_sq_sub_avgP_le`) on `Z*`: oscillation
  `<= 2 sqrt(Z) + 4` gives only `O(L^3)` crudely (and `O(L^2)` only for large
  `L` with a refined Efron–Stein estimate) — insufficient at the uniform
  constant needed.
* Letter-layer subadditivity `(sum_a sqrt(Var Z_a))^2` with the crude
  fourth-moment bound `expect_centered_fourth_le`: `O(L^3)` — too weak.
* The Gaussian-form `2 M^2` quartic without the `-2 sum_i M_i^2` correction
  and without the exact `K_i` sum: does not reproduce `Var(Z*)` (see the
  merged review); the exact mixture covariances above are essential.

## 5. Limitations

* Author's note; the Lean module has not been independently reviewed.
* The median step, `Qhat_j <= A_j`, `Qconj_tail` and the `hQ` discharge are
  not done; `PsiUc_accept_large_rotate` still takes `hQ`.
* The variance bound is proved at `h = L` only, as required by the `(Q)`
  input; nothing here is a claim about `Var(Z*)` at `h > L`.
* No claim about the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
  Proposition SP, runtime, or any other noise rate.

## Ledger

- **Question.** Formalize the variance bound behind `(Q)`
  (`Var(Z*) <= L^2/2` at `h = L`, exactly `epsilon = 1/20`) — with a correct
  paper proof replacing the false explicit estimate — so that the `(Q)`
  input of `Psi_U'` can eventually be discharged; then, if time allows, the
  median step, `Qconj_tail` and the `hQ` discharge.
- **Result.** A correct paper proof of `Var(Z*) <= L^2/2` (exact identity
  `Var = kappa L + 2(sum M^2 - sum_i M_i^2)`, `kappa = 931/5625`,
  `sum M^2 <= 551 L^2/90000`, giving `Var <= (7999/45000) L^2`), verified
  exactly on small `L` under the literal read law, and **kernel-checked in
  Lean** (`varNoisy_Zstar_le`), together with the four-slot pairing lemma
  (`avgP_pairing`). The downstream constant check shows `c = 1/2` is more
  than sufficient (`q <= 1/4` needs only `c <= 245/344`; the proved constant
  is `7999/45000 ≈ 0.178`). The median step, `Qhat_j <= A_j`, `Qconj_tail`
  and the `hQ` discharge are **not** formalized; `PsiUc_accept_large_rotate`
  still takes `hQ`.
- **Epistemic class.** Kernel-checked Lean for the pairing lemma, the
  one-position moments, the variance identity and `Var(Z*) <= L^2/2`;
  mathematical derivation (also kernel-checked here) for the proof;
  exact finite verification (not proof) for the small-`L` enumeration and
  the downstream binomial arithmetic; nothing for the median step.
- **Assumptions.** The repository read model and 5% channel, `h = L` for the
  `(Q)` input (the truth length in this packet's scope), `L >= 2` downstream
  (`L >= 1` suffices for the variance bound itself), `u >= 3` downstream.
- **Evidence.** `AssemblyP1/Noisy5BLGuardQ3.lean`; `lake build --wfail
  AssemblyP1.Noisy5BLGuardQ3` (9161 jobs) and `lake build --wfail
  AssemblyP1` (10045 jobs), all success with no warnings; the `#print axioms`
  block in `AssemblyP1.lean` (47 new endpoints, only standard axioms);
  `python3 docs/research/verify_506_guard_q3_var.py` (all checks pass).
- **Failed approaches.** Section 4.
- **Recommended next packet.** The median step: `Qhat_j <= A_j` over
  `qGroup`, block factorization of `avg` over disjoint read groups,
  `Var(A_j) = Var(Z*)/m`, Chebyshev, the binomial tail
  `C(G_Q,G_Q/2+1) q^(G_Q/2+1) <= 2^{-(u+2)}` in Lean, then `Qconj_tail` and
  the discharge of `hQ` in `PsiUc_accept_large_rotate`.
- **Branch and commit.** `research/506-s50-leanq3-20261215`, based on
  `origin/research/506-s50-leanq2-20261215` (`aff148e2`) merged with
  `origin/optimal-noisy` (`484cd125`).
