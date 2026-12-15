# Independent review of the guard-q3 variance work (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review of `AssemblyP1/Noisy5BLGuardQ3.lean`, the note
[lean-506-guard-q3-506.md](lean-506-guard-q3-506.md) and the verifier
[verify_506_guard_q3_var.py](verify_506_guard_q3_var.py)**, written by a
reviewer who wrote none of the reviewed code. Session 50, 2026-12-15, branch
`research/506-s50-leanq3chk-20261215`, based on
`origin/research/506-s50-leanq3-20261215` (`aae58b68`) with
`origin/optimal-noisy` (`54e7d6ee`) merged in. Exactly `epsilon = 1/20`; no
other noise rate is considered, and no milestone completion is claimed.

The review's own exact verifier is
[verify_506_guard_q3_review.py](verify_506_guard_q3_review.py) (standard
library and `fractions.Fraction` only, about 30 s). It deliberately uses a
different method from the shipped verifier (letter-count distribution
propagation instead of read enumeration).

## Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Build of the new module and the root with `lake build --wfail` | **PASS** |
| 2 | `#print axioms` on every new endpoint | **PASS** |
| 3 | Forbidden constructs (`sorry`, `admit`, `axiom`, ...) | **PASS** |
| 4 | Lean statements mean what the note says (`Z*`, `eta`, `noisy5Law`, `h = L`, literal variance) | **PASS** |
| 5 | Independent exact recomputation of `Var(Z*)` at small `L` | **PASS** |
| 6 | Documentation honesty (formalized vs not; retracted bound) | **PASS with repair** (R-1, R-2) |
| 7 | Downstream arithmetic (`q <= 1/4`, binomial bound, `c = 245/344`) | **PASS with repair** (R-1; the binomial step is finite evidence only and is labelled so) |

No item fails. No reviewed mathematical endpoint is wrong: the variance bound,
the identity, the `kappa` value and the `M` bound all survived an independent
exact recomputation.

## 1. Build

`.lake` was copied from `/home/lubko/ap1-506/check` (read-only source; the
originals were not modified), the Q3 source was `touch`ed to force real
compilation rather than a replay of a stale olean, and then, with
`LEAN_NUM_THREADS=2` and one target at a time:

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ3` -- success,
  `9161 jobs`, Q3 rebuilt in 121 s, no warnings;
* `lake build --wfail AssemblyP1` -- success, `10045 jobs`, exit 0, no
  warnings, with the full `#print axioms` block in the log.

Both job counts match the note's build-evidence paragraph exactly. The module
is imported at `AssemblyP1.lean:28` and its 47 endpoints are printed at
`AssemblyP1.lean:1838-1884`.

## 2. Axioms

The root build log contains exactly 47 `#print axioms` lines for
`AssemblyP1.Noisy5BLGuardQ3` (one per theorem in the module; the module has 47
theorems and 6 definitions), and all 47 report

```
[propext, Classical.choice, Quot.sound]
```

with no exception. This matches the note's claim. No `sorryAx`, no
`Lean.ofReduceBool`, no `Classical.choice`-free custom axiom appears.

## 3. Forbidden constructs

A word-boundary grep of the new Lean module for `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque`, `extern` finds only the
prose comment at line 22 ("No `sorry`, `admit` or `axiom` is used"). There is
no `set_option` in the module either. The same grep over the note and the
verifier finds only prose in the note's axiom paragraph. **PASS.**

## 4. Statement semantics

The definitions were checked against the note's intended objects, not just
their names:

* `Zstar` (`Noisy5BLGuardQ2.lean:43`) is
  `sum_a (readCount y a - mLetter S L a)^2`. `mLetter`
  (`Noisy5BLGuardRandomRepair.lean:1653`) is
  `L/60 + lam5 * L * genomeFreq S a` with `lam5 = 14/15`, i.e.
  `(L + 56 c_a)/60` at `h = L`, which is exactly the mean letter count under
  the 5% channel. `sum_q_eq_mLetter` proves the per-window sum of channel
  probabilities equals that same `mLetter`, and `Zstar_eq_sum_etaCoord` rewrites
  `Z*` as the sum of squared centred letter sums.
* `eta` (`Noisy5BLGuardQ2.lean:70`) is `1[y i = a] - baseChannel (1/20) (W i) a`,
  and `etaCoord` is the same function with the observed letter as an explicit
  argument (`etaCoord_apply` holds by `rfl`).
* `chanLaws W i` is the row `baseChannel (1/20) (W i)`; `avgP_chanLaws_eq` and
  `windowMean_eq_avgP` identify `avgP` over it with the product-channel mean
  (`readChannel`), so the window objects are the literal product channel.
* `noisy5Law` (`Noisy5AdjacentLower.lean:52`) is `noisyLaw (1/20)`, and
  `varNoisy` (`Noisy5BLGuardRandom.lean:57`) is `E f^2 - (E f)^2` with
  `E f = sum_y noisy5Law S L y * f y`. The variance in `varNoisy_Zstar_le` is
  therefore the variance under the literal repository read law, not a proxy.
  `varNoisy_eq_mix` proves it is the window mixture used by
  `varNoisy_le_of_window` (`Noisy5BLGuardRandomRepair.lean:1437`).
* `h = L` is the hypothesis `hSL : S.len = L`; windows are `S.window L t`,
  and `windowMean_Zstar` uses `readCount_window_full` for the whole genome.
* `varNoisy_Zstar_le` applies `varNoisy_le_of_window` with `m0 = 29L/300` and
  `K = L^2/2`, using `windowMean_Zstar` for every window mean and
  `windowVar_Zstar_le` for every window variance. The hypotheses are
  satisfiable (`hSL` is satisfiable and `S.len_pos` gives `L >= 1`), so the
  endpoint is not vacuous.
* `windowVar_Zstar_eq` states verbatim the note's identity
  `Var_W(Z*) = kappa L + 2 (sum_{a,b} M_ab^2 - sum_{a,b,i} M_i(a,b)^2)`, with
  `MW` the summed covariance and `Mi` the one-position covariance
  (`sum_Mi` proves `sum_i Mi = MW`).

One precision remark, not a defect: the Lean endpoint is `Var <= L^2/2`. The
sharper `7999/45000 L^2` is paper arithmetic from two kernel-checked inputs
(`kappa L <= kappa L^2` for `L >= 1` and `sum M^2 <= 551 L^2/90000`); it is not
a separate `#print axioms` endpoint. The note's mapping table states the Lean
endpoint correctly as `L^2/2`.

## 5. Independent exact recomputation

`docs/research/verify_506_guard_q3_review.py` recomputes `(E Z*, Var Z*)`
exactly under the literal `h = L` law by propagating the count-vector
distribution through each rotation's product channel (a different algorithm
from the shipped read enumeration), for every DNA genome at `L = 1..5` and
every binary genome at `L = 6,7`. It checks `E Z* = 29L/300`,
`Var <= 7999/45000 L^2`, `Var <= L^2/2`, the variance identity,
`sum M^2 <= 551 L^2/90000` and `sum_i M_i^2 = L*137/30000`. All checks pass,
and the maxima are

| `L` | family | max `Var/L^2` | note |
|---|---|---|---|
| 1 | all DNA | `931/5625` | same |
| 2 | all DNA | `7859/90000` (at `S = AA`) | same |
| 3 | all DNA | `827/13500` | same |
| 4 | all DNA | `8681/180000` | same |
| 5 | all DNA | `2273/56250` | same |
| 6 | binary | `9503/270000` | same |
| 7 | binary | `4957/157500` | beyond the note |

In particular the stated `L = 2` maximum `7859/90000 L^2` (i.e.
`Var = 7859/22500` at `S = AA`) is exactly right, and the largest observed
ratio over all these families is `931/5625` at `L = 1`, comfortably below
both `7999/45000` and `1/2`. This is finite evidence for those families, not
a proof; the proof is the kernel-checked Lean endpoint.

## 6. Documentation honesty

**PASS with repair.**

* The note's status, mapping table, Section 3 and Limitations agree with the
  code: the median step, `Qhat_j <= A_j`, `Qconj_tail` and the `hQ` discharge
  are marked NOT FORMALIZED. This was checked in the source: `hQ` is still a
  hypothesis of `PsiUc_accept_large_rotate` (`Noisy5BLGuardLag.lean:226`), and
  the note says so explicitly. No milestone completion is claimed.
* The retracted bound `0.106 L + 0.0217 L^2` is not restated as true in the new
  note: it appears only as **false**, in the preface, the `kappa` discussion
  and the failed-approaches section. The older `lean-506-guard-q-506.md` also
  already carries an independent-review repair marking it false, so the
  repository record is consistent.
* Every entry of the mapping table is backed by an existing endpoint of the
  stated name.
* **R-1** (repair, commit `507cda93`): the note wrote
  `q := c * G_Q/(49(u+2))`, but the very next sentence and the `245/344`
  threshold use `q = 2cG_Q/(49(u+2))`; the factor 2 comes from the stated
  `m >= n/(2 G_Q)`. With the missing 2 the threshold would be `245/172`, not
  `245/344`. The definition was corrected.
* **R-2** (repair, same commit): the binomial bound was described as
  "holds (checked exactly for `u = 3..500`)", which can be read as a general
  claim. It now says explicitly that `u > 500` is not checked here and that
  the step is not formalized.

## 7. Downstream arithmetic

**PASS with repair** (the repair is R-1 above; the arithmetic itself is
correct).

* `q <= 1/4` at `c = 1/2`: with `q = G/(49(u+2))` this is
  `4(6u+25) <= 49(u+2)`, i.e. `2 <= 25u`, true for every `u >= 1`. Exact.
* Largest admissible `c`: `q <= 1/4` is `c <= 49(u+2)/(8(6u+25)) =: f(u)`.
  Since `f'(u)` has the sign of `(6u+25) - 6(u+2) = 13 > 0`, `f` is increasing
  on `u >= 3`, so the minimum over all `u >= 3` is `f(3) = 245/344`. The
  note's value and its "attained at `u = 3`" are correct.
* Binomial step `C(G,G/2+1) q^(G/2+1) <= 2^{-(u+2)}`: the packet contains
  **only finite evidence**, the exact verifier check for `u = 3..500`. It is
  **not** backed by a proof for all `u >= 3`, and the note labels it as
  "not formalized" / "finite-range evidence". That labelling is correct.
* **Reviewer observation (not part of the submitted packet, not in Lean).**
  The binomial step is in fact elementary for all `u >= 3`. With
  `G = 6u+25` odd and `k = (G+1)/2 = 3u+13`: `C(G,k) <= 2^G`;
  `q = G/(49(u+2)) <= 43/245` is exactly `245(6u+25) <= 43*49(u+2)`, i.e.
  `1911 <= 637u`, i.e. `u >= 3`; hence
  `C(G,k) q^k <= 2^{6u+25}(43/245)^{3u+13}`, and
  `2^{6u+25}(43/245)^{3u+13} <= 2^{-(u+2)}` follows from
  `2^{7u+27} <= (245/43)^{3u+13}`, which holds at `u = 3`
  (`2^48 <= (245/43)^22`) and propagates because
  `2^7 <= (245/43)^3`. Both integer inequalities, and the actual inequality
  for `u = 3..500`, are checked exactly in the review verifier. So the
  `u = 3..500` range is a real limitation of the packet, but a closable one;
  closing it is left as a follow-up.

## Repairs applied

* `507cda93` -- R-1: factor 2 in the downstream `q`; R-2: qualify the
  binomial range. Both are documentation-only edits; no Lean source was
  changed by this review.

## Merge and documentation checks

* `git merge-tree --write-tree origin/optimal-noisy HEAD` returns tree
  `6806fafea3d17e5ceda7cfe0fd0b7d3a17f81419`, exit 0, no conflicts: merging
  this branch into `origin/optimal-noisy` is clean.
* `python3 scripts/check-research-docs.py` -- `research documentation
  integrity checks passed`.

## Ledger

- **Question.** Independently review the guard-q3 Lean work for #506
  milestone 3 (exactly `epsilon = 1/20`) -- build, axioms, forbidden
  constructs, statement semantics, an independent exact `Var(Z*)`
  recomputation, documentation honesty and the downstream arithmetic --
  before it is merged into `optimal-noisy`.
- **Result.** All seven items pass; two documentation repairs were applied
  (factor 2 in `q`, binomial range qualification). The endpoints
  `avgP_pairing`, `sum_ab_etaCoord`, `sum_MW_sq_le`, `windowVar_Zstar_eq` and
  `varNoisy_Zstar_le` are kernel-checked with only standard axioms, and the
  variance bound was reproduced by an independent exact computation for every
  DNA genome at `L = 1..5` and every binary genome at `L = 6,7`. The `L = 2`
  maximum `7859/90000 L^2` is exactly confirmed. The median step,
  `Qhat_j <= A_j`, `Qconj_tail` and the `hQ` discharge remain open, as the
  note says; `hQ` is still a hypothesis.
- **Epistemic class.** Kernel-checked Lean (reviewed and rebuilt here);
  exact finite computation (independent verifier); documentary review. The
  reviewer's all-`u` binomial argument is a mathematical proof sketch with
  exact finite base/step checks, not Lean-formalized.
- **Assumptions.** Repository read model and 5% channel, `h = L` for the
  variance statement, `L >= 1` for the variance bound (`L >= 2` in the
  packet scope), `u >= 3` downstream.
- **Evidence.** `lake build --wfail AssemblyP1.Noisy5BLGuardQ3` (9161 jobs)
  and `lake build --wfail AssemblyP1` (10045 jobs), both successful; 47/47
  Q3 `#print axioms` lines standard; forbidden-construct grep clean; semantic
  source reading; `python3 docs/research/verify_506_guard_q3_review.py` (all
  checks pass, 25 s); `python3 docs/research/verify_506_guard_q3_var.py` (all
  checks pass, 12 s); `git merge-tree` clean; `scripts/check-research-docs.py`
  passes.
- **Failed approaches.** None of the reviewed endpoints failed. The note's
  written `q` definition was internally inconsistent (factor 2) and was
  repaired; the packet's binomial step stops at finite evidence.
- **Recommended next packet.** Close the remaining `(Q)` chain: prove
  `Qhat_j <= A_j` over `qGroup`, block-factorize `avg` over disjoint read
  groups to get `Var(A_j) = Var(Z*)/m`, formalize the Chebyshev and binomial
  steps (the all-`u` argument above can replace the finite range), then
  `Qconj_tail` and the `hQ` discharge in `PsiUc_accept_large_rotate`.
- **Branch and commit.** `research/506-s50-leanq3chk-20261215`, based on
  `origin/research/506-s50-leanq3-20261215` (`aae58b68`) merged with
  `origin/optimal-noisy` (`54e7d6ee`); review commit `507cda93` plus the
  commit containing this note.
