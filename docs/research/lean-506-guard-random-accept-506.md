# The accept side of the variance-excess guard at `h = L`, kernel-checked (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module**, author's note, **not independently
audited**. Session 50, 2026-12-13, branch `research/506-s50-leanve4-20261213`, based on
`origin/optimal-noisy` at `31549252`. Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2/3:
exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output). This note changes no goal
and proves no general lower bound.

Source note: [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) (independently
audited, PASS with repairs R-1..R-8). Mapping document and review:
[lean-506-guard-random.md](lean-506-guard-random.md),
[lean-506-guard-random-review.md](lean-506-guard-random-review.md) (the review recommended
Lemma VE item 4 as the next Lean obligation).

Companion exact verifier: [verify_506_lean_guard_random.py](verify_506_lean_guard_random.py)
(standard library and `fractions.Fraction` only; exact arithmetic; no randomness; no floating
point in any decision).

## 0. Result

The accept side of the variance-excess conjunct is now kernel-checked in
`AssemblyP1/Noisy5BLGuardRandomRepair.lean` (namespace
`AssemblyP1.Noisy5BLGuardRandomRepair`), with the note's exact constants:

| Repair note item | Lean name | Status |
|---|---|---|
| Lemma VE item 4 (`h = L`, `n >= 2^29 L(u + ln L)`): `Pr[U' > Theta] <= 2^{-(u+2)}` | `U_tail` | kernel-checked |
| Lemma VE item 4, decision form: the `U'` conjunct accepts with probability `>= 1 - 2^{-u}` | `U_accept_correct` | kernel-checked |

`U_tail` states, for `S.len = L`, `L >= 2`, `n >= 2`, `u >= 3` and
`2^29 L (u + ln L) <= n`,

```
eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r) <= (1/2)^{u+2}
```

and `U_accept_correct` states

```
1 - (1/2)^u <= eventProb (noisy5Law S L) n (fun r => Ustat r <= Theta L) .
```

Here `Ustat` is the note's `U'`, `Theta L = 29L/300 + 49L/450`, and `noisy5Law` is the
repository's contiguous circular uniform-start read law through the 5% product channel.

**What is not claimed.** These are the `U'` conjunct only, not the assembled guard `Psi_U'`:
the gate, primitivity, `(V)`, `(S)`, `(UM)`, `(BND)` and `(Q)` conjuncts are not formalized
here, so Theorem SG-2L and the guard's completeness as a whole remain open in Lean.
`h != L`, Proposition 1.3, Theorem OB and Proposition SP are untouched. No lower bound and
no milestone completion.

## 1. Proof outline (as formalized)

The note's item 4 proof is not transcribed literally. The Lean proof establishes the same
final statement by three kernel-checked layers.

1. **Window mixture ([`varNoisy_eq_mix`], [`varNoisy_le_of_window`]).** The noisy law is the
   uniform mixture over contiguous windows of the product channel
   (`noisy5Law_eq_window`). Its variance is the average window variance plus the variance of
   the window means. If every window mean is constant and every window variance is at most
   `K`, then the noisy variance is at most `K`.

2. **Per-window variance by bounded differences ([`avgP_sq_sub_avgP_le`],
   [`avg_sq_sub_avg_le`]).** For a product of possibly different coordinate laws, a function
   with bounded differences `c` has variance at most `n c^2/4`. This is the product-measure
   martingale induction, with a one-coordinate Popoviciu bound
   ([`var_le_oscillation_sq_div_four`]). It applies to the read channel because its
   coordinates are independent but have position-dependent letter laws
   ([`windowVar_eq_avgP`]).
   - For `Z = sum_a X_a^2`, changing one read letter changes two letter counts by one, so the
     bounded difference is at most `4L`; hence `Var(Z) <= 4L^3`
     ([`var_noisy_Zsum_le`]).
   - For `T = sum_a m_a X_a` with `m_a = L/60 + lam5 L p_a`, the bounded difference is at most
     `L`; hence `Var(T) <= L^3/4` ([`var_noisy_Tsum_le`]).
   At `h = L` every window is a rotation of `S`, so the window means of both statistics are
   constant ([`windowMean_Zsum_const`], [`windowMean_Tsum_const`], using
   `readCount_window_full`).

3. **Bernstein and the decision ([`Ustat_gt_imp`], [`U_tail`], [`U_accept_correct`]).** On
   `Theta < U'`, writing `V = (1/n) sum_i Z_i`, `W = sum_a Xbar_a^2`, `Tbar = (1/n) sum_i T_i`
   and `t = 49L/900`, the decomposition `U' = n/(n-1) (V - W)` ([`Ustat_eq`]) and the exact
   means give

   ```
   (V - E V) + (-(2 (Tbar - E T))) > 3t/2
   ```

   so at least one of the two events `V - E V > 3t/4` or `-(2 (Tbar - E T)) > 3t/4` holds.
   Each is a centred sum of `n` iid bounded variables, so the repository's finite Bernstein
   tail ([`Noisy5BLTail.bernstein_one_sided`]) applies with bounds `L^2` and variance proxies
   `4L^3` and `L^3/4`, and a union bound gives the two tails. The exponents are at least
   `2^29 A (u + ln L)` with `A = 2401/(1440000 (8 + 49/1800))` and
   `A = 2401/(5760000 (1/2 + 49/3600))`; both constants satisfy `2^29 A >= 2`, and
   `2 (u + ln L) >= (u + 3) ln 2` for `u >= 3` using `ln 2 <= 7/10`
   ([`exp_neg_le_half_pow`]). The two tails are each at most `(1/2)^{u+3}`, whose sum is
   `(1/2)^{u+2}`.

The internal variance constant for `Z` is `4L^3`, weaker than the note's `(3/2)L^3`; the
internal constant for `T` is `L^3/4`, stronger than the note's `L^3`. The final threshold and
failure probability are the note's, unchanged: the Bernstein coefficients have a large margin
(the verifier checks `2^29 A >= 2` and the `u`-dependent step for a grid).

## 2. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a time. The
worktree's `.lake` was populated by copying the package tree and compiled artifacts from an
already-built checkout (originals not modified), so Mathlib was not built from source.

```
$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandomRepair
Build completed successfully (9156 jobs).

$ LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10040 jobs).
```

`#print axioms` is emitted for every new theorem endpoint in `AssemblyP1.lean` (lines
1630-1677); each reports exactly `[propext, Classical.choice, Quot.sound]`. No `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque` occurs in
the module. The module is imported from `AssemblyP1.lean`.

## 3. Finite verifier

`python3 docs/research/verify_506_lean_guard_random.py` (exact `Fraction` arithmetic) checks,
in addition to the earlier repair constants:

- `Theta = 29L/300 + 2t` with `t = 49L/900`;
- `(2t + 29L/300)/n < t/2` at `n >= 8`;
- the variance constants `L (4L)^2/4 = 4L^3` and `L L^2/4 = L^3/4`;
- the Bernstein constants `A1 = 2401/(1440000(8+49/1800))` and
  `A2 = 2401/(5760000(1/2+49/3600))`, with `2^29 A1 >= 2`, `2^29 A2 >= 2`, and
  `2^29 A u >= (u+3) 7/10` for `3 <= u < 200` (using `ln L >= 0` and `ln 2 < 7/10`);
- `(1/2)^{u+3} + (1/2)^{u+3} = (1/2)^{u+2}` and `(1/2)^{u+2} <= (1/2)^u`.

These are finite arithmetic checks, not substitutes for the kernel proofs.

## 4. Limitations

- **Author's note, not audited.** The Lean proofs are kernel-checked, but this note and the
  statement mapping have not been independently reviewed. The reviewed module
  [lean-506-guard-random-review.md](lean-506-guard-random-review.md) predates this section.
- **The `U'` conjunct only.** `U_accept_correct` is not the guard's completeness theorem:
  the other conjuncts of `Psi_U'` are not formalized, and `U_accept_correct` says nothing
  about the candidate `g` (the conjunct is candidate-independent).
- **Different internal route.** The proof uses a bounded-differences variance bound and a
  window-mixture decomposition rather than the note's `Var(Z) <= (3/2)L^3` covariance count
  and two explicit Bernstein tails for `V` and the linear term. The proved statement is the
  note's item 4, but this is a re-derivation, not a transcription.
- **Standing hypotheses.** `L >= 2`, `n >= 2`, `u >= 3` are explicit. `n >= 2` is implied by
  the threshold, and `L >= 2` is the model's standing range.
- No claim about `h != L`, the assembled guard, Theorem SG-2L, Proposition 1.3, Theorem OB,
  Proposition SP, other noise rates, or milestone completion.

## Ledger

- **Question.** Formalize Lemma VE item 4 and the accept-side decision of the variance-excess
  conjunct at `h = L`, at exactly `epsilon = 1/20`, with the note's constants, reusing the
  existing definitions.
- **Result.** Kernel-checked `U_tail` (`Pr[U' > Theta] <= 2^{-(u+2)}` at
  `n >= 2^29 L(u + ln L)`) and `U_accept_correct` (`Pr[U' <= Theta] >= 1 - 2^{-u}`), plus the
  supporting variance bounds `Var(sum_a X_a^2) <= 4L^3` and `Var(sum_a m_a X_a) <= L^3/4` and
  the product-measure variance machinery. The assembled guard theorem, Proposition 1.3,
  Theorem SG-2L and Proposition SP remain unformalized.
- **Epistemic class.** Kernel-checked Lean (positive result), with exact finite arithmetic in
  the verifier. The note is the author's, not an independent audit.
- **Assumptions.** The existing repository read model and 5% channel only (`noisy5Law`,
  `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`, contiguous circular uniform-start
  `window`), `L >= 2`, `u >= 3`; no new modelling assumption and no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRandomRepair.lean`; the `--wfail` builds of the
  module (9156 jobs) and root (10040 jobs); the `#print axioms` lines in `AssemblyP1.lean`
  1630-1677 (all `[propext, Classical.choice, Quot.sound]`); the exact verifier.
- **Failed approaches.** A direct bounded-differences tail for `U'` itself with the
  `32L^2/n` oscillation: its Hoeffding exponent
  `2401 n/(103680000 L^2) = 2401 2^29 (u+ln L)/(103680000 L)` decays in `L`, so the two-term
  decomposition with variance proxies is needed. A per-coordinate Bernstein for the sample
  variances without the `V`/`T` decomposition was not pursued because the fourth-moment
  bounds would be the same variance work without the clean union bound.
- **Recommended next packet.** Independently review this accept-side module and the new axiom
  lines; then formalize the remaining conjuncts of `Psi_U'` (or Proposition 1.3) before
  attempting Theorem SG-2L. `h >= 2L` is a separate Lean obligation.
- **Branch and commit.** Branch `research/506-s50-leanve4-20261213`, based on
  `origin/optimal-noisy` at `31549252`; signed commits recorded on the branch. Not merged; no
  GitHub post.
