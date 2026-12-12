# #506 milestone 3: per-query Bernstein tail for the `B = L` upper bound at 5% noise

Status: **research note plus kernel-checked Lean module**
(`AssemblyP1/Noisy5BLTail.lean`: generic finite Bernstein inequality plus
the conditional discharge `per_query_tail_of_bound_var`; the concrete
variance assembly `Var(T) ≤ V₉/L`, the mean identity and uniform bound for
the concrete `T_{t,c}` statistic, the formal query type, the §4.3
uniqueness theorem, and the §4.4 estimator all remain open). Session 49,
2026-12-12, branch `research/506-s49-leanbl2-20261212`, base
`origin/optimal-noisy` at `acea661d`. It formalizes the Bernstein tail core
of the audited full-read upper bound in `full-read-nstar-sharp-506.md`
§4.1 — the mgf bound, Bennett auxiliary inequality, Chernoff step, and
one-/two-sided tails — and instantiates it conditionally at exactly the
audited `B = L` constants. It supplies **no estimator, no uniqueness
theorem, no runtime statement and no milestone completion**; milestone 2
remains open, and the full `B = L` upper bound
`N* ≤ 15000·L·(t + ln L)` is **not** proved here.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This packet does not change
the goal, considers no other noise rate, and claims no general lower bound.

Module: `AssemblyP1/Noisy5BLTail.lean`, namespace
`AssemblyP1.Noisy5BLTail`, registered in `AssemblyP1.lean`
(import plus five `#print axioms` lines). Finite verifier:
[verify_506_noisy5_bl_upper_tail.py](verify_506_noisy5_bl_upper_tail.py)
(exact `Fraction` arithmetic except where labelled numeric; it checks the
constants, the exponent identity, and finite grids — not the general
proofs).

## 0. Result

**Theorem `bernstein_one_sided` (kernel-checked).** Let `p` be a pmf on a
finite type, `Y` centred (`∑ p·Y = 0`) with `|Y| ≤ M`, `M > 0`, and
`∑ p·Y² ≤ σ2`. Then for `ε > 0`,

```
eventProb p n (fun r => n·ε ≤ ∑ i, Y (r i))
  ≤ exp(−n·ε² / (2·σ2 + 2·M·ε/3)).
```

The degenerate case `σ2 = 0` is handled directly (`Y` vanishes on the
support, so the bad event is empty unless `n = 0`, where the bound is `1`).

**Theorem `bernstein_two_sided` (kernel-checked).** Under the same
hypotheses,

```
eventProb p n (fun r => n·ε ≤ |∑ i, Y (r i)|)
  ≤ 2·exp(−n·ε² / (2·σ2 + 2·M·ε/3)),
```

from the one-sided tail applied to `Y` and `-Y` plus the finite union
bound `eventProb_union_le`.

**Theorem `per_query_tail_of_bound_var` (kernel-checked, conditional
discharge).** Let `L ≥ 2` and let `Y` be centred with `|Y| ≤ 2·B₁` and
`∑ p·Y² ≤ V₉/L`, where `B₁ = α⁹`, `V₉ = 81·α¹⁸`, `α = 59/56`
(from `Noisy5BLUpperConcentration`). Then

```
eventProb p n (fun r => n/(2·L) ≤ |∑ i, Y (r i)|)
  ≤ 2·exp(−n/(C_B·L)),  C_B = 8·V₉ + (8/3)·B₁,
```

exactly the `hper` form required by
`Noisy5BLUpperConcentration.simultaneous_success_of_per_query`.
The proof instantiates the two-sided tail at `ε = 1/(2L)`,
`M = 2·B₁`, `σ2 = V₉/L` and checks the exponent identity

```
n·ε²/(2·σ2 + 2·M·ε/3) = n/(C_B·L)
```

by `field_simp` + `ring` (the verifier checks it in exact arithmetic on
finite grids).

Supporting kernel-checked pieces: `exp_eq_tsum_real`,
`tuple_mgf_fin`, `moment_pow_abs_le`, `mgf_bernstein_bound`,
`bennett_aux` (via `aux_g_nonneg`/`aux_f_nonneg` monotonicity),
`chernoff_of_mgf`, `bernstein_exponent_opt`, `eventProb_le_one`,
`eventProb_union_le`, `bernB1_pos`, `bernV9_pos`.

Every `#print axioms` line reports only `propext`,
`Classical.choice`, `Quot.sound`. There is no `sorry`, `admit`, or
`axiom` in the module.

## 1. Fidelity mapping to the audited note (§4.1)

| Note object (§4.1) | Lean object here | Status |
|---|---|---|
| Centred mgf bound `E[e^{tY}] ≤ exp(σ²(e^{tM}−1−tM)/M²)` | `mgf_bernstein_bound` | **proved** |
| Bennett `(1+x)ln(1+x)−x ≥ x²/(2+2x/3)` | `bennett_aux` | **proved** |
| Chernoff + `t`-optimization | `chernoff_of_mgf`, `bernstein_exponent_opt` | **proved** |
| One-/two-sided Bernstein tails | `bernstein_one_sided`, `bernstein_two_sided` | **proved** |
| Per-query radius `ε = 1/(2L)`, bound `2B₁`, variance `≤ V₉/L` | hypotheses of `per_query_tail_of_bound_var` | **assumed (conditional)** |
| Per-query tail `2·exp(−n/(C_B·L))` | conclusion of `per_query_tail_of_bound_var` | **proved (conditionally)** |
| Variance assembly `Var(T) ≤ V₉/L` | — | **remaining** |
| Mean identity / uniform bound for concrete `T_{t,c}` | — | **remaining** |
| Formal query type, `\|Q\| ≤ Qcnt L` (assembly side) | `Noisy5BLUpperConcentration.Qcnt_le` | **proved (assembly module)** |
| §4.3 uniqueness, §4.4 estimator | — | **remaining** |

The 5% noise rate enters only through the audited constants
`α = 59/56`, `B₁ = α⁹`, `V₉ = 81·α¹⁸` (from the exact channel moments
`channel_expect_score`, `channel_expect_score_sq`, `M5R_abs_le` in the
assembly module at exactly `epsilon = 1/20`). This packet changes no
noise rate and no goal.

## 2. What remains (exact)

1. **Concrete statistic.** Define `T_{t,c}` in the `noisy5Law` model and
   prove the mean identity `E[T] = D_{t,c}(S)/L`, the uniform bound
   `|T − E[T]| ≤ 2·B₁`, and the second-moment bound `Var(T) ≤ V₉/L`
   (covariance counting over overlapping windows plus Cauchy–Schwarz).
   Only then does `per_query_tail_of_bound_var` discharge `hper` for a
   concrete query.
2. **Formal query type** with `|Q| ≤ Qcnt L` wired to `G q r`
   (the assembly side already has `Qcnt_le`).
3. **§4.3 uniqueness** (order-`≤ 9` moments determine the word up to
   rotation) and **§4.4 estimator** with runtime. A selector proof alone
   does not establish runtime.

## 3. Evidence

* `lake build AssemblyP1.Noisy5BLTail` — builds cleanly (targeted build
  only; no new axioms).
* `lake env lean` `#print axioms` checks for `mgf_bernstein_bound`,
  `bennett_aux`, `bernstein_one_sided`, `bernstein_two_sided`,
  `per_query_tail_of_bound_var` — all `[propext, Classical.choice,
  Quot.sound]`.
* `python3 docs/research/verify_506_noisy5_bl_upper_tail.py` — exact
  constant, exponent-identity, and Padé-identity checks pass.
* `python3 scripts/check-research-docs.py` — documentation integrity
  checks pass.
