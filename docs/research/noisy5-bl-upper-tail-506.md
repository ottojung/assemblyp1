# #506 milestone 3: per-query Bernstein tail and concrete statistic for the `B = L` upper bound at 5% noise

Status: **research note plus kernel-checked Lean modules**
(independently reviewed: PASS on build, axioms, fidelity and merge safety in
[noisy5-bl-tail-lean-review-506.md](noisy5-bl-tail-lean-review-506.md);
the ledger's "64 checks" should read 70; section 4.3 uniqueness, section 4.4
estimator assembly and runtime are not yet formalized)
(`AssemblyP1/Noisy5BLTail.lean` and `AssemblyP1/Noisy5BLStatistic.lean`).
Session 49, 2026-12-12, branch `research/506-s49-leanbl3-20261212`, base
`origin/optimal-noisy` at `e9922c3d`, merged with
`origin/research/506-s49-leanbl2-20261212` at `b8459457`. The tail module
formalizes the finite Bernstein inequality of `full-read-nstar-sharp-506.md`
§4.1 and the conditional discharge `per_query_tail_of_bound_var`. The
statistic module now proves, for the concrete
`T_{t,c}(Y) = (1/L)∑_x ∏_i M(c_i, Y_{x+t_i})` in the repository's exact 5%
noisy read law `noisy5Law S L` at `S.len = L`, the three analytic inputs that
were still open: the mean identity, the uniform bound, and the variance
assembly `Var(T) ≤ V₉/L`. Consequently the per-query tail `hper` is
discharged for this statistic (`per_query_tail_noisy`) and the
simultaneous-success theorem is available without an `hper` hypothesis,
both for an abstract query family (`simultaneous_success_of_statistic`) and
for the concrete query index with `|Q| ≤ Qcnt L` proved
(`simultaneous_success_of_query_index`). It
supplies **no estimator, no uniqueness theorem, no runtime statement and no
milestone completion**; milestone 2 remains open, and the full `B = L`
upper bound `N* ≤ 15000·L·(t + ln L)` is **not** proved here.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This packet does not change
the goal, considers no other noise rate, and claims no general lower bound.
The `B = L` case has genome length `h = L`, which is exactly the setting of
the statistic identities below.

Modules:

* `AssemblyP1/Noisy5BLTail.lean`, namespace `AssemblyP1.Noisy5BLTail`;
* `AssemblyP1/Noisy5BLStatistic.lean`, namespace
  `AssemblyP1.Noisy5BLStatistic`;

both registered in `AssemblyP1.lean`. Finite verifier:
[verify_506_noisy5_bl_upper_tail.py](verify_506_noisy5_bl_upper_tail.py)
(exact `Fraction` arithmetic except where labelled numeric; it checks the
constants, the exponent identity, the statistic bounds and finite grids — not
the general proofs).

## 0. Result

**Tail module (kernel-checked).**

* `bernstein_one_sided`: for a pmf `p`, a centred `Y` (`∑ p·Y = 0`) with
  `|Y| ≤ M`, `M > 0`, and `∑ p·Y² ≤ σ2`, for `ε > 0`,
  `eventProb p n (n·ε ≤ ∑ Y) ≤ exp(−n·ε²/(2σ2 + 2Mε/3))`.
* `bernstein_two_sided`: the same with `|∑ Y|` and the factor `2`.
* `per_query_tail_of_bound_var`: with `L ≥ 2`, `|Y| ≤ 2·B₁`,
  `∑ p·Y² ≤ V₉/L`, the two-sided tail at `ε = 1/(2L)` is exactly
  `2·exp(−n/(C_B·L))`, the `hper` form of
  `simultaneous_success_of_per_query`.

**Statistic module (kernel-checked).** Let `S` be a circular genome, `L =
S.len ≥ 2`, `c : Fin r → DNA`, and `t : Fin r → Fin L` injective; put
`T(Y) = (1/L)∑_x ∏_i M(c_i, Y_{x+t_i})` and
`D = #{x : S_{x+t_i} = c_i ∀ i}`.

* `expect_T_noisy_self`: `∑_Y noisy5Law S L Y · T(Y) = D/L`
  (mean identity; the clean mean is rotation-independent).
* `abs_Tstat_le_bernB1`: `|T| ≤ α^r ≤ B₁ = α⁹` for `r ≤ 9`.
* `abs_centered_Tstat_le`: `|T − D/L| ≤ 2·B₁`.
* `var_Tstat_noisy_le`: `∑_Y noisy5Law S L Y · (T(Y) − D/L)² ≤ V₉/L`
  for `r ≤ 9` (variance assembly).
* `per_query_tail_noisy`: the per-query Bernstein tail of the deviation
  event of `T`, i.e. `hper` discharged for this statistic.
* `simultaneous_success_of_statistic`: the simultaneous all-query success
  `1 − δ ≤ eventProb ... (∀ q, GoodEvent q)` at
  `n ≥ 14000·L·(t + ln L)`, with no `hper` hypothesis (the hypotheses are
  the query map into the `Query` structure, `|Q| ≤ Qcnt L`, and the
  threshold).
* `QueryIdx`, `card_QueryIdx_le`, `simultaneous_success_of_query_index`:
  the concrete query index (order `r = i+1`, pattern, injective offsets with
  `t 0 = 0`) has `|Q| ≤ Qcnt L`, and the simultaneous-success theorem is
  instantiated on it with no `hper` and no query-count hypothesis.

The 5% rate enters only through the audited constants `α = 59/56`,
`B₁ = α⁹`, `V₉ = 81·α¹⁸`, `C_B = 8V₉ + (8/3)B₁`, coming from the exact
channel moments `channel_expect_score`, `channel_expect_score_sq`,
`M5R_abs_le` at exactly `epsilon = 1/20`.

Every `#print axioms` line reports only `propext`, `Classical.choice`,
`Quot.sound`. There is no `sorry`, `admit` or `axiom` in either module.

## 1. Proof outline of the statistic identities

Write `Z_x(Y) = ∏_i M(c_i, Y_{x+t_i})`, so `T = (1/L)∑_x Z_x`.

**Mean.** At a fixed start `ρ`, the noisy read is the product channel with
clean window `u = S.window L ρ`. The product-expectation lemma
`sum_readChannel_mul_prod` (a finite Fubini over `Fin L → DNA`) gives
`E[Z_x] = ∏_i (if u(x+t_i) = c_i then 1 else 0)` from
`channel_expect_score`. Summing over `x` and reindexing `x ↦ x + ρ` on
`Fin L` gives `D/L`, independently of `ρ`; averaging over the uniform start
yields `expect_T_noisy_self`.

**Uniform bound.** `|Z_x| ≤ α^r`, hence `|T| ≤ α^r`; the centred bound adds
`|D/L| ≤ 1` and `1 ≤ B₁`.

**Variance.** For a fixed clean read, expand
`Var(T) = (1/L²)∑_{x,x'} Cov(Z_x, Z_{x'})`.

* If the coordinate sets `{x+t_i}` and `{x'+t_i}` are disjoint,
  `Cov(Z_x, Z_{x'}) = 0`: the product-expectation lemma factorizes
  `E[Z_x Z_{x'}] = E[Z_x] E[Z_{x'}]`.
* Otherwise `|Cov(Z_x, Z_{x'})| ≤ α^{2r}` by weighted Cauchy–Schwarz
  (`abs_weighted_sum_mul_le`) and `Var(Z_x) ≤ E[Z_x²] ≤ α^{2r}`.
* The pairs whose coordinate sets meet are contained in
  `{x' − x = t_i − t_j}`, a union of at most `r²` graphs of `L` pairs each.
  Hence `Var(T) ≤ r²α^{2r}/L`.

Since `r ≤ 9`, `r²α^{2r} ≤ 81α^{18} = V₉`. For the mixture read law, the
mean is rotation-independent, so
`Var(noisy5Law) = (1/L)∑_ρ Var(rotation ρ) ≤ V₉/L`
(`var_Tstat_noisy_le`).

## 2. Fidelity mapping to the audited note (§4.1)

| Note object (§4.1) | Lean object here | Status |
|---|---|---|
| Centred mgf bound | `mgf_bernstein_bound` | **proved** |
| Bennett auxiliary inequality | `bennett_aux` | **proved** |
| Chernoff + `t`-optimization | `chernoff_of_mgf`, `bernstein_exponent_opt` | **proved** |
| One-/two-sided Bernstein tails | `bernstein_one_sided`, `bernstein_two_sided` | **proved** |
| `E[T] = D_{t,c}(S)/L` | `expect_T_noisy_self` | **proved** |
| `|T| ≤ α^r ≤ B₁` | `abs_Tstat_le_bernB1` | **proved** |
| `Var(T) ≤ V₉/L` | `var_Tstat_noisy_le` | **proved** |
| Per-query tail `2·exp(−n/(C_B·L))` | `per_query_tail_noisy` | **proved** |
| Simultaneous success without `hper` | `simultaneous_success_of_statistic`, `simultaneous_success_of_query_index` | **proved** |
| Concrete query type and `|Q| ≤ Qcnt L` | `Query`, `QueryIdx`, `card_QueryIdx_le`, `Qcnt_le` | **proved** |
| §4.3 uniqueness | — | **remaining** |
| §4.4 estimator | — | **remaining** |

## 3. What remains (exact)

1. **§4.3 uniqueness.** Order-`≤ 9` one-hot counts determine a length-`L`
   word up to rotation. Not formalized; this is the largest remaining
   mathematical formalization.
2. **§4.4 estimator assembly.** Define the search estimator, prove
   `Feasible5 L L n δ` for `n ≥ ⌈14000·L·(t + ln L)⌉` via §4.3 and
   `simultaneous_success_of_query_index`, then `Nstar5 L L δ ≤ n`.
3. **Runtime.** Any `O(nL)` claim needs a new fast decoder (milestone 2);
   the audited search decoder is exponential.

No part of (1)–(3) is claimed proved. In particular this packet does not
establish feasibility existence, does not evaluate `N*`, and does not
complete milestone 2 or 3.

## 4. Evidence

* `lake build AssemblyP1.Noisy5BLTail` and
  `lake build AssemblyP1.Noisy5BLStatistic` build cleanly (targeted builds
  only; shared disk nearly full, no full build attempted).
* `#print axioms` for `expect_T_noisy_self`, `abs_centered_Tstat_le`,
  `var_Tstat_noisy_le`, `per_query_tail_noisy`,
  `simultaneous_success_of_statistic`, `mgf_bernstein_bound`, `bennett_aux`,
  `bernstein_one_sided`, `bernstein_two_sided`,
  `per_query_tail_of_bound_var`: all `[propext, Classical.choice,
  Quot.sound]`.
* `python3 docs/research/verify_506_noisy5_bl_upper_tail.py` — 70 exact or
  labelled-numeric checks pass.
* `python3 scripts/check-research-docs.py` — documentation integrity checks
  pass.

## 5. Ledger

- **Question.** Can the three analytic inputs of the `B = L` 5%-noise upper
  bound for the concrete `T_{t,c}` (mean identity, uniform bound, variance
  assembly) be kernel-checked, discharging `hper`?
- **Result.** Yes: `expect_T_noisy_self`, `abs_Tstat_le_bernB1`,
  `abs_centered_Tstat_le`, `var_Tstat_noisy_le`, `per_query_tail_noisy`,
  `simultaneous_success_of_statistic`, and the concrete
  `card_QueryIdx_le`/`simultaneous_success_of_query_index` without `hper`.
  §4.3 uniqueness, §4.4 estimator and runtime remain open.
- **Epistemic class.** Kernel-checked Lean; audited mathematical note for
  the surrounding argument; exact finite verifier as supplement.
- **Assumptions.** `B = L` (genome length equals read length), `L ≥ 2`,
  `0 < δ ≤ 1/8`, `t = log₂(1/δ)`, `r ≤ 9`, distinct offsets; the existing
  repository 5% channel and `eventProb` model.
- **Evidence.** The two Lean modules and their `#print axioms` lines; the
  verifier's 64 checks; the targeted builds.
- **Failed approaches.** Full dependent-type rewriting of `noisy5Law` at an
  arbitrary length `L` failed; the mixture identity was stated and proved at
  the genome's own length (`noisy5Law_eq_avg_self`) and the mean/variance
  reductions were carried out there instead.
- **Recommended next packet.** Formalize §4.3 uniqueness; §4.4 estimator and
  runtime follow.
- **Branch and commit.** `research/506-s49-leanbl3-20261212`; see branch
  history (signed commits, pushed; no merge into `main` or `optimal-noisy`).
