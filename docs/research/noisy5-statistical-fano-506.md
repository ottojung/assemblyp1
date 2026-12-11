# #506 milestone 3: generic Fano/mutual-information lemmas for the `ln L` term

Status: **update: items 5 and 6 below (the two-defect `KL` computation and the
combined `B = L` bound) are now kernel-checked in
`AssemblyP1/Noisy5TwoDefectLower.lean`, reviewed in
`noisy5-two-defect-lower-review-506.md`; this note and its review cover the
generic layer only.** Earlier status:
**kernel-checked generic statistics for the `ln L` term** (items 1-4
of the plan in `noisy5-full-length-lower-506.md` §4), plus the Fano packaging
step. The two-defect `KL` computation (item 5) and the final combined
`B = L` bound (item 6) are **not** formalized and are stated precisely at the
end. No milestone completion, no algorithm and no runtime bound is claimed.

Scope lock (unchanged, [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.

Base: `1ddd35a` on `research/506-s49-leanfano-20261211`. Source note:
`docs/research/full-read-nstar-sharp-506.md` on `origin/optimal-noisy`
(§3.3) and its independent audit `full-read-nstar-sharp-audit-506.md`
(claim 4, PASS). The mathematical content of §3.3 is the source note's; this
packet only formalizes the generic information-theoretic steps.

## 1. What was already available, and what is reused

Milestone-1 / project vocabulary (reused, not duplicated):

- `AssemblyP1.FiniteReadRecovery`: `IsPmf`, `hellinger`, `tupleLikelihood`,
  `eventProb`, `tupleLikelihood_nonneg`, `sum_tupleLikelihood`.
- `AssemblyP1.EmpiricalDivergence`: `scalarKL`, `divergence`,
  `divergence_eq_log`.
- `AssemblyP1.AssemblyMinimax`: `tuple_pmf` (the `n`-read law is a pmf).
- `AssemblyP1.CleanSharpLower`: `kl_le_chiSq` (not needed here, but the
  `log x <= x - 1` style is the same).
- `AssemblyP1.Noisy5AdjacentLower`: `testing_lower_of_divergence_le`, the
  binary affinity form of the testing lemma (used by the `t` term, not by
  this module).

Mathlib (reused):

- `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`: `Real.binEntropy`,
  `Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`,
  `Real.binEntropy_one_sub`, `Real.binEntropy_strictMonoOn`,
  `Real.strictConcave_binEntropy`.
- `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`: `Real.negMulLog`,
  `Real.negMulLog_mul`, `Real.strictConcaveOn_negMulLog`.
- `Mathlib.Analysis.Convex.Jensen`: `ConcaveOn.le_map_sum`.
- `Mathlib.InformationTheory.KullbackLeibler.*`: Mathlib has a
  measure-theoretic `klDiv` on `Measure α` with a chain rule and data
  processing. It has **no** Fano inequality and **no** mutual-information
  definition. It is not reused here because the #506 statements are about the
  project's finite pmf vocabulary (`IsPmf`, `tupleLikelihood`, `divergence`);
  bridging the two would add measure-theoretic overhead without changing the
  statements.

Searches: `grep -ril fano Mathlib` finds no information-theoretic Fano lemma;
`grep -rl "mutualInfo|mutual_information|MutualInfo" Mathlib` is empty;
`klDiv`/`klFun` occur only in `Mathlib/InformationTheory/KullbackLeibler`.
In the project, before this packet, there was no Fano, mutual-information or
tensorization lemma (the only `fano` match was the prose in
`Noisy5FullLengthLower.lean`).

## 2. What was proved

Module: [StatisticalFano](../../AssemblyP1/StatisticalFano.lean), namespace
`AssemblyP1.StatisticalFano`.

Generic layer:

| Lemma | Statement (informal) |
|---|---|
| `entropy` | `H(p) = sum_i negMulLog (p i)`, nats, `0 log 0 = 0`. |
| `entropy_le_log_card` | For a pmf on a finite type, `H(p) <= log (card)`. (Jensen for `log`; also covers the empty type.) |
| `tupleLikelihood_cons`, `sum_fin_succ` | Splitting an `(n+1)`-tuple into its first coordinate and the tail. |
| `sum_tuple_mul_sum` | `sum_t (prod_i p (t i)) * (sum_i g (t i)) = n * sum_w p w * g w` for a pmf `p`. |
| `sum_tuple_mul_single` | `sum_t (prod_i p (t i)) * g (t i0) = sum_w p w * g w` for a pmf `p`. |
| `divergence_tupleLikelihood` | **Item 1:** `D(p^n || q^n) = n D(p || q)` for pmfs `p`, `q` with `q > 0`. |
| `divergence_le_average` | **Item 2:** `D(p || sum_j pi_j q_j) <= sum_j pi_j D(p || q_j)` for a convex weight `pi` and positive pmfs `q_j` (Jensen for `log`). |
| `mutualInformation` | `I(pi; q^n) = sum_d pi_d D((q_d)^n || sum_e pi_e (q_e)^n)`. |
| `mutualInformation_le_average_pairwise_kl` | **Item 3:** `I <= n * sum_d sum_e pi_d pi_e D(q_d || q_e)`. |

Fano layer (uniform prior, finite observation space `Ω`):

| Lemma | Statement (informal) |
|---|---|
| `mixture`, `posterior`, `klMixture`, `conditionalEntropy`, `errorProb` | Mixture law, posterior, average divergence to the mixture, `H(D|Y)`, and average decoder error. |
| `conditionalEntropy_eq_sum_entropy` | `H(D|Y) = sum_y P(y) H(posterior_y)`. |
| `klMixture_eq_log_sub_conditionalEntropy` | `I(D;Y) = log M - H(D|Y)`. |
| `entropy_eq_binEntropy_add` | `H(p) = h(p d0) + (1-p d0) H(rest)`. |
| `entropy_le_binEntropy_add` | `H(p) <= h(p d0) + (1-p d0) log M`. |
| `errorProb_eq` | `P_e = sum_y P(y) (1 - posterior_y (hat y))`. |
| `fano_uniform` | **Item 4:** `log M <= I(D;Y) + h(P_e) + P_e log M`. |
| `fano_mutualInformation` | If `P_e <= 1/8`, then `(7/8) log M - h(1/8) <= I(D;Y)`. |
| `fano_average_pairwise_kl` | The same with `I` bounded by `n * sum_d sum_e (1/M)^2 D(q_d || q_e)`. |
| `fano_of_pairwise_kl` | If every pairwise `D(q_d || q_e) <= K`, then `(7/8) log M - h(1/8) <= n K`. |

Axioms: the module ends with seven `#print axioms` reports; each lists only
`propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit` or
`axiom`. Targeted build: `lake build AssemblyP1.StatisticalFano` (9120 jobs)
in this worktree against the shared build directory; disk check before the
build reported 11 GB free.

## 3. What remains (not formalized)

The combined `B = L` bound needs the following two items. They are
**planned**, not proved.

### 3.1 Item 5: the two-defect KL bound (5%-specific)

There is no `twoDefect` definition in the repository yet, so this item must
start by defining, for `L >= 5` and `1 <= d <= (L-1)/2`, the circular genome
`S_d` of length `L` with `C` at positions `0` and `d` (and `A` elsewhere),
and proving `S_d` lies in `InClass L L` (primitive: a repetition factor
divides the `C`-count `2`, and factor `2` would force `d = L/2`, excluded).

The source note's computation (§3.3) is: with `P_0` the all-`A` product law
and `Z_i = ratio5 (y_i) - 1`,

    q_d / P_0 = 1 + (2/L) sum_i Z_i + (1/L) sum_i Z_i Z_{i+d},

    E_{P_0}[(q_d/P_0 - q_e/P_0)^2] = 2 v5^2 / L   (d != e),

    KL(q_d || q_e) <= K2 / L,   K2 = 57^2 * 2 v5^2 = 4135405568/225.

The missing Lean ingredients are:

1. a two-defect density formula (the analogue of
   `noisy5Law_runGenomeSym_succ`), obtained by averaging the read-start
   position and using `R_C = 1 + Z`;
2. the pair-set orthogonality: for `d != e` the unordered pair sets
   `{{i,i+d}}` and `{{i,i+e}}` are disjoint, and the fourth moment of
   distinct pairs factors under `P_0` (a four-coordinate version of
   `prod_expect_pair`, together with `E[Z^2] = v5` and `E[Z] = 0`);
3. `q_e / P_0 >= (1/57)^2` (a two-coordinate version of `one_add_ZG5_div_ge`;
   here `G` is not involved, only `R_C >= 1/57`);
4. `KL <= chi^2` and the exact constant arithmetic.

Items 1-4 are the same style as the reviewed `t`-term file, but the fourth
moment and pair-set bookkeeping are new. A finite verifier for the identity
already exists in the source note (`verify_506_s49_blnstar.py`: exact
enumeration at `L = 5,6,7`); none of it is a Lean proof.

### 3.2 Item 6: packaging

Once `hKL : forall d e, d != e -> D(q_d || q_e) <= K2/L` is available, with
`M = (L-1)/2` spacings, `fano_of_pairwise_kl` (proved here) gives

    (7/8) log M - h(1/8) <= n K2 / L.

The remaining steps are:

- connect a `Feasible5 L L n delta` comparator to a decoder of the spacing
  family: each `S_d` is an `InClass L L` truth, so the comparator's error on
  each is `<= delta`, hence the uniform average `P_e <= delta` (this is the
  `errorProb` of the joint law with `Q d = noisy5Law S_d L`);
- `M >= L/4` for `L >= 4` (so `log M >= log L - log 4`);
- `h` increasing on `[0,1/2]`, `delta <= 1/8`;
- the case split with the `t` term and the constants `a = ln2/(3 K1)`,
  `b = 7/(8 K2)`, `e = ((7/8)ln4 + h(1/8))/K2`, including `8^8 < 14^7`.

The final theorem shape (not proved) is

    c * L * (t + ln L) <= n,   t = log_2(1/delta),   c = 10^-8,

for every `Feasible5 L L n delta` and every `Feasible5U L L n delta`, with
`2 <= L`, `0 < delta <= 1/8`. The `t` half is the reviewed
`feasible5_full_length_two_point`; the `ln L` half needs 3.1 and 3.2.

## 4. Epistemic status

| Claim | Status |
|---|---|
| Items 1-4 (tensorization, convexity, MI bound, Fano) | **kernel-checked** in `StatisticalFano.lean` |
| Fano packaging `(7/8) log M - h(1/8) <= n K` | **kernel-checked** (`fano_of_pairwise_kl`) |
| Two-defect `KL <= K2/L` | **planned**; finite exact evidence at small `L` in the source note's verifier |
| Combined `c L (t + ln L) <= n` at `B = L` | **open**; needs 3.1 and 3.2 |
| 5% upper bound / algorithm / `O(nL)` runtime | **open** (milestone 2) |

## Ledger

- **Question.** Can the `ln L` term of the 5% `B = L` lower bound be
  formalized, reusing milestone-1 statistics and Mathlib?
- **Result.** The generic chain (divergence tensorization, KL-to-mixture
  convexity, mutual-information bound, Fano, and the `(7/8) log M - h(1/8)`
  packaging) is kernel-checked in `AssemblyP1/StatisticalFano.lean`, with no
  new axioms. The noise-specific two-defect KL bound and the final combined
  theorem are not formalized; their exact remaining statements are in §3.
- **Epistemic class.** Lean theorems for the generic layer; proof plan for
  the remaining noise-specific layer; finite exact evidence only where the
  source note records it.
- **Assumptions.** Finite pmfs in the milestone-1 vocabulary; positivity of
  the comparator laws where `log` is used; uniform prior over the hypothesis
  family; `P_e <= 1/8` for the packaged Fano step; scope lock above.
- **Evidence.** `AssemblyP1/StatisticalFano.lean`; seven axiom reports with
  only `propext`, `Classical.choice`, `Quot.sound`; targeted build (9120
  jobs); source note §3.3 and audit claim 4; the finite supplement
  `verify_506_statistical_fano.py` (`OK: 426 checks passed`: exact rational
  Fano-layer identities, numeric tensorization/convexity/entropy/Fano on
  small distributions, and the exact `8^8 < 14^7` check).
- **Failed approaches.** None needed. Mathlib's measure-theoretic `klDiv`
  was inspected and not used: no Fano or mutual information exists there,
  and the finite pmf vocabulary is already the project's.
- **Recommended next packet.** Define `twoDefect`, prove the two-defect
  density, pair-set orthogonality and `KL <= K2/L` (item 5), then close the
  packaging of §3.2 and state the combined theorem for `Feasible5` and
  `Feasible5U`.
- **Branch / commit.** `research/506-s49-leanfano-20261211`; see the commit
  containing this note.
