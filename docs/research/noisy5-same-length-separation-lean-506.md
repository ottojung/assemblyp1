# Lean formalization of the same-length separation at 5% noise (#506 milestone 3)

Status: **kernel-checked Lean formalization of the audited analytical
note; independently reviewed in
`noisy5-same-length-separation-lean-review-506.md` (`980ef2e`): build,
axioms, statement fidelity, the order-1 hypothesis and merge safety all
PASS; the `k* = 1` case is not formalized and not claimed**, session 49, branch `research/506-s49-leansep-20261211`, based on
`origin/optimal-noisy` at `13743a1`. This note records exactly what the
Lean statements cover, what they assume, and how each maps to
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
(independently audited with no FAIL in
[nstar6-audit-506.md](nstar6-audit-506.md)). No claim is made that
milestone 2 (discovering the 5% algorithm) or milestone 3 (formalizing
that algorithm) is complete; this packet formalizes only the
algorithm-independent same-length *lower-bound* chain. No other noise
rate is considered, no cross-length claim is made, and no manuscript
claim is asserted.

## 1. Scope lock and question

The packet is inside the #506 scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common
length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`. This packet proves no algorithmic or
runtime statement; it kernel-checks the same-length KL separation used
as one input to the lower-bound side.

Question (from the audited note): for two distinct same-length class
truths, is there an absolute `c > 0` with
`KL(q_S || q_T) >= c L / B^4` (or stronger `c / h^2`) uniformly in
`L >= 2`, also when the first differing window order `k* >= 3`?

Answer formalized: yes, in the stronger form, with
`lambda = 14/15` and `c = 8 lambda^4 = 307328/50625`.

## 2. What the Lean module proves

Module: `AssemblyP1/Noisy5SameLengthSeparation.lean`, importing the
existing `Noisy5ChannelAlgebra`, `StatisticalFano`,
`Noisy5FullLengthLower` and `SingletonLengthSeparation` modules (KL
divergence `divergence`, read laws `readLaw`/`noisy5Law`, and the class
predicate `CleanBoundaryL.InClass` are reused, not redefined). The
module is registered in `AssemblyP1.lean` with `#print axioms` lines
for the main endpoints. There is no `sorry`, no `admit`, and no new
`axiom` in the module.

### 2.1 Support lemma (note Lemma 1)

`support_ge_pow` (line 76): for any finite alphabet `G`, a nonzero
`f : (Fin m -> G) -> ℝ` with `LineZero f` satisfies
`2^m <= suppCard f`, where `suppCard f` is the cardinality of
`{u // f u != 0}` and `LineZero f` means every coordinate line sums to
zero. This is the note's order-`<m` marginal vanishing, stated in the
line-sum form the induction needs; the one-slice case is the audited
repair (a single nonzero slice would have to vanish identically,
contradicting nonvanishing), not the original misapplied induction.

### 2.2 Marginal collapse (note Lemma 2 and Sec. 1 identity)

`tensorK_collapse` (line 254): if `LineZero g` then the 5% tensor
channel acts on `g` by `lambda5^m`, where `lambda5 = 14/15` and the
decomposition `K = lambda I + (1-lambda) Pi` is proved
(`baseChannel_decomp`, line 175).

Coordinate subsets are represented by an injective enumeration
`e : Fin m -> Fin L`; `marginalAlong e f` is the marginal on those
ordered coordinates (line 290). `marginalAlong_transform` (line 431)
proves marginalizing commutes with the product channel:
`marginalAlong e (transform (1/20) f) = tensorK (marginalAlong e f)`.
`lineZero_marginalAlong_of_lower` (line 477) derives `LineZero` of an
order-`m` marginal from vanishing of all lower-order marginals, and
`exists_first_marginal` (line 493) constructs the first order `m` and
an attaining `e` for any nonzero signed mass. Together these give the
note's identity `(q_S)_J - (q_T)_J = lambda^m D_J` whenever all
lower-order marginals of `D = p_S - p_T` vanish.

Pinsker and data processing are proved in-module because the reused
modules contain no Pinsker lemma: `binary_pinsker` (line 643, via
convexity of the Bernoulli divergence), `pinsker` (line 778,
`(1/2) ||p-q||_1^2 <= divergence p q` for pmfs with positive second
argument), and `l1_marginalAlong_le` (line 889, marginalizing contracts
`l1`). The KL step uses Pinsker on the full laws plus `l1` contraction,
which is equivalent to the note's data-processing step.

### 2.3 Mass bound and KL theorem (note Lemma 3 and Theorem)

`mass_ge_of_integer` (line 956): a line-zero `f` with values in
`(1/h) ℤ`, `h > 0`, nonzero, has `∑ v, |f v| >= 2^m / h`.

`kl_ge_of_first_marginal` (line 997): for pmfs `p q` on
`(Fin L -> DNA)`, injective `e`, nonzero order-`m` marginal of
`p - q`, all lower marginals zero, and `(1/h)ℤ`-valued marginal,
`(1/2) (4 lambda5^2)^m / h^2 <= divergence (transform p) (transform q)`.

`kl_ge_of_first_marginal_sq` (line 1069) adds `2 <= m` to get
`8 lambda5^4 / h^2 <= divergence ...`, and `kl_ge_LB` (line 1093) adds
`2 <= L <= h <= B` to get
`8 lambda5^4 * L / B^4 <= divergence ...`.

`marginal_readLaw_grid` (line 1146): for same-length circular words
`S.len = T.len`, every marginal of `readLaw S L - readLaw T L` has
entries in `(1/S.len) ℤ` (window counts over the common length).

### 2.4 Class corollary

`same_length_class_kl_ge` (line 1186): for `2 <= L`,
`CleanBoundaryL.InClass B L S` and `CleanBoundaryL.InClass B L T`
(primitive, singleton own-length `L`-spectrum fibre,
`L <= len <= B`), `S.len = T.len`, `¬ IsRotation T S`, and vanishing
of every order-1 marginal of the clean difference,

    8 * lambda5^4 * L / B^4 <= divergence (noisy5Law S L) (noisy5Law T L).

Distinctness of the window laws is obtained from
`SingletonLengthSeparation.equal_law_rotation`: equal laws would force
same rotation class. The order-1 vanishing hypothesis is exactly
"equal one-letter compositions"; the audit records that `k* >= 2`
already implies it, so the note's `k* >= 3` hypothesis is sufficient
but not sharp. The Lean statement takes the order-1 vanishing as an
explicit hypothesis rather than defining `k*` (first differing
contiguous-window order), which is not otherwise used.

## 3. Statement-to-note correspondence

| Note claim | Lean endpoint | Status |
| --- | --- | --- |
| Lemma 1 support `>= 2^m` | `support_ge_pow` | kernel-checked |
| `K = lambda I + (1-lambda) Pi` | `baseChannel_decomp`, `lambda5` | kernel-checked |
| Lemma 2 collapse `K^{⊗m} D_J = lambda^m D_J` | `tensorK_collapse` + `marginalAlong_transform` + `lineZero_marginalAlong_of_lower` | kernel-checked (ordered-coordinate form) |
| first order `m` well defined | `exists_first_marginal` | kernel-checked |
| Lemma 3 mass `>= 2^m/h` | `mass_ge_of_integer` + `marginal_readLaw_grid` | kernel-checked |
| Pinsker + data processing | `pinsker`, `l1_marginalAlong_le`, `binary_pinsker` | kernel-checked (proved in-module) |
| Theorem `(1/2)(4 lambda^2)^m/h^2` | `kl_ge_of_first_marginal` | kernel-checked |
| `m >= 2` form `8 lambda^4/h^2` | `kl_ge_of_first_marginal_sq` | kernel-checked |
| Corollary `8 lambda^4 L/B^4` | `kl_ge_LB`, `same_length_class_kl_ge` | kernel-checked |
| `k* >= 3` implies `m >= 2` | order-1 hypothesis in `same_length_class_kl_ge` | assumed explicitly; `k* >= 2` suffices per audit |
| cross-length `(US)` | — | out of scope, not claimed |
| optimal constant / matching upper bound | — | not addressed |

## 4. Assumptions made explicit

* `epsilon = 1/20` only; channel `19/20` diagonal, `1/60` off-diagonal.
* `m` is the first order at which some coordinate marginal of the clean
  difference is nonzero; in Lean `m` and the attaining injective
  `e : Fin m -> Fin L` come from `exists_first_marginal` applied to a
  nonzero difference, and `2 <= m` is derived from total-mass
  vanishing (order 0) plus the order-1 hypothesis.
* Class predicate is the existing `CleanBoundaryL.InClass B L`
  (primitive, singleton own-length `L`-spectrum fibre, `L <= h <= B`);
  distinct truths are assumed non-rotations of each other.
* Oriented uniform-start reads: `readLaw` is the existing uniform-start
  circular window law; `noisy5Law` applies the 5% product channel.
* Divergences are the project's finite `divergence` (sum of scalar KL),
  in nats, over the finite read universe `(Fin L -> DNA)`.

Not assumed and not proved: cross-length pairs, any upper bound or
matching constant, any algorithm, runtime, or estimator correctness,
and any completion of milestones 2–4.

## 5. Evidence

* Target build `lake build --old AssemblyP1.Noisy5SameLengthSeparation`
  completed successfully (no errors; the `--old` flag only skips
  re-checking unchanged dependency modules in the shared build
  directory). Single-file elaboration
  `lake env lean AssemblyP1.Noisy5SameLengthSeparation.lean` also
  passes with no errors. No root or full build was run. The module is
  additionally registered in
  `AssemblyP1.lean` with `#print axioms` lines for `support_ge_pow`,
  `tensorK_collapse`, `marginalAlong_transform`,
  `kl_ge_of_first_marginal` and `same_length_class_kl_ge`; the
  expected axiom set is only `propext`, `Classical.choice`,
  `Quot.sound` (to be confirmed by the axiom lines on a root build by
  the integrator; the target build itself is the packet requirement).
* `python3 docs/research/verify_506_noisy5_same_length_separation_lean.py`
  (standard library only): source checks (no `sorry`/`admit`/new
  `axiom`, endpoints present and registered, statement shapes), exact
  constant checks (`4 lambda^2 = 784/225 > 1`,
  `8 lambda^4 = 307328/50625`), and one exact finite sanity check
  (binary analogue of the collapse/mass/KL bounds on the nstar3 pair
  `0000101`/`0001001` at `L = 3`, coordinate pair `(0,2)`, `m = 2`:
  `|supp D_J| = 4`, `||D_J||_1 = 4/7`, collapse exact in `Fraction`
  arithmetic, `KL ≈ 0.2085 >= 0.1071`). These finite checks are
  corroboration only; the all-parameter statements rest on the
  kernel-checked proofs.
* The analytical result itself is the audited note
  [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
  with its own verifiers; this packet adds the Lean formalization and
  does not re-audit the analysis.

## 6. Failed approaches (preserved)

* The nstar4 mixture/convexity bridge and the `k*`-tensor identity are
  both invalid for `k* >= 3` (per the audits); the formalization
  follows the audited replacement (exact marginal collapse at the
  first nonvanishing order `m`, support bound, Pinsker).
* Bounding `m` by a constant is false (`m = 4` occurs); no such bound
  is used — the growing factor `(4 lambda^2)^m` is harmless because
  `2^m <= |supp D_J| <= 2h`.
* In the Lean Pinsker proof, a Hellinger-only route gives a factor-2
  weaker constant; the sharp `(1/2)||·||_1^2` form needs the binary
  Pinsker step, which is proved via convexity in the first argument.

## Ledger

* **Question.** Kernel-check, in Lean, the same-length separation chain
  of the audited nstar6 note at exactly 5% noise: support lemma,
  marginal collapse, mass bound `>= 2^m/h`, and
  `KL >= (1/2)(4 lambda^2)^m/h^2 >= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4`.
* **Result.** `AssemblyP1/Noisy5SameLengthSeparation.lean` proves all
  steps with no `sorry`/`admit`/new axiom, registered in
  `AssemblyP1.lean`; endpoint `same_length_class_kl_ge` gives
  `8 lambda5^4 L/B^4 <= KL(noisy5Law S L || noisy5Law T L)` for
  distinct same-length class truths with vanishing order-1 marginal.
* **Epistemic class.** Kernel-checked Lean theorems formalizing an
  independently audited analytical proof; finite verifier script is
  corroboration only. No milestone completion or manuscript claim.
* **Assumptions.** `eps = 1/20`; `2 <= L <= h <= B`; `S.len = T.len`;
  `CleanBoundaryL.InClass B L` for both truths; non-rotation distinct
  truths; order-1 marginal vanishing (equal compositions; implied by
  `k* >= 2`, hence by `k* >= 3`); first-nonvanishing-marginal order
  `m` as constructed in `exists_first_marginal`.
* **Evidence.** Target build `lake build --old
  AssemblyP1.Noisy5SameLengthSeparation` (success) and
  `lake env lean` (no errors); verifier script above (all checks
  pass); `#print axioms` registration in `AssemblyP1.lean`.
* **Failed approaches.** Mixture/convexity bridge; `k*`-tensor
  identity; full-length `l1` bound losing `lambda^L`; bounding `m`
  by 3; Hellinger-only Pinsker (factor 2 weak).
* **Recommended next packet.** Cross-length Lean analogue (mass
  `2^m g/(h h')`, audit Sec. 7) if the `(US)` question is to be
  formalized; otherwise integrate this endpoint into the lower-bound
  assembly for milestone 3. Optimal constant / matching upper bound
  remains open and is not addressed here.
* **Branch and commit.** `research/506-s49-leansep-20261211`; commits
  on the branch history (not merged).
