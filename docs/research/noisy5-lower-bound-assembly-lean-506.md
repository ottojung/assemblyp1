# #506 milestone 3: Lean assembly of the 5% read-count lower bound

Status: **research note plus kernel-checked Lean module, independently
reviewed in `noisy5-lower-bound-assembly-lean-review-506.md` (`da15e24`):
build and axioms PASS (only `propext`, `Classical.choice`, `Quot.sound`);
statement fidelity PASS; it is exactly the lower-bound half of the #506
target; merge safety PASS. Two prose nits are recorded in the review.** Session 49, 2026-12-11, branch `research/506-s49-leanlb-20261211`,
base `origin/optimal-noisy` at `29da67d`. It formalizes the lower-bound side of
the #506 yardstick `N*`: the `X5(2)` adjacent bound with the sample constant
`c_B = 1/52500` and the `B = L` bound `10^-8 L(t + ln L)`, assembled into one
statement uniform in `B >= L` and `0 < delta <= 1/8`. It supplies **no
algorithm, no upper bound, no runtime statement and no milestone completion**;
milestone 2 remains open.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

Module: `AssemblyP1/Noisy5LowerBoundAssembly.lean`, namespace
`AssemblyP1.Noisy5LowerBoundAssembly`, registered in `AssemblyP1.lean`.
Finite verifier:
[verify_506_noisy5_lower_bound_assembly.py](verify_506_noisy5_lower_bound_assembly.py)
(exact `Fraction` arithmetic; it checks constants, the algebraic identity and
the shape of the closed form, not the general proofs).

## 0. Result

Define the explicit closed form (`NstarLB` in Lean), with
`t = log_2(1/delta)`,

```
NstarLB(B,L,delta) = max {
    B^4 t / (52500 L)        if B > L,
    10^-8 L (t + ln L)
  }.
```

**Theorem `feasible5U_NstarLB_le` (kernel-checked).** For every `L >= 2`,
`B >= L`, `0 < delta <= 1/8`, and every comparator `A` over the 5% read law
whose error on every benchmark truth `S` with `InClass B L S` is at most
`delta`,

```
NstarLB(B,L,delta) <= n.
```

The comparator is the countably supported randomized kernel `Feasible5U`
(equivalently the finitely supported `Feasible5`, by `feasible5U_iff`). It may
depend on `B`, as the definition of `N*` allows, and it does not know `h`; a
length-blind estimator is a special case, recorded by
`lengthBlind_NstarLB_le`.

Since a feasible `n` is exactly an `n` with `N*(B,L,delta) <= n`, the theorem
says `NstarLB(B,L,delta) <= N*(B,L,delta)` whenever `N*` is finite. It does
**not** say that `N*` is at most a constant multiple of `NstarLB`; see §6.

Constants: the adjacent argument gives the exact `ln 2 / (684 v5)` with
`v5 = 45472/855`, which is about `1/52480`; `sample_constant_le` proves
`1/52500 <= ln 2 / (684 v5)` from Mathlib's `0.6931471803 < ln 2`, so the
`1/52500` of the composition notes is a valid rounding. The `B = L` constant
`10^-8` is the one already kernel-checked in `Noisy5TwoDefectLower`.

## 1. Benchmark and estimator class (source facts)

* **Truth class.** `CleanBoundaryL.InClass B L S` is
  `S.IsPrimitive ∧ L <= S.len ∧ S.len <= B ∧ spectrumFibreCard S L = 1`:
  primitive circular words of length `h` with `L <= h <= B`, singleton
  own-length `L`-spectrum fibre. Branching is not excluded. This is the #506
  benchmark; this packet does not change it.
* **Reads.** `Noisy5AdjacentLower.noisy5Law S L` is the existing
  `noisyLaw (1/20) S L` on `DNARead L`: `n` iid oriented uniform-start reads of
  common length `L` with exactly 5% symmetric substitution.
* **Estimators.** `Noisy5AdjacentLower.Feasible5 B L n delta` is a finite
  output set with a randomized kernel `A r D` whose error mass on every
  `InClass B L` truth is at most `delta`.
  `Noisy5UnrestrictedComparator.Feasible5U B L n delta` is the same for
  countably supported kernels, and `feasible5U_iff` proves the two equivalent.
  This is the comparator class of `N*` in the composition notes (unrestricted
  computation, may know `B`, not `h`).
* **Threshold.** `Nstar5 B L delta h` is `Nat.find` of feasibility of
  `Feasible5 B L n delta`, conditional on `h : exists n, Feasible5 B L n delta`.
  It mirrors the clean `CleanMinimaxDefinition.Nstar`.

## 2. Statement-to-note correspondence

The composition note `composition3-promise-506.md` is not on this branch (it
lives on the composition branches, e.g. `research/506-s49-compose3-20261211`);
the correspondence below is read from it and from its independent audit
`composition3-audit-506.md`. It uses `t = log_2(1/delta)`.

| Note object | Note statement | Lean object here | Where |
|---|---|---|---|
| `X5(2)` | `N*(B,L,delta) >= c_B B^4 t/L` for `B > L` | `feasible5U_lower` (exact `ln 2/(684 v5)`) converted by `sample_constant_le` to `c_B = 1/52500`; the `B^4` component of `NstarLB` | `Noisy5UnrestrictedComparator.feasible5U_lower`; `Noisy5LowerBoundAssembly.feasible5U_NstarLB_le`, `sample_constant_le` |
| `X5(3)` lower half | `N*(L,L,delta) >= 10^-8 L(t + ln L)` | `feasible5U_full_length_combined`; the second component of `NstarLB` | `Noisy5TwoDefectLower.feasible5U_full_length_combined`; `feasible5U_NstarLB_le` |
| `X5(4)` | `N*(B,L,delta) >= c_= L(t + ln L)` for every `B >= L` | apply the `B = L` bound after monotonicity | `Noisy5LowerBoundAssembly.feasible5U_mono`, then `feasible5U_full_length_combined L L` |
| `X5(1)` | `N*` nondecreasing in `B` | `inClass_mono` and `feasible5U_mono` | `Noisy5LowerBoundAssembly` |
| §1.2 of the composition | `N*` comparator knows `B`, not `h` | `Feasible5U` (the kernel may depend on `B`) | `Noisy5UnrestrictedComparator` |
| `X2'(a)-(c)` | confidence conversion and `N*` stability | not needed on the lower-bound side; only used to transfer a branch scale to `N*` | — |

The packet parenthetical writes `t = ln(1/delta)` for the `B = L` order. The
composition note, the kernel-checked modules and this note use
`t = log_2(1/delta)`. For `0 < delta <= 1/8`, `ln(1/delta) <= t`, so every
stated inequality also holds with `ln` in place of `log_2` at the same
constants; the `log_2` form is the stronger one and is the one formalized.

## 3. Inventory, claim by claim

"Already formalized" means on `origin/optimal-noisy` at `29da67d`, before this
packet. The last column is what this packet adds; it adds only packaging and
one constant conversion, no new mathematical lower-bound input.

| Claim | Already formalized | Exact endpoint and hypotheses | Added here |
|---|---|---|---|
| Exact 5% channel algebra | yes, `Noisy5ChannelAlgebra` | `K5`, `M5`, `K5_mul_M5`, `chanExp5_debias_sq`; rational identities at `epsilon = 1/20` | imported transitively |
| Adjacent one-`C` KL bound | yes, `Noisy5AdjacentLower` | `noisy5_adjacent_kl (g L)`: `2 <= L`, `L <= g`, `KL(q_g || q_{g+1}) <= 57 L v5/(g^2 (g+1)^2)` | none |
| Binary testing lower bound | yes, `Noisy5AdjacentLower` | `testing_lower_of_divergence_le`: finite pmfs, everywhere positive, any `C >= 0`, `KL <= C`, maximal error `<= delta` | none |
| `Feasible5` adjacent lower | yes, `Noisy5AdjacentLower` | `feasible5_lower B L n hL hBL delta hdelta0 hdelta h`: `B^4 ln(1/delta)/(684 v5 L) <= n` for `B > L` | restated for `Feasible5U` in the assembly |
| Unrestricted vs finite kernels | yes, `Noisy5UnrestrictedComparator` | `feasible5U_iff`, `deterministic_feasible5`, `feasible5U_lower` | monotonicity in `B` |
| Full-length `t` term | yes, `Noisy5FullLengthLower` | `feasible5_full_length_two_point_L`: `(ln 2/(3 K1_5)) L t <= n`, `K1_5 = 29792/5`, `B = L` | none |
| Fano `ln L` term | yes, `StatisticalFano`, `Noisy5TwoDefectLower` | `feasible5_full_length_log_term`: `L >= 5`, `Feasible5 L L n delta` | none |
| Combined `B = L` bound | yes, `Noisy5TwoDefectLower` | `feasible5_full_length_combined`, `feasible5U_full_length_combined`: `2 <= L`, `10^-8 L (t + ln L) <= n` | used at every `B >= L` via monotonicity |
| Same-length separation | yes, `Noisy5SameLengthSeparation` | `same_length_class_kl_ge` (reviewed PASS) | **not used**: it is an algorithm-side `(US)` input, not a read-count lower-bound input |
| `N*` threshold packaging | clean analogue `CleanMinimaxDefinition.Nstar`; noisy `Nstar5` only for `B > L` | `Nstar5_lower` is conditional on feasibility and covers `B > L` only | `Nstar5_NstarLB_le`, uniform in `B >= L` |
| Uniform `B >= L` assembly | **missing** | — | `NstarLB`, `feasible5U_NstarLB_le` |
| `c_B = 1/52500` conversion | **missing** | exact constant was `ln 2/(684 v5)` | `sample_constant_le` |
| Deterministic / B-blind wrappers | deterministic comparator only | `deterministic_feasible5` | `deterministic_NstarLB_le`, `lengthBlind_NstarLB_le` |

## 4. What is proved (kernel-checked)

Endpoints of `AssemblyP1/Noisy5LowerBoundAssembly.lean`:

* `inClass_mono` : `B' <= B -> InClass B' L S -> InClass B L S`.
* `feasible5U_mono` : `B' <= B -> Feasible5U B L n delta -> Feasible5U B' L n delta`.
* `feasible5_mono` : the same for `Feasible5`.
* `sample_constant_le` : `1/52500 <= ln 2/(684 v5)`.
* `feasible5U_NstarLB_le` : the main uniform theorem of §0.
* `feasible5_NstarLB_le` : the same for finitely supported kernels.
* `Nstar5_NstarLB_le` : if `Feasible5 B L n delta` is feasible for some `n`,
  then `NstarLB B L delta <= Nstar5 B L delta h`.
* `deterministic_NstarLB_le` : a deterministic estimator with rotation-failure
  probability at most `delta` on every `InClass B L` truth pays `NstarLB`.
* `lengthBlind_NstarLB_le` : the estimator's type contains no ceiling `B`; if
  it is correct for every `B' >= L`, then every `B >= L` pays `NstarLB`.

Build and axioms (targeted build only, no root or full build):

```
lake build AssemblyP1.Noisy5LowerBoundAssembly
Build completed successfully (9209 jobs).
```

Every `#print axioms` line in the module and in `AssemblyP1.lean` reports only
`propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit`,
`axiom`, `native_decide`, `opaque` or `unsafe` in the module.

## 5. What is assumed

* The definitions `InClass`, `noisy5Law`, `Feasible5`, `Feasible5U`,
  `errorMass`, `outputMass` and the 5% channel are the existing formalization;
  this packet introduces no new modeling assumption and changes no definition.
* `Feasible5U` is the comparator class of `N*`: unrestricted computation,
  may know `B`, not `h`. This is the goal's definition, not a weakening; a
  length-blind estimator is covered a fortiori (`lengthBlind_NstarLB_le`).
* The `Nstar5` statements assume feasibility somewhere,
  `h : exists n, Feasible5 B L n delta`, because `Nstar5` is `Nat.find`.
  Existence is exactly the open upper-bound direction.
* The constant conversion uses Mathlib's kernel-checked
  `Real.log_two_gt_d9`.
* No runtime bound is assumed or proved: the lower bound is
  algorithm-independent.

## 6. Exact remaining gap

The lower-bound assembly itself has no remaining gap: both audited lower-bound
components are kernel-checked, and the only new arithmetic (the `1/52500`
conversion) is proved.

What is **not** proved, and is not claimed:

1. **No upper bound / no matching constant.** `NstarLB <= N*` is proved;
   `N* <= C NstarLB` is not. For `B > L` the uniform upper bound
   `N* <= C B^4 t/L` is `X5(5)` and is **OPEN** in the audited notes. For
   `B = L` the audited note proves `N* <= 15000 L(t + ln L)`, but that upper
   half is not formalized in Lean here. Hence the closed form is a proved
   lower bound, not a kernel-checked evaluation or `Theta`-classification of
   `N*`.
2. **No feasibility existence.** No `n` is proved feasible (`Feasible5 B L n
   delta`) for any `B,L,delta`; that is the 5% algorithm side (milestone 2).
   The `Nstar5` theorem is therefore conditional on it.
3. **No algorithm, runtime or dispatch statement.** The `O(nL)` word-RAM
   target, the composition's branch obligations and the `X6'`-`X10'`
   interfaces are untouched. In particular this packet does not use the
   same-length separation module and does not certify any estimator.

## 7. Finite verifier

```
python3 docs/research/verify_506_noisy5_lower_bound_assembly.py
OK: 1043 checks passed
```

It checks with exact rationals: `684 v5 = 181888/5`; `1/52500 <=
0.6931471803/(684 v5)`; the identity
`(1/52500) B^4 (x/y)/L = (B^4 x/(684 v5 L)) ((684 v5)/(52500 y))` on a grid;
and that the `B^4` component is absent at `B = L`, present at `B > L`, and
dominated by the maximum. It does not replace the general Lean proofs.

## 8. Ledger

* **Question.** What read-count lower bound on `N*(B,L,delta)` is
  kernel-checked for the #506 5% benchmark, uniformly in `B >= L` and
  `0 < delta <= 1/8`?
* **Result.** `NstarLB(B,L,delta) = max{B^4 t/(52500 L) if B > L, 10^-8 L
  (t + ln L)} <= n` for every feasible comparator, with `t = log_2(1/delta)`;
  equivalently `NstarLB <= N*` when `N*` is finite. Corollaries for
  `Feasible5`, `Nstar5` (conditional), deterministic and length-blind
  estimators.
* **Epistemic class.** Kernel-checked Lean for the assembly (given the
  previously kernel-checked lower-bound modules); source notes independently
  audited; the finite verifier is exact arithmetic evidence for the constants.
  The module itself is not yet independently reviewed.
* **Assumptions.** `L >= 2`, `B >= L`, `0 < delta <= 1/8`; comparator class
  `Feasible5U`; feasibility existence for the `Nstar5` statement.
* **Evidence.** `AssemblyP1/Noisy5LowerBoundAssembly.lean`; targeted build
  `9209 jobs`; axioms only `propext`, `Classical.choice`, `Quot.sound`;
  verifier `1043 checks passed`.
* **Failed approaches.** Early build attempts were killed by host OOM under
  unrelated load (not a mathematical failure); one `hEq` proof had a redundant
  `ring` after `field_simp` closed the goal, removed; deprecated
  `if_pos`/`if_neg` were replaced by `simp only` with `ite_true`/`ite_false`.
* **Recommended next packet.** Independent Lean review of this module; then
  either formalize the audited `B = L` upper bound to obtain a kernel-checked
  two-sided `Theta(L(t + ln L))` at `B = L`, or integrate `NstarLB` into the
  composition's `X1'`/guard arithmetic once `X5(5)` (or the milestone-2
  estimator) is available.
* **Branch and commit.** `research/506-s49-leanlb-20261211`, Lean commit
  `391750f` (signed, pushed); this note is the follow-up commit.
