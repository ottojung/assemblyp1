# Lean endpoint: likelihood-ratio Markov soundness (length-ordered tournament)

**Question.** Formalize the soundness step of the length-ordered tournament
([length-ordered-tournament-506.md](length-ordered-tournament-506.md), Lemma 2(a),
"truth not beaten (Markov)"): for a true read law `p` and any rival law `q` with
total mass at most 1, the `p`-mass of outcomes whose likelihood ratio `q/p` is at
least `Q` is at most `1/Q`.

**Result.** [proved, kernel-checked] Added
[`AssemblyP1/LikelihoodRatioMarkov.lean`](../../AssemblyP1/LikelihoodRatioMarkov.lean)
(namespace `AssemblyP1.LikelihoodRatioMarkov`) with two theorems:

```lean
theorem lr_markov {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) (Q : ℝ) (hQ : 0 < Q) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q * p ω ≤ q ω), p ω ≤ 1 / Q
```

```lean
theorem lr_markov_pi {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (_hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (n : ℕ) (Q : ℝ) (hQ : 0 < Q) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ω =>
        Q * (∏ i : Fin n, p (y i)) ≤ ∏ i : Fin n, q (y i)),
      ∏ i : Fin n, p (y i) ≤ 1 / Q
```

`lr_markov` is the finite Markov inequality: on the ratio-large set,
`Q * p ω ≤ q ω` implies `p ω ≤ q ω / Q`, so the filtered `p`-sum is at most
`(1/Q) * ∑ q ω ≤ 1/Q`. `lr_markov_pi` applies it to product read laws on
`Fin n → Ω`, using the finite Fubini identity
`∑ y : Fin n → Ω, ∏ i, q (y i) = (∑ ω, q ω) ^ n`
(`sum_prod_pi_eq_pow`, proved via `Fintype.prod_sum`).

**Matching lemma.** This is the finite real-valued form of Lemma 2(a) in
[length-ordered-tournament-506.md](length-ordered-tournament-506.md): the
note's `Pr_S[P_{g'}^m >= Q P_S^m] <= 1/Q` is the same bound with
`p = q_S`, `q = q_{g'}`, and the product law over `m` reads.

**Epistemic class.** [proved, kernel-checked] Lean theorem (`lr_markov`,
`lr_markov_pi`); `#print axioms` reports only `propext`, `Classical.choice`,
`Quot.sound` (no `sorryAx`, no new axiom). This formalizes only the soundness
Markov step, not completeness, not the tournament algorithm, and not the noisy
read model.

**Assumptions / scope.** Finite sample space (`Fintype Ω`), real-valued
nonnegative weights, total mass of `q` at most 1 (exactly 1 in the n-read
product theorem). No measure theory. Does not touch the E43 / Noisy5BLGuard*
modules.

**Evidence.** `lake build AssemblyP1.LikelihoodRatioMarkov` succeeds (Lean
4.34.0, Mathlib as pinned). The module is registered in `AssemblyP1.lean` with
`#print axioms` lines for both theorems. A full root `lake build AssemblyP1`
was started but not completed in this session because compiling the existing
project modules from source is long on the shared machine; the module itself
compiled cleanly.

**Failed approaches.** First attempt used Mathlib lemma names (`Finset.sum_div`,
`Finset.sum_filter_le_sum`, `Fintype.sum_prod_type` form, `Finset.prod_nonneg`)
that do not exist in this Mathlib version; fixed by using the version-local
names (`Finset.mul_sum` from `Algebra.BigOperators.Ring.Finset`,
`Finset.sum_nonneg` / `Finset.sum_add_sum_compl` from
`Algebra.Order.BigOperators.Group.Finset`, `one_le_prod`-family naming context,
and `Fintype.prod_sum`).

**Recommended next packet.** Connect `lr_markov_pi` to the project read-law
types (`tupleLikelihood` / `IsPmf` / noisy read law) so Lemma 2(a) can be stated
directly over the tournament's read model (separate packet; needs the read-law
product lemma in that vocabulary).
