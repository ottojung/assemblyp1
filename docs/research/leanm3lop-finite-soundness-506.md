# Lean M3 small next step: LO-P finite Markov+union soundness skeleton (#506)

**Status:** Lean-checked finite skeleton (this branch); not a proof of Theorem LO-P end to end.

**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This note supports milestone 2's LO-P theorem statement only as a small finite-read-space Lean skeleton. It does not change the goal, does not consider other noise rates, and does not claim the 5% milestone or a general lower bound.

## Question

HANDOVER priority 7 asks for one small exact Lean lemma/theorem statement or proof step that combines the Markov+union bound into the LO-P theorem statement over finite read spaces.

## What was added

New module: `AssemblyP1/LOPFiniteSoundness.lean`.

It composes two existing Lean ingredients on `origin/optimal-noisy`:

- `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi`: finite n-read product likelihood-ratio Markov bound (Lemma 2(a) soundness, finite read space).
- `AssemblyP1.LengthOrderedRule.shortest_unbeaten_eq_truth`: combinatorial Lemma 1 (shortest unbeaten candidate is equivalent to the truth when soundness and completeness hold).

New Lean declarations:

- `badSet` / `badUnion`: per-rival and union bad read-vector sets where some rival reaches product likelihood ratio >= `Q`.
- `markov_union_bound`: for `n` iid reads from truth law `p` and a finite rival family `q_j`, the total `p`-mass of `badUnion` is at most `|ι| / Q`. This is `lr_markov_pi` composed with a finite union bound (`Finset` biUnion subadditivity for nonnegative weights).
- `lop_finite_soundness`: the LO-P-shaped finite theorem statement. It packages (i) the Markov+union mass bound and (ii) the Lemma 1 conclusion on every read vector outside `badUnion`, given a completeness hypothesis on that read vector.

The theorem is intentionally honest about the gap: completeness is a hypothesis (`complete`), representing the Chernoff/LC side of Theorem LO-P; it is not proved here.

## Epistemic class

- [proved, Lean] `markov_union_bound` and `lop_finite_soundness` (from the stated finite assumptions; no `sorry`, no `admit`, no new axiom).
- [not proved here] The completeness hypothesis for the noisy 5% tournament (Chernoff / Lemma 2(c) / LC / `N*` argument in the note), the two-half algorithm, the branch list, worst-case `O(nL)` runtime, and end-to-end Theorem LO-P.

## Assumptions

- Finite read alphabet/sample space `Ω` (`Fintype`).
- One-read laws `p, q_j : Ω → ℝ` nonnegative with total mass 1.
- `n` iid reads represented as the product law on `Fin n → Ω`.
- A finite rival index type `ι`.
- Combinatorial LO-P hypotheses (`S ∈ F`, soundness outside bad union, completeness outside bad union) supplied as explicit assumptions.

## Evidence

- Lean module: `AssemblyP1/LOPFiniteSoundness.lean`.
- Focused build: `lake build AssemblyP1.LOPFiniteSoundness` (recorded in the packet ledger / commit message context).
- Axioms: `#print axioms AssemblyP1.LOPFiniteSoundness.markov_union_bound` and `#print axioms AssemblyP1.LOPFiniteSoundness.lop_finite_soundness` contain only standard Lean/Mathlib axioms (no `sorryAx`, no new axiom).

## Failed approaches / notes

- A previous unmerged attempt on `research/506-s51-leanm3lop-20261225` (`leanm3lo-p-506.lean`) proved the Markov+union bound but did not compose it with `LengthOrderedRule` into an LO-P theorem statement. This packet adds that composition.
- A fully end-to-end LO-P Lean theorem would need the completeness/Chernoff side and the algorithmic/read-model wiring; that is larger than one small packet and is left as the next M3 step.

## Recommended next packet

Formalize the finite completeness-side event shape (or a small Chernoff/Lemma-2(b) finite bound) as a separate small Lean lemma, then combine it with `lop_finite_soundness` to discharge the `complete` hypothesis under an explicit D_B/N* assumption. Alternatively, wire `lop_finite_soundness` into a concrete LO-P tournament statement over the actual candidate/read model once those pieces are available.
