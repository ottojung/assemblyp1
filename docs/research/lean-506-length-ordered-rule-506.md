# Lean combinatorial core of the length-ordered tournament rule (#506, milestone 3 support)

Status: **research note plus kernel-checked Lean module**. Session 51,
2026-12-24, branch `research/506-s51-leanlo1-20261224`, based on
`origin/optimal-noisy` at `1b7720a2`. Exactly `epsilon = 1/20` is the scope
lock of #506, but this file formalizes only the pure combinatorial rule used by
the length-ordered tournament; it contains no probability, no read law, and no
noise parameter. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

## 0. Result

Kernel-checked in `AssemblyP1/LengthOrderedRule.lean`
(namespace `AssemblyP1.LengthOrderedRule`).

| Note statement ([length-ordered-tournament-506.md](length-ordered-tournament-506.md), Lemma 1) | Lean object | Status |
|---|---|---|
| Lemma 1 (shortest-unbeaten rule): soundness + completeness for shorter-or-equal rivals implies the truth is the shortest unbeaten candidate and is unique among unbeaten candidates of length `<= |S|` | `shortest_unbeaten_eq_truth` | **kernel-checked** (pure combinatorics) |
| Corollary: any unbeaten candidate minimizing length over unbeaten candidates is equivalent to the truth | `equiv_of_unbeaten_minimal` | **kernel-checked** (follows from the theorem) |

Exact Lean statements (as in the module):

```lean
variable {α : Type*} (F : Finset α) (len : α → Nat) (beats : α → α → Prop)
  (equiv : α → α → Prop)

def unbeaten (g : α) : Prop :=
  g ∈ F ∧ ∀ g' ∈ F, len g ≤ len g' → ¬ beats g' g

theorem shortest_unbeaten_eq_truth (S : α) (hS : S ∈ F)
    (hsound : ∀ g' ∈ F, len S ≤ len g' → ¬ beats g' S)
    (hcomplete : ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats S g) :
    unbeaten F len beats S ∧
      ∀ g, unbeaten F len beats g → len g ≤ len S → equiv g S

theorem equiv_of_unbeaten_minimal (S g : α) (hS : S ∈ F)
    (hsound : ∀ g' ∈ F, len S ≤ len g' → ¬ beats g' S)
    (hcomplete : ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats S g)
    (hg : unbeaten F len beats g)
    (hmin : ∀ g', unbeaten F len beats g' → len g ≤ len g') :
    equiv g S
```

`#print axioms` for both theorems is recorded by the module build; it shows no
`sorryAx` and no project axiom.

## 1. Proof outline

The proof is the direct formalization of Lemma 1's argument:

1. `S` is unbeaten by `hS` and `hsound`.
2. For any unbeaten `g` with `len g ≤ len S`, supposing `¬ equiv g S` gives
   `beats S g` by `hcomplete` (since `len g ≤ len S` and `g ∈ F`), which
   contradicts `unbeaten g` instantiated at `g' = S`.
3. The minimality corollary applies (2) after showing `len g ≤ len S` from the
   minimality hypothesis and the fact that `S` is unbeaten.

The `beats` relation is only ever used on pairs `(g', g)` with
`len g ≤ len g'`, matching the note's "longer-or-equal challenges shorter-or-equal"
discipline. Longer rivals need not be beaten by `S`; they are harmless because
the selector takes the shortest unbeaten candidate.

## 2. What is not formalized

* No probability, read law, rotation/circular-word model, or noise model.
* No formalization of Theorem LO-P / LO-F, Lemma 2, admissible contests, or the
  `O(nL)` algorithmic accounting from `length-ordered-tournament-506.md`.
* No connection to `DNAGenome`/read-law objects in this repository; `equiv` is
  an arbitrary relation here (the note instantiates it as "not a rotation of").
* No claim that this combinatorial lemma alone closes any #506 milestone.

## 3. Ledger

- **Question.** Formalize, in Lean, the combinatorial core of the
  length-ordered tournament rule: if the truth is never strongly beaten by a
  longer-or-equal candidate and strongly beats every shorter-or-equal
  non-equivalent candidate, then the shortest unbeaten candidate is the truth.
- **Result.** Added `AssemblyP1/LengthOrderedRule.lean` with `unbeaten`,
  `shortest_unbeaten_eq_truth`, and `equiv_of_unbeaten_minimal`; registered the
  module in `AssemblyP1.lean`. The proofs are direct (no `sorry`, no new axiom).
- **Epistemic class.** Kernel-checked Lean theorem (pure combinatorial lemma);
  source correspondence is to Lemma 1 of the independently audited research note
  `length-ordered-tournament-506.md` (PASS with repairs R-LO-1..R-LO-10).
- **Assumptions.** Only the explicit hypotheses in the theorem statements:
  `S ∈ F`, soundness against longer-or-equal challengers, and completeness
  against shorter-or-equal non-equivalent candidates. `equiv`/`beats`/`len` are
  abstract.
- **Evidence.** `lake build AssemblyP1.LengthOrderedRule` (and root registration
  in `AssemblyP1.lean`); `#print axioms` for both theorems shows no `sorryAx`
  and no project axiom. `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** None; the lemma is the intended small combinatorial
  core and typechecks directly.
- **Recommended next packet.** Connect this lemma to a concrete #506 candidate
  selector interface (finite candidate set + computable/abstract beat
  certificates) only when the probabilistic soundness/completeness obligations
  for an actual 5%-noise contest are available; keep probability out of this
  module.
- **Branch and commit.** Branch `research/506-s51-leanlo1-20261224` (see git log
  on that branch for the commit).
