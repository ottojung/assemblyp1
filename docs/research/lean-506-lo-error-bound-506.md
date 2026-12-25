# Lean: length-ordered tournament error bound (#506, milestone 3 support)

Status: Lean source written (not kernel-checked in this environment: `lake exe cache get`
hung with no output/progress, so Mathlib cache was unavailable and no Lean build was run).
This is a small formalization target for the combinatorial/probabilistic shell used by the
length-ordered tournament; it does not claim milestone 2 or milestone 3
completion and it does not settle any open genome claim.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506). This note records only the exact `epsilon = 1/20`-oriented
length-ordered shell; no other noise rate is considered.

## Lean module

`AssemblyP1/LengthOrderedErrorBound.lean`, namespace
`AssemblyP1.LengthOrderedErrorBound`, importing
`AssemblyP1.LengthOrderedRule`.

Setting (as formalized): a finite sample space `Ω` (`[Fintype Ω]`) with
nonnegative weights `p : Ω → ℝ`; a finite candidate set `F : Finset α`;
lengths `len : α → Nat`; a sample-dependent decidable relation
`beats : Ω → α → α → Prop`; an equivalence predicate `equiv : α → α → Prop`; and
the truth `S ∈ F`.

Definitions:

```lean
def badSound (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop) (S : α)
    (ω : Ω) : Prop :=
  ∃ g' ∈ F, len S ≤ len g' ∧ beats ω g' S

def badComplete (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop)
    (equiv : α → α → Prop) (S : α) (ω : Ω) : Prop :=
  ∃ g ∈ F, len g ≤ len S ∧ ¬ equiv g S ∧ ¬ beats ω S g
```

Theorems:

```lean
theorem good_imp_truth (F : Finset α) (len : α → Nat)
    (beats : Ω → α → α → Prop) (equiv : α → α → Prop) (S : α) (hS : S ∈ F)
    (ω : Ω)
    (hgood : ¬ badSound F len beats S ω ∧ ¬ badComplete F len beats equiv S ω)
    (g : α) (hg : LengthOrderedRule.unbeaten F len (beats ω) g)
    (hmin : ∀ g', LengthOrderedRule.unbeaten F len (beats ω) g' → len g ≤ len g') :
    equiv g S

theorem error_le_sum (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop)
    [∀ ω g g', Decidable (beats ω g g')] (equiv : α → α → Prop) (S : α)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω ∈ (Finset.univ : Finset Ω).filter
        (fun ω => badSound F len beats S ω ∨ badComplete F len beats equiv S ω), p ω)
      ≤
    (∑ g' ∈ F.filter (fun g' => len S ≤ len g'),
        ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => beats ω g' S), p ω)
      +
    (∑ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
        ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬ beats ω S g), p ω)
```

## Match to the cited notes

- `good_imp_truth` is the samplewise deterministic core used by Lemma 1 of
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md): on a
  sample where no longer-or-equal rival beats the truth and the truth beats every
  shorter-or-equal non-equivalent rival, the shortest unbeaten candidate is
  equivalent to the truth. The proof applies
  `AssemblyP1.LengthOrderedRule.equiv_of_unbeaten_minimal` to the sample-indexed
  relation `beats ω`.
- `error_le_sum` is the abstract union bound matching the error decomposition in
  Theorem LO-P of
  [length-ordered-tournament-506.md](length-ordered-tournament-506.md): bad
  samples are covered by per-pair soundness events (`beats ω g' S` for
  longer-or-equal `g'`) and per-pair completeness events (`¬ beats ω S g` for
  shorter-or-equal non-equivalent `g`). The Lean proof is a finite
  `Finset.biUnion`/subset-sum argument with nonnegative weights.
- This is the tournament-side shell that sits below the pairwise statistical
  estimates supplied by the composition setting in
  [tournament-composition-506.md](tournament-composition-506.md); the Lean
  statement keeps those estimates abstract as per-pair masses.

## Axiom check

Not executed in this environment (no Lean build). The source includes
`#print axioms` for both theorems; a successful build should show only standard
Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorryAx`/no project axiom.

## Ledger

- Question: formalize the length-ordered tournament error bound (Lemma 1 shell +
  Theorem LO-P union bound) in Lean for the #506 milestone-3 support.
- Result: added `AssemblyP1/LengthOrderedErrorBound.lean` with
  `badSound`/`badComplete`, `good_imp_truth`, and `error_le_sum`; registered it
  in `AssemblyP1.lean`.
- Epistemic class: Lean proof source written (not kernel-checked in this environment; build blocked by cache download hang). The connection to the full
  noisy-read LO-P theorem remains a note-level citation, not a Lean proof.
- Assumptions: finite sample space, nonnegative weights, finite candidate set,
  decidable samplewise beat relation; the per-pair statistical bounds are left
  abstract as filter masses.
- Evidence: source in `AssemblyP1/LengthOrderedErrorBound.lean` and note;
  `python3 scripts/check-research-docs.py` passes. Lean build not executed here
  because `lake exe cache get` hung with no output/progress (network to GitHub
  reachable), and building Mathlib from source was not attempted per instructions.
- Failed approaches: none (small direct formalization).
- Recommended next packet: instantiate `beats`/`p` with the noisy-read pairwise
  likelihood events and connect `error_le_sum` to the concrete LO-P constants.
- Branch/commit: `research/506-s51-leantc-20261224`, commit `93ed6079` (+ follow-up correction).
