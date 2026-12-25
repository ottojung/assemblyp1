# Lean easy-half of Lemma UNIT: L-mer spectrum scaling under cyclic-word powers (#506)

## Question

Formalize, in Lean, the easy combinatorial half of Lemma UNIT from
`docs/research/long-exact-repeat-proposer-506.md` §4A (exactly
`epsilon = 1/20`, milestone 2 / joint-input-linear scope lock
`docs/research/joint-input-linear-goal-506.md`):

for a cyclic word `w` of length `m`, its `g`-fold power `w^g` has every
`L`-window count multiplied by `g`, and for `g >= 2` the power is a nontrivial
rotation of itself and therefore not primitive.  Consequently a primitive cyclic
word is not a rotation of a proper power.

This is the "witness" direction used by Lemma UNIT: if every `L`-mer count were
divisible by `g > 1`, a shorter word `S'` with spectrum `c/g` would make `S'^g`
an equal-length same-`L`-spectrum non-primitive witness.  The Euler-circuit /
de Bruijn existence of such an `S'` is **not** formalized here.

## Result

`AssemblyP1/SpectrumPower.lean` (namespace `AssemblyP1.SpectrumPower`) defines
cyclic windows and `L`-spectrum counts over `ZMod m` and proves:

```lean
def window {m : ℕ} (w : ZMod m → β) (L : ℕ) (i : ZMod m) : Fin L → β
noncomputable def specCount {m : ℕ} [Fintype (ZMod m)] [DecidableEq β]
    (w : ZMod m → β) (L : ℕ) (u : Fin L → β) : ℕ
def powWord {m g : ℕ} [NeZero m] (w : ZMod m → β) : ZMod (g * m) → β
def IsPrimitive {m : ℕ} (w : ZMod m → β) : Prop

theorem spec_pow {m g : ℕ} [NeZero m] [NeZero g] [DecidableEq β]
    (w : ZMod m → β) (L : ℕ) (u : Fin L → β) :
    specCount (powWord (g := g) w) L u = g * specCount w L u

theorem pow_not_primitive {m g : ℕ} [NeZero m] [NeZero g] (w : ZMod m → β)
    (hg : 2 ≤ g) : ¬ IsPrimitive (powWord (g := g) w)

theorem not_rotation_of_primitive {m g : ℕ} [NeZero m] [NeZero g]
    {w : ZMod m → β} {S : ZMod (g * m) → β}
    (hS : IsPrimitive S) (hg : 2 ≤ g) :
    ¬ ∃ r : ZMod (g * m), S = fun i => powWord (g := g) w (i + r)
```

`#print axioms` for the three theorems reports only `propext`,
`Classical.choice`, `Quot.sound` (no `sorryAx`, no new axiom).

## Matching parts of Lemma UNIT

Lemma UNIT (§4A of `long-exact-repeat-proposer-506.md`) states: for primitive
`S in C_506(L)`, `gcd` of all `L`-mer counts is `1`.  Its proof splits as:

1. **Spectrum scaling (formalized, `spec_pow`)**: the `g`-fold power `S'^g` has
   `L`-window at position `i` equal to the window of `S'` at `i mod h/g`, hence
   its `L`-spectrum is `g` times the spectrum of `S'`.
2. **Non-primitivity of a proper power (formalized, `pow_not_primitive` /
   `not_rotation_of_primitive`)**: for `g >= 2`, `S'^g` is fixed by the
   nontrivial rotation by `m = h/g`, so it is not primitive and not a rotation
   of a primitive `S`.
3. **Existence of the quotient word `S'` (NOT formalized)**: from balanced
   divided counts `c(e)/g` on the connected support graph, obtain an Euler
   circuit / cyclic word of length `h/g` with that spectrum.  This is the graph
   (Euler circuit / de Bruijn) step; it remains open in Lean.

Thus this module proves the algebraic/combinatorial counting half but does not
by itself prove Lemma UNIT.

## What remains

- Formalize the quotient-spectrum-to-word existence step (an Euler circuit in
  the balanced divided multigraph yields a cyclic word whose `L`-spectrum is the
  divided count), then combine with `spec_pow` and `not_rotation_of_primitive`
  to obtain Lemma UNIT.
- Connect `IsPrimitive` here (no nontrivial cyclic rotation fixes the word) to
  the project’s existing primitivity/rotation notions where needed.
- The proof is over an arbitrary alphabet `β`; the `epsilon = 1/20` DNA
  instantiation is downstream of the Lemma UNIT application, not of this module.

## Ledger

- Question: Lean-formalize the easy half of Lemma UNIT (spectrum scaling under
  cyclic-word powers and non-primitivity of proper powers), for the #506
  scope-locked `epsilon = 1/20` route.
- Result: `AssemblyP1/SpectrumPower.lean` proves `spec_pow`,
  `pow_not_primitive`, and `not_rotation_of_primitive`; root `AssemblyP1` build
  includes the module.  Euler-circuit existence is left as the remaining step.
- Epistemic class: Lean-checked theorem (for the three stated lemmas); the full
  Lemma UNIT remains unproved in Lean.
- Assumptions: `m,g >= 1` (`[NeZero m] [NeZero g]`), `g >= 2` for the
  non-primitivity corollaries; cyclic words modeled as `ZMod m → β`; window as
  `j ↦ w (i + j)` in `ZMod m`.  No `epsilon`-specific assumption is used.
- Evidence: `lake build AssemblyP1.SpectrumPower` and root `lake build`; `#print
  axioms` for `spec_pow`, `pow_not_primitive`, `not_rotation_of_primitive` shows
  no `sorryAx`/no new axiom.  Source note:
  `docs/research/long-exact-repeat-proposer-506.md` §4A; review:
  `docs/research/xrep-unit-free-506-review.md`.
- Failed approaches: none (straightforward fiber-counting proof over `ZMod`).
- Recommended next packet: formalize the Euler-circuit/de Bruijn quotient-word
  existence step (balanced divided multigraph -> cyclic word with spectrum
  `c/g`) and assemble the full Lemma UNIT on top of this module.
- Branch and commit: `research/506-s51-leanunit-20261224` (see git log for the
  recorded commit).
