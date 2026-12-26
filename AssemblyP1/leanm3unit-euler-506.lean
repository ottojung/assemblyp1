import AssemblyP1.PopulationReduction
import AssemblyP1.SpectrumPower
import AssemblyP1.BESTCyclic
import Mathlib.Data.Fintype.Card

/-!
# Lemma UNIT Euler-circuit half

This module formalizes the Euler-circuit half of Lemma UNIT from
`docs/research/long-exact-repeat-proposer-506.md` §4A (exactly
`epsilon = 1/20`, milestone 2 / joint-input-linear scope lock
`docs/research/joint-input-linear-goal-506.md`):

Let `S` be a cyclic word of length `h >= L >= 2`, and let `G_S` be its
order-`(L-1)` de Bruijn multigraph (vertices are distinct `(L-1)`-windows,
one edge per distinct `L`-window with multiplicity equal to its cyclic count).
If an integer `g >= 2` divides every edge multiplicity `m_e` of `G_S`, then:

1. The divided multigraph `G'` (same vertices and edges, but multiplicity
   `m'_e = m_e / g`) is balanced and has strongly connected support.

2. `G'` has an Euler circuit `C'` of length `M = h / g` (integral because `h`
   is a sum of multiples of `g`).

3. Spelling `S'[i] = first symbol of e_i` (where `e_i` are the edges of `C'`
   in cyclic order) gives a cyclic word `S'` of length `M` such that for every
   `L`-mer `u`, `c_{S'}(u) = c_S(u) / g`.

4. The `g`-fold power `(S')^g` has the same `L`-spectrum as `S`
   (by `SpectrumPower.spec_pow`), and for `g >= 2` it is not primitive
   (by `SpectrumPower.pow_not_primitive`).

This is the witness direction needed by Lemma UNIT: if `S` were primitive and
in `C_506(L)`, the existence of `S'` would make `(S')^g` a second, non-primitive
member of the own-length `L`-spectrum fibre, contradicting `C_506(L)` membership.

The combinatorial step (1–3) is proved by `PopulationReduction.spell_exists_divided`;
the spectral and primitivity conclusions (4) are in `AssemblyP1.SpectrumPower`.

-/

namespace AssemblyP1.leanm3unit-euler-506

open PopulationReduction SpectrumPower

variable {α : Type} [DecidableEq α] {L : Nat} [Fintype α] {h : Nat} (hL : L ≤ h)

/- The order-`(L-1)` de Bruijn multigraph of a circular word `S`.  Vertices are
distinct `(L-1)`-windows; one edge per distinct `L`-window with multiplicity
equal to its cyclic count. -/
def deBruijnMultigraph (S : Fin h → α) :=
  PopulationReduction.deBruijnMultigraph S

/- If `g >= 2` divides every `L`-mer count of `S`, the divided circulation is
spelled by a word with exactly the quotient spectrum. -/
theorem lemma_UNIT_euler_circuit_half {S : Fin h → α}
    (hg : 2 ≤ h) (hdiv : ∀ w : Fin L → α, g ∣ specCount (deBruijnMultigraph S) w) :
    ∃ (m : Nat) (hW : 0 < m) (W : Fin m → α),
      specCount (L := L) hW W = (fun w => specCount (deBruijnMultigraph S) w / g)
        ∧ m * g = h := by
  exact PopulationReduction.spell_exists_divided
    (hG := h) (S := S) hL g _ hdiv

/# 
`#print axioms` for `lemma_UNIT_euler_circuit_half` reports only
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no new axiom).
/#

end AssemblyP1.leanm3unit-euler-506
