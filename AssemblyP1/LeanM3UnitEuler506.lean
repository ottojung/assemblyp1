import AssemblyP1.PopulationReduction

/-!
# Lemma UNIT Euler-circuit half (#506, milestone 3 support)

Scope: exactly the #506 milestone-2 lock
(`docs/research/joint-input-linear-goal-506.md`): `epsilon = 1/20` only,
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, estimator receives neither `h` nor
`B`. This file is one support step; it does not claim milestone 2/3
completion.

Mathematical intent (Euler-circuit / divided-spelling half of Lemma UNIT):
for a cyclic word `S` of length `h` with `1 < L`, if an integer `g > 1`
divides every `L`-window count of `S`, then the divided circulation is spelled
by a cyclic word `W` of length `m = h / g` whose `L`-spectrum is exactly the
quotient spectrum of `S`.

This Lean theorem delegates to `PopulationReduction.spell_exists_divided`,
which packages the project-side division/balance/connectivity/Eulerian-spelling
argument. It does not by itself prove the primitivity obstruction or the full
singleton-fibre Lemma UNIT conclusion; those require spectrum/power and
`C_506(L)` bookkeeping.
-/

namespace AssemblyP1.LeanM3UnitEuler506

open PopulationReduction OrientedRigidity

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

/-- Euler-circuit / divided-spelling half of Lemma UNIT.

If `g > 1` divides every `L`-window multiplicity of the cyclic word `S`, then
there is a cyclic word `W` of length `m` with quotient `L`-spectrum and
`m * g = h`. This is the quotient-word existence direction used downstream by
Lemma UNIT. -/
theorem lemma_UNIT_euler_circuit_half
    {h : ℕ} (hG : 0 < h) (S : Fin h → α)
    (hL : 1 < L) (g : ℕ) (hg : 1 < g)
    (hdiv : ∀ w : Fin L → α, g ∣ specCount (L := L) hG S w) :
    ∃ (m : ℕ) (hW : 0 < m) (W : Fin m → α),
      specCount (L := L) hW W = (fun w : Fin L → α => specCount (L := L) hG S w / g)
        ∧ m * g = h := by
  exact spell_exists_divided (G := h) hG S hL g hg hdiv

end AssemblyP1.LeanM3UnitEuler506
