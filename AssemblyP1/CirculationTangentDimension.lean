import Mathlib
import AssemblyP1.UnrestrictedRationalRealization

/-! Rational tangent dimension for the branching asymptotic argument.
One balance equation is redundant, so replacing it with total mass
leaves at most |V| independent constraints. -/
namespace AssemblyP1.CirculationTangentDimension

open Finset
open scoped BigOperators

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def weight (tail head : E → V) (v0 v : V) (e : E) : ℚ :=
  if v = v0 then 1 else (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)

def constraints (tail head : E → V) (v0 : V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun h v := ∑ e, weight tail head v0 v e * h e
  map_add' f g := by
    funext v
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

def divergence (tail head : E → V) (h : E → ℚ) (v : V) : ℚ :=
  (∑ e, if tail e = v then h e else 0) - ∑ e, if head e = v then h e else 0

theorem sum_divergence_zero (tail head : E → V) (h : E → ℚ) :
    ∑ v, divergence tail head h v = 0 := by
  classical
  unfold divergence
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
  simp

omit [Fintype V] in
theorem constraint_apply_at (tail head : E → V) (v0 : V) (h : E → ℚ) :
    constraints tail head v0 h v0 = ∑ e, h e := by
  simp [constraints, weight]

omit [Fintype V] in
theorem constraint_apply_away (tail head : E → V) (v0 v : V) (h : E → ℚ) (hv : v ≠ v0) :
    constraints tail head v0 h v = divergence tail head h v := by
  classical
  simp only [constraints, LinearMap.coe_mk, AddHom.coe_mk, weight, hv, ite_false,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, divergence]

theorem mem_tangent_iff (tail head : E → V) (v0 : V) (h : E → ℚ) :
    h ∈ (constraints tail head v0).ker ↔
      (∑ e, h e = 0) ∧ ∀ v, divergence tail head h v = 0 := by
  classical
  rw [LinearMap.mem_ker]
  constructor
  · intro hc
    refine ⟨?_, fun v => ?_⟩
    · rw [← constraint_apply_at tail head v0 h, hc]; rfl
    · by_cases hv : v = v0
      · subst v
        have hz : (∑ w ∈ Finset.univ.erase v0, divergence tail head h w) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          rw [← constraint_apply_away tail head v0 w h (Finset.mem_erase.mp hw).1, hc]
          rfl
        have hall := Finset.sum_erase_add Finset.univ (divergence tail head h) (Finset.mem_univ v0)
        rw [hz, zero_add, sum_divergence_zero] at hall
        exact hall
      · rw [← constraint_apply_away tail head v0 v h hv, hc]; rfl
  · rintro ⟨hm,hdiv⟩
    funext v
    by_cases hv : v = v0
    · subst v
      exact (constraint_apply_at tail head v0 h).trans hm
    · exact (constraint_apply_away tail head v0 v h hv).trans (hdiv v)

/-- At least |E|-|V| dimensions of rational tangent directions. This
lower bound suffices for the paper's claimed anti-concentration exponent,
without needing an independent proof that the rank is exactly |V|. -/
theorem tangent_finrank_lower (tail head : E → V) (v0 : V) :
    Fintype.card E - Fintype.card V ≤ Module.finrank ℚ (constraints tail head v0).ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (constraints tail head v0)
  have hr := Submodule.finrank_le (constraints tail head v0).range
  rw [Module.finrank_fintype_fun_eq_card] at h hr
  omega

/-- In particular, the branching excess gives a nonzero rational direction. -/
theorem exists_nonzero_tangent (tail head : E → V) (v0 : V)
    (hbranch : Fintype.card V < Fintype.card E) :
    ∃ h : E → ℚ, h ≠ 0 ∧ (∑ e, h e = 0) ∧ ∀ v, divergence tail head h v = 0 := by
  have hdim := tangent_finrank_lower tail head v0
  have hpos : 0 < Module.finrank ℚ (constraints tail head v0).ker := by omega
  have hnb : (constraints tail head v0).ker ≠ ⊥ := fun hb =>
    (Nat.ne_of_gt hpos) (Submodule.finrank_eq_zero.mpr hb)
  obtain ⟨h, hh, hn⟩ := (Submodule.ne_bot_iff _).mp hnb
  exact ⟨h, hn, (mem_tangent_iff tail head v0 h).mp hh⟩

#print axioms tangent_finrank_lower
#print axioms exists_nonzero_tangent

end AssemblyP1.CirculationTangentDimension
