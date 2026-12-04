import Mathlib

/-! A finite collection of independent mass-zero tangent vectors yields
equally many linearly independent differences of positive-probability
score values. This is the algebraic rank bridge for anti-concentration. -/
namespace AssemblyP1.TangentScoreDirections

open Finset
open scoped BigOperators Classical

variable {J W : Type*} [Fintype J] [Fintype W]

def scoreVector (p : W → ℚ) (h : J → W → ℚ) (w : W) : J → ℚ :=
  fun j => h j w / p w

/-- A linear functional on a finite coordinate space is a dot product. -/
theorem functional_eval (f : (J → ℚ) →ₗ[ℚ] ℚ) (v : J → ℚ) :
    f v = ∑ j, f (Pi.single j 1) * v j := by
  classical
  have hv : (∑ j, v j • Pi.single j (1:ℚ)) = v := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc
    f v = f (∑ j, v j • Pi.single j (1:ℚ)) := congrArg f hv.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]

/-- Independent tangent scores have full affine span on the positive
support, so one may select independent score differences from an anchor. -/
theorem exists_independent_score_differences (p : W → ℚ) (h : J → W → ℚ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (hzero : ∀ j w, p w = 0 → h j w = 0)
    (hmass : ∀ j, ∑ w, h j w = 0)
    (hlin : LinearIndependent ℚ h) :
    ∃ (a : J → W) (b : W), 0 < p b ∧ (∀ j, 0 < p (a j)) ∧
      LinearIndependent ℚ (fun j => scoreVector p h (a j) - scoreVector p h b) := by
  classical
  obtain ⟨b,hb⟩ : ∃ w, 0 < p w := by
    by_contra! hn
    have hz : ∀ w, p w = 0 := fun w => le_antisymm (hn w) (hp w)
    simp [hz] at hp1
  let A := {w : W // 0 < p w}
  let Y := scoreVector p h
  let D : A → J → ℚ := fun w => Y w.val - Y b
  have hspan : Submodule.span ℚ (Set.range D) = ⊤ := by
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _
      (lt_top_iff_ne_top.mpr hn)
    let c : J → ℚ := fun j => f (Pi.single j 1)
    let H : W → ℚ := ∑ j, c j • h j
    have hconst (w : W) (hw : 0 < p w) : f (Y w) = f (Y b) := by
      have hz : f (D ⟨w,hw⟩) = 0 :=
        LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩))
      change f (Y w - Y b) = 0 at hz
      rw [map_sub,sub_eq_zero] at hz
      exact hz
    have hH (w : W) : H w = f (Y b) * p w := by
      by_cases hw : 0 < p w
      · have he := hconst w hw
        rw [functional_eval f (Y w)] at he
        have hdiv : (∑ j, c j * (h j w / p w)) = H w / p w := by
          unfold H
          rw [Finset.sum_apply,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Pi.smul_apply,smul_eq_mul]
          ring
        change (∑ j, c j * (h j w / p w)) = f (Y b) at he
        rw [hdiv] at he
        exact (div_eq_iff hw.ne').mp he
      · have hw0 := le_antisymm (le_of_not_gt hw) (hp w)
        unfold H
        rw [Finset.sum_apply]
        simp [hzero _ _ hw0,hw0]
    have hsum : ∑ w, H w = 0 := by
      simp only [H,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,hmass]
    simp_rw [hH,← Finset.mul_sum,hp1,mul_one] at hsum
    have hHz : H = 0 := by
      funext w
      rw [hH,hsum,zero_mul]
      rfl
    have hc : ∀ j, c j = 0 :=
      Fintype.linearIndependent_iff.mp hlin c hHz
    apply hf
    apply LinearMap.ext
    intro v
    rw [functional_eval]
    simp [show ∀ j, f (Pi.single j 1) = 0 from hc]
  obtain ⟨t,htsub,htspan,htlin⟩ := exists_linearIndependent ℚ (Set.range D)
  let : Fintype t := ((Set.finite_range D).subset htsub).fintype
  have hrange : Set.range (fun v : t => v.val) = t := by
    ext v
    simp
  let B : Module.Basis t ℚ (J → ℚ) := Module.Basis.mk htlin
    (by rw [hrange,htspan,hspan])
  have hcard : Fintype.card J = Fintype.card t := by
    rw [← Module.finrank_fintype_fun_eq_card ℚ,Module.finrank_eq_card_basis B]
  let e : J ≃ t := Fintype.equivOfCardEq hcard
  let a : J → W := fun j => (Classical.choose (htsub (e j).property)).val
  have ha (j : J) : 0 < p (a j) := (Classical.choose (htsub (e j).property)).property
  have hD (j : J) : Y (a j) - Y b = (e j).val :=
    Classical.choose_spec (htsub (e j).property)
  refine ⟨a,b,hb,ha,?_⟩
  have hLI := htlin.comp e e.injective
  change LinearIndependent ℚ (fun j : J => (e j).val) at hLI
  have heq : (fun j => Y (a j) - Y b) = fun j => (e j).val := funext hD
  change LinearIndependent ℚ (fun j => Y (a j) - Y b)
  rwa [heq]

#print axioms exists_independent_score_differences

end AssemblyP1.TangentScoreDirections
