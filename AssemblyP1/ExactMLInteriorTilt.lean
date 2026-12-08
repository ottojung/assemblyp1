import AssemblyP1.ExactMLTiltFormula

/-! Positive, centered minimizing tilts for distinct full-support laws. -/
namespace AssemblyP1.ExactMLInteriorTilt
open FiniteReadRecovery OneSidedTilt OneSidedMomentBound Finset
open scoped BigOperators Classical
variable {W : Type*} [Fintype W]

theorem full_support_interior (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hp' : ∀ w, 0 < p w) (hq' : ∀ w, 0 < q w) (hne : p ≠ q) :
    ∃ t : ℝ, 0 < t ∧ 0 < M p q t ∧ M p q t = optimalMoment p q ∧
      mean p q t = 0 := by
  classical
  have hgt : ∃ w, p w < q w := by
    by_contra! h
    apply hne
    funext w
    by_contra hneq
    have hlt : q w < p w := lt_of_le_of_ne (h w) (Ne.symm hneq)
    have hs : ∑ x, q x < ∑ x, p x :=
      sum_lt_sum (fun x _ => h x) ⟨w,mem_univ w,hlt⟩
    rw [hp.2,hq.2] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨w,hw⟩ := hgt
  obtain ⟨t,ht,hmin,hder⟩ := exists_minimizer p q ⟨w,hp' w,hw⟩
  have hM0 : M p q 0 = 1 := by
    unfold M term
    simp [hp',hq',hp.2]
  have hop : optimalMoment p q = M p q t := optimal_eq_minimizer p q hp hq t ht hmin
  have hb : M p q t < 1 :=
    (hop ▸ optimalMoment_le_hellinger p q hp hq).trans_lt
      ((hellinger_lt_one_iff_ne p q hp hq).mpr hne)
  have ht' : 0 < t := by
    by_contra! h
    have hz : t=0 := le_antisymm h ht
    rw [hz,hM0] at hb
    exact lt_irrefl _ hb
  have hM := M_pos p q ⟨w,hp' w,hq' w⟩ t
  have hd : M' p q t = 0 := (mul_eq_zero.mp hder).resolve_left ht'.ne'
  exact ⟨t,ht',hM,hop.symm,by simp [mean,hd]⟩

#print axioms full_support_interior
end AssemblyP1.ExactMLInteriorTilt
