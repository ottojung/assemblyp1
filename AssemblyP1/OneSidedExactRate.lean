import AssemblyP1.OneSidedMomentBound
import AssemblyP1.FiniteCategoricalHoeffding

/-! Exact likelihood-ratio error rates: boundary case and exponential
change of measure on the positive common support. -/
namespace AssemblyP1.OneSidedExactRate
open FiniteReadRecovery OneSidedMomentBound Filter Finset
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

noncomputable def pairError (p q : W → ℝ) (n : ℕ) : ℝ :=
  eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r)

theorem pairError_nonneg (p q : W → ℝ) (hp : IsPmf p) (n : ℕ) :
    0 ≤ pairError p q n := by
  unfold pairError eventProb
  apply sum_nonneg
  intro r _
  split_ifs
  · exact tupleLikelihood_nonneg p n r hp.1
  · exact le_rfl

noncomputable def tieMass (p q : W → ℝ) : ℝ :=
  ∑ w, if p w=q w then p w else 0

theorem tieMass_nonneg (p q : W → ℝ) (hp : IsPmf p) : 0 ≤ tieMass p q := by
  unfold tieMass
  apply sum_nonneg
  intro w _
  split_ifs
  · exact hp.1 w
  · exact le_rfl

/-- If no read with positive true mass favors the competitor, a wrong tie
or defeat occurs precisely when all draws have equal single-read masses. -/
theorem boundary_pairError (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∀ w, 0 < p w → q w ≤ p w) (n : ℕ) :
    pairError p q n = tieMass p q ^ n := by
  let f : W → ℝ := fun w => if p w=q w then p w else 0
  change pairError p q n = (∑ w, f w)^n
  rw [← sum_tupleLikelihood f n]
  unfold pairError eventProb
  apply sum_congr rfl
  intro r _
  by_cases hz : ∃ i, p (r i)=0
  · obtain ⟨i,hi⟩ := hz
    have hz1 : tupleLikelihood p n r=0 := prod_eq_zero (mem_univ i) hi
    have hz2 : tupleLikelihood f n r=0 := by
      apply prod_eq_zero (mem_univ i)
      dsimp [f]
      rw [hi]
      split_ifs <;> rfl
    simp [hz1,hz2]
  · push Not at hz
    have hp' (i : Fin n) : 0 < p (r i) :=
      lt_of_le_of_ne (hp.1 _) (Ne.symm (hz i))
    by_cases hall : ∀ i, p (r i)=q (r i)
    · have he : tupleLikelihood p n r=tupleLikelihood q n r := by
        unfold tupleLikelihood
        exact prod_congr rfl (fun i _ => hall i)
      have hf : tupleLikelihood f n r=tupleLikelihood p n r := by
        unfold tupleLikelihood f
        exact prod_congr rfl (fun i _ => ite_eq_left (hall i))
      simp [he,hf]
    · push Not at hall
      obtain ⟨i,hi⟩ := hall
      have hratio (j : Fin n) : q (r j)/p (r j) ≤ 1 :=
        (div_le_iff₀ (hp' j)).2 (by simpa using h (r j) (hp' j))
      have hstrict : q (r i)/p (r i) < 1 :=
        (div_lt_iff₀ (hp' i)).2 (by simpa using lt_of_le_of_ne (h (r i) (hp' i)) (Ne.symm hi))
      have hprod : (∏ j, q (r j)/p (r j)) < 1 := by
        rw [← prod_erase_mul univ _ (mem_univ i)]
        have he : (∏ j ∈ univ.erase i, q (r j)/p (r j)) ≤ 1 :=
          prod_le_one₀ (fun j _ => div_nonneg (hq.1 _) (hp.1 _)) (fun j _ => hratio j)
        calc
          _ ≤ 1*(q (r i)/p (r i)) :=
            mul_le_mul_of_nonneg_right he (div_nonneg (hq.1 _) (hp.1 _))
          _ < _ := by simpa using hstrict
      rw [prod_div_distrib] at hprod
      have hlt : tupleLikelihood q n r < tupleLikelihood p n r := by
        unfold tupleLikelihood
        have hpp : 0 < ∏ j, p (r j) := prod_pos (fun j _ => hp' j)
        simpa using (div_lt_iff₀ hpp).mp hprod
      have hf : tupleLikelihood f n r=0 := by
        apply prod_eq_zero (mem_univ i)
        exact ite_eq_right hi
      simp [not_le.mpr hlt,hf]

theorem tieMass_le_moment (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) : tieMass p q ≤ moment p q t := by
  unfold tieMass moment
  apply sum_le_sum
  intro w _
  split_ifs with h
  · by_cases hz : p w=0
    · simp [hz]
    · rw [← h,div_self hz,Real.one_rpow,mul_one]
  · exact mul_nonneg (hp.1 _) (Real.rpow_nonneg (div_nonneg (hq.1 _) (hp.1 _)) _)

theorem boundary_moment_limit (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∀ w, 0 < p w → q w ≤ p w) :
    Tendsto (fun n : ℕ => moment p q (n:ℝ)) atTop (𝓝 (tieMass p q)) := by
  unfold moment tieMass
  apply tendsto_finsetSum
  intro w _
  by_cases hz : p w=0
  · simp [hz]
  · have hpos : 0 < p w := lt_of_le_of_ne (hp.1 _) (Ne.symm hz)
    by_cases he : p w=q w
    · simp [← he,div_self hz]
    · have hr : q w/p w < 1 :=
        (div_lt_iff₀ hpos).2 (by simpa using lt_of_le_of_ne (h w hpos) (Ne.symm he))
      simp only [he,ite_false,Real.rpow_natCast]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hq.1 _) (hp.1 _)) hr).const_mul (p w)

theorem boundary_optimalMoment (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∀ w, 0 < p w → q w ≤ p w) :
    optimalMoment p q = tieMass p q := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (boundary_moment_limit p q hp hq h)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact optimalMoment_le p q hp hq _ (by exact_mod_cast hn)
  · unfold optimalMoment
    apply le_csInf
    · exact ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
    · rintro _ ⟨t,rfl⟩
      exact tieMass_le_moment p q hp hq t

/-- Exact finite probability, not just asymptotic equivalence, in the
one-sided boundary regime. -/
theorem boundary_exact (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∀ w, 0 < p w → q w ≤ p w) (n : ℕ) :
    pairError p q n = optimalMoment p q ^ n := by
  rw [boundary_pairError p q hp hq h,boundary_optimalMoment p q hp hq h]

#print axioms boundary_exact
end AssemblyP1.OneSidedExactRate
