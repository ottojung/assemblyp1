import AssemblyP1.NoisyRecovery

/-! A coercive bound for the finite noisy ray information. Weighted
Cauchy--Schwarz with the inverse channel statistic gives a sharper
coordinate bound than a generic matrix norm. -/
namespace AssemblyP1.FixedLRayInformation

open Finset FiniteReadRecovery NoisyRecovery NoisyReadModel
open SourceFaithfulIs ResearchQuestions
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

noncomputable def information (u v : W → ℝ) : ℝ :=
  ∑ y, v y^2/u y

/-- A supported signed perturbation has information at least the square
of its expectation under any test statistic bounded by one. -/
theorem weighted_statistic_bound (u v f : W → ℝ) (hu : IsPmf u)
    (hv : ∀ y, u y=0 → v y=0) (hf : ∀ y, |f y| ≤ 1) :
    (∑ y, v y*f y)^2 ≤ information u v := by
  let a := fun y => v y/Real.sqrt (u y)
  let b := fun y => Real.sqrt (u y)*f y
  have hprod (y : W) : a y*b y=v y*f y := by
    by_cases hz : u y=0
    · simp [a,b,hz,hv y hz]
    · have hp : 0 < u y := lt_of_le_of_ne (hu.1 y) (Ne.symm hz)
      dsimp [a,b]
      field_simp [(Real.sqrt_pos.mpr hp).ne']
  have ha : (∑ y, a y^2)=information u v := by
    unfold information
    apply Finset.sum_congr rfl
    intro y _
    dsimp [a]
    rw [div_pow,Real.sq_sqrt (hu.1 y)]
  have hb : (∑ y, b y^2)≤1 := by
    rw [← hu.2]
    apply Finset.sum_le_sum
    intro y _
    dsimp [b]
    rw [mul_pow,Real.sq_sqrt (hu.1 y)]
    have h := (abs_le.mp (hf y))
    have hsq : f y^2≤1 := by nlinarith [mul_nonneg (by linarith : 0≤1-f y) (by linarith : 0≤1+f y)]
    simpa using mul_le_mul_of_nonneg_left hsq (hu.1 y)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hprod] at hc
  rw [ha] at hc
  have hi : 0 ≤ information u v := Finset.sum_nonneg (fun y _ => div_nonneg (sq_nonneg _) (hu.1 y))
  exact hc.trans (by simpa using mul_le_mul_of_nonneg_left hb hi)

/-- For an informative symmetric substitution channel, ray information
controls every clean signed coordinate with an explicit constant. The
support hypothesis is precisely eligibility at the exclusion endpoint. -/
theorem information_coercive (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) {L : ℕ} (hL : 0<L) (u w : DNARead L → ℝ)
    (hu : IsPmf u) (hsupp : ∀ y, u y=0 → transform ε w y=0)
    (x : DNARead L) :
    (signal ε^L*w x)^2 ≤ information u (transform ε w) := by
  have h := weighted_statistic_bound u (transform ε w)
    (fun y => inverseRead ε y x) hu hsupp (fun y => by
      have hr := inverseRead_range ε h0 h1 hL y x
      exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  rwa [reconstruct_coordinate ε hne w x] at h

/-- A nonzero integer signed vector has a uniformly positive information
gap, even when its limiting distribution is not everywhere positive. -/
theorem positive_integer_information (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) {L : ℕ} (hL : 0<L) (u : DNARead L → ℝ)
    (w : DNARead L → ℤ) (hu : IsPmf u)
    (hsupp : ∀ y, u y=0 → transform ε (fun x => (w x:ℝ)) y=0)
    (x : DNARead L) (hx : w x≠0) :
    (signal ε^L)^2 ≤ information u (transform ε (fun x => (w x:ℝ))) := by
  have h := information_coercive ε h0 h1 hne hL u (fun x => (w x:ℝ)) hu hsupp x
  have hw : (1:ℤ)≤(w x)^2 := by
    rcases lt_or_gt_of_ne hx with h|h
    · have h' : w x≤-1 := by omega
      nlinarith
    · have h' : 1≤w x := by omega
      nlinarith
  have hw' : (1:ℝ)≤(w x:ℝ)^2 := by exact_mod_cast hw
  rw [mul_pow] at h
  exact (by simpa using mul_le_mul_of_nonneg_left hw' (sq_nonneg (signal ε^L)) :
    (signal ε^L)^2≤(signal ε^L)^2*(w x:ℝ)^2).trans h

/-- An a priori information upper bound yields a coordinate bound on
the integer invariant. Together with the bounded-representative lemma,
this gives a finite search region, conditional on lap validity. -/
theorem coordinate_bound (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) {L : ℕ} (hL : 0<L) (u : DNARead L → ℝ)
    (w : DNARead L → ℤ) (hu : IsPmf u)
    (hsupp : ∀ y, u y=0 → transform ε (fun x => (w x:ℝ)) y=0)
    (I : ℝ) (hI : information u (transform ε (fun x => (w x:ℝ)))≤I)
    (R : ℕ) (hR : I≤(signal ε^L)^2*(R:ℝ)^2) :
    ∀ x, |w x| ≤(R:ℤ) := by
  intro x
  have h := (information_coercive ε h0 h1 hne hL u (fun x => (w x:ℝ)) hu hsupp x).trans
    (hI.trans hR)
  rw [mul_pow] at h
  have hs : 0<(signal ε^L)^2 := by
    apply sq_pos_of_ne_zero
    apply pow_ne_zero
    unfold signal
    intro he
    apply hne
    linarith
  have hh := le_of_mul_le_mul_left h hs
  have ha : |(w x:ℝ)|≤(R:ℝ) := abs_le_of_sq_le_sq hh (Nat.cast_nonneg R)
  exact_mod_cast ha

#print axioms weighted_statistic_bound
#print axioms information_coercive
#print axioms positive_integer_information
#print axioms coordinate_bound
end AssemblyP1.FixedLRayInformation
