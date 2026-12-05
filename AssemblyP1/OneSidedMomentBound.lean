import AssemblyP1.ResearchRecovery
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# One-sided likelihood-ratio moment bounds

The optimization is over strictly positive real moments. Zero true mass
contributes zero, and the infimum can vanish. No asymptotic large-deviation
theorem is assumed in these finite-sample bounds.
-/
namespace AssemblyP1.OneSidedMomentBound
open FiniteReadRecovery Finset
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-- The moment of the likelihood ratio under the truth. -/
noncomputable def moment (p q : W → ℝ) (t : ℝ) : ℝ :=
  ∑ w, p w * (q w / p w)^t

/-- The optimized one-sided exponential base. Zero means an infinite
error exponent. -/
noncomputable def optimalMoment (p q : W → ℝ) : ℝ :=
  sInf (Set.range (fun t : {t : ℝ // 0 < t} => moment p q t))

theorem moment_nonneg (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) : 0 ≤ moment p q t := by
  unfold moment
  exact Finset.sum_nonneg (fun w _ => mul_nonneg (hp.1 w)
    (Real.rpow_nonneg (div_nonneg (hq.1 w) (hp.1 w)) t))

theorem pairwise_moment_bound (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ≤
      moment p q t ^ n := by
  classical
  let f : W → ℝ := fun w => p w * (q w/p w)^t
  have hf (w : W) : 0 ≤ f w :=
    mul_nonneg (hp.1 w) (Real.rpow_nonneg (div_nonneg (hq.1 w) (hp.1 w)) _)
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood f n r := by
      unfold eventProb
      apply Finset.sum_le_sum
      intro r _
      split_ifs with hr
      · have he : tupleLikelihood f n r =
            tupleLikelihood p n r * (tupleLikelihood q n r / tupleLikelihood p n r)^t := by
          unfold tupleLikelihood f
          rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ _ (fun i _ =>
            div_nonneg (hq.1 (r i)) (hp.1 (r i))),Finset.prod_div_distrib]
        rw [he]
        by_cases hz : tupleLikelihood p n r = 0
        · simp [hz]
        · have hpos : 0 < tupleLikelihood p n r :=
            lt_of_le_of_ne (tupleLikelihood_nonneg p n r hp.1) (Ne.symm hz)
          have hratio : 1 ≤ tupleLikelihood q n r / tupleLikelihood p n r :=
            (le_div_iff₀ hpos).2 (by simpa using hr)
          have hm := Real.one_le_rpow hratio ht.le
          nlinarith
      · exact tupleLikelihood_nonneg f n r hf
    _ = _ := sum_tupleLikelihood f n

theorem optimalMoment_nonneg (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    0 ≤ optimalMoment p q := by
  unfold optimalMoment
  apply le_csInf
  · exact ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
  · rintro _ ⟨t,rfl⟩
    exact moment_nonneg p q hp hq t

theorem optimalMoment_le (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0<t) : optimalMoment p q ≤ moment p q t := by
  unfold optimalMoment
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨u,rfl⟩; exact moment_nonneg p q hp hq u⟩
  · exact ⟨⟨t,ht⟩,rfl⟩

theorem moment_half (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    moment p q (1/2) = hellinger p q := by
  unfold moment hellinger
  apply Finset.sum_congr rfl
  intro w _
  by_cases hz : p w=0
  · simp [hz]
  · have hpos : 0<p w := lt_of_le_of_ne (hp.1 w) (Ne.symm hz)
    rw [← Real.sqrt_eq_rpow,Real.sqrt_div (hq.1 w),Real.sqrt_mul (hp.1 w)]
    have hs : Real.sqrt (p w) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
    have hsq := Real.sq_sqrt (hp.1 w)
    field_simp
    rw [hsq]
    ring

theorem optimalMoment_le_hellinger (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    optimalMoment p q ≤ hellinger p q := by
  rw [← moment_half p q hp hq]
  exact optimalMoment_le p q hp hq _ (by norm_num)

theorem pairwise_optimal_bound (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (n : ℕ) (hn : 0<n) :
    eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ≤
      optimalMoment p q ^ n := by
  let E := eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r)
  have hE : 0 ≤ E := by
    unfold E eventProb
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact tupleLikelihood_nonneg p n r hp.1
    · exact le_rfl
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hpow (x : ℝ) (hx : 0≤x) : (x^n : ℝ)^(1/(n:ℝ))=x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    rw [mul_one_div,div_self hnr.ne',Real.rpow_one]
  have hroot : E^(1/(n:ℝ)) ≤ optimalMoment p q := by
    unfold optimalMoment
    apply le_csInf
    · exact ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
    · rintro _ ⟨t,rfl⟩
      have hh := Real.rpow_le_rpow hE (pairwise_moment_bound p q hp hq n t t.property)
        (by positivity : 0 ≤ (1/(n:ℝ)))
      rw [hpow _ (moment_nonneg p q hp hq t)] at hh
      exact hh
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hE _) hroot n
  rw [← Real.rpow_natCast,← Real.rpow_mul hE,div_mul_cancel₀ _ hnr.ne',
    Real.rpow_one] at hh
  exact hh

/-- For a finite family, each alternative can optimize its own positive
moment. -/
theorem finite_family_optimal_bound (p : W → ℝ) (hp : IsPmf p)
    (C : Finset (W → ℝ)) (hC : ∀ q ∈ C, IsPmf q) (n : ℕ) (hn : 0<n) :
    eventProb p n (wrongEvent p C n) ≤ ∑ q ∈ C, optimalMoment p q ^ n := by
  apply (eventProb_wrong_le_sum p C n hp).trans
  apply Finset.sum_le_sum
  intro q hq
  exact pairwise_optimal_bound p q hp (hC q hq) n hn

/-- When the competitor is supported on the truth support, the moment
is at least one for every exponent at least one (weighted Jensen).
Thus optimization beyond one cannot improve the conventional exponent. -/
theorem moment_ge_one_of_support (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hs : ∀ w, p w=0 → q w=0) (t : ℝ) (ht : 1≤t) :
    1 ≤ moment p q t := by
  have hmean : ∑ w, p w*(q w/p w)=1 := by
    rw [← hq.2]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hz : p w=0
    · simp [hz,hs w hz]
    · field_simp
  have hj := (convexOn_rpow ht).map_sum_le (t := Finset.univ)
    (w := p) (p := fun w => q w/p w)
    (fun w _ => hp.1 w) hp.2
    (fun w _ => show q w/p w ∈ Set.Ici 0 from div_nonneg (hq.1 w) (hp.1 w))
  simp only [smul_eq_mul] at hj
  rw [hmean,Real.one_rpow] at hj
  exact hj

theorem optimalMoment_restricted (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hs : ∀ w, p w=0 → q w=0) :
    optimalMoment p q =
      sInf (Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} => moment p q t)) := by
  let A : Set ℝ := Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} => moment p q t)
  have hA : BddBelow A := ⟨0,by rintro _ ⟨t,rfl⟩; exact moment_nonneg p q hp hq t⟩
  have hm1 : moment p q 1=1 := by
    unfold moment
    simp only [Real.rpow_one]
    rw [← hq.2]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hz : p w=0
    · simp [hz,hs w hz]
    · field_simp
  have h1 : sInf A ≤ 1 := csInf_le_of_le hA
    (show moment p q 1 ∈ A from ⟨⟨1,by norm_num⟩,rfl⟩) hm1.le
  have hAne : A.Nonempty := ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
  change optimalMoment p q = sInf A
  apply le_antisymm
  · apply le_csInf hAne
    rintro _ ⟨t,rfl⟩
    exact optimalMoment_le p q hp hq t t.property.1
  · unfold optimalMoment
    have hne : (Set.range (fun t : {t : ℝ // 0<t} => moment p q t)).Nonempty :=
      ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
    apply le_csInf hne
    rintro _ ⟨t,rfl⟩
    by_cases ht : (t:ℝ)≤1
    · exact csInf_le hA ⟨⟨t,t.property,ht⟩,rfl⟩
    · exact h1.trans (moment_ge_one_of_support p q hp hq hs t (by linarith))

section Genomes
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics ResearchRecovery
open ExactReadLikelihood FiniteReadRecoveryGenome

variable {α : Type} [Fintype α] [DecidableEq α]

theorem genome_family_optimal_bound (S : Genome α) (C : Finset (Genome α))
    (L n : ℕ) (hn : 0<n) :
    probability S L n (CandidateError S C L n) ≤
      ∑ q ∈ readLawFamily C L, optimalMoment (readLaw S L) q ^ n := by
  rw [candidate_probability_eq]
  exact finite_family_optimal_bound _ (circularReadPMF_isPmf S L) _
    (readLawFamily_all_pmf C L) n hn

theorem genome_family_uniform_bound (S : Genome α) (C : Finset (Genome α))
    (L n : ℕ) (hn : 0<n) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ D ∈ C, optimalMoment (readLaw S L) (readLaw D L) ≤ b) :
    probability S L n (CandidateError S C L n) ≤ (C.card : ℝ) * b^n := by
  apply (genome_family_optimal_bound S C L n hn).trans
  calc
    _ ≤ ∑ _q ∈ readLawFamily C L, b^n := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
      exact pow_le_pow_left₀ (optimalMoment_nonneg _ _
        (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L)) (h D hD) n
    _ = ((readLawFamily C L).card : ℝ) * b^n := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb n)
      exact_mod_cast Finset.card_image_le (s := C)

end Genomes

#print axioms finite_family_optimal_bound
#print axioms optimalMoment_le_hellinger
#print axioms optimalMoment_restricted
end AssemblyP1.OneSidedMomentBound
