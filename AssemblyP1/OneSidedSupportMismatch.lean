import AssemblyP1.OneSidedMomentBound
import AssemblyP1.DNAReadModel

/-! A DNA example in which the unrestricted positive moment infimum is zero,
but its restriction to (0,1] is strictly positive. -/
namespace AssemblyP1.OneSidedSupportMismatch
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open DNAReadModel FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open OneSidedMomentBound Filter
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

theorem constant_ratio_moment (p q : W → ℝ) (hp : IsPmf p)
    (b : ℝ) (h : ∀ w, p w ≠ 0 → q w / p w = b) (t : ℝ) :
    moment p q t = b^t := by
  unfold moment
  calc
    _ = ∑ w, p w * b^t := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hz : p w = 0
      · simp [hz]
      · rw [h w hz]
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

theorem zero_base_of_constant_ratio (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1)
    (h : ∀ w, p w ≠ 0 → q w / p w = b) :
    optimalMoment p q = 0 := by
  apply le_antisymm _ (optimalMoment_nonneg p q hp hq)
  have ht : Tendsto (fun k : ℕ => b^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb hb1
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have he := optimalMoment_le p q hp hq (k:ℝ) (by exact_mod_cast hk)
  rwa [constant_ratio_moment p q hp b h, Real.rpow_natCast] at he

theorem restricted_base_of_constant_ratio (p q : W → ℝ) (hp : IsPmf p)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (h : ∀ w, p w ≠ 0 → q w / p w = b) :
    sInf (Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} => moment p q t)) = b := by
  let A := Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} => moment p q t)
  have hm : moment p q 1 = b := by rw [constant_ratio_moment p q hp b h,Real.rpow_one]
  have hmem : b ∈ A := ⟨⟨1,by norm_num⟩,hm⟩
  have hlower : ∀ a ∈ A, b ≤ a := by
    rintro _ ⟨t,rfl⟩
    change b ≤ moment p q (t : ℝ)
    rw [constant_ratio_moment p q hp b h]
    calc b = b^(1:ℝ) := (Real.rpow_one b).symm
         _ ≤ b^(t:ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 t.property.2
  exact le_antisymm (csInf_le ⟨b,hlower⟩ hmem) (le_csInf ⟨b,hmem⟩ hlower)

private abbrev S : DNAGenome := ⟨3,by decide,![0,0,1]⟩
private abbrev D : DNAGenome := ⟨4,by decide,![0,0,1,1]⟩

private theorem ratio (w : DNARead 2) (h : readLaw S 2 w ≠ 0) :
    readLaw D 2 w / readLaw S 2 w = 3/4 := by
  rw [readLaw,circularReadPMF_eq_count] at h
  rw [readLaw,circularReadPMF_eq_count,readLaw,circularReadPMF_eq_count]
  have hc : ∀ w : DNARead 2,
      (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = w)).card = 0 ∨
      ((Finset.univ.filter (fun t : Fin S.len => S.window 2 t = w)).card = 1 ∧
      (Finset.univ.filter (fun t : Fin D.len => D.window 2 t = w)).card = 1) := by decide
  rcases hc w with hz | ⟨hs,hd⟩
  · simp [hz] at h
  · rw [hs,hd]
    norm_num

theorem exists_strict_difference :
    ∃ (S D : DNAGenome) (L : ℕ), 2 ≤ L ∧ L ≤ S.len ∧ L ≤ D.len ∧
      optimalMoment (readLaw S L) (readLaw D L) = 0 ∧
      sInf (Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} =>
        moment (readLaw S L) (readLaw D L) t)) = 3/4 := by
  refine ⟨S,D,2,by decide,by decide,by decide,?_,?_⟩
  · exact zero_base_of_constant_ratio _ _ (circularReadPMF_isPmf S 2)
      (circularReadPMF_isPmf D 2) _ (by norm_num) (by norm_num) ratio
  · exact restricted_base_of_constant_ratio _ _ (circularReadPMF_isPmf S 2)
      _ (by norm_num) (by norm_num) ratio

#print axioms exists_strict_difference
end AssemblyP1.OneSidedSupportMismatch
