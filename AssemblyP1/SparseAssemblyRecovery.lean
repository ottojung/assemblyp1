import AssemblyP1.FiniteVectorConcentration
import AssemblyP1.AssemblyComplexityCertificate

/-! Statistical core of the sparse reconstruction algorithms.
This verifies ideal independent signed sampling, not machine runtime
or the capped bit-level implementation. -/
namespace AssemblyP1.SparseAssemblyRecovery
open Finset ResearchQuestions ResearchPopulation FiniteReadRecovery
open FiniteReadRecoveryGenome GenomeSpectrumFibre NoisyReadModel NoisyRecovery
open FiniteVectorConcentration ExactReadLikelihood
open scoped Classical BigOperators

noncomputable def oneHot {W : Type*} (x y : W) : ℝ := if x=y then 1 else 0

theorem oneHot_norm_sq {W : Type*} [Fintype W] (x : W) :
    ‖vector (oneHot x)‖^2 = 1 := by
  rw [vector_norm_sq]
  simp [oneHot,ite_pow]

theorem oneHot_diff {W : Type*} [Fintype W] (x y : W) :
    ‖vector (oneHot x)-vector (oneHot y)‖ ≤ Real.sqrt 2 := by
  by_cases h : x=y
  · subst y; simp
  · rw [← vector_sub]
    have hs : ‖vector (fun i => oneHot x i-oneHot y i)‖^2 = 2 := by
      rw [vector_norm_sq]
      have he (i : W) : (oneHot x i-oneHot y i)^2 = oneHot x i+oneHot y i := by
        unfold oneHot
        by_cases hx : x=i <;> by_cases hy : y=i <;> simp_all
      simp_rw [he,Finset.sum_add_distrib]
      norm_num [oneHot]
    have hn := norm_nonneg (vector (fun i => oneHot x i-oneHot y i))
    have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]

theorem oneHot_mean {W : Type*} [Fintype W] (p : W → ℝ) (x : W) :
    ∑ y, p y*oneHot y x = p x := by
  simp [oneHot,mul_ite]

theorem clean_error_tail (S : DNAGenome) (L n : ℕ)
    (a : ℝ) (ha : 0<a) (hn : 0<n)
    (hs : 1/Real.sqrt (n:ℝ) ≤ a/2) :
    eventProb (readLaw S L) n
      (fun r => a ≤ sampleError oneHot (readLaw S L) n r) ≤
      Real.exp (-(n:ℝ)*a^2/4) := by
  have h := mean_error_tail (readLaw S L) (circularReadPMF_isPmf S L)
    oneHot (readLaw S L) (oneHot_mean _) 1 (Real.sqrt 2)
    (by norm_num) (by positivity)
    (fun w => by rw [oneHot_norm_sq]; norm_num)
    oneHot_diff n hn a ha hs
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at h
  convert h using 1
  norm_num

theorem clean_rounding_margin (S : DNAGenome) (L n : ℕ)
    (hn : 0<n) (r : Fin n → DNARead L) (x : DNARead L) :
    |DirectSpectrumRecovery.estimate 0 S.len L n r x - (readCount S L x:ℝ)| ≤
      (S.len:ℝ)*sampleError oneHot (readLaw S L) n r := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast (ne_of_gt hn)
  have hG : (S.len:ℝ)≠0 := by exact_mod_cast (ne_of_gt S.len_pos)
  have he (y : DNARead L) : inverseRead 0 y x = oneHot y x := by
    have hh : inverseRead 0 y x = readChannel 0 y x := by
      unfold inverseRead readChannel
      apply Finset.prod_congr rfl
      intro i _
      simp [inverseBase,baseChannel]
    rw [hh,channel_zero]
    unfold oneHot
    split <;> simp_all
  have hm : (readCount S L x:ℝ) = (S.len:ℝ)*readLaw S L x := by
    unfold readLaw
    rw [circularReadPMF_eq_count]
    field_simp [hG]
    rfl
  have hval :
      DirectSpectrumRecovery.estimate 0 S.len L n r x - (readCount S L x:ℝ) =
      (S.len:ℝ)*((1/(n:ℝ))*∑ i, (oneHot (r i) x-readLaw S L x)) := by
    unfold DirectSpectrumRecovery.estimate
    rw [hm]
    rw [show signal 0 = 1 by norm_num [signal],one_pow,mul_one]
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [hval,abs_mul,abs_of_nonneg (by positivity : 0≤(S.len:ℝ))]
  exact mul_le_mul_of_nonneg_left (coordinate_le_error _ _ _ _ _) (by positivity)

theorem clean_rounding_failure (S : DNAGenome) (L n : ℕ)
    (hn : 16*S.len^2 ≤ n) :
    eventProb (readLaw S L) n (DirectSpectrumRecovery.roundingBad 0 S L n) ≤
      Real.exp (-(n:ℝ)/(16*(S.len:ℝ)^2)) := by
  have hG : 0 < (S.len:ℝ) := by exact_mod_cast S.len_pos
  have hnpos : 0<n := by
    have hh : 0 < 16*S.len^2 := by have := S.len_pos; positivity
    exact hh.trans_le hn
  have hnR : 16*(S.len:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsqrt : 4*(S.len:ℝ) ≤ Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith
  have hs : 1/Real.sqrt (n:ℝ) ≤ (1/(2*(S.len:ℝ)))/2 := by
    have hpos : 0<Real.sqrt (n:ℝ) := by positivity
    apply (div_le_iff₀ hpos).mpr
    field_simp
    nlinarith
  have h := clean_error_tail S L n (1/(2*(S.len:ℝ))) (by positivity) hnpos hs
  refine (DirectSpectrumRecovery.eventProb_mono _ (circularReadPMF_isPmf S L) n _ _ ?_).trans (h.trans_eq ?_)
  · intro r hr
    obtain ⟨x,hx⟩ := hr
    have hm := hx.trans (clean_rounding_margin S L n hnpos r x)
    apply (div_le_iff₀ (show 0<2*(S.len:ℝ) by positivity)).mpr
    linarith
  · congr 1
    ring

noncomputable def scale (ε : ℝ) : ℝ := (1+2*ε/3)/|signal ε|

theorem abs_inverseBase_sum (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (y : DNA) :
    ∑ x : DNA, |inverseBase ε y x| = 1+2*ε/3 := by
  have ha : 0≤1-ε/3 := by linarith
  have hb : -ε/3≤0 := by linarith
  fin_cases y <;> simp [inverseBase,Fin.sum_univ_succ,abs_of_nonneg ha,abs_of_nonpos hb] <;> ring

theorem abs_inverseRead_sum (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) {L : ℕ} (y : DNARead L) :
    ∑ x : DNARead L, |inverseRead ε y x| = (1+2*ε/3)^L := by
  unfold inverseRead
  simp_rw [Finset.abs_prod]
  calc
    _ = ∏ i : Fin L, ∑ x : DNA, |inverseBase ε (y i) x| :=
      sum_product (fun i x => |inverseBase ε (y i) x|)
    _ = _ := by simp [abs_inverseBase_sum ε h0 h1]

/-- Joint law of the observed word and an absolute-inverse pseudo-read. -/
noncomputable def signedLaw (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (w : DNARead L × DNARead L) : ℝ :=
  noisyLaw ε S L w.1 * (|inverseRead ε w.1 w.2| / (1+2*ε/3)^L)

theorem signedLaw_isPmf (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (S : DNAGenome) (L : ℕ) :
    IsPmf (signedLaw ε S L) := by
  have hp := noisyLaw_isPmf ε h0 h1 S L
  have hb : 0<1+2*ε/3 := by linarith
  refine ⟨fun w => mul_nonneg (hp.1 w.1) (div_nonneg (abs_nonneg _) (pow_nonneg hb.le _)),?_⟩
  unfold signedLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_div,abs_inverseRead_sum ε h0 h1,
    div_self (pow_ne_zero _ (ne_of_gt hb)),mul_one]
  exact hp.2

noncomputable def signedWeight (ε : ℝ) {L : ℕ} (w : DNARead L × DNARead L) : ℝ :=
  (if inverseRead ε w.1 w.2 < 0 then -1 else 1) *
    ((1+2*ε/3)/signal ε)^L

noncomputable def signedVector (ε : ℝ) {L : ℕ} (w : DNARead L × DNARead L)
    (x : DNARead L) : ℝ := signedWeight ε w * oneHot w.2 x

theorem signedWeight_abs (ε : ℝ) {L : ℕ} (h0 : 0≤ε) (w : DNARead L × DNARead L) :
    |signedWeight ε w| = scale ε^L := by
  unfold signedWeight scale
  rw [abs_mul,abs_pow,abs_div,abs_of_nonneg (by linarith : 0≤1+2*ε/3)]
  split <;> simp

theorem scale_pos (ε : ℝ) (h0 : 0≤ε) (hne : ε≠3/4) : 0<scale ε := by
  unfold scale
  apply div_pos (by linarith)
  apply abs_pos.mpr
  unfold signal
  intro he; apply hne; linarith

theorem signed_mean (ε : ℝ) (h0 : 0≤ε) (hne : ε≠3/4)
    (S : DNAGenome) (L : ℕ) (x : DNARead L) :
    ∑ w, signedLaw ε S L w * signedVector ε w x = readLaw S L x := by
  have hd : signal ε≠0 := by unfold signal; intro he; apply hne; linarith
  have hb : 1+2*ε/3≠0 := by linarith
  have he (y z : DNARead L) :
      signedLaw ε S L (y,z) * signedWeight ε (y,z) =
        noisyLaw ε S L y * inverseRead ε y z / signal ε^L := by
    unfold signedLaw signedWeight
    simp only
    rw [div_pow]
    by_cases h : inverseRead ε y z < 0
    · rw [ite_eq_left h,abs_of_neg h]
      field_simp
    · rw [ite_eq_right h,abs_of_nonneg (le_of_not_gt h)]
      field_simp
  unfold signedVector
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_assoc,he,oneHot,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_div]
  change (∑ y, transform ε (readLaw S L) y * inverseRead ε y x) / signal ε^L = _
  rw [reconstruct_coordinate ε hne]
  field_simp

theorem signed_norm_sq (ε : ℝ) (h0 : 0≤ε) {L : ℕ} (w : DNARead L × DNARead L) :
    ‖vector (signedVector ε w)‖^2 = (scale ε^L)^2 := by
  unfold signedVector
  rw [vector_scale,norm_smul,Real.norm_eq_abs,signedWeight_abs ε h0,mul_pow,oneHot_norm_sq,mul_one]

theorem signed_norm (ε : ℝ) (h0 : 0≤ε) (hne : ε≠3/4) {L : ℕ}
    (w : DNARead L × DNARead L) : ‖vector (signedVector ε w)‖ = scale ε^L := by
  have h := signed_norm_sq ε h0 w
  nlinarith [norm_nonneg (vector (signedVector ε w)),pow_nonneg (scale_pos ε h0 hne).le L]

theorem signed_error_tail (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (hne : ε≠3/4)
    (S : DNAGenome) (L n : ℕ) (hn : 0<n)
    (hs : 16*(S.len:ℝ)^2*(scale ε^L)^2 ≤ (n:ℝ)) :
    eventProb (signedLaw ε S L) n
      (fun r => 1/(2*(S.len:ℝ)) ≤ sampleError (signedVector ε) (readLaw S L) n r) ≤
      Real.exp (-(n:ℝ)/(32*(S.len:ℝ)^2*(scale ε^L)^2)) := by
  have hG : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  have hb : 0<scale ε^L := pow_pos (scale_pos ε h0 hne) L
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hsqrt : 4*(S.len:ℝ)*scale ε^L ≤ Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by positivity) hnR.le).mpr
    calc
      _ = 16*(S.len:ℝ)^2*(scale ε^L)^2 := by ring
      _ ≤ _ := hs
  have hmean : scale ε^L/Real.sqrt (n:ℝ) ≤ (1/(2*(S.len:ℝ)))/2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hnR)).mpr
    field_simp
    linarith
  have h := mean_error_tail (signedLaw ε S L) (signedLaw_isPmf ε h0 h1 S L)
    (signedVector ε) (readLaw S L) (signed_mean ε h0 hne S L)
    (scale ε^L) (2*scale ε^L) hb.le (by positivity)
    (fun w => (signed_norm_sq ε h0 w).le)
    (fun x y => by
      have h := norm_sub_le (vector (signedVector ε x)) (vector (signedVector ε y))
      rw [signed_norm ε h0 hne,signed_norm ε h0 hne] at h
      linarith)
    n hn (1/(2*(S.len:ℝ))) (by positivity) hmean
  convert h using 1
  congr 1
  ring

#print axioms clean_rounding_failure
#print axioms signed_mean
#print axioms signed_error_tail

noncomputable def signedEstimate (ε : ℝ) (G L n : ℕ)
    (r : Fin n → DNARead L × DNARead L) (x : DNARead L) : ℝ :=
  (G:ℝ)/(n:ℝ)*∑ i, signedVector ε (r i) x

noncomputable def signedRoundedCount (ε : ℝ) (G L n : ℕ)
    (r : Fin n → DNARead L × DNARead L) (x : DNARead L) : ℤ :=
  ⌊signedEstimate ε G L n r x + 1/2⌋

def signedRoundingBad (ε : ℝ) (S : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L × DNARead L) : Prop :=
  ∃ x, 1/2 ≤ |signedEstimate ε S.len L n r x - (readCount S L x:ℝ)|

theorem signed_good_counts (ε : ℝ) (S : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L × DNARead L) (h : ¬ signedRoundingBad ε S L n r) :
    ∀ x, signedRoundedCount ε S.len L n r x = (readCount S L x:ℤ) := by
  intro x
  have hx : |signedEstimate ε S.len L n r x - (readCount S L x:ℝ)| < 1/2 := by
    by_contra! hh
    exact h ⟨x,hh⟩
  have hh := abs_lt.mp hx
  unfold signedRoundedCount
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith [hh.1,hh.2]

theorem signed_good_spelling (ε : ℝ) (S D : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L × DNARead L) (hi : spectrumFibreCard S L = 1)
    (h : ¬ signedRoundingBad ε S L n r) (hG : D.len = S.len)
    (hD : ∀ x, (readCount D L x:ℤ) = signedRoundedCount ε S.len L n r x) :
    IsRotation D S := by
  apply (KnownLengthIdentifiability.fibre_one_iff S L).mp hi D hG
  funext x
  exact_mod_cast (hD x).trans (signed_good_counts ε S L n r h x)

theorem signed_rounding_failure (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (hne : ε≠3/4)
    (S : DNAGenome) (L n : ℕ) (hn : 0<n)
    (hs : 16*(S.len:ℝ)^2*(scale ε^L)^2 ≤ (n:ℝ)) :
    eventProb (signedLaw ε S L) n (signedRoundingBad ε S L n) ≤
      Real.exp (-(n:ℝ)/(32*(S.len:ℝ)^2*(scale ε^L)^2)) := by
  have hG : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  have hnR : (n:ℝ)≠0 := by exact_mod_cast (ne_of_gt hn)
  refine (DirectSpectrumRecovery.eventProb_mono _ (signedLaw_isPmf ε h0 h1 S L) n _ _ ?_).trans
    (signed_error_tail ε h0 h1 hne S L n hn hs)
  intro r hr
  obtain ⟨x,hx⟩ := hr
  have hm : (readCount S L x:ℝ) = (S.len:ℝ)*readLaw S L x := by
    unfold readLaw
    rw [circularReadPMF_eq_count]
    field_simp [ne_of_gt hG]
    rfl
  have he : signedEstimate ε S.len L n r x - (readCount S L x:ℝ) =
      (S.len:ℝ)*((1/(n:ℝ))*∑ i, (signedVector ε (r i) x-readLaw S L x)) := by
    unfold signedEstimate
    rw [hm]
    simp_rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he,abs_mul,abs_of_pos hG] at hx
  have hc := coordinate_le_error (signedVector ε) (readLaw S L) n r x
  apply (div_le_iff₀ (by positivity : 0<2*(S.len:ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hc hG.le]

#print axioms signed_rounding_failure
#print axioms signed_good_spelling

end AssemblyP1.SparseAssemblyRecovery

