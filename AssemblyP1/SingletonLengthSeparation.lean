import AssemblyP1.SingletonBESTDegree
import AssemblyP1.NoisyRecovery
import AssemblyP1.PrimitiveP2UniformSeparation

/-! Length identifiability and quantitative separation on the full primitive
singleton-fibre class. No genome-length input or nonbranching hypothesis. -/
namespace AssemblyP1.SingletonLengthSeparation
open SourceFaithfulIs ResearchQuestions ResearchStatistics ResearchPopulation
open ExactReadLikelihood GenomeSpectrumFibre FiniteReadRecoveryGenome
open PrimitiveP2UniformSeparation NoisyRecovery FiniteReadRecovery NoisyReadModel
open scoped Classical BigOperators

private theorem law_count (S : DNAGenome) (L : ℕ) (w : DNARead L) :
    readLaw S L w = (readCount S L w : ℝ) / S.len :=
  circularReadPMF_eq_count S L w

private theorem len_pos (S : DNAGenome) : (0:ℝ) < S.len := by
  exact_mod_cast S.len_pos

theorem positive_mass_lower (S : DNAGenome) (L : ℕ) (w : DNARead L)
    (hw : 0 < readLaw S L w) : 1/(S.len:ℝ) ≤ readLaw S L w := by
  rw [law_count] at hw ⊢
  have hc : (0:ℝ) < readCount S L w := (div_pos_iff.mp hw).resolve_right
    (fun h => not_lt_of_ge (len_pos S).le h.2) |>.1
  have hn : 0 < readCount S L w := by exact_mod_cast hc
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (len_pos S).le

/-- The minimum positive probability of the clean read law is the reciprocal
of the genome length, even for branching singleton spectra. -/
theorem minimum_positive_mass (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L = 1) :
    (∃ w : DNARead L, 0 < readLaw S L w ∧ readLaw S L w = 1/(S.len:ℝ)) ∧
    ∀ w : DNARead L, 0 < readLaw S L w → 1/(S.len:ℝ) ≤ readLaw S L w := by
  obtain ⟨w, hw⟩ := SingletonBESTDegree.exists_count_one S L hL hp hf
  have he : readLaw S L w = 1/(S.len:ℝ) := by rw [law_count, hw, Nat.cast_one]
  exact ⟨⟨w, he ▸ one_div_pos.mpr (len_pos S), he⟩, positive_mass_lower S L⟩

/-- Equal population read laws identify the unknown length and spelling
(up to rotation) on the full promise class. -/
theorem equal_law_rotation (S D : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hpS : S.IsPrimitive) (hfS : spectrumFibreCard S L = 1)
    (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L = 1)
    (he : readLaw D L = readLaw S L) : IsRotation D S := by
  obtain ⟨⟨w, hw, hwe⟩, hS⟩ := minimum_positive_mass S L hL hpS hfS
  obtain ⟨⟨v, hv, hve⟩, hD⟩ := minimum_positive_mass D L hL hpD hfD
  rw [he] at hv hve
  have ha := hS v hv
  rw [hve] at ha
  have hb := hD w (by rw [he]; exact hw)
  rw [he,hwe] at hb
  have hDS : D.len = S.len := by
    have h1 := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (len_pos S) (len_pos D)).mp ha
    have h2 := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (len_pos D) (len_pos S)).mp hb
    exact_mod_cast le_antisymm h1 h2
  exact (KnownLengthIdentifiability.fibre_one_iff_law S L).mp hfS D hDS he

/-- A uniform noisy separation bound with no known-length restriction. -/
theorem noisy_pair_separation (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S D : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hpS : S.IsPrimitive) (hfS : spectrumFibreCard S L = 1)
    (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L = 1)
    (hr : ¬ IsRotation D S) :
    (signal ε ^ L)^2 / (2*((S.len:ℝ)*(D.len:ℝ))^2) ≤
      1 - hellinger (noisyLaw ε S L) (noisyLaw ε D L) := by
  have hd : readLaw S L ≠ readLaw D L := fun he =>
    hr (equal_law_rotation S D L hL hpS hfS hpD hfD he.symm)
  obtain ⟨w, hw⟩ := readLaw_separation S D L hd
  change 1/((S.len:ℝ)*(D.len:ℝ)) ≤ |readLaw S L w - readLaw D L w| at hw
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/((S.len:ℝ)*(D.len:ℝ))) hw 2
  rw [div_pow, one_pow, sq_abs] at hsq
  have hh := coordinate_gap_bound ε h0 h1 hne (by omega : 0 < L)
    (readLaw S L) (readLaw D L) (circularReadPMF_isPmf S L)
    (circularReadPMF_isPmf D L) w
  rw [mul_pow] at hh
  have hmul := (mul_le_mul_of_nonneg_left hsq (sq_nonneg (signal ε ^ L))).trans hh
  rw [mul_one_div] at hmul
  change _ ≤ 1 - hellinger (transform ε (readLaw S L)) (transform ε (readLaw D L))
  rw [show (signal ε ^ L)^2 / (2*((S.len:ℝ)*(D.len:ℝ))^2) =
    (signal ε ^ L)^2 / ((S.len:ℝ)*(D.len:ℝ))^2 / 2 by ring]
  linarith

theorem length_gap_le_sqrt_gap {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) :
    (h - g) ^ 2 / (8 * h ^ 3) ≤
      (1 / 2) * (1 / Real.sqrt g - 1 / Real.sqrt h) ^ 2 := by
  have hh : 0 < h := lt_of_lt_of_le hg hgh
  have ha : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hb : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hga : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  have hhb : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hab : Real.sqrt g ≤ Real.sqrt h := Real.sqrt_le_sqrt hgh
  have hsum_le : Real.sqrt g + Real.sqrt h ≤ 2 * Real.sqrt h := by linarith
  have hsum_pos : 0 < Real.sqrt g + Real.sqrt h := by positivity
  have hsum_sq : (Real.sqrt g + Real.sqrt h) ^ 2 ≤ 4 * h := by
    have h1 : (Real.sqrt g + Real.sqrt h) ^ 2 ≤ (2 * Real.sqrt h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    have h2 : (2 * Real.sqrt h) ^ 2 = 4 * h := by rw [mul_pow, hhb]; ring
    linarith
  have hdiff : (Real.sqrt h - Real.sqrt g) * (Real.sqrt g + Real.sqrt h)
      = h - g := by nlinarith [hga, hhb]
  have hsq : (Real.sqrt h - Real.sqrt g) ^ 2 * (Real.sqrt g + Real.sqrt h) ^ 2
      = (h - g) ^ 2 := by
    rw [← mul_pow, hdiff]
  have hstep : 1 / Real.sqrt g - 1 / Real.sqrt h
      = (Real.sqrt h - Real.sqrt g) / (Real.sqrt g * Real.sqrt h) := by
    field_simp
  have hsqrt_sq : (1 / Real.sqrt g - 1 / Real.sqrt h) ^ 2
      = (Real.sqrt h - Real.sqrt g) ^ 2 / (g * h) := by
    rw [hstep, div_pow, mul_pow, hga, hhb]
  have hkey' : (1 / Real.sqrt g - 1 / Real.sqrt h) ^ 2
      * (g * h * (Real.sqrt g + Real.sqrt h) ^ 2) = (h - g) ^ 2 := by
    rw [hsqrt_sq]
    field_simp
    exact hsq
  have hkey : (1 / Real.sqrt g - 1 / Real.sqrt h) ^ 2
      = (h - g) ^ 2 / (g * h * (Real.sqrt g + Real.sqrt h) ^ 2) := by
    rw [eq_div_iff (by positivity)]
    exact hkey'
  have hden : g * h * (Real.sqrt g + Real.sqrt h) ^ 2 ≤ 4 * h ^ 3 := by
    have h1 : g * h * (Real.sqrt g + Real.sqrt h) ^ 2 ≤ g * h * (4 * h) :=
      mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    have h2 : g * h ^ 2 ≤ h * h ^ 2 := by
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith [hgh]
    nlinarith [h1, h2]
  rw [hkey]
  have hYZ : (h - g) ^ 2 / (4 * h ^ 3)
      ≤ (h - g) ^ 2 / (g * h * (Real.sqrt g + Real.sqrt h) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (h - g)]
  have hhalf := mul_le_mul_of_nonneg_left hYZ (by norm_num : (0:ℝ) ≤ 1 / 2)
  have heq : (h - g) ^ 2 / (8 * h ^ 3) = (1 / 2) * ((h - g) ^ 2 / (4 * h ^ 3)) := by
    ring
  rw [heq]
  exact hhalf

/-- The contribution of any read to squared Hellinger distance. -/
private theorem coordinate_hellinger {W : Type} [Fintype W] (p q : W → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (w : W) :
    (1/2:ℝ) * (Real.sqrt (p w) - Real.sqrt (q w))^2 ≤ 1-hellinger p q := by
  have hi := hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  have hs := Finset.single_le_sum (f := fun v => (Real.sqrt (p v)-Real.sqrt (q v))^2)
    (fun v _ => sq_nonneg _) (Finset.mem_univ w)
  linarith

/-- At different lengths, the count-one read of the longer genome yields
the cubic clean separation. No shared-support hypothesis is necessary. -/
theorem clean_different_length_gap (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L = 1)
    (hlt : S.len < D.len) :
    ((D.len:ℝ)-(S.len:ℝ))^2/(8*(D.len:ℝ)^3) ≤
      1-hellinger (readLaw S L) (readLaw D L) := by
  obtain ⟨⟨w, _, he⟩, _⟩ := minimum_positive_mass D L hL hpD hfD
  have h := coordinate_hellinger (readLaw S L) (readLaw D L)
    (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L) w
  rw [he] at h
  have hle : (S.len:ℝ) ≤ D.len := by exact_mod_cast hlt.le
  by_cases hz : readLaw S L w = 0
  · rw [hz, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (by positivity)] at h
    have hdiff : ((D.len:ℝ)-(S.len:ℝ))^2 ≤ (D.len:ℝ)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith [len_pos S]) 2
    calc
      _ ≤ (D.len:ℝ)^2/(8*(D.len:ℝ)^3) :=
        div_le_div_of_nonneg_right hdiff (by positivity)
      _ = 1/(8*(D.len:ℝ)) := by field_simp
      _ ≤ (1/2:ℝ)*(1/(D.len:ℝ)) := by
        have := one_div_pos.mpr (len_pos D)
        linarith [show 1/(8*(D.len:ℝ)) = (1/8:ℝ)*(1/(D.len:ℝ)) by ring]
      _ ≤ _ := h
  · have hpos : 0 < readLaw S L w :=
      lt_of_le_of_ne ((circularReadPMF_isPmf S L).1 w) (Ne.symm hz)
    have hp := positive_mass_lower S L w hpos
    have hq := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (len_pos D) (len_pos S)).mpr hle
    have hs := Real.sqrt_le_sqrt hp
    have ht := Real.sqrt_le_sqrt hq
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ht)
      (sub_le_sub_right hs (Real.sqrt (1/(D.len:ℝ)))) 2
    have hn := length_gap_le_sqrt_gap (len_pos S) hle
    simp only [one_div] at hn hsq h; rw [← Real.sqrt_inv, ← Real.sqrt_inv] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)).trans h)

/-- Uniform clean separation at a fixed length ceiling, on the full class. -/
theorem clean_ceiling_gap (S D : DNAGenome) (L B : ℕ) (hL : 2 ≤ L)
    (hpS : S.IsPrimitive) (hfS : spectrumFibreCard S L = 1)
    (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L = 1)
    (hS : S.len ≤ B) (hD : D.len ≤ B) (hr : ¬ IsRotation D S) :
    1/(8*(B:ℝ)^3) ≤ 1-hellinger (readLaw S L) (readLaw D L) := by
  have hB : (0:ℝ) < B := lt_of_lt_of_le (len_pos S) (by exact_mod_cast hS)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := S.len_pos; omega)
  have hd : readLaw S L ≠ readLaw D L := fun he =>
    hr (equal_law_rotation S D L hL hpS hfS hpD hfD he.symm)
  rcases lt_trichotomy S.len D.len with hlt | he | hgt
  · have hh := clean_different_length_gap S D L hL hpD hfD hlt
    have hdiff : (1:ℝ) ≤ (D.len:ℝ)-(S.len:ℝ) := by
      have : S.len+1 ≤ D.len := by omega
      exact_mod_cast (show (1:ℝ) ≤ (D.len:ℝ)-(S.len:ℝ) by
        have h : (S.len:ℝ)+1 ≤ D.len := by exact_mod_cast this
        linarith)
    have hsq : (1:ℝ) ≤ ((D.len:ℝ)-(S.len:ℝ))^2 := by
      nlinarith [sq_nonneg ((D.len:ℝ)-(S.len:ℝ)-1)]
    calc
      _ ≤ 1/(8*(D.len:ℝ)^3) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by have := len_pos D; positivity)
        gcongr
      _ ≤ _ := (div_le_div_of_nonneg_right hsq (by positivity)).trans hh
  · obtain ⟨w, hw⟩ := clean_coordinate_separation S D L he.symm hd
    have hs : (1/(S.len:ℝ))^2 ≤ |readLaw S L w-readLaw D L w|^2 := by
      rw [div_pow,one_pow,sq_abs]
      exact hw
    have ha : 1/(S.len:ℝ) ≤ |readLaw S L w-readLaw D L w| :=
      le_of_sq_le_sq hs (abs_nonneg _)
    have hh := one_sub_hellinger_ge_of_gap (readLaw S L) (readLaw D L)
      (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L)
      (S.len:ℝ) 1 (len_pos S) (by norm_num) w (by simpa using ha)
    rw [mul_one] at hh
    calc
      _ ≤ 1/(8*(S.len:ℝ)^2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by have := len_pos S; positivity)
        have hSB : (S.len:ℝ) ≤ B := by exact_mod_cast hS
        have hpow : (S.len:ℝ)^2 ≤ (B:ℝ)^2 := by gcongr
        have hpow' : (B:ℝ)^2 ≤ (B:ℝ)^3 := by
          nlinarith [mul_nonneg (sq_nonneg (B:ℝ)) (sub_nonneg.mpr hB1)]
        linarith
      _ ≤ _ := hh
  · have hh := clean_different_length_gap D S L hL hpS hfS hgt
    have h : hellinger (readLaw D L) (readLaw S L) =
        hellinger (readLaw S L) (readLaw D L) := by
      unfold hellinger
      simp only [mul_comm]
    rw [h] at hh
    have hdiff : (1:ℝ) ≤ (S.len:ℝ)-(D.len:ℝ) := by
      have : D.len+1 ≤ S.len := by omega
      have h : (D.len:ℝ)+1 ≤ S.len := by exact_mod_cast this
      linarith
    have hsq : (1:ℝ) ≤ ((S.len:ℝ)-(D.len:ℝ))^2 := by
      nlinarith [sq_nonneg ((S.len:ℝ)-(D.len:ℝ)-1)]
    calc
      _ ≤ 1/(8*(S.len:ℝ)^3) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by have := len_pos S; positivity)
        gcongr
      _ ≤ _ := (div_le_div_of_nonneg_right hsq (by positivity)).trans hh

/-- Uniform quartic noisy separation at a fixed genome-length ceiling. -/
theorem noisy_ceiling_gap (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S D : DNAGenome) (L B : ℕ) (hL : 2 ≤ L)
    (hpS : S.IsPrimitive) (hfS : spectrumFibreCard S L = 1)
    (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L = 1)
    (hS : S.len ≤ B) (hD : D.len ≤ B) (hr : ¬ IsRotation D S) :
    (signal ε ^ L)^2/(2*(B:ℝ)^4) ≤
      1-hellinger (noisyLaw ε S L) (noisyLaw ε D L) := by
  have hh := noisy_pair_separation ε h0 h1 hne S D L hL hpS hfS hpD hfD hr
  apply le_trans _ hh
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by have := len_pos S; have := len_pos D; positivity)
  have hSB : (S.len:ℝ) ≤ B := by exact_mod_cast hS
  have hDB : (D.len:ℝ) ≤ B := by exact_mod_cast hD
  have hab : (S.len:ℝ)*(D.len:ℝ) ≤ (B:ℝ)^2 := by rw [pow_two]; gcongr
  have hab2 := pow_le_pow_left₀ (by positivity : 0 ≤ (S.len:ℝ)*(D.len:ℝ)) hab 2
  rw [← pow_mul] at hab2
  norm_num at hab2
  linarith

/-- A Hellinger gap gives a finite-read likelihood comparison guarantee. -/
theorem pairwise_exp_of_gap {W : Type} [Fintype W] (p q : W → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (t : ℝ) (ht : t ≤ 1-hellinger p q)
    (n : ℕ) :
    eventProb p n (fun x => tupleLikelihood q n x ≥ tupleLikelihood p n x)
      ≤ Real.exp (-(n:ℝ)*t) := by
  have hρ : hellinger p q ≤ 1-t := by linarith
  have hnn := hellinger_nonneg p q
  have hbase := hρ.trans (Real.one_sub_le_exp_neg t)
  calc
    _ ≤ (hellinger p q)^n := eventProb_pairwise p q n hp hq
    _ ≤ Real.exp (-t)^n := pow_le_pow_left₀ hnn hbase n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

#print axioms pairwise_exp_of_gap
#print axioms clean_ceiling_gap
#print axioms noisy_ceiling_gap
#print axioms clean_different_length_gap
#print axioms minimum_positive_mass
#print axioms equal_law_rotation
#print axioms noisy_pair_separation

/-- Far longer same-support competitors are separated at the stronger
linear-inverse scale. Unlike a false uniform unknown-length gap, this
uses the exact support restriction of the clean estimator. -/
theorem clean_far_same_support_gap (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L=1)
    (hfar : 2*S.len ≤ D.len)
    (hsupp : ∀ w, 0 < readLaw D L w → 0 < readLaw S L w) :
    1/(32*(S.len:ℝ)) ≤ 1-hellinger (readLaw S L) (readLaw D L) := by
  obtain ⟨⟨w,hw,he⟩,_⟩ := minimum_positive_mass D L hL hpD hfD
  have hps := positive_mass_lower S L w (hsupp w hw)
  have hs := Real.sqrt_le_sqrt hps
  have hfarR : (2:ℝ)*(S.len:ℝ) ≤ D.len := by exact_mod_cast hfar
  have hb : 1/(D.len:ℝ) ≤ (1/2:ℝ)*(1/(S.len:ℝ)) := by
    rw [show (1/2:ℝ)*(1/(S.len:ℝ))=1/(2*(S.len:ℝ)) by ring]
    exact (div_le_div_iff_of_pos_left (by norm_num) (len_pos D)
      (mul_pos (by norm_num) (len_pos S))).mpr hfarR
  let a := Real.sqrt (1/(S.len:ℝ))
  let b := Real.sqrt (1/(D.len:ℝ))
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=1/(S.len:ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : b^2=1/(D.len:ℝ) := Real.sq_sqrt (by positivity)
  have hab : b≤(3/4:ℝ)*a := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [show (0:ℝ)≤1/(S.len:ℝ) by positivity]
  have hd : (1/4:ℝ)*a ≤ Real.sqrt (readLaw S L w)-b := by
    change a≤Real.sqrt (readLaw S L w) at hs
    linarith
  have hsq := pow_le_pow_left₀ (show (0:ℝ)≤(1/4:ℝ)*a by positivity) hd 2
  have hh := coordinate_hellinger (readLaw S L) (readLaw D L)
    (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L) w
  rw [he] at hh
  change (1/2:ℝ)*(Real.sqrt (readLaw S L w)-b)^2≤_ at hh
  have harg : (1/2:ℝ)*((1/4:ℝ)*a)^2=1/(32*(S.len:ℝ)) := by
    rw [mul_pow,ha2]
    ring
  rw [← harg]
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans hh

/-- The clean promise class with the truth's support admits a uniform
cubic separation against competitors of arbitrary genome length.
Only the truth length is bounded. -/
theorem clean_same_support_gap (S D : DNAGenome) (L B : ℕ) (hL : 2≤L)
    (hpS : S.IsPrimitive) (hfS : spectrumFibreCard S L=1)
    (hpD : D.IsPrimitive) (hfD : spectrumFibreCard D L=1)
    (hS : S.len≤B) (hr : ¬IsRotation D S)
    (hsupp : ∀ w, 0<readLaw D L w → 0<readLaw S L w) :
    1/(64*(B:ℝ)^3) ≤ 1-hellinger (readLaw S L) (readLaw D L) := by
  by_cases hb : D.len≤2*B
  · have h := clean_ceiling_gap S D L (2*B) hL hpS hfS hpD hfD (by omega) hb hr
    push_cast at h
    convert h using 1
    ring
  · have hfar : 2*S.len≤D.len := by omega
    have hh := clean_far_same_support_gap S D L hL hpD hfD hfar hsupp
    have hBR : (S.len:ℝ)≤B := by exact_mod_cast hS
    have hB1 : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by have := S.len_pos; omega)
    have hBpos : (0:ℝ)<B := lt_of_lt_of_le (len_pos S) hBR
    apply le_trans _ hh
    apply div_le_div_of_nonneg_left (by norm_num) (by have := len_pos S; positivity)
    have hB2 : (B:ℝ)≤(B:ℝ)^2 := by nlinarith
    have hB3 : (B:ℝ)^2≤(B:ℝ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (B:ℝ)) (sub_nonneg.mpr hB1)]
    linarith

#print axioms clean_far_same_support_gap
#print axioms clean_same_support_gap

end AssemblyP1.SingletonLengthSeparation
