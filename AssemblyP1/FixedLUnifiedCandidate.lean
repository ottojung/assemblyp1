import AssemblyP1.SingletonLengthSeparation

/-!
# Fixed-L unified estimator: deterministic candidate inclusion, length
interval, and count rounding

This module formalizes the deterministic part of Section 3 of
`docs/research/fixed-L-unified-estimator-506.md` for the actual primitive
singleton-spectrum DNA class `C(B,L)`.  No genome length is supplied to the
estimator, and no runtime claim is made here.

Given a truth `S` with `2 ≤ L`, `S` primitive and `spectrumFibreCard S L = 1`,
and any estimated read histogram `phat` within sup-norm error `η` of the true
read law, with `η ≤ 1/(10*G)` where `G = S.len`:

* the threshold set `{w | 2η < phat w}` is exactly the true positive support;
* the minimum estimated mass `m` on that support satisfies
  `G ∈ [9/(10m), 11/(10m)]`;
* every `h` in that interval is `< 2G`;
* at `h = G`, nearest-integer rounding of `G * phat` recovers the true read
  counts coordinatewise, and their total is `G`.

The only research input is `SingletonLengthSeparation.minimum_positive_mass`,
which supplies `min_{p_w > 0} p_w = 1/G` on this class.
-/

namespace AssemblyP1.FixedLUnifiedCandidate

open SourceFaithfulIs ResearchQuestions ResearchStatistics ResearchPopulation
open ExactReadLikelihood GenomeSpectrumFibre FiniteReadRecoveryGenome
open PrimitiveP2UniformSeparation NoisyRecovery FiniteReadRecovery NoisyReadModel
open SingletonLengthSeparation
open scoped Classical BigOperators

variable {L : ℕ}

/-- The true positive support of the length-`L` read law. -/
noncomputable def support (S : DNAGenome) (L : ℕ) : Finset (DNARead L) :=
  Finset.univ.filter (fun w => 0 < readLaw S L w)

@[simp] theorem mem_support {S : DNAGenome} {w : DNARead L} :
    w ∈ support S L ↔ 0 < readLaw S L w := by
  simp [support]

/-- Threshold support `{w | t < phat w}` used by the estimator.  The noisy
branch takes `t = 2u`; the clean branch takes `t = 0`. -/
noncomputable def thresholdSupport (t : ℝ) (phat : DNARead L → ℝ) :
    Finset (DNARead L) :=
  Finset.univ.filter (fun w => t < phat w)

@[simp] theorem mem_thresholdSupport {t : ℝ} {phat : DNARead L → ℝ}
    {w : DNARead L} : w ∈ thresholdSupport t phat ↔ t < phat w := by
  simp [thresholdSupport]

/-- Minimum of a real function over a nonempty finite set. -/
noncomputable def minMass (E : Finset (DNARead L)) (hE : E.Nonempty)
    (f : DNARead L → ℝ) : ℝ :=
  (E.image f).min' (hE.image f)

/-- The length interval proposed from the minimum estimated mass. -/
def LengthInterval (m h : ℝ) : Prop :=
  9/(10*m) ≤ h ∧ h ≤ 11/(10*m)

/-- The rounded candidate spectrum at candidate length `h`. -/
noncomputable def roundedSpectrum (h : ℝ) (phat : DNARead L → ℝ) :
    DNARead L → ℤ :=
  fun w => round (h * phat w)

/-! ## Support and total count -/

theorem support_nonempty (S : DNAGenome) (L : ℕ) : (support S L).Nonempty := by
  by_contra h
  have hz : ∑ w : DNARead L, readLaw S L w = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    have hw : ¬ 0 < readLaw S L w := by
      intro hpos
      exact h ⟨w, mem_support.mpr hpos⟩
    exact le_antisymm (le_of_not_gt hw) ((circularReadPMF_isPmf S L).1 w)
  have h1 : ∑ w : DNARead L, readLaw S L w = 1 :=
    (circularReadPMF_isPmf S L).2
  linarith

/-- The read multiplicities of a circular genome sum to its length. -/
theorem sum_readCount (S : DNAGenome) (L : ℕ) :
    ∑ w : DNARead L, readCount S L w = S.len := by
  have hsum : ∑ w : DNARead L, readLaw S L w = 1 :=
    (circularReadPMF_isPmf S L).2
  have h2 : ∑ w : DNARead L, (readCount S L w : ℝ) / (S.len:ℝ) = 1 := by
    simpa [readLaw, circularReadPMF_eq_count, readCount] using hsum
  rw [← Finset.sum_div] at h2
  have hG : (S.len:ℝ) ≠ 0 := by exact_mod_cast S.len_pos.ne'
  have h3 : (∑ w : DNARead L, (readCount S L w : ℝ)) = (S.len:ℝ) :=
    (div_eq_one_iff_eq hG).mp h2
  exact_mod_cast h3

/-! ## Minimum of a finite set -/

theorem minMass_le {E : Finset (DNARead L)} {hE : E.Nonempty}
    {f : DNARead L → ℝ} {w : DNARead L} (hw : w ∈ E) :
    minMass E hE f ≤ f w := by
  unfold minMass
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)

theorem exists_minMass {E : Finset (DNARead L)} {hE : E.Nonempty}
    {f : DNARead L → ℝ} : ∃ w ∈ E, f w = minMass E hE f := by
  unfold minMass
  obtain ⟨x, hx, hxw⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (E.image f) (hE.image f))
  exact ⟨x, hx, hxw⟩

/-- The minimum is independent of the particular nonemptiness proof. -/
theorem minMass_congr {E E' : Finset (DNARead L)} (h : E = E')
    (hE : E.Nonempty) (hE' : E'.Nonempty) (f : DNARead L → ℝ) :
    minMass E hE f = minMass E' hE' f := by
  subst h
  rfl

/-- Taking a minimum over a nonempty finite set is 1-Lipschitz in sup norm. -/
theorem abs_minMass_sub_le (E : Finset (DNARead L)) (hE : E.Nonempty)
    (f g : DNARead L → ℝ) {η : ℝ}
    (h : ∀ w ∈ E, |f w - g w| ≤ η) :
    |minMass E hE f - minMass E hE g| ≤ η := by
  obtain ⟨wf, hwf, hfw⟩ := exists_minMass (E := E) (hE := hE) (f := f)
  obtain ⟨wg, hwg, hgw⟩ := exists_minMass (E := E) (hE := hE) (f := g)
  have h1 : minMass E hE g ≤ g wf := minMass_le hwf
  have h2 : minMass E hE f ≤ f wg := minMass_le hwg
  have h3 := abs_le.mp (h wf hwf)
  have h4 := abs_le.mp (h wg hwg)
  rw [abs_le]
  constructor <;> linarith

/-- On the primitive singleton class the minimum positive read mass is
`1/G`.  This is the deterministic research input of the certificate. -/
theorem minMass_readLaw_eq_inv_len (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) :
    minMass (support S L) (support_nonempty S L) (readLaw S L) =
      1/(S.len:ℝ) := by
  obtain ⟨⟨w0, hw0pos, hw0eq⟩, hlow⟩ :=
    minimum_positive_mass S L hL hp hf
  apply le_antisymm
  · calc minMass (support S L) (support_nonempty S L) (readLaw S L)
        ≤ readLaw S L w0 := minMass_le (mem_support.mpr hw0pos)
      _ = 1/(S.len:ℝ) := hw0eq
  · unfold minMass
    apply Finset.le_min'
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact hlow w (mem_support.mp hw)

/-- The minimum estimated mass is within `η` of `1/G`. -/
theorem abs_minMass_phat_sub_inv_len_le (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ} (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    |minMass (support S L) (support_nonempty S L) phat - 1/(S.len:ℝ)| ≤ η := by
  have h := abs_minMass_sub_le (support S L) (support_nonempty S L) phat
    (readLaw S L) (fun w _ => hclose w)
  rwa [minMass_readLaw_eq_inv_len S L hL hp hf] at h

/-! ## Threshold support recovery -/

/-- General threshold inclusion/exclusion lemma.  Positive truth coordinates
survive because their mass is at least `1/G`; zero coordinates are excluded
by `hzero`. -/
theorem thresholdSupport_eq_support_of (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η t : ℝ} (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η)
    (hzero : ∀ w, readLaw S L w = 0 → phat w ≤ t)
    (hsep : t + η < 1/(S.len:ℝ)) :
    thresholdSupport t phat = support S L := by
  ext w
  rw [mem_thresholdSupport, mem_support]
  constructor
  · intro hw
    have hne : readLaw S L w ≠ 0 := by
      intro h0
      have := hzero w h0
      linarith
    exact lt_of_le_of_ne ((circularReadPMF_isPmf S L).1 w) (Ne.symm hne)
  · intro hw
    have hlow : 1/(S.len:ℝ) ≤ readLaw S L w :=
      (minimum_positive_mass S L hL hp hf).2 w hw
    have := abs_le.mp (hclose w)
    linarith

/-- Noisy threshold `2u`: with `u ≤ 1/(10G)`, the candidate support is
exactly the true support. -/
theorem thresholdSupport_two_mul_eq_support (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    thresholdSupport (2*η) phat = support S L := by
  have hG : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  apply thresholdSupport_eq_support_of S L hL hp hf phat hclose
  · intro w hw
    have h := abs_le.mp (hclose w)
    rw [hw] at h
    simp only [sub_zero] at h
    linarith [h.2]
  · have h3 : 3*η < 1/(S.len:ℝ) := by
      have hle : 3*η ≤ 3*(1/(10*(S.len:ℝ))) := by linarith
      have hlt : 3*(1/(10*(S.len:ℝ))) < 1/(S.len:ℝ) := by
        rw [show 3*(1/(10*(S.len:ℝ))) = 3/(10*(S.len:ℝ)) by ring]
        rw [div_lt_div_iff₀ (by nlinarith) hG]
        nlinarith
      linarith
    linarith

/-- Clean threshold `0`, assuming no zero-probability read has positive
estimated mass.  This is the deterministic content of "no zero coordinate is
observed" for an empirical histogram. -/
theorem thresholdSupport_zero_eq_support (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ}
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η)
    (hno : ∀ w, readLaw S L w = 0 → phat w = 0) :
    thresholdSupport 0 phat = support S L := by
  have hG : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  apply thresholdSupport_eq_support_of S L hL hp hf phat hclose
  · intro w hw
    rw [hno w hw]
  · have hlt : η < 1/(S.len:ℝ) := by
      have hlt10 : 1/(10*(S.len:ℝ)) < 1/(S.len:ℝ) := by
        rw [div_lt_div_iff₀ (show (0:ℝ) < 10*(S.len:ℝ) by nlinarith) hG]
        nlinarith
      exact lt_of_le_of_lt hη hlt10
    simpa using hlt

/-! ## Length interval -/

theorem lengthInterval_of_abs_sub_le {G m η : ℝ} (hG : 0 < G)
    (hm : |m - 1/G| ≤ η) (hη : η ≤ 1/(10*G)) :
    LengthInterval m G := by
  have hm' := abs_le.mp hm
  have hlow : 9/(10*G) ≤ m := by
    have h9 : 1/G - 1/(10*G) = 9/(10*G) := by field_simp; ring
    linarith [hm'.1, hη, h9]
  have hhigh : m ≤ 11/(10*G) := by
    have h11 : 1/G + 1/(10*G) = 11/(10*G) := by field_simp; ring
    linarith [hm'.2, hη, h11]
  have hmpos : 0 < m := lt_of_lt_of_le (div_pos (by norm_num) (by nlinarith)) hlow
  have h9m : 9 ≤ 10*m*G := by
    have := (div_le_iff₀ (show (0:ℝ) < 10*G by nlinarith)).mp hlow
    linarith
  have h11m : 10*m*G ≤ 11 := by
    have := (le_div_iff₀ (show (0:ℝ) < 10*G by nlinarith)).mp hhigh
    linarith
  constructor
  · rw [div_le_iff₀ (show (0:ℝ) < 10*m by nlinarith)]
    nlinarith
  · rw [le_div_iff₀ (show (0:ℝ) < 10*m by nlinarith)]
    nlinarith

/-- The recovered candidate set yields the proposed length interval for the
true genome length. -/
theorem lengthInterval_minMass (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ}
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    LengthInterval (minMass (support S L) (support_nonempty S L) phat)
      (S.len:ℝ) :=
  lengthInterval_of_abs_sub_le (by exact_mod_cast S.len_pos)
    (abs_minMass_phat_sub_inv_len_le S L hL hp hf phat hclose) hη

/-- The same interval, computed from the threshold-recovered candidate set. -/
theorem lengthInterval_thresholdSupport (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η)
    (hne : (thresholdSupport (2*η) phat).Nonempty) :
    LengthInterval (minMass (thresholdSupport (2*η) phat) hne phat)
      (S.len:ℝ) := by
  rw [minMass_congr
    (thresholdSupport_two_mul_eq_support S L hL hp hf hη0 hη phat hclose)
    hne (support_nonempty S L) phat]
  exact lengthInterval_minMass S L hL hp hf hη phat hclose

/-- Any proposed candidate length in the interval is below `2G`. -/
theorem candidate_length_lt_two_genome {G m h : ℝ} (hG : 0 < G)
    (hm : 9/(10*G) ≤ m) (hh : LengthInterval m h) : h < 2*G := by
  have hmpos : 0 < m := lt_of_lt_of_le (div_pos (by norm_num) (by nlinarith)) hm
  by_contra hge
  push Not at hge
  have h1 : 2*G ≤ 11/(10*m) := le_trans hge hh.2
  have h2 : 2*G*(10*m) ≤ 11 :=
    (le_div_iff₀ (show (0:ℝ) < 10*m by nlinarith)).mp h1
  have h3 : 9 ≤ m*(10*G) :=
    (div_le_iff₀ (show (0:ℝ) < 10*G by nlinarith)).mp hm
  nlinarith

/-- The interval itself gives the lower bound on `m` needed by the cap. -/
theorem nine_tenths_inv_le_of_interval {G m : ℝ} (hG : 0 < G) (hmpos : 0 < m)
    (hh : LengthInterval m G) : 9/(10*G) ≤ m := by
  have h := hh.1
  rw [div_le_iff₀ (show (0:ℝ) < 10*m by nlinarith)] at h
  rw [div_le_iff₀ (show (0:ℝ) < 10*G by nlinarith)]
  nlinarith

/-! ## Count rounding at the true length -/

/-- At `h = G`, nearest-integer rounding of `G * phat` is exactly the true
integer read spectrum.  In particular coordinates outside the support round
to zero. -/
theorem round_count_exact (S : DNAGenome) (L : ℕ) {η : ℝ}
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) (w : DNARead L) :
    round ((S.len:ℝ) * phat w) = (readCount S L w : ℤ) := by
  have hG : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  have hpw : (S.len:ℝ) * readLaw S L w = (readCount S L w : ℝ) := by
    rw [show readLaw S L w = circularReadPMF S L w from rfl]
    rw [circularReadPMF_eq_count]
    field_simp
    rfl
  have hbound : |(S.len:ℝ) * phat w - (readCount S L w : ℝ)| ≤ 1/10 := by
    rw [← hpw, ← mul_sub, abs_mul, abs_of_nonneg hG.le]
    calc (S.len:ℝ) * |phat w - readLaw S L w|
        ≤ (S.len:ℝ) * η := mul_le_mul_of_nonneg_left (hclose w) hG.le
      _ ≤ (S.len:ℝ) * (1/(10*(S.len:ℝ))) :=
          mul_le_mul_of_nonneg_left hη hG.le
      _ = 1/10 := by field_simp
  rw [round_eq_iff, Set.mem_Ico]
  constructor
  · push_cast
    have := (abs_le.mp hbound).1
    linarith
  · push_cast
    have := (abs_le.mp hbound).2
    linarith

theorem roundedSpectrum_eq_readCount (S : DNAGenome) (L : ℕ) {η : ℝ}
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    roundedSpectrum (S.len:ℝ) phat = fun w => (readCount S L w : ℤ) := by
  funext w
  exact round_count_exact S L hη phat hclose w

/-- The rounded spectrum has the correct total mass. -/
theorem roundedSpectrum_total (S : DNAGenome) (L : ℕ) {η : ℝ}
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    ∑ w : DNARead L, roundedSpectrum (S.len:ℝ) phat w = (S.len : ℤ) := by
  have h : ∀ w, roundedSpectrum (S.len:ℝ) phat w = (readCount S L w : ℤ) :=
    fun w => round_count_exact S L hη phat hclose w
  simp_rw [h]
  exact_mod_cast sum_readCount S L

/-- Summary of the deterministic candidate-inclusion, length-interval and
rounding guarantees at fixed read length. -/
theorem deterministic_candidate_certificate (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : SourceFaithfulIs.Genome.IsPrimitive S)
    (hf : spectrumFibreCard S L = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1/(10*(S.len:ℝ))) (phat : DNARead L → ℝ)
    (hclose : ∀ w, |phat w - readLaw S L w| ≤ η) :
    thresholdSupport (2*η) phat = support S L ∧
    LengthInterval (minMass (support S L) (support_nonempty S L) phat)
      (S.len:ℝ) ∧
    (∀ h : ℝ,
      LengthInterval (minMass (support S L) (support_nonempty S L) phat) h →
        h < 2*(S.len:ℝ)) ∧
    roundedSpectrum (S.len:ℝ) phat = fun w => (readCount S L w : ℤ) := by
  have hsupp := thresholdSupport_two_mul_eq_support S L hL hp hf hη0 hη phat hclose
  have hint := lengthInterval_minMass S L hL hp hf hη phat hclose
  have hG : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
  have hmpos : 0 < minMass (support S L) (support_nonempty S L) phat := by
    have hm := abs_minMass_phat_sub_inv_len_le S L hL hp hf phat hclose
    have hlow : 9/(10*(S.len:ℝ)) ≤
        minMass (support S L) (support_nonempty S L) phat := by
      have h9 : 1/(S.len:ℝ) - 1/(10*(S.len:ℝ)) = 9/(10*(S.len:ℝ)) := by
        field_simp; ring
      linarith [abs_le.mp hm |>.1, hη, h9]
    exact lt_of_lt_of_le (div_pos (by norm_num) (by nlinarith)) hlow
  have hm : 9/(10*(S.len:ℝ)) ≤
      minMass (support S L) (support_nonempty S L) phat :=
    nine_tenths_inv_le_of_interval (by exact_mod_cast S.len_pos) hmpos hint
  exact ⟨hsupp, hint,
    fun h hh => candidate_length_lt_two_genome (by exact_mod_cast S.len_pos) hm hh,
    roundedSpectrum_eq_readCount S L hη phat hclose⟩

#print axioms minMass_readLaw_eq_inv_len
#print axioms thresholdSupport_two_mul_eq_support
#print axioms thresholdSupport_zero_eq_support
#print axioms lengthInterval_minMass
#print axioms lengthInterval_thresholdSupport
#print axioms candidate_length_lt_two_genome
#print axioms round_count_exact
#print axioms roundedSpectrum_total
#print axioms deterministic_candidate_certificate

end AssemblyP1.FixedLUnifiedCandidate
