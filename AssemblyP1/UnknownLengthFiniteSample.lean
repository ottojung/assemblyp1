import AssemblyP1.InverseHistogramRecovery

/-! Composition of the inverse-histogram inclusion certificate and full-sample
likelihood selection. The truth-length ceiling is an analysis parameter only. -/
namespace AssemblyP1.UnknownLengthFiniteSample
open Finset FiniteReadRecovery EmpiricalDivergence UnknownLengthSelection
open InverseHistogramRecovery SingletonLengthSeparation
open SourceFaithfulIs ResearchQuestions ResearchPopulation GenomeSpectrumFibre
open NoisyReadModel NoisyRecovery FiniteReadRecoveryGenome
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

noncomputable def inverseGood (ε : ℝ) (S : DNAGenome) (L n : ℕ)
    (u : ℝ) (r : Fin n → DNARead L) : Prop :=
  ∀ x, |inverseEstimate ε L n r x - readLaw S L x| < u

theorem inverseGood_failure (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L n : ℕ) (hL : 0<L)
    (hn : 0<n) (u : ℝ) (hu : 0<u) :
    eventProb (noisyLaw ε S L) n (fun r => ¬ inverseGood ε S L n u r) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) := by
  have h := inverse_histogram_tail ε h0 h1 hne S L n hL hn u hu
  have hm := DirectSpectrumRecovery.eventProb_mono (noisyLaw ε S L)
    (noisyLaw_isPmf ε h0 h1 S L) n
    (fun r => ¬ inverseGood ε S L n u r)
    (fun r => ∃ x, u ≤ |inverseEstimate ε L n r x - readLaw S L x|) (by
      intro r hr
      simpa only [inverseGood, not_forall, not_lt] using hr)
  have he : @eventProb (DNARead L) _ (noisyLaw ε S L) n
      (fun r => ∃ x, u ≤ |inverseEstimate ε L n r x - readLaw S L x|)
      (fun t => Classical.propDecidable _) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) := by
    convert h using 1
    apply event_dec_eq
  convert hm.trans he using 1
  apply event_dec_eq

theorem noisy_full_sample_bound (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L B n : ℕ)
    (hL : 2≤L) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (A : (Fin n → DNARead L) → DNAGenome) (u s : ℝ)
    (hu : 0<u) (hs : s/(n:ℝ) < (signal ε^L)^2/(2*(B:ℝ)^4))
    (hg : ∀ r, inverseGood ε S L n u r → ¬IsRotation (A r) S →
      tupleLikelihood (noisyLaw ε S L) n r ≠ 0 →
      (A r).IsPrimitive ∧ spectrumFibreCard (A r) L=1 ∧ (A r).len≤B ∧
      (∀ w, 0 < freq w n r → 0 < noisyLaw ε (A r) L w) ∧
      (∑ i, Real.log (noisyLaw ε S L (r i))) ≤
        (∑ i, Real.log (noisyLaw ε (A r) L (r i)))+s) :
    eventProb (noisyLaw ε S L) n (fun r => ¬IsRotation (A r) S) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) +
      2*(4:ℝ)^L*Real.exp
          (-(n:ℝ)*((signal ε^L)^2/(2*(B:ℝ)^4)-s/(n:ℝ))/(2*(4:ℝ)^L)) := by
  have h := noisy_selection_bound ε h0 h1 hne S L B n hL hn hp hf hB A
    (inverseGood ε S L n u) s hs hg
  have hgood := inverseGood_failure ε h0 h1 hne S L n (by omega) hn u hu
  exact h.trans (add_le_add_left hgood _)

theorem inverseEstimate_zero (L n : ℕ) (r : Fin n → DNARead L) (x : DNARead L) :
    inverseEstimate 0 L n r x = freq x n r := by
  unfold inverseEstimate freq
  rw [hits_eq_sum]
  have hs : signal 0 = 1 := by norm_num [signal]
  simp only [hs,one_pow,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inverseRead_eq 0 (by norm_num)]
  simp [hs, channel_zero]

theorem noisyLaw_zero' (S : DNAGenome) (L : ℕ) :
    noisyLaw 0 S L = readLaw S L := by
  unfold noisyLaw
  exact transform_zero _

theorem clean_histogram_failure (S : DNAGenome) (L n : ℕ) (hL : 0<L)
    (hn : 0<n) (u : ℝ) (hu : 0<u) :
    eventProb (readLaw S L) n
      (fun r => ∃ x, u ≤ |freq x n r - readLaw S L x|) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*u^2) := by
  have h := inverse_histogram_tail 0 (by norm_num) (by norm_num)
    (by norm_num) S L n hL hn u hu
  simp only [noisyLaw_zero', inverseEstimate_zero, show signal 0 = 1 by norm_num [signal],
    one_pow, mul_one] at h
  convert h using 1

/-- On a positive-probability clean tuple the empirical support is exact
whenever its uniform error is smaller than the minimum positive mass. -/
theorem clean_support_exact (S : DNAGenome) (L B n : ℕ)
    (hB : S.len ≤ B) (r : Fin n → DNARead L)
    (hr : tupleLikelihood (readLaw S L) n r ≠ 0)
    (hg : ∀ x, |freq x n r - readLaw S L x| < 1/(B:ℝ)) :
    ∀ x, 0 < freq x n r ↔ 0 < readLaw S L x := by
  intro x
  constructor
  · exact freq_support _ (circularReadPMF_isPmf S L) n r hr x
  · intro hx
    have hmin := positive_mass_lower S L x hx
    have hgR : (0:ℝ) < S.len := by exact_mod_cast S.len_pos
    have hBR : (S.len:ℝ) ≤ B := by exact_mod_cast hB
    have hbR : (0:ℝ) < B := hgR.trans_le hBR
    have hrec : 1/(B:ℝ) ≤ 1/(S.len:ℝ) :=
      one_div_le_one_div_of_le hgR hBR
    have he := (abs_lt.mp (hg x)).1
    linarith

#print axioms clean_support_exact
#print axioms noisy_full_sample_bound
#print axioms clean_histogram_failure
end AssemblyP1.UnknownLengthFiniteSample
