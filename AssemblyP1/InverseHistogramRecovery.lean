import AssemblyP1.UnknownLengthSelection

/-! Concentration of the length-blind inverse-channel empirical law. This
is the candidate-inclusion probability layer; no genome length appears in
the estimator itself. -/
namespace AssemblyP1.InverseHistogramRecovery

open Finset FiniteReadRecovery DirectSpectrumRecovery
open ResearchQuestions ResearchPopulation NoisyReadModel NoisyRecovery
open scoped Classical BigOperators

noncomputable def inverseEstimate (ε : ℝ) (L n : ℕ)
    (r : Fin n → DNARead L) (x : DNARead L) : ℝ :=
  (∑ i, inverseRead ε (r i) x)/((n:ℝ)*signal ε^L)

theorem inverse_coordinate_tail (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L n : ℕ) (hL : 0<L)
    (hn : 0<n) (u : ℝ) (hu : 0<u) (x : DNARead L) :
    eventProb (noisyLaw ε S L) n
      (fun r => u ≤ |inverseEstimate ε L n r x-readLaw S L x|) ≤
      2*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) := by
  let p := noisyLaw ε S L
  let b := fun y : DNARead L => inverseRead ε y x
  let μ := signal ε^L*readLaw S L x
  let X := fun y : DNARead L => b y-μ
  let δ := |signal ε^L| * u
  have hp := noisyLaw_isPmf ε h0 h1 S L
  have hs : signal ε≠0 := by unfold signal; intro h; apply hne; linarith
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hsp : 0 < |signal ε^L| := abs_pos.mpr (pow_ne_zero L hs)
  have hδ : 0<δ := mul_pos hsp hu
  have hX (y : DNARead L) : -(ε/3)-μ ≤ X y ∧ X y ≤ -(ε/3)-μ+1 := by
    have hb := inverseRead_range ε h0 h1 hL y x
    dsimp [X,b]
    constructor <;> linarith [hb.1,hb.2]
  have hm : ∑ y, p y*X y=0 := by
    dsimp [X]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    exact sub_eq_zero.mpr (reconstruct_coordinate ε hne (readLaw S L) x)
  have ht := two_sided p X hp (-(ε/3)-μ) hX hm n δ hδ
  have he (r : Fin n → DNARead L) :
      inverseEstimate ε L n r x-readLaw S L x =
        (∑ i, X (r i))/((n:ℝ)*signal ε^L) := by
    unfold inverseEstimate
    simp only [X,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    dsimp [b,μ]
    field_simp [hnR.ne',hs]
  refine (eventProb_mono p hp n
    (fun r => u ≤ |inverseEstimate ε L n r x-readLaw S L x|)
    (fun r => (n:ℝ)*δ ≤ |∑ i, X (r i)|) (fun r hr => by
      rw [he,abs_div,abs_mul,abs_of_pos hnR] at hr
      have h := (le_div_iff₀ (mul_pos hnR hsp)).mp hr
      dsimp [δ]
      nlinarith)).trans ?_
  have harg : -2*(n:ℝ)*δ^2 = -2*(n:ℝ)*(signal ε^L)^2*u^2 := by
    dsimp [δ]
    rw [mul_pow,sq_abs]
    ring
  rwa [harg] at ht

/-- The complete inverse histogram has uniform additive concentration,
even when the channel has zeros (epsilon=1). -/
theorem inverse_histogram_tail (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (hne : ε≠3/4) (S : DNAGenome) (L n : ℕ) (hL : 0<L)
    (hn : 0<n) (u : ℝ) (hu : 0<u) :
    eventProb (noisyLaw ε S L) n
      (fun r => ∃ x, u ≤ |inverseEstimate ε L n r x-readLaw S L x|) ≤
      2*(4:ℝ)^L*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) := by
  let E := fun x : DNARead L => fun r : Fin n → DNARead L =>
    u ≤ |inverseEstimate ε L n r x-readLaw S L x|
  have h := eventProb_exists_le (noisyLaw ε S L) (noisyLaw_isPmf ε h0 h1 S L) n E
  have h' : eventProb (noisyLaw ε S L) n
      (fun r => ∃ x, u ≤ |inverseEstimate ε L n r x-readLaw S L x|) ≤
      ∑ x : DNARead L, eventProb (noisyLaw ε S L) n (E x) := by
    convert h using 1
  refine h'.trans ?_
  calc
    _ ≤ ∑ _ : DNARead L, 2*Real.exp (-2*(n:ℝ)*(signal ε^L)^2*u^2) :=
      Finset.sum_le_sum (fun x _ => inverse_coordinate_tail ε h0 h1 hne S L n hL hn u hu x)
    _ = _ := by simp [DNARead,DNA]; ring

#print axioms inverse_coordinate_tail
#print axioms inverse_histogram_tail

end AssemblyP1.InverseHistogramRecovery
