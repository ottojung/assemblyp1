import AssemblyP1.NoisyRecovery
import AssemblyP1.FiniteCategoricalHoeffding

/-! Statistical certificate for direct spectrum reconstruction. The
algorithmic implementation and complexity proof are separate artifacts.
The probability here is the existing finite iid observation experiment. -/
namespace AssemblyP1.DirectSpectrumRecovery

open Finset ResearchQuestions ResearchPopulation FiniteReadRecovery
open FiniteReadRecoveryGenome GenomeSpectrumFibre NoisyReadModel NoisyRecovery
open ExactReadLikelihood
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

theorem eventProb_mono (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (E F : (Fin n → W) → Prop) (h : ∀ r, E r → F r) :
    eventProb p n E ≤ eventProb p n F := by
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  have hn := tupleLikelihood_nonneg p n r hp.1
  by_cases he : E r
  · simp [he, h r he]
  · by_cases hf : F r <;> simp [he,hf,hn]

theorem eventProb_or_le (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (E F : (Fin n → W) → Prop) :
    eventProb p n (fun r => E r ∨ F r) ≤ eventProb p n E + eventProb p n F := by
  unfold eventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hn := tupleLikelihood_nonneg p n r hp.1
  by_cases he : E r <;> by_cases hf : F r <;> simp [he,hf,hn]

theorem eventProb_exists_le {I : Type*} [Fintype I]
    (p : W → ℝ) (hp : IsPmf p) (n : ℕ) (E : I → (Fin n → W) → Prop) :
    eventProb p n (fun r => ∃ i, E i r) ≤ ∑ i, eventProb p n (E i) := by
  unfold eventProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  have hn := tupleLikelihood_nonneg p n r hp.1
  have hnn (j : I) : 0 ≤ (if E j r then tupleLikelihood p n r else 0) := by
    split_ifs <;> linarith
  by_cases h : ∃ i, E i r
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset I))
      (f := fun j : I => if E j r then tupleLikelihood p n r else 0)
      (fun j _ => hnn j) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using hh
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun j _ => hnn j)

/-- Two-sided Hoeffding in the finite tuple model, for a statistic of
range width at most one. -/
theorem two_sided (p X : W → ℝ) (hp : IsPmf p)
    (a : ℝ) (hX : ∀ w, a ≤ X w ∧ X w ≤ a+1)
    (hmean : ∑ w, p w * X w = 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    eventProb p n (fun r => (n:ℝ)*δ ≤ |∑ i, X (r i)|) ≤
      2 * Real.exp (-2*(n:ℝ)*δ^2) := by
  have hpos := FiniteCategoricalHoeffding.eventProb_sum_ge p X hp a hX hmean n δ hδ
  let Y : W → ℝ := fun w => -X w
  have hY : ∀ w, -(a+1) ≤ Y w ∧ Y w ≤ -(a+1)+1 := by
    intro w
    dsimp [Y]
    constructor <;> linarith [(hX w).1,(hX w).2]
  have hmY : ∑ w, p w * Y w = 0 := by
    simp [Y, mul_neg, Finset.sum_neg_distrib, hmean]
  have hneg := FiniteCategoricalHoeffding.eventProb_sum_ge p Y hp (-(a+1)) hY hmY n δ hδ
  have h := eventProb_or_le p hp n
    (fun r => (n:ℝ)*δ ≤ ∑ i, X (r i))
    (fun r => (n:ℝ)*δ ≤ ∑ i, Y (r i))
  have hm := eventProb_mono p hp n
    (fun r => (n:ℝ)*δ ≤ |∑ i, X (r i)|)
    (fun r => (n:ℝ)*δ ≤ ∑ i, X (r i) ∨ (n:ℝ)*δ ≤ ∑ i, Y (r i)) (by
      intro r hr
      rw [le_abs] at hr
      simpa [Y,Finset.sum_neg_distrib] using hr)
  refine hm.trans ?_
  calc
    _ ≤ eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, X (r i)) +
        eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Y (r i)) := by
          convert h using 1
          unfold eventProb
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : (n:ℝ)*δ ≤ ∑ i, X (r i) ∨ (n:ℝ)*δ ≤ ∑ i, Y (r i) <;> simp [hr]
    _ ≤ _ := by linarith

/-- The actual estimator's real-valued count before rounding. -/
noncomputable def estimate (ε : ℝ) (G L n : ℕ)
    (r : Fin n → DNARead L) (x : DNARead L) : ℝ :=
  (G:ℝ) / ((n:ℝ)*signal ε^L) * ∑ i, inverseRead ε (r i) x

noncomputable def roundedCount (ε : ℝ) (G L n : ℕ)
    (r : Fin n → DNARead L) (x : DNARead L) : ℤ :=
  ⌊estimate ε G L n r x + 1/2⌋

/-- A conservative failure event: some coordinate lies at or beyond the
half-integer rounding margin. -/
def roundingBad (ε : ℝ) (S : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L) : Prop :=
  ∃ x, 1/2 ≤ |estimate ε S.len L n r x - (readCount S L x:ℝ)|

theorem good_counts (ε : ℝ) (S : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L) (h : ¬ roundingBad ε S L n r) :
    ∀ x, roundedCount ε S.len L n r x = (readCount S L x:ℤ) := by
  intro x
  have hx : |estimate ε S.len L n r x - (readCount S L x:ℝ)| < 1/2 := by
    by_contra! hh
    exact h ⟨x,hh⟩
  have hh := abs_lt.mp hx
  unfold roundedCount
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith [hh.1,hh.2]

/-- When rounding succeeds and the truth is identifiable, every circular
spelling of the recovered counts is the truth, modulo rotation. -/
theorem good_spelling (ε : ℝ) (S D : DNAGenome) (L n : ℕ)
    (r : Fin n → DNARead L) (hi : spectrumFibreCard S L = 1)
    (h : ¬ roundingBad ε S L n r) (hG : D.len = S.len)
    (hD : ∀ x, (readCount D L x:ℤ) = roundedCount ε S.len L n r x) :
    IsRotation D S := by
  apply (KnownLengthIdentifiability.fibre_one_iff S L).mp hi D hG
  funext x
  exact_mod_cast (hD x).trans (good_counts ε S L n r h x)

theorem one_coordinate (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S : DNAGenome) (L n : ℕ) (hL : 0 < L) (hn : 0 < n)
    (x : DNARead L) :
    eventProb (noisyLaw ε S L) n
      (fun r => 1/2 ≤ |estimate ε S.len L n r x - (readCount S L x:ℝ)|) ≤
        2 * Real.exp (-(n:ℝ)*noiseExponent ε S.len L) := by
  let p := noisyLaw ε S L
  let b := fun y : DNARead L => inverseRead ε y x
  let μ := signal ε^L * readLaw S L x
  let X := fun y : DNARead L => b y - μ
  let δ := |signal ε^L|/(2*(S.len:ℝ))
  have hp : IsPmf p := noisyLaw_isPmf ε h0 h1 S L
  have hs : signal ε ≠ 0 := by unfold signal; intro h; apply hne; linarith
  have hG : 0 < (S.len:ℝ) := by exact_mod_cast S.len_pos
  have hδ : 0 < δ := div_pos (abs_pos.mpr (pow_ne_zero L hs)) (by positivity)
  have hb (y : DNARead L) : -(ε/3) ≤ b y ∧ b y ≤ 1-ε/3 :=
    inverseRead_range ε h0 h1 hL y x
  have hX (y : DNARead L) : -(ε/3)-μ ≤ X y ∧ X y ≤ -(ε/3)-μ+1 := by
    dsimp [X]
    constructor <;> linarith [(hb y).1,(hb y).2]
  have hmean : ∑ y, p y * X y = 0 := by
    dsimp [X]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    exact sub_eq_zero.mpr (reconstruct_coordinate ε hne (readLaw S L) x)
  have htail := two_sided p X hp (-(ε/3)-μ) hX hmean n δ hδ
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : (readCount S L x:ℝ) = (S.len:ℝ)*readLaw S L x := by
    unfold readLaw
    rw [circularReadPMF_eq_count]
    field_simp [ne_of_gt hG]
    rfl
  have he (r : Fin n → DNARead L) :
      estimate ε S.len L n r x - (readCount S L x:ℝ) =
        (S.len:ℝ)/((n:ℝ)*signal ε^L) * ∑ i, X (r i) := by
    unfold estimate
    rw [hm]
    simp only [X,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    dsimp [μ,b]
    field_simp [ne_of_gt hG,ne_of_gt hnR,hs]
  refine (eventProb_mono p hp n _ _ ?_).trans (htail.trans_eq ?_)
  · intro r hr
    rw [he,abs_mul,abs_div,abs_mul,abs_of_pos hG,abs_of_pos hnR] at hr
    have hsp : 0 < |signal ε^L| := abs_pos.mpr (pow_ne_zero L hs)
    have hden : 0 < (n:ℝ)*|signal ε^L| := mul_pos hnR hsp
    dsimp [δ]
    rw [div_mul_eq_mul_div] at hr
    have hh := (le_div_iff₀ hden).mp hr
    apply (mul_le_mul_iff_right₀ hG).mp
    field_simp
    nlinarith
  · congr 1
    congr 1
    dsimp [δ,noiseExponent]
    rw [div_pow,sq_abs,Nat.mul_comm 2 L,pow_mul]
    ring

/-- The direct estimator recovers the exact spectrum with an exponentially
small failure bound, including noise on either side of the singular rate.
This certifies the statistical core of the linear-time algorithm. -/
theorem rounding_failure_bound (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (S : DNAGenome) (L n : ℕ) (hL : 0 < L) (hn : 0 < n) :
    eventProb (noisyLaw ε S L) n (roundingBad ε S L n) ≤
      2*(4:ℝ)^L * Real.exp (-(n:ℝ)*noiseExponent ε S.len L) := by
  unfold roundingBad
  have hu := eventProb_exists_le (I := DNARead L) (noisyLaw ε S L)
    (noisyLaw_isPmf ε h0 h1 S L) n
    (fun x r => 1/2 ≤ |estimate ε S.len L n r x - (readCount S L x:ℝ)|)
  calc
    _ ≤ ∑ x : DNARead L, eventProb (noisyLaw ε S L) n
      (fun r => 1/2 ≤ |estimate ε S.len L n r x - (readCount S L x:ℝ)|) := by
        convert hu using 1
        unfold eventProb
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : ∃ x, 1/2 ≤ |estimate ε S.len L n r x - (readCount S L x:ℝ)| <;> simp_all
    _ ≤ _ := by
      calc
        _ ≤ ∑ _ : DNARead L, 2 * Real.exp (-(n:ℝ)*noiseExponent ε S.len L) :=
          Finset.sum_le_sum (fun x _ => one_coordinate ε h0 h1 hne S L n hL hn x)
        _ = _ := by simp [DNARead,DNA]; ring

#print axioms rounding_failure_bound
#print axioms good_spelling

end AssemblyP1.DirectSpectrumRecovery
