import AssemblyP1.FixedLSelector

/-! Explicit fixed-L sample budgets for the mathematical selectors.
The noisy confidence radius depends on n,L,epsilon,k, never on G or B.
The clean radius is only used in its proof. -/
namespace AssemblyP1.FixedLConfidence

open FiniteReadRecovery FixedLSelector
open SourceFaithfulIs ResearchQuestions ResearchPopulation GenomeSpectrumFibre
open NoisyReadModel NoisyRecovery
open scoped Classical BigOperators

noncomputable def radius (ε : ℝ) (L n : ℕ) (k : ℝ) : ℝ :=
  Real.sqrt (k/(2*(n:ℝ)*(signal ε^L)^2))

def cap (L n : ℕ) : ℕ := L+n.sqrt

theorem cap_includes (L n B : ℕ) (h : B*B≤n) : B≤cap L n :=
  (Nat.le_sqrt.mpr h).trans (Nat.le_add_left _ _)

private theorem alphabet_ge_one (L : ℕ) : (1:ℝ)≤4^L :=
  one_le_pow₀ (by norm_num)

private theorem budget_two_terms (D k a b : ℝ) (hD : 0≤D)
    (ha : k≤a) (hb : k≤b) :
    2*D*Real.exp (-a)+2*D*Real.exp (-b)≤4*D*Real.exp (-k) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ha))
    (show 0≤2*D by positivity)
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb))
    (show 0≤2*D by positivity)
  linarith

/-- Confidence-free clean estimator, with a cap from n alone. -/
theorem clean_budget (S : DNAGenome) (L B n : ℕ) (hL : 2≤L)
    (hLS : L≤S.len) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B) (hcap : B*B≤n)
    (k : ℝ) (hk : 0<k)
    (hsample : 128*(4:ℝ)^L*(B:ℝ)^3*k≤n)
    (fallback : DNAGenome) :
    eventProb (readLaw S L) n
      (fun r => ¬ IsRotation (cleanML L n (cap L n) fallback r) S) ≤
      4*(4:ℝ)^L*Real.exp (-k) := by
  have hBpos : 0<B := S.len_pos.trans_le hB
  have hBR : 0<(B:ℝ) := by exact_mod_cast hBpos
  have hG : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  have hBG : (S.len:ℝ)≤B := by exact_mod_cast hB
  have hB1 : (1:ℝ)≤B := by exact_mod_cast hBpos
  let u : ℝ := 1/(10*(B:ℝ))
  have hu : 0<u := by dsimp [u]; positivity
  have hus : u≤1/(10*(S.len:ℝ)) := by
    dsimp [u]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h := cleanML_bound S L B n (cap L n) hL hLS hn hp hf hB
    (hB.trans (cap_includes L n B hcap)) u hu hus fallback
  have ha : k≤(n:ℝ)/(50*(B:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hD := alphabet_ge_one L
    have haux : 50*(B:ℝ)^2≤128*(4:ℝ)^L*(B:ℝ)^3 := by
      calc
        _ ≤ 128*(B:ℝ)^3 := by
          have hh := mul_nonneg (sq_nonneg (B:ℝ)) (sub_nonneg.mpr hB1)
          nlinarith
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hD (show 0≤128*(B:ℝ)^3 by positivity)
          nlinarith
    exact (by nlinarith [mul_le_mul_of_nonneg_right haux hk.le] : k*(50*(B:ℝ)^2)≤(n:ℝ))
  have hb : k≤(n:ℝ)/(128*(4:ℝ)^L*(B:ℝ)^3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have he1 : -2*(n:ℝ)*u^2= -((n:ℝ)/(50*(B:ℝ)^2)) := by
    dsimp [u]; field_simp; ring
  have he2 : -(n:ℝ)*(1/(64*(B:ℝ)^3))/(2*(4:ℝ)^L)=
      -((n:ℝ)/(128*(4:ℝ)^L*(B:ℝ)^3)) := by ring
  rw [he1,he2] at h
  exact h.trans (budget_two_terms (4^L) k _ _ (by positivity) ha hb)

/-- Noisy selector with a confidence budget k and sample-size-only cap.
No length information is passed to the estimator. -/
theorem noisy_budget (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (hne : ε≠3/4)
    (S : DNAGenome) (L B n : ℕ) (hL : 2≤L) (hLS : L≤S.len)
    (hn : 0<n) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hB : S.len≤B) (hcap : B*B≤n) (k : ℝ) (hk : 0<k)
    (hsample : 64*(4:ℝ)^L*(B:ℝ)^4*k≤(n:ℝ)*(signal ε^L)^2)
    (fallback : DNAGenome) :
    eventProb (noisyLaw ε S L) n
      (fun r => ¬ IsRotation (intervalML ε L n (cap L n)
        (radius ε L n k) fallback r) S) ≤ 4*(4:ℝ)^L*Real.exp (-k) := by
  have hBpos : 0<B := S.len_pos.trans_le hB
  have hBR : 0<(B:ℝ) := by exact_mod_cast hBpos
  have hG : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  have hBG : (S.len:ℝ)≤B := by exact_mod_cast hB
  have hB1 : (1:ℝ)≤B := by exact_mod_cast hBpos
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : signal ε≠0 := by unfold signal; intro h; apply hne; linarith
  have hs2 : 0<(signal ε^L)^2 := sq_pos_of_ne_zero (pow_ne_zero L hs)
  let u := radius ε L n k
  have harg : 0<k/(2*(n:ℝ)*(signal ε^L)^2) := by positivity
  have hu : 0<u := Real.sqrt_pos.mpr harg
  have hu2 : u^2=k/(2*(n:ℝ)*(signal ε^L)^2) := Real.sq_sqrt harg.le
  have haux : 50*(B:ℝ)^2≤64*(4:ℝ)^L*(B:ℝ)^4 := by
    have hD := alphabet_ge_one L
    have hb2 : 1≤(B:ℝ)^2 := by nlinarith
    have hb4 : (B:ℝ)^2≤(B:ℝ)^4 := by nlinarith [sq_nonneg ((B:ℝ)^2-1)]
    calc
      _ ≤ 64*(B:ℝ)^4 := by nlinarith
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hD (show 0≤64*(B:ℝ)^4 by positivity)
        nlinarith
  have ht : 50*(B:ℝ)^2*k≤(n:ℝ)*(signal ε^L)^2 :=
    (mul_le_mul_of_nonneg_right haux hk.le).trans hsample
  have husB : u≤1/(10*(B:ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hu2]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_pow,one_pow]
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0<(10*(B:ℝ))^2)).mpr
    nlinarith
  have hus : u≤1/(10*(S.len:ℝ)) :=
    husB.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h := intervalML_bound ε h0 h1 hne S L B n (cap L n) hL hLS hn hp hf hB
    (hB.trans (cap_includes L n B hcap)) u hu hus fallback
  have he1 : -2*(n:ℝ)*(signal ε^L)^2*u^2 = -k := by
    rw [hu2]
    field_simp
  have he2 : -(n:ℝ)*((signal ε^L)^2/(2*((2*B:ℕ):ℝ)^4))/(2*(4:ℝ)^L) =
      -((n:ℝ)*(signal ε^L)^2/(64*(4:ℝ)^L*(B:ℝ)^4)) := by
    push_cast
    ring
  have hb : k≤(n:ℝ)*(signal ε^L)^2/(64*(4:ℝ)^L*(B:ℝ)^4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  rw [he1,he2] at h
  have h' := budget_two_terms (4^L) k k _ (by positivity) le_rfl hb
  exact h.trans h'

theorem confidence_budget_identity (L : ℕ) (δ : ℝ) (hδ : 0<δ) :
    4*(4:ℝ)^L*Real.exp (-Real.log (4*(4:ℝ)^L/δ))=δ := by
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp

#print axioms clean_budget
#print axioms noisy_budget
#print axioms confidence_budget_identity

private theorem budget_ge_one (L : ℕ) (δ : ℝ) (hδ : 0<δ)
    (hδ1 : δ≤1) : 1≤Real.log (4*(4:ℝ)^L/δ) := by
  have hD := alphabet_ge_one L
  have h : (4:ℝ)≤4*(4:ℝ)^L/δ := by
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) h
  have h4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

private theorem clean_cap_from_budget (L B n : ℕ) (hB : 0<B) (k : ℝ)
    (hk : 1≤k) (hs : 128*(4:ℝ)^L*(B:ℝ)^3*k≤n) : B*B≤n := by
  have hb : (1:ℝ)≤B := by exact_mod_cast hB
  have hD := alphabet_ge_one L
  have h1 : (B:ℝ)^2≤(B:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (B:ℝ)) (sub_nonneg.mpr hb)]
  have h2 : (B:ℝ)^3≤128*(4:ℝ)^L*(B:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hD (show 0≤(B:ℝ)^3 by positivity)]
  have h3 : 128*(4:ℝ)^L*(B:ℝ)^3≤128*(4:ℝ)^L*(B:ℝ)^3*k := by
    have h := mul_le_mul_of_nonneg_left hk (show 0≤128*(4:ℝ)^L*(B:ℝ)^3 by positivity)
    simpa using h
  have h4 := h1.trans (h2.trans (h3.trans hs))
  exact_mod_cast (show (B:ℝ)*(B:ℝ)≤n by simpa [pow_two] using h4)

private theorem signal_power_sq_le_one (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (L : ℕ) : (signal ε^L)^2≤1 := by
  have hab : |signal ε|≤1 := by
    apply abs_le.mpr
    unfold signal
    constructor <;> linarith
  have hp : |signal ε|^L≤1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg (signal ε)) hab L
  have hh : (|signal ε|^L)^2≤(1:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  rw [← abs_pow, sq_abs, one_pow] at hh
  exact hh

private theorem noisy_cap_from_budget (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (L B n : ℕ) (hB : 0<B) (k : ℝ) (hk : 1≤k)
    (hs : 64*(4:ℝ)^L*(B:ℝ)^4*k≤(n:ℝ)*(signal ε^L)^2) : B*B≤n := by
  have hb : (1:ℝ)≤B := by exact_mod_cast hB
  have hD := alphabet_ge_one L
  have hb2 : 1≤(B:ℝ)^2 := by nlinarith
  have h1' : (B:ℝ)^2≤(B:ℝ)^4 := by
    nlinarith [sq_nonneg ((B:ℝ)^2-1)]
  have h2 : (B:ℝ)^4≤64*(4:ℝ)^L*(B:ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hD (show 0≤(B:ℝ)^4 by positivity)]
  have h3 : 64*(4:ℝ)^L*(B:ℝ)^4≤64*(4:ℝ)^L*(B:ℝ)^4*k := by
    have h := mul_le_mul_of_nonneg_left hk (show 0≤64*(4:ℝ)^L*(B:ℝ)^4 by positivity)
    simpa using h
  have h4 : (n:ℝ)*(signal ε^L)^2≤n := by
    simpa using mul_le_mul_of_nonneg_left (signal_power_sq_le_one ε h0 h1 L)
      (Nat.cast_nonneg n)
  have h5 := h1'.trans (h2.trans (h3.trans (hs.trans h4)))
  exact_mod_cast (show (B:ℝ)*(B:ℝ)≤n by simpa [pow_two] using h5)

/-- Explicit clean confidence bound; the estimator sees neither B nor delta. -/
theorem clean_confidence (S : DNAGenome) (L B n : ℕ) (hL : 2≤L)
    (hLS : L≤S.len) (hn : 0<n) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L=1) (hB : S.len≤B)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hsample : 128*(4:ℝ)^L*(B:ℝ)^3*Real.log (4*(4:ℝ)^L/δ)≤n)
    (fallback : DNAGenome) :
    eventProb (readLaw S L) n
      (fun r => ¬ IsRotation (cleanML L n (cap L n) fallback r) S) ≤ δ := by
  let k := Real.log (4*(4:ℝ)^L/δ)
  have hk : 1≤k := budget_ge_one L δ hδ hδ1
  have h := clean_budget S L B n hL hLS hn hp hf hB
    (clean_cap_from_budget L B n (S.len_pos.trans_le hB) k hk hsample)
    k (by linarith) hsample fallback
  simpa [k,confidence_budget_identity L δ hδ] using h

/-- Explicit noisy confidence bound; neither G nor B is supplied. -/
theorem noisy_confidence (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) (hne : ε≠3/4)
    (S : DNAGenome) (L B n : ℕ) (hL : 2≤L) (hLS : L≤S.len)
    (hn : 0<n) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hB : S.len≤B) (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hsample : 64*(4:ℝ)^L*(B:ℝ)^4*Real.log (4*(4:ℝ)^L/δ)≤(n:ℝ)*(signal ε^L)^2)
    (fallback : DNAGenome) :
    eventProb (noisyLaw ε S L) n
      (fun r => ¬ IsRotation (intervalML ε L n (cap L n)
        (radius ε L n (Real.log (4*(4:ℝ)^L/δ))) fallback r) S) ≤ δ := by
  let k := Real.log (4*(4:ℝ)^L/δ)
  have hk : 1≤k := budget_ge_one L δ hδ hδ1
  have h := noisy_budget ε h0 h1 hne S L B n hL hLS hn hp hf hB
    (noisy_cap_from_budget ε h0 h1 L B n (S.len_pos.trans_le hB) k hk hsample)
    k (by linarith) hsample fallback
  simpa [k,confidence_budget_identity L δ hδ] using h

#print axioms clean_confidence
#print axioms noisy_confidence

end AssemblyP1.FixedLConfidence
