import AssemblyP1.ExactMLIntervalUpper
import AssemblyP1.ExactMLPrefactorTransfer
import AssemblyP1.ExactMLInteriorTilt
import AssemblyP1.NoisyRecovery

/-! The sharp square-root upper order follows directly from existing
finite-product fair-coin concentration, without Berry--Esseen. -/
namespace AssemblyP1.ExactMLSharpUpper
open FiniteReadRecovery OneSidedMomentBound OneSidedTilt OneSidedExactRate
open ExactMLPrefactorTransfer ExactMLIntervalUpper ExactMLInteriorTilt PairMaskLaw Finset
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

theorem full_support_pair_upper (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hp' : ∀ w, 0 < p w) (hq' : ∀ w, 0 < q w) (hne : p ≠ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      pairError p q n ≤ C * (optimalMoment p q)^n / Real.sqrt ((n:ℝ)+1) := by
  classical
  obtain ⟨t,ht,hM,he,hmean⟩ := full_support_interior p q hp hq hp' hq' hne
  have exists_gt (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) (hne : p ≠ q) :
      ∃ w, p w < q w := by
    by_contra! h
    apply hne
    funext w
    by_contra hh
    have hs : ∑ v, q v < ∑ v, p v :=
      sum_lt_sum (fun v _ => h v) ⟨w,mem_univ w,lt_of_le_of_ne (h w) (Ne.symm hh)⟩
    rw [hp.2,hq.2] at hs
    exact lt_irrefl _ hs
  obtain ⟨a,ha⟩ := exists_gt p q hp hq hne
  obtain ⟨b,hb⟩ := exists_gt q p hq hp (Ne.symm hne)
  let d := logRatio p q a - logRatio p q b
  have hd : 0 < d := by
    have ha' : 0 < logRatio p q a := Real.log_pos ((one_lt_div (hp' a)).mpr ha)
    have hb' : logRatio p q b < 0 :=
      Real.log_neg (div_pos (hq' b) (hp' b)) ((div_lt_one (hp' b)).mpr hb)
    dsimp [d]
    linarith
  let r := tilted p q t
  have hr : IsPmf r := tilted_pmf p q t hM
  have hrpos (w : W) : 0 < r w := by
    unfold r tilted
    apply div_pos _ hM
    simp only [term,ite_eq_left (show 0 < p w ∧ 0 < q w from ⟨hp' w,hq' w⟩)]
    exact mul_pos (hp' w) (Real.exp_pos _)
  let θ := maskLaw r a b none
  have hθ : 0 < θ := mask_active_pos r a b (hrpos a) (hrpos b)
  have hden : 0 < 1 - Real.exp (-t*d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ht hd]))
  let C := Real.sqrt (2/θ) / (1 - Real.exp (-t*d))
  have hC : 0 < C := div_pos (Real.sqrt_pos.mpr (by positivity)) hden
  refine ⟨C,hC,fun n => ?_⟩
  have hlocal (k : ℕ) := finite_iid_interval_upper r (logRatio p q) hr a b (hrpos a) (hrpos b) hd n ((k:ℝ)*d)
  have hbound := upper_from_width_intervals p q hp hq t ht hM n
    (Real.sqrt (2 / (((n:ℝ)+1)*θ))) d hd (Real.sqrt_nonneg _) (by
      intro k
      convert hlocal k using 1
      · congr 1
        funext rr
        apply propext
        unfold score
        rw [add_mul,one_mul]
      )
  rw [he] at hbound
  refine hbound.trans_eq ?_
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hs : Real.sqrt (2 / (((n:ℝ)+1)*θ)) =
      Real.sqrt (2/θ) / Real.sqrt ((n:ℝ)+1) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ 2/θ)]
    congr 1
    field_simp
  rw [hs]
  dsimp [C]
  ring

/-- A complete finite family of distinct full-support competitor laws has
a square-root improvement to the exponential union upper bound. -/
theorem full_support_family_upper (p : W → ℝ) (hp : IsPmf p)
    (hp' : ∀ w, 0 < p w) (A : Finset (W → ℝ))
    (hA : ∀ q ∈ A, IsPmf q ∧ (∀ w, 0 < q w) ∧ p ≠ q)
    (q₀ : W → ℝ) (hq₀ : q₀ ∈ A)
    (hmax : ∀ q ∈ A, optimalMoment p q ≤ optimalMoment p q₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, eventProb p n (wrongEvent p A n) ≤
      C * (optimalMoment p q₀)^n / Real.sqrt ((n:ℝ)+1) := by
  classical
  have h (q : ↥A) := full_support_pair_upper p q.val hp (hA _ q.property).1
    hp' (hA _ q.property).2.1 (hA _ q.property).2.2
  choose c hc using h
  let C := ∑ q : ↥A, c q
  have hC : 0 < C := (hc ⟨q₀,hq₀⟩).1.trans_le
    (single_le_sum (fun q _ => (hc q).1.le) (mem_univ (⟨q₀,hq₀⟩ : ↥A)))
  refine ⟨C,hC,fun n => ?_⟩
  apply (eventProb_wrong_le_sum p A n hp).trans
  rw [← Finset.sum_attach]
  calc
    _ ≤ ∑ q : ↥A, c q * (optimalMoment p q.val)^n / Real.sqrt ((n:ℝ)+1) := by
      apply sum_le_sum
      intro q _
      exact (hc q).2 n
    _ ≤ ∑ q : ↥A, c q * (optimalMoment p q₀)^n / Real.sqrt ((n:ℝ)+1) := by
      apply sum_le_sum
      intro q _
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (optimalMoment_nonneg p q.val hp (hA _ q.property).1) (hmax _ q.property) n) (hc q).1.le
    _ = _ := by simp only [C, ← sum_div, ← sum_mul]

section DNA
open ResearchQuestions NoisyReadModel NoisyRecovery

/-- At interior informative noise rates the exact all-competitor strict
failure probability has the square-root improved upper bound, with
the same base as the exact root-limit theorem. -/
theorem noisy_failure_sharp_upper (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L)
    (hident : ∀ q ∈ alternatives ε S L, noisyLaw ε S L ≠ q) :
    ∃ q₀ ∈ alternatives ε S L,
      (∀ q ∈ alternatives ε S L,
        optimalMoment (noisyLaw ε S L) q ≤ optimalMoment (noisyLaw ε S L) q₀) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        R.failureProbability n ≤ C * (optimalMoment (noisyLaw ε S L) q₀)^n /
          Real.sqrt ((n:ℝ)+1) := by
  classical
  obtain ⟨q₀,hq₀,hmax,_⟩ := exact_failure_base ε h0.le h1.le S L R
  have hA : ∀ q ∈ alternatives ε S L,
      IsPmf q ∧ (∀ w, 0 < q w) ∧ noisyLaw ε S L ≠ q := by
    intro q hq
    refine ⟨?_,?_,hident q hq⟩
    · obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
      exact noisyLaw_isPmf ε h0.le h1.le D L
    · obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
      exact noisyLaw_pos ε h0 h1 D L
  obtain ⟨C,hC,hbound⟩ := full_support_family_upper (noisyLaw ε S L)
    (noisyLaw_isPmf ε h0.le h1.le S L) (noisyLaw_pos ε h0 h1 S L)
    (alternatives ε S L) hA q₀ hq₀ hmax
  exact ⟨q₀,hq₀,hmax,C,hC,fun n => by rw [failure_eq]; exact hbound n⟩

end DNA

#print axioms full_support_pair_upper
#print axioms full_support_family_upper
#print axioms noisy_failure_sharp_upper
end AssemblyP1.ExactMLSharpUpper
