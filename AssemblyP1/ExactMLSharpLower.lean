import AssemblyP1.ExactMLIntervalLower
import AssemblyP1.ExactMLSharpUpper

/-! Sharp lower likelihood-error prefactor at an interior minimizing tilt. -/
namespace AssemblyP1.ExactMLSharpLower

open FiniteReadRecovery OneSidedMomentBound OneSidedTilt OneSidedExactRate
open ExactMLPrefactorTransfer ExactMLIntervalLower ExactMLSharpUpper Filter Finset
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

theorem interior_pair_lower (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0 < t) (hM : 0 < M p q t)
    (hopt : M p q t = optimalMoment p q) (hmean : mean p q t = 0)
    (a b : W) (ha : 0 < tilted p q t a) (hb : 0 < tilted p q t b)
    (hd : 0 < logRatio p q a-logRatio p q b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (optimalMoment p q)^n / Real.sqrt ((n:ℝ)+1) ≤ pairError p q n := by
  classical
  let r := tilted p q t
  have hr : IsPmf r := tilted_pmf p q t hM
  have hm : ∑ w, r w*logRatio p q w = 0 := (tilted_mean p q t).trans hmean
  obtain ⟨c,h,hc,hh,hlocal⟩ := finite_iid_interval_lower r (logRatio p q) hr a b ha hb hd hm
  refine ⟨Real.exp (-t*h)*c,by positivity,?_⟩
  filter_upwards [hlocal] with n hn
  have hclosed : c / Real.sqrt ((n:ℝ)+1) ≤
      eventProb r n (fun rr => 0 ≤ score p q n rr ∧ score p q n rr ≤ h) := by
    apply hn.trans
    apply ExactMLFiniteRisk.positive_event_mono _ _ _ _ hr.1
    intro rr _ hh'
    exact ⟨hh'.1,hh'.2.le⟩
  calc
    _ = (M p q t)^n * (Real.exp (-t*h)*(c/Real.sqrt ((n:ℝ)+1))) := by rw [hopt]; ring
    _ ≤ (M p q t)^n * (Real.exp (-t*h) *
        eventProb r n (fun rr => 0 ≤ score p q n rr ∧ score p q n rr ≤ h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclosed (Real.exp_pos _).le)
        (pow_nonneg hM.le _)
    _ ≤ _ := lower_from_interval p q hp hq t ht.le hM n h

/-- Distinct full-support probability laws have the matching lower bound. -/
theorem full_support_pair_lower (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hp' : ∀ w, 0 < p w) (hq' : ∀ w, 0 < q w) (hne : p ≠ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (optimalMoment p q)^n / Real.sqrt ((n:ℝ)+1) ≤ pairError p q n := by
  classical
  obtain ⟨t,ht,hM,hopt,hmean⟩ := ExactMLInteriorTilt.full_support_interior p q hp hq hp' hq' hne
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
  have hd : 0 < logRatio p q a-logRatio p q b := by
    have ha' : 0 < logRatio p q a := Real.log_pos ((one_lt_div (hp' a)).mpr ha)
    have hb' : logRatio p q b < 0 :=
      Real.log_neg (div_pos (hq' b) (hp' b)) ((div_lt_one (hp' b)).mpr hb)
    linarith
  have hrpos (w : W) : 0 < tilted p q t w := by
    unfold tilted
    apply div_pos _ hM
    simp only [term,ite_eq_left (show 0 < p w ∧ 0 < q w from ⟨hp' w,hq' w⟩)]
    exact mul_pos (hp' w) (Real.exp_pos _)
  exact interior_pair_lower p q hp hq t ht hM hopt hmean a b (hrpos a) (hrpos b) hd

/-- The complete finite family has matching upper and lower square-root
prefactors when all competing laws have full support and differ from truth. -/
theorem full_support_family_order (p : W → ℝ) (hp : IsPmf p)
    (hp' : ∀ w, 0 < p w) (A : Finset (W → ℝ))
    (hA : ∀ q ∈ A, IsPmf q ∧ (∀ w, 0 < q w) ∧ p ≠ q)
    (q₀ : W → ℝ) (hq₀ : q₀ ∈ A)
    (hmax : ∀ q ∈ A, optimalMoment p q ≤ optimalMoment p q₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (optimalMoment p q₀)^n / Real.sqrt ((n:ℝ)+1) ≤
        eventProb p n (wrongEvent p A n) ∧
      eventProb p n (wrongEvent p A n) ≤
        C * (optimalMoment p q₀)^n / Real.sqrt ((n:ℝ)+1) := by
  classical
  obtain ⟨c,hc,hlow⟩ := full_support_pair_lower p q₀ hp (hA _ hq₀).1 hp'
    (hA _ hq₀).2.1 (hA _ hq₀).2.2
  obtain ⟨C,hC,hupper⟩ := full_support_family_upper p hp hp' A hA q₀ hq₀ hmax
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hlow] with n hn
  refine ⟨hn.trans ?_, hupper n⟩
  unfold pairError
  apply ExactMLFiniteRisk.positive_event_mono _ _ _ _ hp.1
  intro r _ h
  exact ⟨q₀,hq₀,h⟩

section DNA
open ResearchQuestions NoisyReadModel NoisyRecovery

/-- Sharp order in the actual iid noisy known-length experiment for
an identifiable true circular DNA genome and an interior informative rate. -/
theorem noisy_failure_sharp_order (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (hne : ε ≠ 3/4)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L)
    (hident : GenomeSpectrumFibre.spectrumFibreCard S L = 1) :
    ∃ q₀ ∈ alternatives ε S L,
      (∀ q ∈ alternatives ε S L,
        optimalMoment (noisyLaw ε S L) q ≤ optimalMoment (noisyLaw ε S L) q₀) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        c * (optimalMoment (noisyLaw ε S L) q₀)^n / Real.sqrt ((n:ℝ)+1) ≤
          R.failureProbability n ∧
        R.failureProbability n ≤ C * (optimalMoment (noisyLaw ε S L) q₀)^n /
          Real.sqrt ((n:ℝ)+1) := by
  classical
  obtain ⟨q₀,hq₀,hmax,_⟩ := exact_failure_base ε h0.le h1.le S L R
  have hA : ∀ q ∈ alternatives ε S L,
      IsPmf q ∧ (∀ w, 0 < q w) ∧ noisyLaw ε S L ≠ q := by
    intro q hq
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
    refine ⟨noisyLaw_isPmf ε h0.le h1.le D L,noisyLaw_pos ε h0 h1 D L,?_⟩
    intro he
    exact hrot ((KnownLengthIdentifiability.fibre_one_iff_law S L).mp hident D hlen
      ((noisyLaw_eq_iff ε hne S D L).mp he.symm))
  obtain ⟨c,C,hc,hC,hh⟩ := full_support_family_order (noisyLaw ε S L)
    (noisyLaw_isPmf ε h0.le h1.le S L) (noisyLaw_pos ε h0 h1 S L)
    (alternatives ε S L) hA q₀ hq₀ hmax
  refine ⟨q₀,hq₀,hmax,c,C,hc,hC,?_⟩
  filter_upwards [hh] with n hn
  rw [failure_eq]
  exact hn

end DNA

#print axioms interior_pair_lower
#print axioms full_support_pair_lower
#print axioms full_support_family_order
#print axioms noisy_failure_sharp_order
end AssemblyP1.ExactMLSharpLower
