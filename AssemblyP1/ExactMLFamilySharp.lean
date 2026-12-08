import AssemblyP1.ExactMLBoundaryLimit

/-! Sharp finite-family failure classification including support mismatch. -/
namespace AssemblyP1.ExactMLFamilySharp
open FiniteReadRecovery OneSidedMomentBound OneSidedTilt OneSidedExactRate
open ExactMLSharpSupport ExactMLBoundaryLimit Finset Filter
open scoped BigOperators Classical Topology
variable {W : Type} [Fintype W]

def Interior (p q : W → ℝ) : Prop := Favorable p q ∧ mean p q 0 < 0

theorem noninterior_lower (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hi : ¬ Interior p q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(optimalMoment p q)^n ≤ pairError p q n := by
  by_cases hf : Favorable p q
  · have hm : 0 ≤ mean p q 0 := le_of_not_gt (fun h => hi ⟨hf,h⟩)
    have hpos : 0 < optimalMoment p q := by
      obtain ⟨hM,he⟩ := nonnegative_drift_base p q hp hq hf hm
      rwa [he]
    have hlim : ∃ l : ℝ, (1/4:ℝ) < l ∧
        Tendsto (fun n : ℕ => pairError p q n / (optimalMoment p q)^n) atTop (𝓝 l) := by
      rcases hm.eq_or_lt with he | ht
      · exact ⟨1/2,by norm_num,zero_drift_limit p q hp hq hf he.symm⟩
      · exact ⟨1,by norm_num,positive_drift_limit p q hp hq hf ht⟩
    obtain ⟨l,hl,h⟩ := hlim
    refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [h.eventually_const_lt hl] with n hn
    exact ((le_div_iff₀ (pow_pos hpos n)).mp hn.le)
  · refine ⟨1,by norm_num,Eventually.of_forall (fun n => ?_)⟩
    rw [boundary_exact p q hp hq (fun w hw => le_of_not_gt (fun h => hf ⟨w,hw,h⟩)) n,one_mul]

theorem subdominant_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, a^n ≤ b^n/Real.sqrt ((n:ℝ)+1) := by
  let r := a/b
  have hr0 : 0 ≤ r := div_nonneg ha hb.le
  have hr1 : r < 1 := (div_lt_one hb).mpr hab
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*r^n) atTop (𝓝 0) := by
    convert (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) using 1
    · ext n
      ring
    · simp
  filter_upwards [hlim.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn
  have hnr : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hsle : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ)+1 := by
    have hh := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-1)]
  have hh := (mul_le_mul_of_nonneg_right hsle (pow_nonneg hr0 n)).trans hn.le
  dsimp [r] at hh
  rw [div_pow] at hh
  rw [← mul_div_assoc] at hh
  have he := (div_le_iff₀ (pow_pos hb n)).mp hh
  apply (le_div_iff₀ hs).mpr
  simpa [mul_comm] using he

theorem family_zero (p : W → ℝ) (hp : IsPmf p) (A : Finset (W → ℝ))
    (hA : ∀ q ∈ A, IsPmf q) (q₀ : W → ℝ) (hmax : ∀ q ∈ A, optimalMoment p q ≤ optimalMoment p q₀)
    (hz : optimalMoment p q₀ = 0) (n : ℕ) (hn : 0 < n) :
    eventProb p n (wrongEvent p A n) = 0 := by
  have hu := finite_family_optimal_bound p hp A hA n hn
  have he : ∑ q ∈ A, optimalMoment p q ^ n = 0 := by
    apply sum_eq_zero
    intro q hq
    have hh := le_antisymm ((hmax q hq).trans_eq hz) (optimalMoment_nonneg p q hp (hA q hq))
    simp [hh,zero_pow hn.ne']
  rw [he] at hu
  apply le_antisymm hu
  unfold eventProb
  exact sum_nonneg (fun r _ => by split_ifs; exact tupleLikelihood_nonneg p n r hp.1; exact le_rfl)

theorem family_boundary_order (p : W → ℝ) (hp : IsPmf p) (A : Finset (W → ℝ))
    (hA : ∀ q ∈ A, IsPmf q) (q₀ : W → ℝ) (hq₀ : q₀ ∈ A)
    (hmax : ∀ q ∈ A, optimalMoment p q ≤ optimalMoment p q₀)
    (hboundary : ∃ q ∈ A, optimalMoment p q = optimalMoment p q₀ ∧ ¬ Interior p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(optimalMoment p q₀)^n ≤ eventProb p n (wrongEvent p A n) ∧
      eventProb p n (wrongEvent p A n) ≤ C*(optimalMoment p q₀)^n := by
  obtain ⟨q,hq,he,hi⟩ := hboundary
  obtain ⟨c,hc,hl⟩ := noninterior_lower p q hp (hA q hq) hi
  refine ⟨c,A.card,hc,by exact_mod_cast card_pos.mpr ⟨q₀,hq₀⟩,?_⟩
  filter_upwards [hl,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  constructor
  · rw [← he]
    apply hn.trans
    unfold pairError
    exact ExactMLFiniteRisk.positive_event_mono _ _ _ _ hp.1 (fun r _ h => ⟨q,hq,h⟩)
  · apply (finite_family_optimal_bound p hp A hA n hnpos).trans
    calc
      _ ≤ ∑ q ∈ A, (optimalMoment p q₀)^n := sum_le_sum (fun q hq =>
        pow_le_pow_left₀ (optimalMoment_nonneg p q hp (hA q hq)) (hmax q hq) n)
      _ = _ := by simp

theorem family_interior_order (p : W → ℝ) (hp : IsPmf p) (A : Finset (W → ℝ))
    (hA : ∀ q ∈ A, IsPmf q) (q₀ : W → ℝ) (hq₀ : q₀ ∈ A)
    (hmax : ∀ q ∈ A, optimalMoment p q ≤ optimalMoment p q₀)
    (hb : 0 < optimalMoment p q₀)
    (hi : ∀ q ∈ A, optimalMoment p q = optimalMoment p q₀ → Interior p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(optimalMoment p q₀)^n/Real.sqrt ((n:ℝ)+1) ≤ eventProb p n (wrongEvent p A n) ∧
      eventProb p n (wrongEvent p A n) ≤ C*(optimalMoment p q₀)^n/Real.sqrt ((n:ℝ)+1) := by
  classical
  have h0 := hi q₀ hq₀ rfl
  obtain ⟨c,_,hc,_,hl⟩ := negative_drift_pair_order p q₀ hp (hA q₀ hq₀) h0.1 h0.2
  have hu (q : ↥A) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      pairError p q.val n ≤ C*(optimalMoment p q₀)^n/Real.sqrt ((n:ℝ)+1) := by
    rcases lt_or_eq_of_le (hmax q.val q.property) with hlt | he
    · refine ⟨1,by norm_num,?_⟩
      filter_upwards [subdominant_bound _ _ (optimalMoment_nonneg p q.val hp (hA _ q.property)) hb hlt,
        eventually_gt_atTop (0:ℕ)] with n hn hnpos
      simpa only [one_mul,pairError] using (pairwise_optimal_bound p q.val hp (hA _ q.property) n hnpos).trans hn
    · have hh := hi q.val q.property he
      obtain ⟨_,C,_,hC,h⟩ := negative_drift_pair_order p q.val hp (hA _ q.property) hh.1 hh.2
      exact ⟨C,hC,h.mono (fun n hn => by simpa only [he] using hn.2)⟩
  choose C hC hCu using hu
  let Csum := ∑ q : ↥A, C q
  have hCsum : 0 < Csum := (hC ⟨q₀,hq₀⟩).trans_le (single_le_sum (fun q _ => (hC q).le) (mem_univ (⟨q₀,hq₀⟩ : ↥A)))
  refine ⟨c,Csum,hc,hCsum,?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∀ q : ↥A,
      pairError p q.val n ≤ C q*(optimalMoment p q₀)^n/Real.sqrt ((n:ℝ)+1) :=
    Filter.eventually_all.mpr hCu
  filter_upwards [hl,hev] with n hn hnu
  constructor
  · apply hn.1.trans
    unfold pairError
    exact ExactMLFiniteRisk.positive_event_mono _ _ _ _ hp.1 (fun r _ h => ⟨q₀,hq₀,h⟩)
  · apply (eventProb_wrong_le_sum p A n hp).trans
    rw [← sum_attach]
    calc
      _ ≤ ∑ q : ↥A, C q*(optimalMoment p q₀)^n/Real.sqrt ((n:ℝ)+1) := sum_le_sum (fun q _ => hnu q)
      _ = _ := by rw [← sum_div,← sum_mul]

section DNA
open ResearchQuestions NoisyReadModel NoisyRecovery

/-- All substitution rates, including both endpoints, on the full family
of nonrotational same-length circular genomes. -/
theorem noisy_failure_classification (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L) :
    ∃ q₀ ∈ alternatives ε S L,
      let p := noisyLaw ε S L
      let A := alternatives ε S L
      let b := optimalMoment p q₀
      (∀ q ∈ A, optimalMoment p q ≤ b) ∧
      (b = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
      ((∃ q ∈ A, optimalMoment p q = b ∧ ¬ Interior p q) →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          c*b^n ≤ R.failureProbability n ∧ R.failureProbability n ≤ C*b^n) ∧
      ((0 < b ∧ ∀ q ∈ A, optimalMoment p q = b → Interior p q) →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          c*b^n/Real.sqrt ((n:ℝ)+1) ≤ R.failureProbability n ∧
          R.failureProbability n ≤ C*b^n/Real.sqrt ((n:ℝ)+1)) := by
  classical
  obtain ⟨q₀,hq₀,hmax,_⟩ := exact_failure_base ε h0 h1 S L R
  let p := noisyLaw ε S L
  let A := alternatives ε S L
  have hp : IsPmf p := noisyLaw_isPmf ε h0 h1 S L
  have hA : ∀ q ∈ A, IsPmf q := by
    intro q hq
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hq
    exact noisyLaw_isPmf ε h0 h1 D L
  refine ⟨q₀,hq₀,hmax,?_,?_,?_⟩
  · intro hz n hn
    rw [failure_eq]
    exact family_zero p hp A hA q₀ hmax hz n hn
  · intro hb
    obtain ⟨c,C,hc,hC,h⟩ := family_boundary_order p hp A hA q₀ hq₀ hmax hb
    exact ⟨c,C,hc,hC,h.mono (fun n hn => by rw [failure_eq]; exact hn)⟩
  · rintro ⟨hb,hi⟩
    obtain ⟨c,C,hc,hC,h⟩ := family_interior_order p hp A hA q₀ hq₀ hmax hb hi
    exact ⟨c,C,hc,hC,h.mono (fun n hn => by rw [failure_eq]; exact hn)⟩

/-- The zero-noise specialization is exactly the pre-existing clean
strict failure probability, including ties. -/
theorem clean_failure_eq (S : DNAGenome) (L n : ℕ) :
    (NoisyPopulation.generated : NoisyPopulation 0 S L).failureProbability n =
      ResearchStatistics.probability S L n (ResearchStatistics.KnownLengthError S L n) := by
  unfold NoisyPopulation.failureProbability
  rw [probability_zero]
  apply ResearchStatistics.probability_congr
  intro r
  unfold ResearchStatistics.KnownLengthError
  simp only [noisyMultinomialLikelihood_zero, Rat.cast_le]

end DNA

#print axioms clean_failure_eq
#print axioms noisy_failure_classification
#print axioms family_zero
#print axioms family_boundary_order
#print axioms family_interior_order
end AssemblyP1.ExactMLFamilySharp
