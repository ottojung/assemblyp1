import AssemblyP1.IidStreamMeasure

/-! Countable-prior MAP consistency by first hitting and Hellinger
bounds. The proof does not require an identifiable entire model:
observational twins are allowed if their individual weights are lower. -/
namespace AssemblyP1.CountableMAPConsistency

open MeasureTheory Filter Finset FiniteReadRecovery IidStreamMeasure
open scoped ENNReal BigOperators Classical

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

def weightedBeat (p q : W → ℝ) (c : ℝ) (n : ℕ) (x : ℕ → W) : Prop :=
  tupleLikelihood p n (readPrefix n x) ≤ c * tupleLikelihood q n (readPrefix n x)

def firstHit (p q : W → ℝ) (c : ℝ) (n : ℕ) : Set (ℕ → W) :=
  {x | weightedBeat p q c n x ∧ ∀ k<n, ¬ weightedBeat p q c k x}

def everHit (p q : W → ℝ) (c : ℝ) : Set (ℕ → W) :=
  {x | ∃ n, weightedBeat p q c n x}

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem firstHit_eq_prefixEvent (p q : W → ℝ) (c : ℝ) (n : ℕ) :
    firstHit p q c n = prefixEvent n (fun r =>
      tupleLikelihood p n r ≤ c*tupleLikelihood q n r ∧
      ∀ k, ∀ hk : k<n, ¬ tupleLikelihood p k (fun i => r (Fin.castLE hk.le i)) ≤
        c*tupleLikelihood q k (fun i => r (Fin.castLE hk.le i))) := by
  rfl

theorem firstHit_measurable (p q : W → ℝ) (c : ℝ) (n : ℕ) :
    MeasurableSet (firstHit p q c n) := by
  rw [firstHit_eq_prefixEvent]
  exact prefixEvent_measurable _ _

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem firstHit_pairwise (p q : W → ℝ) (c : ℝ) :
    Pairwise (Function.onFun Disjoint (firstHit p q c)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hy.2 i h hx.1
  · exact hx.2 j h hy.1

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem everHit_eq_union (p q : W → ℝ) (c : ℝ) :
    everHit p q c = ⋃ n, firstHit p q c n := by
  classical
  ext x
  constructor
  · intro h
    change ∃ n, weightedBeat p q c n x at h
    exact Set.mem_iUnion.mpr ⟨Nat.find h,Nat.find_spec h,fun k hk => Nat.find_min h hk⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨n,hn.1⟩

theorem firstHit_compare (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    streamMeasure p hp (firstHit p q c n) ≤
      ENNReal.ofReal c * streamMeasure q hq (firstHit p q c n) := by
  classical
  rw [firstHit_eq_prefixEvent,measure_prefixEvent,measure_prefixEvent,
    ← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  unfold eventProb
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with h
  · exact h.1
  · rw [mul_zero]

/-- The chance that a single competitor ever ties or beats the truth is
at most its weight ratio. First-hit cylinders are disjoint under both
laws, so the bound is valid on an infinite stream. -/
theorem everHit_le_weight (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (c : ℝ) (hc : 0 ≤ c) :
    streamMeasure p hp (everHit p q c) ≤ ENNReal.ofReal c := by
  rw [everHit_eq_union,measure_iUnion (firstHit_pairwise p q c) (firstHit_measurable p q c)]
  calc
    _ ≤ ∑' n, ENNReal.ofReal c * streamMeasure q hq (firstHit p q c n) :=
      ENNReal.tsum_le_tsum (firstHit_compare p q hp hq c hc)
    _ = ENNReal.ofReal c * streamMeasure q hq (⋃ n, firstHit p q c n) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion (firstHit_pairwise p q c) (firstHit_measurable p q c)]
    _ ≤ ENNReal.ofReal c * 1 := by
      have hle : streamMeasure q hq (⋃ n, firstHit p q c n) ≤ 1 := by
        calc
          _ ≤ streamMeasure q hq Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      gcongr
    _ = _ := mul_one _

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem sum_sqrt_tuple (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) (n : ℕ) :
    ∑ r : Fin n → W, Real.sqrt (tupleLikelihood p n r * tupleLikelihood q n r)
      = hellinger p q ^ n := by
  have hfac : ∀ r : Fin n → W,
      Real.sqrt (tupleLikelihood p n r * tupleLikelihood q n r)
        = tupleLikelihood (fun w => Real.sqrt (p w*q w)) n r := by
    intro r
    unfold tupleLikelihood
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (hp.1 (r i)) (hq.1 (r i)))
  simp only [hfac,sum_tupleLikelihood,hellinger]

theorem weighted_pairwise_bound (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    streamMeasure p hp {x | weightedBeat p q c n x} ≤
      ENNReal.ofReal (Real.sqrt c * hellinger p q ^ n) := by
  classical
  change streamMeasure p hp (prefixEvent n (fun r =>
    tupleLikelihood p n r ≤ c*tupleLikelihood q n r)) ≤ _
  rw [measure_prefixEvent]
  apply ENNReal.ofReal_le_ofReal
  rw [← sum_sqrt_tuple p q hp hq n,Finset.mul_sum]
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  split_ifs with h
  · have hp0 := tupleLikelihood_nonneg p n r hp.1
    have hq0 := tupleLikelihood_nonneg q n r hq.1
    have hh : tupleLikelihood p n r ^ 2 ≤
        c * (tupleLikelihood p n r * tupleLikelihood q n r) := by
      have := mul_le_mul_of_nonneg_left h hp0
      nlinarith
    have hs := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hp0,Real.sqrt_mul hc] at hs
    exact hs
  · positivity

/-- A distinguishable competitor eventually loses almost surely. -/
theorem ae_eventually_not_beat (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hne : p ≠ q) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᵐ x ∂streamMeasure p hp, ∀ᶠ n in atTop, ¬ weightedBeat p q c n x := by
  have hρ := (hellinger_lt_one_iff_ne p q hp hq).mpr hne
  have hρ0 := hellinger_nonneg p q
  have hs : Summable (fun n : ℕ => Real.sqrt c * hellinger p q ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_left _
  have ht : (∑' n, streamMeasure p hp {x | weightedBeat p q c n x}) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' n, ENNReal.ofReal (Real.sqrt c * hellinger p q ^ n) :=
        ENNReal.tsum_le_tsum (weighted_pairwise_bound p q hp hq c hc)
      _ = ENNReal.ofReal (∑' n, Real.sqrt c * hellinger p q ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hf := ae_finite_setOfPred_mem ht
  filter_upwards [hf] with x hx
  obtain ⟨N,hN⟩ := hx.bddAbove
  apply eventually_atTop.mpr
  refine ⟨N+1,?_⟩
  intro n hn hbeat
  have hh := hN hbeat
  omega

/-- Countable-model consistency of the weighted likelihood. The only
identifiability assumption is that the fixed truth has strictly larger
weight than every other model with exactly the same law. -/
theorem ae_eventual_unique_MAP {Θ : Type} [Countable Θ]
    (law : Θ → W → ℝ) (hLaw : ∀ d, IsPmf (law d))
    (weight : Θ → ℝ) (hWeight : ∀ d, 0 ≤ weight d)
    (hSum : Summable weight) (s : Θ) (hs : 0 < weight s)
    (hTwin : ∀ d, d ≠ s → law d = law s → weight d < weight s) :
    ∀ᵐ x ∂streamMeasure (law s) (hLaw s),
      ∃ N : ℕ, ∀ n ≥ N, ∀ d, d ≠ s →
        weight d * tupleLikelihood (law d) n (readPrefix n x) <
          weight s * tupleLikelihood (law s) n (readPrefix n x) := by
  classical
  let c : Θ → ℝ := fun d => weight d / weight s
  have hc : ∀ d, 0 ≤ c d := fun d => div_nonneg (hWeight d) hs.le
  have hcs : Summable c := hSum.div_const _
  have hfinite : (∑' d, streamMeasure (law s) (hLaw s)
      (everHit (law s) (law d) (c d))) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' d, ENNReal.ofReal (c d) :=
        ENNReal.tsum_le_tsum (fun d => everHit_le_weight _ _ (hLaw s) (hLaw d) _ (hc d))
      _ = ENNReal.ofReal (∑' d, c d) := (ENNReal.ofReal_tsum_of_nonneg hc hcs).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hf := ae_finite_setOfPred_mem hfinite
  have heach : ∀ᵐ x ∂streamMeasure (law s) (hLaw s),
      ∀ d, d ≠ s → ∀ᶠ n in atTop, ¬ weightedBeat (law s) (law d) (c d) n x := by
    apply ae_all_iff.mpr
    intro d
    by_cases hd : d=s
    · exact Filter.Eventually.of_forall (fun _ h => (h hd).elim)
    by_cases hl : law d=law s
    · filter_upwards [ae_positive_likelihood (law s) (hLaw s)] with x hx
      intro _
      apply Filter.Eventually.of_forall
      intro n
      unfold weightedBeat
      rw [hl]
      have hlt : c d < 1 := (div_lt_one hs).mpr (hTwin d hd hl)
      have hh := mul_lt_mul_of_pos_right hlt (hx n)
      rw [one_mul] at hh
      exact not_le_of_gt hh
    · filter_upwards [ae_eventually_not_beat (law s) (law d) (hLaw s) (hLaw d)
          (Ne.symm hl) (c d) (hc d)] with x hx
      exact fun _ => hx
  filter_upwards [hf,heach] with x hx hxe
  have hev : ∀ᶠ n in atTop, ∀ d ∈ {d | x ∈ everHit (law s) (law d) (c d)},
      d ≠ s → ¬ weightedBeat (law s) (law d) (c d) n x := by
    apply hx.eventually_all.mpr
    intro d _
    by_cases hd : d=s
    · exact Filter.Eventually.of_forall (fun _ h => (h hd).elim)
    · filter_upwards [hxe d hd] with n hn
      exact fun _ => hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨N,?_⟩
  intro n hn d hd
  have hnbeat : ¬ weightedBeat (law s) (law d) (c d) n x := by
    intro hb
    have hm : x ∈ everHit (law s) (law d) (c d) := ⟨n,hb⟩
    exact hN n hn d hm hd hb
  unfold weightedBeat at hnbeat
  have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hnbeat) hs
  change (weight d/weight s * tupleLikelihood (law d) n (readPrefix n x))*weight s <
    tupleLikelihood (law s) n (readPrefix n x)*weight s at hh
  have hcancel : weight d/weight s * tupleLikelihood (law d) n (readPrefix n x)*weight s =
      weight d * tupleLikelihood (law d) n (readPrefix n x) := by
    field_simp
  rw [hcancel,mul_comm (tupleLikelihood (law s) n (readPrefix n x))] at hh
  exact hh

/-- Strong consistency of exact ML on a finite distinguishable family.
Zero candidate read probabilities require no logarithmic conventions. -/
theorem ae_finite_ML_consistent (p : W → ℝ) (hp : IsPmf p)
    (Θ : Finset (W → ℝ)) (hq : ∀ q ∈ Θ, IsPmf q)
    (hne : ∀ q ∈ Θ, p ≠ q) :
    ∀ᵐ x ∂streamMeasure p hp, ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ Θ,
      tupleLikelihood q n (readPrefix n x) < tupleLikelihood p n (readPrefix n x) := by
  classical
  have hall : ∀ᵐ x ∂streamMeasure p hp,
      ∀ q : Θ, ∀ᶠ n in atTop, ¬ weightedBeat p q.val 1 n x := by
    apply ae_all_iff.mpr
    intro q
    exact ae_eventually_not_beat p q.val hp (hq q.val q.property)
      (hne q.val q.property) 1 zero_le_one
  filter_upwards [hall] with x hx
  have he : ∀ᶠ n in atTop, ∀ q : Θ, ¬ weightedBeat p q.val 1 n x :=
    Filter.eventually_all.mpr hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,?_⟩
  intro n hn q hqmem
  have hh := hN n hn ⟨q,hqmem⟩
  simpa [weightedBeat,not_le] using hh

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
/-- The corresponding fixed-sample error probabilities tend to zero
under the same finite-family hypotheses, without assuming a supplied
uniform affinity bound. -/
theorem finite_ML_error_tendsto_zero (p : W → ℝ) (hp : IsPmf p)
    (Θ : Finset (W → ℝ)) (hq : ∀ q ∈ Θ, IsPmf q)
    (hne : ∀ q ∈ Θ, p ≠ q) :
    Tendsto (fun n => eventProb p n (wrongEvent p Θ n)) atTop (nhds 0) := by
  classical
  rcases Finset.eq_empty_or_nonempty Θ with h0|hN
  · exact eventProb_wrong_tendsto_zero p Θ 0 hp hq
      (by simp [h0]) (by norm_num) (by norm_num)
  · obtain ⟨q,hqmem,hmax⟩ := Finset.exists_max_image Θ (hellinger p) hN
    exact eventProb_wrong_tendsto_zero p Θ (hellinger p q) hp hq hmax
      (hellinger_nonneg p q) ((hellinger_lt_one_iff_ne p q hp (hq q hqmem)).mpr (hne q hqmem))

#print axioms ae_finite_ML_consistent
#print axioms finite_ML_error_tendsto_zero
#print axioms ae_eventual_unique_MAP
#print axioms everHit_le_weight
#print axioms ae_eventually_not_beat

end AssemblyP1.CountableMAPConsistency
