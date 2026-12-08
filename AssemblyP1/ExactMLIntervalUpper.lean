import AssemblyP1.IndependentScoreAntiConcentration
import AssemblyP1.FiniteReadRecovery

/-! A direct finite-law interval anti-concentration bound: a positive
two-symbol fair-coin component yields the required square-root order. -/
namespace AssemblyP1.ExactMLIntervalUpper
open FiniteReadRecovery FiniteProductMass FairCoinAtomBound PairMaskLaw
open IndependentScoreAntiConcentration Finset
open scoped BigOperators Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem coin_interval (X : W → ℝ) (a b : W) (hd : 0 < X a-X b)
    (n : ℕ) (m : Fin n → Option W) (z : ℝ) :
    (∑ c : Fin n → Bool,
      if z ≤ ∑ i, X (emit a b (m i) (c i)) ∧
          (∑ i, X (emit a b (m i) (c i))) < z+(X a-X b)
      then coinRow n c else 0) ≤
      Real.sqrt (2/(((active m).card:ℝ)+1)) := by
  classical
  let E := fun c : Fin n → Bool =>
    z ≤ ∑ i, X (emit a b (m i) (c i)) ∧
      (∑ i, X (emit a b (m i) (c i))) < z+(X a-X b)
  change (∑ c, if E c then coinRow n c else 0) ≤ _
  by_cases hex : ∃ c, E c
  · obtain ⟨c0,hc0⟩ := hex
    have hcount (c : Fin n → Bool) (hc : E c) :
        maskedCount (active m) c = maskedCount (active m) c0 := by
      have h1 := row_score_decomp X a b m c
      have h2 := row_score_decomp X a b m c0
      simp only [Rat.smul_def, Rat.cast_natCast] at h1 h2
      dsimp [E] at hc hc0
      rw [h1] at hc
      rw [h2] at hc0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · have hh : (maskedCount (active m) c:ℝ)+1 ≤ maskedCount (active m) c0 := by exact_mod_cast hl
        nlinarith [mul_le_mul_of_nonneg_right hh hd.le, hc.1, hc0.2]
      · have hh : (maskedCount (active m) c0:ℝ)+1 ≤ maskedCount (active m) c := by exact_mod_cast hg
        nlinarith [mul_le_mul_of_nonneg_right hh hd.le, hc0.1, hc.2]
    calc
      _ ≤ ∑ c : Fin n → Bool, if maskedCount (active m) c = maskedCount (active m) c0
          then coinRow n c else 0 := by
        apply sum_le_sum
        intro c _
        by_cases hc : E c
        · simp [hc,hcount c hc]
        · simp only [hc,↓reduceIte]
          split_ifs <;> simp [coinRow]
      _ ≤ _ := by
        simpa [coinRow,Fintype.card_fin] using maskedCount_mass_le (active m) (maskedCount (active m) c0)
  · have hz : (∑ c, if E c then coinRow n c else 0) = 0 := by
      apply sum_eq_zero
      intro c _
      simp [show ¬ E c from fun h => hex ⟨c,h⟩]
    rw [hz]
    exact Real.sqrt_nonneg _

theorem finite_iid_interval_upper (p X : W → ℝ) (hp : IsPmf p)
    (a b : W) (ha : 0 < p a) (hb : 0 < p b) (hd : 0 < X a-X b)
    (n : ℕ) (z : ℝ) :
    eventProb p n (fun r => z ≤ ∑ i, X (r i) ∧
      (∑ i, X (r i)) < z+(X a-X b)) ≤
      Real.sqrt (2 / (((n:ℝ)+1)*maskLaw p a b none)) := by
  classical
  have hab : a ≠ b := by
    intro h
    subst b
    simp at hd
  let E := fun r : Fin n → W => z ≤ ∑ i, X (r i) ∧
      (∑ i, X (r i)) < z+(X a-X b)
  change eventProb p n E ≤ _
  have hpush : eventProb p n E =
      ∑ t : (Fin n → Option W) × (Fin n → Bool),
        if E (emitRow a b t) then pairRow p a b t else 0 := by
    unfold eventProb
    calc
      _ = ∑ r : Fin n → W, ∑ t : (Fin n → Option W) × (Fin n → Bool),
          if emitRow a b t = r ∧ E r then pairRow p a b t else 0 := by
        apply sum_congr rfl
        intro r _
        by_cases h : E r
        · simp only [h, and_true, ↓reduceIte]
          exact (row_emit_mass p a b hab n r).symm
        · simp [h]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [sum_eq_single_of_mem (emitRow a b t) (mem_univ _)]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
  rw [hpush,Fintype.sum_prod_type]
  calc
    _ = ∑ m : Fin n → Option W, maskRow p a b m *
        (∑ c : Fin n → Bool, if E (emitRow a b (m,c)) then coinRow n c else 0) := by
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      by_cases h : E (emitRow a b (m,c)) <;> simp [h,pairRow]
    _ ≤ ∑ m : Fin n → Option W, maskRow p a b m * Real.sqrt (2/(((active m).card:ℝ)+1)) := by
      apply sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (coin_interval X a b hd n m z)
        (weight_nonneg _ (fun _ => maskLaw_nonneg p a b hp.1) m)
    _ ≤ _ := mean_mask_bound p a b hab hp.1 hp.2 ha hb n

#print axioms finite_iid_interval_upper
end AssemblyP1.ExactMLIntervalUpper
