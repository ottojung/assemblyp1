import AssemblyP1.CleanWeightedSelection
import AssemblyP1.FiniteReadRecoveryGenome

/-!
# Actual clean-read penalized score comparison for issue #506

The score penalty is 64^{-(h-L)}. Dropping the common L term has no
effect on ordering. An additive score error of at most 1/8 for each
candidate entails the exact weighted likelihood event needed by
CleanWeightedSelection.
-/
namespace AssemblyP1.CleanPenaltyScore
open Finset FiniteReadRecovery FiniteReadRecoveryGenome CleanWeightedSelection
open SourceFaithfulIs
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

noncomputable def score (p : W → ℝ) (n : ℕ) (r : Fin n → W) (h : ℕ) : ℝ :=
  (∑ i, Real.log (p (r i))) - (h:ℝ)*Real.log 64

noncomputable def penaltyRoot (G h : ℕ) : ℝ :=
  Real.exp (1/8) * (8:ℝ)^G / (8:ℝ)^h

theorem penaltyRoot_nonneg (G h : ℕ) : 0 ≤ penaltyRoot G h := by
  unfold penaltyRoot
  positivity

omit [Fintype W] in theorem exp_score (p : W → ℝ) (n : ℕ) (r : Fin n → W) (h : ℕ)
    (hp : ∀ i, 0 < p (r i)) :
    Real.exp (score p n r h) = tupleLikelihood p n r / (64:ℝ)^h := by
  unfold score tupleLikelihood
  rw [Real.exp_sub, Real.exp_sum, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (64:ℝ))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Real.exp_log (hp i)

theorem penaltyRoot_sq (G h : ℕ) :
    (penaltyRoot G h)^2 = Real.exp (1/4) * (64:ℝ)^G / (64:ℝ)^h := by
  have he : (Real.exp (1/8))^2 = Real.exp (1/4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hp (k : ℕ) : ((8:ℝ)^k)^2 = (64:ℝ)^k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  unfold penaltyRoot
  rw [div_pow, mul_pow, he, hp G, hp h]

omit [Fintype W] in
/-- A comparison of approximate log scores with certified additive error
at most 1/8 implies a weighted likelihood comparison. -/
theorem approximate_implies_weighted (p q : W → ℝ) (n G h : ℕ) (r : Fin n → W)
    (hp : ∀ i, 0 < p (r i)) (hq : ∀ i, 0 < q (r i))
    (a b : ℝ) (ha : |a-score p n r G| ≤ 1/8)
    (hb : |b-score q n r h| ≤ 1/8) (hab : a ≤ b) :
    tupleLikelihood p n r ≤ (penaltyRoot G h)^2 * tupleLikelihood q n r := by
  have hs : score p n r G ≤ score q n r h + 1/4 := by
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    linarith [ha'.1, hb'.2]
  have he := Real.exp_le_exp.mpr hs
  rw [Real.exp_add, exp_score p n r G hp, exp_score q n r h hq] at he
  rw [penaltyRoot_sq]
  have ht := (div_le_iff₀ (show 0 < (64:ℝ)^G by positivity)).mp he
  convert ht using 1
  ring

/-- The clean genome law has integer masses: a positive read has
probability at least the reciprocal of genome length. -/
theorem positive_genome_mass {α : Type*} [Fintype α] [DecidableEq α]
    (S : Genome α) (L : ℕ) (w : Fin L → α) (hp : 0 < circularReadPMF S L w) :
    1/(S.len:ℝ) ≤ circularReadPMF S L w := by
  rw [circularReadPMF_eq_count] at hp ⊢
  have hlen : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  have hc : 0 < (Finset.univ.filter (fun t : Fin S.len => S.window L t = w)).card := by
    have h := (div_pos_iff.mp hp).resolve_right (fun h => not_lt_of_ge hlen.le h.2)
    exact_mod_cast h.1
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hlen.le

theorem affinity_comm (p q : W → ℝ) : hellinger p q = hellinger q p := by
  unfold hellinger
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_comm]

/-- Different support gives a length-uniform gap whenever the candidate
length is at most twice the truth length, even for nonprimitive or
ambiguous competitors. -/
theorem different_support_gap {α : Type*} [Fintype α] [DecidableEq α]
    (S D : Genome α) (L : ℕ) (hlen : D.len ≤ 2*S.len)
    (hdiff : ∃ w : Fin L → α,
      (0 < circularReadPMF S L w ∧ circularReadPMF D L w=0) ∨
      (0 < circularReadPMF D L w ∧ circularReadPMF S L w=0)) :
    1/(4*(S.len:ℝ)) ≤ 1-hellinger (circularReadPMF S L) (circularReadPMF D L) := by
  obtain ⟨w, hw|hw⟩ := hdiff
  · have hm := positive_genome_mass S L w hw.1
    have hg := missing_coordinate_gap _ _ (circularReadPMF_isPmf S L)
      (circularReadPMF_isPmf D L) w hw.2
    have hS : 0 < (S.len:ℝ) := by exact_mod_cast S.len_pos
    have ht : 1/(4*(S.len:ℝ)) ≤ (1/(S.len:ℝ))/2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have hm := positive_genome_mass D L w hw.1
    have hg := missing_coordinate_gap _ _ (circularReadPMF_isPmf D L)
      (circularReadPMF_isPmf S L) w hw.2
    rw [affinity_comm] at hg
    have hD : 0 < (D.len:ℝ) := by exact_mod_cast D.len_pos
    have hlenR : (D.len:ℝ) ≤ 2*(S.len:ℝ) := by exact_mod_cast hlen
    have ht : 1/(4*(S.len:ℝ)) ≤ (1/(D.len:ℝ))/2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

#print axioms exp_score
#print axioms penaltyRoot_sq
#print axioms approximate_implies_weighted
#print axioms positive_genome_mass
#print axioms different_support_gap
end AssemblyP1.CleanPenaltyScore
