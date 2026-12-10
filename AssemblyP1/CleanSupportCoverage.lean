import AssemblyP1.CleanRepresentativeConcentration
import AssemblyP1.CleanPairProbability
import AssemblyP1.CleanPenaltyScore

/-! Uniform coupon coverage of the clean truth spectrum in block one. -/
namespace AssemblyP1.CleanSupportCoverage
open Finset FiniteReadRecovery CleanRepresentativeConcentration
open CleanPairProbability CleanPenaltyScore
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

theorem missing_type_exp (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (w : W) (a : ℝ) (ha : a ≤ p w) :
    eventProb p n (fun r => ∀ i, r i ≠ w) ≤ Real.exp (-(n:ℝ)*a) := by
  classical
  have hsum : ∑ v : W, (if v=w then p v else 0) = p w := by simp
  have h := avoid_event_bound p n hp (fun v => v=w) a (by rwa [hsum])
  have hbase : 0 ≤ 1-a := by
    have h1 : p w ≤ 1 := by
      rw [← hp.2]
      exact Finset.single_le_sum (fun v _ => hp.1 v) (Finset.mem_univ w)
    linarith
  calc
    _ ≤ (1-a)^n := h
    _ ≤ (Real.exp (-a))^n := pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (-a)]) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

set_option maxHeartbeats 1000000 in
theorem coverage_tail (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (C : Finset W) (a : ℝ) (ha : ∀ w ∈ C, a ≤ p w) :
    eventProb p n (fun r => ∃ w ∈ C, ∀ i, r i ≠ w) ≤
      (C.card:ℝ)*Real.exp (-(n:ℝ)*a) := by
  classical
  calc
    _ ≤ ∑ w ∈ C, eventProb p n (fun r => ∀ i, r i ≠ w) :=
      by
        convert finset_union p hp n C (fun w r => ∀ i, r i ≠ w) using 1
        · unfold eventProb
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> rfl
        · apply Finset.sum_congr rfl
          intro w _
          unfold eventProb
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> rfl
    _ ≤ ∑ _ ∈ C, Real.exp (-(n:ℝ)*a) :=
      Finset.sum_le_sum (fun w hw => missing_type_exp p hp n w a (ha w hw))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

#print axioms missing_type_exp
#print axioms coverage_tail
end AssemblyP1.CleanSupportCoverage
