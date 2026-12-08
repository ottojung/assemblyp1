import AssemblyP1.CleanFilterSelection

/-! Uniform training-block sample budgets for the representative and
global frequency concentration results. -/
namespace AssemblyP1.CleanTrainingBudget
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeConcentration CleanGenomeFilter CleanGenomeSelection
open CleanConfidenceBudget EmpiricalDivergence
open scoped Classical BigOperators

theorem rep_accuracy_budget (S : DNAGenome) (L n : ℕ) (hL : 0<L) (hLG : L<S.len)
    (C : Finset (DNARead L)) (hC : C⊆supportEdges S L)
    (hbudget : ∑ w∈C,readCount S L w ≤ 9*(S.len-L))
    (t : ℝ) (ht : 1≤t) (hn : 1620000*scale S.len L*t≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬Accurate S L C (fun w => freq w n r)) ≤ Real.exp (-t) := by
  let R := 9*(S.len-L)
  have hR : 0<R := by dsimp [R]; omega
  have hG : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hRr : (0:ℝ)<R := by exact_mod_cast hR
  have hscale := scale_ge_gr S.len L hL hLG.le
  have hmul := mul_le_mul_of_nonneg_right hscale (show 0≤1620000*t by linarith)
  have hnr : (2*t)*(90000*(S.len:ℝ)*(R:ℝ))≤n := by
    dsimp [R]
    push_cast
    nlinarith
  have hnRr : (90000:ℝ)*(S.len:ℝ)*(R:ℝ)≤n := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*t by linarith)
      (show 0≤90000*(S.len:ℝ)*(R:ℝ) by positivity)
    nlinarith
  have hnR : 90000*S.len*R≤n := by exact_mod_cast hnRr
  have hnpos : 0<n := by
    have hpos : 0<90000*S.len*R := Nat.mul_pos (Nat.mul_pos (by decide) S.len_pos) hR
    omega
  have htail := genome_rep_tail S L n R hnpos hR C hC hbudget hnR
  have hx : 2*t≤(n:ℝ)/(90000*(S.len:ℝ)*(R:ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr hnr
  refine le_trans ?_ (htail.trans (by
    convert two_exp_budget t ((n:ℝ)/(90000*(S.len:ℝ)*(R:ℝ))) ht hx using 1 <;> ring))
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases he : ¬Accurate S L C (fun w => freq w n r)
  · have he' : ∃ w∈C,1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w| := by
      unfold Accurate at he
      push_neg at he
      obtain ⟨w,hw,herr⟩ := he
      refine ⟨w,hw,?_⟩
      rw [abs_sub_comm]
      have heq : 1/(100*(S.len:ℝ))=(0.01:ℝ)/S.len := by ring
      rw [heq]
      exact herr.le
    rw [ite_eq_left he,ite_eq_left he']
  · rw [ite_eq_right he]
    split_ifs
    · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
    · rfl

theorem global_accuracy_budget (S : DNAGenome) (L n : ℕ) (hL : 0<L)
    (hfar : 3*L≤2*S.len) (t : ℝ) (ht : 1≤t)
    (hn : 360000*scale S.len L*t≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ∃ w,1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w|)
      ≤ Real.exp (-t) := by
  have hG : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hs := scale_far S.len L hL hfar
  have hm := mul_le_mul_of_nonneg_right hs (show 0≤360000*t by linarith)
  have hnr : 2*t*(90000*(S.len:ℝ)^2)≤n := by nlinarith
  have hnRr : (90000:ℝ)*(S.len:ℝ)*(S.len:ℝ)≤n := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*t by linarith)
      (show 0≤90000*(S.len:ℝ)^2 by positivity)
    nlinarith
  have hnR : 90000*S.len*S.len≤n := by exact_mod_cast hnRr
  have hnpos : 0<n := by
    have hpos : 0<90000*S.len*S.len := Nat.mul_pos (Nat.mul_pos (by decide) S.len_pos) S.len_pos
    omega
  have hx : 2*t≤(n:ℝ)/(90000*(S.len:ℝ)^2) :=
    (le_div_iff₀ (by positivity)).mpr hnr
  refine (global_accuracy_tail S L n hnpos hnR).trans ?_
  convert two_exp_budget t ((n:ℝ)/(90000*(S.len:ℝ)^2)) ht hx using 1 <;> ring

#print axioms rep_accuracy_budget
#print axioms global_accuracy_budget
end AssemblyP1.CleanTrainingBudget
