import AssemblyP1.SmallCountHellinger

/-! Uniform linear pairwise separation and the explicit finite-read
recovery bound for the complete primitive-P2 oriented candidate class. -/
namespace AssemblyP1.PrimitiveP2LinearSeparation

open SourceFaithfulIs OrientedRigidity PopulationReduction
open FiniteReadRecovery FiniteReadRecoveryGenome FiniteReadRecoveryP2Complete
open PrimitiveP2FiniteClass PrimitiveP2UniformSeparation SmallCountHellinger
open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem count_le_nodeCount {G L : ℕ} (hG : 0 < G) (S : Fin G → α) (w : Fin L → α) :
    specCount hG S w ≤ nodeCount hG S (winPrefix w) := by
  unfold specCount nodeCount
  apply Finset.card_le_card
  intro t ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have he := (Finset.mem_filter.mp ht).2
  funext k
  exact congrFun he ⟨k.val,by have := k.isLt; omega⟩

omit [Fintype α] in
theorem primitiveP2_read_count_le_two (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hp : PopulationReduction.IsPrimitive S.sym)
    (hP2 : P2 S.len_pos L S.sym) (w : Fin L → α) :
    specCount S.len_pos S.sym w ≤ 2 := by
  apply (count_le_nodeCount S.len_pos S.sym w).trans
  by_cases hLG : L ≤ S.len
  · exact P2RepeatResidual.P2.imp_nodeCount_le_two S.len_pos hL hLG S.sym
      (P2RepeatResidual.IsPrimitive.shiftPrimitive S.len_pos hp) hP2 _
  · have hcap : nodeCount S.len_pos S.sym (winPrefix w) ≤ 1 := by
      unfold nodeCount
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact nodeWindow_injective_of_short S.len_pos S.sym (by omega) hp a b
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    omega

/-- Pairwise separation at the exact constant of the paper, including
read lengths larger than the genome. -/
theorem primitiveP2_linear_gap (S D : Genome α) (L B : ℕ)
    (hL : 2 ≤ L) (hS : PopulationReduction.IsPrimitive S.sym)
    (hD : PopulationReduction.IsPrimitive D.sym)
    (hPS : P2 S.len_pos L S.sym) (hPD : P2 D.len_pos L D.sym)
    (hSB : S.len ≤ B) (hDB : D.len ≤ B)
    (hne : circularReadPMF S L ≠ circularReadPMF D L) :
    1/(64*(B:ℝ)) ≤ 1-hellinger (circularReadPMF S L) (circularReadPMF D L) := by
  have hS_eq : circularReadPMF S L =
      fun w => (specCount S.len_pos S.sym w:ℝ)/S.len := by
    funext w
    exact circularReadPMF_eq_count S L w
  have hD_eq : circularReadPMF D L =
      fun w => (specCount D.len_pos D.sym w:ℝ)/D.len := by
    funext w
    exact circularReadPMF_eq_count D L w
  have hp := circularReadPMF_isPmf S L
  have hq := circularReadPMF_isPmf D L
  rw [hS_eq,hD_eq] at hne ⊢
  rw [hS_eq] at hp
  rw [hD_eq] at hq
  exact normalized_small_count_gap _ _ S.len D.len B
    (by exact_mod_cast S.len_pos) (by exact_mod_cast D.len_pos)
    (by exact_mod_cast hSB) (by exact_mod_cast hDB)
    (primitiveP2_read_count_le_two S L hL hS hPS)
    (primitiveP2_read_count_le_two D L hL hD hPD) hp hq hne

theorem linear_error_bound (L : ℕ) (hL : 2 ≤ L) (S : Genome α)
    (hS : PopulationReduction.IsPrimitive S.sym) (hPS : P2 S.len_pos L S.sym)
    (n : ℕ) :
    eventProb (circularReadPMF S L) n
      (wrongEvent (circularReadPMF S L) (readLawFamily (nonRotationalCandidates L S) L) n)
    ≤ ((readLawFamily (nonRotationalCandidates L S) L).card : ℝ) *
      Real.exp (-(n:ℝ)/(64*(maxLen (α:=α) L:ℝ))) := by
  classical
  let B := maxLen (α:=α) L
  let C := nonRotationalCandidates L S
  let t : ℝ := 1/(64*(B:ℝ))
  have hSB : S.len ≤ B := primitive_P2_len_le S.len_pos S.sym hL hS hPS
  have hB : 0 < B := lt_of_lt_of_le S.len_pos hSB
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have ht : t ≤ 1 := by
    unfold t
    exact (div_le_one (by positivity : 0 < 64*(B:ℝ))).mpr (by linarith)
  have hρ : ∀ D ∈ C, hellinger (circularReadPMF S L) (circularReadPMF D L) ≤ 1-t := by
    intro D hD
    have hAdm := mem_nonRotationalCandidates_adm L hL S D hD
    have hDB : D.len ≤ B := primitive_P2_len_le D.len_pos D.sym hL hAdm.1 hAdm.2
    have hne : circularReadPMF S L ≠ circularReadPMF D L := by
      intro he
      exact mem_nonRotationalCandidates_notRot L hL S D hD
        (equal_laws_imply_rotation_of_primitiveP2 S D L (by omega) hS hPS hAdm he)
    have hh := primitiveP2_linear_gap S D L B hL hS hAdm.1 hPS hAdm.2 hSB hDB hne
    change t ≤ _ at hh
    linarith
  have hcard := circular_wrong_le_card S C L n (1-t) hρ
  have hpow : (1-t)^n ≤ Real.exp (-(n:ℝ)*t) := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr ht) (Real.one_sub_le_exp_neg t) n
    rw [← Real.exp_nat_mul] at hh
    convert hh using 2; ring
  calc
    _ ≤ ((readLawFamily C L).card:ℝ)*(1-t)^n := hcard
    _ ≤ ((readLawFamily C L).card:ℝ)*Real.exp (-(n:ℝ)*t) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = _ := by simp [t,B,C,div_eq_mul_inv]

theorem linear_confidence_bound (L : ℕ) (hL : 2 ≤ L) (S : Genome α)
    (hS : PopulationReduction.IsPrimitive S.sym) (hPS : P2 S.len_pos L S.sym)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (hn : 64*(maxLen (α:=α) L:ℝ) *
      Real.log (((readLawFamily (nonRotationalCandidates L S) L).card:ℝ)/δ) ≤ n) :
    eventProb (circularReadPMF S L) n
      (wrongEvent (circularReadPMF S L) (readLawFamily (nonRotationalCandidates L S) L) n) ≤ δ := by
  have hB : 0 < maxLen (α:=α) L :=
    lt_of_lt_of_le S.len_pos (primitive_P2_len_le S.len_pos S.sym hL hS hPS)
  have hBR : 0 < (maxLen (α:=α) L:ℝ) := by exact_mod_cast hB
  exact (linear_error_bound L hL S hS hPS n).trans
    (card_mul_exp_neg_div_le hδ (by positivity : 0 < 64*(maxLen (α:=α) L:ℝ)) n hn)

#print axioms primitiveP2_read_count_le_two
#print axioms primitiveP2_linear_gap
#print axioms linear_error_bound
#print axioms linear_confidence_bound

end AssemblyP1.PrimitiveP2LinearSeparation
