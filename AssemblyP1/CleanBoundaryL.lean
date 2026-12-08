import AssemblyP1.CleanAdjacentLower
import AssemblyP1.CleanFullLength

/-! The `B = L` boundary of the clean unknown-length problem (Milestone 1).

At `B = L` one read suffices (the full-length shortcut), while with zero
reads no estimator can be correct at both adjacent lengths. -/

namespace AssemblyP1.CleanBoundaryL

open Finset FiniteReadRecovery
open SourceFaithfulIs ResearchQuestions UnbridgeableIdentifiability ResearchPopulation
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-- With no reads the observation is a single empty tuple. -/
theorem eventProb_zero (p : W → ℝ) (E : (Fin 0 → W) → Prop) [DecidablePred E] :
    eventProb p 0 E = if E (fun i => i.elim0) then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 0 → W)) = {fun i => i.elim0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · exact Finset.mem_univ _
    · intro b _
      funext i
      exact i.elim0
  unfold eventProb
  rw [huniv, Finset.sum_singleton]
  have htl : tupleLikelihood p 0 (fun i => i.elim0) = 1 := by
    unfold tupleLikelihood
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  by_cases h : E (fun i => i.elim0)
  · rw [if_pos h, if_pos h, htl]
  · rw [if_neg h, if_neg h]

/-- At `B = L` one read suffices: it is already the full genome. -/
theorem one_read_boundary (S : DNAGenome) :
    eventProb (readLaw S S.len) 1
      (fun r => ¬ IsRotation (CleanFullLength.readGenome S.len_pos (r 0)) S) = 0 :=
  CleanFullLength.first_read_zero_error S 1

/-- With zero reads no estimator can be correct at both adjacent lengths: its
single output cannot be a rotation of two genomes of different lengths. -/
theorem zero_read_impossibility (L : ℕ) (_hL : 2 ≤ L)
    (A : (Fin 0 → DNARead L) → DNAGenome) :
    max
      (eventProb (readLaw (runGenome (L - 1)) L) 0
        (fun r => ¬ IsRotation (A r) (runGenome (L - 1))))
      (eventProb (readLaw (runGenome L) L) 0
        (fun r => ¬ IsRotation (A r) (runGenome L))) = 1 := by
  let r0 : Fin 0 → DNARead L := fun i => i.elim0
  have h0 := eventProb_zero (readLaw (runGenome (L - 1)) L)
    (fun r => ¬ IsRotation (A r) (runGenome (L - 1)))
  have h1 := eventProb_zero (readLaw (runGenome L) L)
    (fun r => ¬ IsRotation (A r) (runGenome L))
  rw [h0, h1]
  have hlenS : (runGenome (L - 1)).len = L := by
    show (L - 1) + 1 = L
    omega
  have hlenT : (runGenome L).len = L + 1 := rfl
  have hnot : ¬ (IsRotation (A r0) (runGenome (L - 1)) ∧
      IsRotation (A r0) (runGenome L)) := by
    rintro ⟨hs, ht⟩
    have e1 := hs.1
    have e2 := ht.1
    omega
  rcases not_and_or.mp hnot with h | h
  · have hfirst : (if ¬ IsRotation (A r0) (runGenome (L - 1)) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left h
    rw [hfirst]
    exact max_eq_left (by split_ifs <;> norm_num)
  · have hsecond : (if ¬ IsRotation (A r0) (runGenome L) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left h
    rw [hsecond]
    exact max_eq_right (by split_ifs <;> norm_num)

#print axioms eventProb_zero
#print axioms one_read_boundary
#print axioms zero_read_impossibility

end AssemblyP1.CleanBoundaryL
