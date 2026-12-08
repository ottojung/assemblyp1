import AssemblyP1.CleanRepresentativeConcentration
import AssemblyP1.CleanGenomeSeparation
import AssemblyP1.CleanSupportCoverage

/-! The representative-weighted concentration lemma handles both the
near generator and the global accuracy condition of the large generator.
For all supported types the multiplicity budget is exactly G, so a
separate dimension-independent L2 concentration theorem is unnecessary. -/
namespace AssemblyP1.CleanGenomeConcentration
open Finset FiniteReadRecovery FiniteReadRecoveryGenome SourceFaithfulIs
open ResearchQuestions ExactReadLikelihood CleanAllLengthsStructure
open CleanRepresentativeConcentration CleanGenomeSeparation EmpiricalDivergence
open scoped Classical BigOperators

theorem genome_rep_tail (S : DNAGenome) (L n R : ℕ) (hn : 0<n) (hR : 0<R)
    (C : Finset (DNARead L)) (hC : C⊆supportEdges S L)
    (hbudget : ∑ w ∈ C, readCount S L w≤R) (hnR : 90000*S.len*R≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ∃ w∈C, 1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w|)
    ≤2*Real.exp (-(n:ℝ)/(90000*(S.len:ℝ)*(R:ℝ))) := by
  have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have hmin (w : DNARead L) (hw : w∈C) : (1:ℝ)≤readCount S L w := by
    exact_mod_cast (show 1≤readCount S L w from (mem_supportEdges S L w).mp (hC hw))
  have hlaw (w : DNARead L) (_ : w∈C) :
      circularReadPMF S L w=(readCount S L w:ℝ)/(S.len:ℝ) := by
    rw [←count_pmf]
  have hbudgetR : ∑ w ∈ C, (readCount S L w:ℝ)≤(R:ℝ) := by exact_mod_cast hbudget
  have hnR' : (90000:ℝ)*(S.len:ℝ)*(R:ℝ)≤n := by exact_mod_cast hnR
  exact representative_tail _ (circularReadPMF_isPmf S L) n hn C
    (fun w => (readCount S L w:ℝ)) S.len R hg hr hmin hlaw hbudgetR hnR'

/-- A zero true coordinate cannot have a positive empirical frequency
on an observation of nonzero likelihood. -/
theorem zero_coordinate_freq (S : DNAGenome) (L n : ℕ) (hn : 0<n)
    (r : Fin n → DNARead L) (hr : tupleLikelihood (circularReadPMF S L) n r≠0)
    (w : DNARead L) (hw : w∉supportEdges S L) :
    freq w n r=0 ∧ circularReadPMF S L w=0 := by
  have hc : readCount S L w=0 := by
    rw [mem_supportEdges] at hw
    omega
  have hp : circularReadPMF S L w=0 := by rw [←count_pmf]; simp [hc]
  refine ⟨?_,hp⟩
  have hnon := (freq_pmf n hn r).1 w
  by_contra hne
  have hpos : 0<freq w n r := lt_of_le_of_ne hnon (Ne.symm hne)
  have h := freq_support _ (circularReadPMF_isPmf S L) n r hr w hpos
  rw [hp] at h
  linarith

theorem global_accuracy_tail (S : DNAGenome) (L n : ℕ) (hn : 0<n)
    (hnG : 90000*S.len*S.len≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ∃ w, 1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w|)
      ≤2*Real.exp (-(n:ℝ)/(90000*(S.len:ℝ)^2)) := by
  classical
  have h := genome_rep_tail S L n S.len hn S.len_pos (supportEdges S L)
    (Finset.Subset.refl _) (le_of_eq (support_sum_eq_len S L)) hnG
  have hform : 90000*(S.len:ℝ)*(S.len:ℝ)=90000*(S.len:ℝ)^2 := by ring
  rw [hform] at h
  refine le_trans ?_ h
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : tupleLikelihood (circularReadPMF S L) n r=0
  · simp [hr]
  · by_cases he : ∃ w, 1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w|
    · obtain ⟨w,hw⟩ := he
      have hs : w∈supportEdges S L := by
        by_contra hnot
        have hz := zero_coordinate_freq S L n hn r hr w hnot
        rw [hz.1,hz.2,sub_self,abs_zero] at hw
        have hp : 0<1/(100*(S.len:ℝ)) := by
          have hh : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
          positivity
        linarith
      have he' : ∃ w, 1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w| := ⟨w,hw⟩
      have he'' : ∃ w∈supportEdges S L, 1/(100*(S.len:ℝ))≤|freq w n r-circularReadPMF S L w| := ⟨w,hs,hw⟩
      rw [ite_eq_left he',ite_eq_left he'']
    · rw [ite_eq_right he]
      split_ifs
      · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
      · rfl

#print axioms genome_rep_tail
#print axioms global_accuracy_tail
end AssemblyP1.CleanGenomeConcentration
