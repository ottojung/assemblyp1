import AssemblyP1.CleanSameSupportSeparation
import AssemblyP1.CleanPenaltyScore

/-! Actual-genome adapter for the clean separation theorem. The sole
remaining combinatorial input here is the primitive window-growth bound. -/
namespace AssemblyP1.CleanGenomeSeparation
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood GenomeSpectrumFibre
open FiniteReadRecovery FiniteReadRecoveryGenome CleanCountComparison
open CleanSameSupportSeparation CleanAllLengthsStructure
open scoped Classical BigOperators

theorem count_pmf (S : DNAGenome) (L : ℕ) :
    (fun w => (readCount S L w:ℝ)/(S.len:ℝ))=circularReadPMF S L := by
  funext w
  rw [circularReadPMF_eq_count]
  rfl

theorem count_total (S : DNAGenome) (L : ℕ) :
    ∑ w : DNARead L, readCount S L w=S.len := by
  rw [readCount_eq_spec]
  exact PopulationReduction.spec_sum_total S.len_pos S.sym

theorem positiveSupport_eq_edges (S : DNAGenome) (L : ℕ) :
    positiveSupport (readCount S L)=supportEdges S L := by
  rfl

/-- Actual truth and candidate, with both possible length orderings.
The candidate need not be primitive or have a singleton fibre. -/
theorem genome_separation_of_card (S D : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hLG : L<S.len)
    (hprim : S.IsPrimitive) (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (hdiff : S.len≠D.len)
    (hlo : (0.89:ℝ)*S.len≤D.len) (hhi : (D.len:ℝ)≤(1.12:ℝ)*S.len)
    (hsupp : ∀ w,0<readCount S L w ↔ 0<readCount D L w)
    (hclose : ∀ w, |circularReadPMF S L w-circularReadPMF D L w|≤(0.061:ℝ)/S.len) :
    (1/500:ℝ)*(Nat.dist S.len D.len:ℝ)/
      ((S.len:ℝ)^2*((S.len-L:ℕ):ℝ)/L)
      ≤1-hellinger (circularReadPMF S L) (circularReadPMF D L) := by
  classical
  have hexcess : (∑ w ∈ positiveSupport (readCount S L), (readCount S L w-1))≤S.len-L := by
    rw [positiveSupport_eq_edges]
    exact (excess_cap_of_card_lower S L hLG.le hcard).trans (by omega)
  have hunit := SingletonBESTDegree.exists_count_one S L hL hprim hfibre
  have hcardS : L+1≤(positiveSupport (readCount S L)).card := by
    rwa [positiveSupport_eq_edges]
  have hsame : positiveSupport (readCount S L)=positiveSupport (readCount D L) := by
    ext w
    simpa [positiveSupport] using hsupp w
  have hcardD : L+1≤(positiveSupport (readCount D L)).card := by rwa [←hsame]
  have hSpos : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  rcases lt_or_gt_of_ne hdiff with hs|hs
  · have hgs : (0.89:ℝ)*S.len≤S.len := by linarith
    have hc : ∀ w, |(readCount S L w:ℝ)/S.len-(readCount D L w:ℝ)/D.len|≤(0.061:ℝ)/S.len := by
      intro w
      simpa only [congrFun (count_pmf S L) w,congrFun (count_pmf D L) w] using hclose w
    have hp : IsPmf (fun w => (readCount S L w:ℝ)/S.len) := by rw [count_pmf]; exact circularReadPMF_isPmf S L
    have hq : IsPmf (fun w => (readCount D L w:ℝ)/D.len) := by rw [count_pmf]; exact circularReadPMF_isPmf D L
    have h := count_separation (readCount S L) (readCount D L) S.len S.len D.len L
      hL hLG hs hgs hhi (count_total S L) (count_total D L) hsupp hc hcardS
      (Or.inl ⟨rfl,hexcess,hunit⟩) hp hq
    rw [count_pmf,count_pmf] at h
    have hd : Nat.dist S.len D.len=D.len-S.len := by simp [Nat.dist,Nat.sub_eq_zero_of_le hs.le]
    rwa [hd]
  · have hhs : (S.len:ℝ)≤(1.12:ℝ)*S.len := by linarith
    have hc : ∀ w, |(readCount D L w:ℝ)/D.len-(readCount S L w:ℝ)/S.len|≤(0.061:ℝ)/S.len := by
      intro w
      rw [abs_sub_comm]
      simpa only [congrFun (count_pmf S L) w,congrFun (count_pmf D L) w] using hclose w
    have hp : IsPmf (fun w => (readCount D L w:ℝ)/D.len) := by rw [count_pmf]; exact circularReadPMF_isPmf D L
    have hq : IsPmf (fun w => (readCount S L w:ℝ)/S.len) := by rw [count_pmf]; exact circularReadPMF_isPmf S L
    have h := count_separation (readCount D L) (readCount S L) S.len D.len S.len L
      hL hLG hs hlo hhs (count_total D L) (count_total S L) (fun w => (hsupp w).symm) hc hcardD
      (Or.inr ⟨rfl,hexcess,hunit⟩) hp hq
    rw [count_pmf,count_pmf,CleanPenaltyScore.affinity_comm] at h
    have hd : Nat.dist S.len D.len=S.len-D.len := by simp [Nat.dist,Nat.sub_eq_zero_of_le hs.le]
    rwa [hd]

#print axioms genome_separation_of_card
end AssemblyP1.CleanGenomeSeparation
