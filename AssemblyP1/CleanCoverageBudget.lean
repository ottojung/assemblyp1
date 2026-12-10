import AssemblyP1.CleanGeneratorBudget

/-! The coverage bound at a quadratic sample budget. Separate scalar
arithmetic from the finite genome experiment to keep elaboration small. -/
namespace AssemblyP1.CleanCoverageBudget
open Finset FiniteReadRecovery FiniteReadRecoveryGenome
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood CleanAllLengthsStructure
open CleanGenomeSelection CleanGenomeSeparation CleanConfidenceBudget
open CleanSupportCoverage
open scoped Classical BigOperators

theorem scalar_budget (g t n k : ℝ) (hg : 1 ≤ g) (ht : 1 ≤ t)
    (hk : k ≤ g) (hn : 2*g^2*t ≤ n) :
    k*Real.exp (-n*(1/g)) ≤ Real.exp (-t) := by
  have hgpos : 0<g := by linarith
  have hx : 2*g*t ≤ n/g := by
    apply (le_div_iff₀ hgpos).mpr
    nlinarith
  have hgt : g ≤ g*t := by
    simpa using mul_le_mul_of_nonneg_left ht hgpos.le
  have htg : t ≤ g*t := by
    simpa using mul_le_mul_of_nonneg_right hg (show 0≤t by linarith)
  have he : g ≤ Real.exp g := by linarith [Real.add_one_le_exp g]
  calc
    _ ≤ Real.exp g*Real.exp (-n*(1/g)) :=
      mul_le_mul_of_nonneg_right (hk.trans he) (Real.exp_nonneg _)
    _ = Real.exp (g-n/g) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 400000 in
theorem coverage_budget (S : DNAGenome) (L n : ℕ) (t : ℝ) (ht : 1≤t)
    (hn : 2*(S.len:ℝ)^2*t≤n) :
    eventProb (W:=DNARead L) (circularReadPMF S L) n
      (fun (r : Fin n → DNARead L) => ∃ w∈supportEdges S L,∀ i,r i≠w) ≤ Real.exp (-t) := by
  classical
  have hg : (1:ℝ)≤S.len := by exact_mod_cast S.len_pos
  have hcard : ((supportEdges S L).card:ℝ)≤S.len := by
    exact_mod_cast card_le_len S L
  have hm (w : DNARead L) (hw : w∈supportEdges S L) :
      1/(S.len:ℝ)≤circularReadPMF S L w := by
    apply CleanPenaltyScore.positive_genome_mass
    exact (pmf_pos_iff_count S L w).mpr ((mem_supportEdges S L w).mp hw)
  let p : DNARead L → ℝ := circularReadPMF S L
  let C : Finset (DNARead L) := supportEdges S L
  let g : ℝ := S.len
  have hp : IsPmf p := circularReadPMF_isPmf S L
  have hb : ∀ w∈C, 1/g≤p w := hm
  have hh := @coverage_tail (DNARead L) (inferInstance : Fintype (DNARead L)) p hp n C (1/g) hb
  have hs : (C.card:ℝ)*Real.exp (-(n:ℝ)*(1/g)) ≤ Real.exp (-t) :=
    scalar_budget g t n C.card hg ht hcard hn
  refine le_trans ?_ (hh.trans hs)
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases he : ∃ w∈supportEdges S L,∀ i,r i≠w
  · rw [ite_eq_left he]
    have he' : ∃ w∈C,∀ i,r i≠w := he
    rw [ite_eq_left he']
  · rw [ite_eq_right he]
    have he' : ¬ ∃ w∈C,∀ i,r i≠w := he
    rw [ite_eq_right he']

#print axioms scalar_budget
#print axioms coverage_budget
end AssemblyP1.CleanCoverageBudget
