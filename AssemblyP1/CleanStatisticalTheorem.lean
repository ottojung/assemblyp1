import AssemblyP1.CleanSupportRepresentatives
import AssemblyP1.CleanFullEstimator
import AssemblyP1.CleanMinimaxDefinition

/-! Close the structural hypotheses of the clean length-blind estimator.
The exact-score specialization is statistical, not a runtime claim. -/
namespace AssemblyP1.CleanStatisticalTheorem
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter GenomeSpectrumFibre CleanGenomeSelection CleanPenaltyScore
open CleanFullEstimator CleanGuardSuccess CleanMinimaxBridge CleanMinimaxDefinition CleanBoundaryL
open scoped Classical BigOperators

def fallback (L : ℕ) : DNAGenome :=
  ⟨max 1 L, by omega, fun _ => 0⟩

noncomputable def withScore (approx : ∀ L, ScoreProvider L)
    (L n s : ℕ) (r : Fin n → DNARead L) : DNAGenome :=
  complete L n s (CleanSupportRepresentatives.RepFamily L)
    (CleanSupportRepresentatives.RepMap L) (approx L) (fallback L) r

def CertifiedScore (approx : ∀ L, ScoreProvider L) : Prop :=
  ∀ L k x y D z,D.len≤k+L →
    tupleLikelihood (circularReadPMF D L) (k-2*(k/3)) z≠0 →
    |approx L k x y D z-score (circularReadPMF D L) (k-2*(k/3)) z D.len|≤1/8

theorem full_error_withScore (approx : ∀ L,ScoreProvider L)
    (S : DNAGenome) (L n s : ℕ) (hL : 2≤L) (hfull : L=S.len) (hn : 0<n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (withScore approx L n s r) S)=0 :=
  full_error S L n s hL hfull hn _ _ _ _

theorem far_error_withScore (approx : ∀ L,ScoreProvider L)
    (hc : CertifiedScore approx) (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (withScore approx L n s r) S)≤dyadic s := by
  apply far_error S L n s hL hLG hprim hfibre
    (CleanJunctionRepresentatives.card_edges_ge S L hprim hLG)
  · exact CleanSupportRepresentatives.RepFamily_sub L _
  · exact CleanSupportRepresentatives.RepMap_count_one L _ S rfl hL hprim hfibre
  · exact CleanSupportRepresentatives.RepMap_cover' L
  · have h := CleanSupportRepresentatives.RepFamily_sum_le L _ S rfl hprim hL hLG
    omega
  · exact hn
  · exact hc L

noncomputable def exactScore (L : ℕ) : ScoreProvider L :=
  fun n _ _ D z => score (circularReadPMF D L) (n-2*(n/3)) z D.len

theorem exactScore_certified : CertifiedScore exactScore := by
  intro L k x y D z _ _
  simp [exactScore]

noncomputable def exactEstimator := withScore exactScore

theorem exact_full_error (S : DNAGenome) (L n s : ℕ) (hL : 2≤L) (hfull : L=S.len) (hn : 0<n) :
    eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (exactEstimator L n s r) S)=0 :=
  full_error_withScore exactScore S L n s hL hfull hn

theorem exact_far_error (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n) :
    eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (exactEstimator L n s r) S)≤dyadic s :=
  far_error_withScore exactScore exactScore_certified S L n s hL hLG hp hf hn

theorem competitive_withScore (approx : ∀ L,ScoreProvider L)
    (hc : CertifiedScore approx)
    (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ)
    (hn : 10000000000*m≤n) :
    ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (withScore approx L n (exponent δ) r) S)≤δ :=
  real_competitiveness (withScore approx) (full_error_withScore approx)
    (fun S L n s hL hLG hp hf _ hn => far_error_withScore approx hc S L n s hL hLG hp hf hn)
    B L m n δ hL hLB hδ0 hδ hm hn

theorem exact_competitive (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ) (hn : 10000000000*m≤n) :
    ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (exactEstimator L n (exponent δ) r) S)≤δ :=
  competitive_withScore exactScore exactScore_certified B L m n δ hL hLB hδ0 hδ hm hn

#print axioms exact_full_error
#print axioms exact_far_error
#print axioms exact_competitive
end AssemblyP1.CleanStatisticalTheorem
