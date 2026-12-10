import AssemblyP1.CleanConfidenceBudget
import AssemblyP1.CleanGenomeFilter

/-! Discharge the selector's same-support conditions from the common
representative filter. The candidate generation still needs to prove the
existence and budget of such representatives, and the other-support length cap. -/
namespace AssemblyP1.CleanFilterSelection
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeSeparation CleanGenomeFilter GenomeSpectrumFibre
open CleanGenomeSelection CleanConfidenceBudget CleanPenaltyScore
open scoped Classical BigOperators

theorem filter_family_confidence (S : DNAGenome) (L n : ℕ) (hL : 2≤L) (hLG : L<S.len)
    (hprim : S.IsPrimitive) (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (C : Finset DNAGenome) (u : DNARead L) (T : DNAGenome)
    (hT : T∈C) (hTrot : IsRotation T S)
    (hlen : ∀ D∈C,L≤D.len ∧ D.len≤2*S.len)
    (hanchor : ∀ D∈C,0<readCount D L u)
    (R : Finset (DNARead L)) (x : DNARead L → ℝ) (m : ℝ)
    (hR : R⊆supportEdges S L) (hunit : ∃ w∈R,readCount S L w=1)
    (hmin : IsMinimum R x m) (hacc : Accurate S L R x)
    (hpass : ∀ D∈C,supportEdges S L=supportEdges D L → Passes D L R x m)
    (rep : DNARead L → DNARead L)
    (hrepS : ∀ w∈supportEdges S L,rep w∈R ∧ readCount S L w=readCount S L (rep w))
    (hrepD : ∀ D∈C,supportEdges S L=supportEdges D L →
      ∀ w∈supportEdges S L,readCount D L w=readCount D L (rep w))
    (t : ℝ) (ht : 1≤t) (hn : 10000*scale S.len L*t≤n)
    (A : (Fin n → DNARead L) → DNAGenome)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (hvalid : ∀ r,tupleLikelihood (circularReadPMF S L) n r≠0 →
      A r∈C ∧ tupleLikelihood (circularReadPMF (A r) L) n r≠0 ∧
      approx T r≤approx (A r) r)
    (happrox : ∀ D∈C,∀ r,tupleLikelihood (circularReadPMF D L) n r≠0 →
      |approx D r-score (circularReadPMF D L) n r D.len|≤1/8) :
    eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (A r) S)≤2*Real.exp (-t) := by
  have hrep (D : DNAGenome) (hD : D∈C) (he : supportEdges S L=supportEdges D L) :
      ∀ w∈supportEdges S L,∃ v∈R,readCount S L w=readCount S L v ∧ readCount D L w=readCount D L v :=
    fun w hw => ⟨rep w,(hrepS w hw).1,(hrepS w hw).2,hrepD D hD he w hw⟩
  have hs := truth_passes S L R x m hR hunit hmin hacc
  apply selector_confidence_bound S L n hL hLG hprim hfibre hcard C u T hT hTrot
    hlen hanchor _ _ _ t ht hn A approx hvalid happrox
  · intro D hD he
    exact same_support_close S D L R x m hR hunit hmin hacc (hpass D hD he) he (hrep D hD he)
  · intro D hD he hl
    apply (KnownLengthIdentifiability.fibre_one_iff S L).mp hfibre D hl
    exact (passing_same_length_counts S D L R x m hl.symm he hs (hpass D hD he) (hrep D hD he)).symm
  · intro D hD E hE heD heE hl
    have hde : supportEdges D L=supportEdges E L := heD.symm.trans heE
    have hc := passing_same_length_counts D E L R x m hl hde (hpass D hD heD) (hpass E hE heE) (by
      intro w hw
      rw [←heD] at hw
      exact ⟨rep w,(hrepS w hw).1,hrepD D hD heD w hw,hrepD E hE heE w hw⟩)
    exact (KnownLengthIdentifiability.law_eq_iff_count_eq E D L hl).mpr hc

#print axioms filter_family_confidence
end AssemblyP1.CleanFilterSelection
