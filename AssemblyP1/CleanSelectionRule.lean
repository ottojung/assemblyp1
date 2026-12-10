import AssemblyP1.CleanArgmax
import AssemblyP1.CleanStreamSelection

/-! Selection on the actual retained union of the two generator families.
The selected maximizer may break ties arbitrarily, including a streaming
integer argmax. No equality with Classical.choose is assumed. -/
namespace AssemblyP1.CleanSelectionRule
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeSeparation CleanGenomeFilter GenomeSpectrumFibre
open CleanGenomeSelection CleanConfidenceBudget CleanPenaltyScore
open CleanCandidateFilter CleanArgmax CleanFilterSelection
open scoped Classical BigOperators

theorem retained_confidence_rule (S : DNAGenome) (L n : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (Cnear Clarge : Finset DNAGenome) (u : DNARead L) (hu : 0<readCount S L u)
    (T : DNAGenome) (hT : T∈Cnear∪Clarge) (hTrot : IsRotation T S)
    (hnear : ∀ D∈Cnear,D.len≤2*S.len)
    (hlarge : ∀ D∈Clarge,supportEdges D L=supportEdges S L)
    (R : RepFamily L) (rep : RepMap L) (x : DNARead L → ℝ)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) x)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (t : ℝ) (ht : 1≤t) (hn : 10000*scale S.len L*t≤n)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hvalid : ∀ (T : DNAGenome), T∈retain L R x u (Cnear∪Clarge) →
      ∀ r, tupleLikelihood (circularReadPMF T L) n r≠0 →
      A r∈retain L R x u (Cnear∪Clarge) ∧
      tupleLikelihood (circularReadPMF (A r) L) n r≠0 ∧ approx T r≤approx (A r) r)
    (happrox : ∀ D∈retain L R x u (Cnear∪Clarge),∀ r,
      tupleLikelihood (circularReadPMF D L) n r≠0 →
      |approx D r-score (circularReadPMF D L) n r D.len|≤1/8) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (A r) S)
      ≤2*Real.exp (-t) := by
  classical
  let C := retain L R x u (Cnear∪Clarge)
  let R0 := R (supportEdges S L)
  let m := minimum R0 x
  have hnon : R0.Nonempty := by
    obtain ⟨w,hw,_⟩ := hunit
    exact ⟨w,hw⟩
  have hTc : T∈C := true_retained S T L hLG.le hTrot u hu _ hT R x hR hunit hacc
  have hlen := retained_length_cap S L Cnear Clarge u R x hnear hlarge hR hunit hacc
  have hanchor (D : DNAGenome) (hD : D∈C) : 0<readCount D L u :=
    (Finset.mem_filter.mp hD).2.2.1
  have hpass (D : DNAGenome) (hD : D∈C) (he : supportEdges S L=supportEdges D L) :
      Passes D L R0 x m := by
    have hp := (Finset.mem_filter.mp hD).2.2.2
    rw [←he] at hp
    exact hp
  have hrepD (D : DNAGenome) (he : supportEdges S L=supportEdges D L)
      (w : DNARead L) (hw : w∈supportEdges S L) :
      readCount D L w=readCount D L (rep (supportEdges S L) w) := by
    rw [he]
    exact (hrep D w (he ▸ hw)).2
  exact filter_family_confidence S L n hL hLG hprim hfibre hcard C u T hTc hTrot hlen hanchor
    R0 x m hR hunit (minimum_spec _ _ hnon) hacc hpass
    (rep (supportEdges S L)) (hrep S) (fun D _ he w hw => hrepD D he w hw)
    t ht hn A approx
    (fun r hr => hvalid T hTc r (by rwa [CleanCandidateKeys.rotation_law S T L hTrot])) happrox

#print axioms retained_confidence_rule
end AssemblyP1.CleanSelectionRule
