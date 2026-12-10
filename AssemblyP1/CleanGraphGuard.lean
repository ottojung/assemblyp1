import AssemblyP1.CleanConnectivityTransfer
import AssemblyP1.CleanMainComposition

/-! Concrete connectivity guard and its exact safety properties for
the three-block estimator. Representative computation is intentionally
left as a separate obligation. -/
namespace AssemblyP1.CleanGraphGuard
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open PopulationReduction CleanFixedTrie CleanObservedGraph CleanObservedIndex
open CleanLargeScore CleanLargeGuarded CleanAllLengthsStructure
open CleanObservedConnectivity CleanConnectivityTransfer CleanMainComposition

variable {L a b c : ℕ}

theorem sample_connected (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (hL : 0<L) :
    connectedArcs (arcList (source x y z))=true ↔
      WeakConn winPrefix winSuffix (observedSupport L a x) := by
  rw [connected_support _ (source_nodup x y z) hL]
  unfold source
  rw [CleanObservedIndex.sample_edges_finset x y z]

theorem sample_reject (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (hL : 2≤L)
    (hr : connectedArcs (arcList (source x y z))≠true) :
    ¬∃ D : DNAGenome,supportEdges D L=observedSupport L a x := by
  rintro ⟨D,hD⟩
  apply hr
  apply (sample_connected x y z (by omega)).mpr
  rw [←hD]
  exact (CleanLargeGenerator.valid_true D L hL).2.2.2.1

/-- Run a representative preprocessor only after the connectivity check. -/
def guardedPrep (prep : GraphPrep) : GraphPrep :=
  fun L K arcs =>
    if connectedArcs arcs then prep L K arcs
    else ⟨false,fun _ => 0,fun _ => false⟩

/-- The remaining preprocessor contract is required only on connected inputs.
It must still reject any other inputs on which its representative method
cannot produce correct labels, and must never reject realizable support. -/
def ConnectedPrepValid (prep : GraphPrep) : Prop :=
  ∀ L n (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L),
    2≤L → 0<n/3 →
    let E := observedSupport L (n/3) x
    let es := source x y z
    let info := prep L (CleanVertexIndex.vertexDictionary es).next (arcList es)
    connectedArcs (arcList es)=true →
    (info.accepted≠true → ¬∃ D : DNAGenome,supportEdges D L=E) ∧
    (info.accepted=true → ∀ e∈arcList es,info.isRep e=true ↔
      e.word∈CleanCanonicalRepresentatives.family L E) ∧
    (info.accepted=true → ∀ e∈arcList es,info.observed e=
      CleanHistogramScore.multiplicity y (CleanCanonicalRepresentatives.representative L E e.word))

theorem guarded_valid (prep : GraphPrep) (hp : ConnectedPrepValid prep) :
    GraphValid (guardedPrep prep) := by
  intro L n x y z hL ha
  dsimp only
  unfold guardedPrep
  by_cases hc : connectedArcs (arcList (source x y z))=true
  · rw [ite_eq_left hc]
    have h := hp L n x y z hL ha hc
    exact ⟨fun _ => (sample_connected x y z (by omega)).mp hc,h⟩
  · rw [ite_eq_right hc]
    refine ⟨by simp,fun _ => sample_reject x y z hL hc,by simp,by simp⟩

#print axioms sample_connected
#print axioms sample_reject
#print axioms guarded_valid
end AssemblyP1.CleanGraphGuard
