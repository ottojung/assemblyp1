import AssemblyP1.CleanStrongSupport
import AssemblyP1.CleanGraphGuard

/-! Strong connectivity is the exact realizability guard. The
representative preprocessor can now be proved exclusively on
realizable support, with no behavior specified on rejected inputs. -/
namespace AssemblyP1.CleanRealizableGuard
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open PopulationReduction CleanFixedTrie CleanObservedGraph CleanObservedIndex
open CleanLargeScore CleanLargeGuarded CleanAllLengthsStructure CleanMainComposition
open CleanStrongSupport CleanStrongConnectivity CleanConnectivityTransfer

variable {L a b c : ℕ}

theorem source_nonempty (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (ha : 0< a) :
    0< (arcArray (source x y z)).size := by
  classical
  have he : (source x y z |>.map Prod.fst).toFinset=observedSupport L a x :=
    sample_edges_finset x y z
  let w := x ⟨0,ha⟩
  have hw : w∈(source x y z |>.map Prod.fst).toFinset := by
    rw [he]
    exact Finset.mem_image.mpr ⟨⟨0,ha⟩,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_⟩ := (word_range (source x y z) w).mp hw
  exact Nat.zero_lt_of_lt i.isLt

theorem sample_realizable (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (hL : 0< L) (ha : 0< a) :
    strongArcs (arcList (source x y z))=true ↔
      ∃ D : DNAGenome,supportEdges D L=observedSupport L a x := by
  rw [strong_support _ (source_nodup x y z) hL (source_nonempty x y z ha)]
  unfold source
  rw [sample_edges_finset x y z]

def guarded (prep : GraphPrep) : GraphPrep :=
  fun L K arcs =>
    if strongArcs arcs then prep L K arcs
    else ⟨false,fun _ => 0,fun _ => false⟩

def RealizablePrepValid (prep : GraphPrep) : Prop :=
  ∀ L n (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L),
    2≤ L → 0< n/3 →
    let E := observedSupport L (n/3) x
    let es := source x y z
    let info := prep L (CleanVertexIndex.vertexDictionary es).next (arcList es)
    (∃ D : DNAGenome,supportEdges D L=E) →
    info.accepted=true ∧
    (∀ e∈arcList es,info.isRep e=true ↔ e.word∈CleanCanonicalRepresentatives.family L E) ∧
    (∀ e∈arcList es,info.observed e=
      CleanHistogramScore.multiplicity y (CleanCanonicalRepresentatives.representative L E e.word))

theorem guarded_valid (prep : GraphPrep) (hp : RealizablePrepValid prep) :
    GraphValid (guarded prep) := by
  intro L n x y z hL ha
  dsimp only
  unfold guarded
  by_cases hc : strongArcs (arcList (source x y z))=true
  · rw [ite_eq_left hc]
    have hR := (sample_realizable x y z (by omega) ha).mp hc
    have ⟨ha',hf,ho⟩ := hp L n x y z hL ha hR
    refine ⟨?_,fun h => False.elim (h ha'),fun _ => hf,fun _ => ho⟩
    intro _
    obtain ⟨D,hD⟩ := hR
    rw [←hD]
    exact (CleanLargeGenerator.valid_true D L hL).2.2.2.1
  · rw [ite_eq_right hc]
    exact ⟨by simp,fun _ h => hc ((sample_realizable x y z (by omega) ha).mpr h),by simp,by simp⟩

#print axioms sample_realizable
#print axioms guarded_valid
end AssemblyP1.CleanRealizableGuard
