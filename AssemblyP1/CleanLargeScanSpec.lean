import AssemblyP1.CleanGuardedLengthScan
import AssemblyP1.CleanKeySaturation

/-! The large winner represents exactly a retained mathematical candidate,
with a maximum certified score. Disconnected support yields no candidate
at any length. The final realization remains deferred. -/
namespace AssemblyP1.CleanLargeScanSpec
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction OrientedRigidity CleanAllLengthsStructure
open CleanCandidateFilter CleanLargeGuarded CleanLargeGenerator
open CleanObservedGraph CleanLargeScore CleanGuardedLengthScan CleanLargeLengthSelection
open CleanFixedTrie CleanVertexIndex CleanCappedScore CleanLogPrecision CleanCertifiedScore
open CleanExecutableContract CleanGuardSuccess CleanLinearRuntime
open EmpiricalDivergence

theorem freq_eq {L n : ℕ} (y : Fin n → DNARead L) :
    (fun w => freq w n y) = (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/n) := by
  classical
  funext w
  unfold freq hits CleanHistogramScore.multiplicity
  congr 3
  ext i
  simp

theorem guarded_cap_cases (L n t : ℕ) (hn : 0 < n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (hR : R (observedSupport L (n/3) x) ⊆ observedSupport L (n/3) x)
    (hr : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R (observedSupport L (n/3) x)) :
    CleanLargeGuarded.guarded L n t R rep x y =
    match cap? L n t (arcList (source x y z)) isRep with
    | none => ∅
    | some h => generate L h (observedSupport L (n/3) x) R rep (fun w => freq w (n/3) y) := by
  classical
  have hc := cap_eq L n t hn x y z R isRep hR hr
  dsimp only at hc
  rw [←freq_eq y] at hc
  unfold CleanLargeGuarded.guarded
  dsimp only
  rw [hc]
  split_ifs <;> rfl

theorem disconnected_empty (L n t : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x y : Fin (n/3) → DNARead L)
    (hc : ¬WeakConn winPrefix winSuffix (observedSupport L (n/3) x)) :
    CleanLargeGuarded.guarded L n t R rep x y=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hd
  unfold CleanLargeGuarded.guarded at hd
  dsimp only at hd
  split_ifs at hd
  · obtain ⟨h,_,hh⟩ := Finset.mem_biUnion.mp hd
    exact hc (atLength_spec _ _ _ _ _ _ D hh).2.2.2.2.2.1
  · exact Finset.notMem_empty _ hd

/-- Rejecting a support which has no genome realization cannot lose any
candidate, even if the underlying undirected graph is connected. -/
theorem unrealizable_empty (L n t : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x y : Fin (n/3) → DNARead L)
    (hc : ¬ ∃ D : DNAGenome,supportEdges D L=observedSupport L (n/3) x) :
    CleanLargeGuarded.guarded L n t R rep x y=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hd
  unfold CleanLargeGuarded.guarded at hd
  dsimp only at hd
  split_ifs at hd
  · exact hc ⟨D,generate_support _ _ _ _ _ _ D hd⟩
  · exact Finset.notMem_empty _ hd

def runConnected (L K n t : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) (connected : Bool) :
    Option (ℕ × ℤ) :=
  if connected then CleanGuardedLengthScan.run L K n t es observed isRep else none

open scoped Classical in
def Eligible (L n t : ℕ) (hn : 0 < n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L) (D : DNAGenome) : Prop :=
    D∈CleanLargeGuarded.guarded L n t R rep x y ∧
    keep L R (fun w => freq w (n/3) y) (x ⟨0,hn⟩) D ∧
    tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0

/-- The selected length satisfies the exact count-vector equations, so
the final realizer has a precise specification independent of the reads. -/
theorem runAccepted_spec (L n t : ℕ) (hL : 2≤ L) (hn : 0 < n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (connected : Bool)
    (hconn : connected=true → WeakConn winPrefix winSuffix (observedSupport L (n/3) x))
    (hreject : connected≠true → CleanLargeGuarded.guarded L n t R rep x y=∅)
    (hR : R (observedSupport L (n/3) x) ⊆ observedSupport L (n/3) x)
    (hr : connected=true → ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R (observedSupport L (n/3) x))
    (ho : connected=true → ∀ e∈arcList (source x y z),observed e=CleanHistogramScore.multiplicity y
      (rep (observedSupport L (n/3) x) e.word)) :
    let eligible := Eligible L n t hn x y z R rep
    (match runConnected L _ n t (arcList (source x y z)) observed isRep connected with
    | none => ∀ D,¬eligible D
    | some (h,s) => ∃ D, eligible D ∧ D.len=h ∧ intScore L n D z = s ∧
      readCount D L=counts L h (observedSupport L (n/3) x) rep (fun w => freq w (n/3) y) ∧
      ∀ T,eligible T → intScore L n T z ≤ s) := by
  classical
  dsimp only
  unfold runConnected
  by_cases hc : connected=true
  · rw [ite_eq_left hc]
    unfold CleanGuardedLengthScan.run
    have hg := guarded_cap_cases L n t hn x y z R rep isRep hR (hr hc)
    cases hcap : cap? L n t (arcList (source x y z)) isRep with
    | none =>
      rw [hcap] at hg
      dsimp only at hg ⊢
      intro D hd
      exact Finset.notMem_empty _ (hg ▸ hd.1)
    | some cap =>
      rw [hcap] at hg
      dsimp only at hg ⊢
      have htable := bestLength_capped_eq L (vertexDictionary (source x y z)).next n cap (arcList (source x y z)) observed isRep
      simp only [tableLookup] at htable
      rw [htable]
      have he : ((source x y z).map Prod.fst).toFinset=observedSupport L (n/3) x := by
        unfold source
        exact CleanObservedIndex.sample_edges_finset x y z
      have hbest := bestLength_candidates L n cap hL hn x y z R rep observed isRep
        (observedSupport L (n/3) x) he hR (hr hc) (ho hc) (hconn hc)
      rw [←freq_eq y] at hbest
      cases hs : bestLength L (vertexDictionary (source x y z)).next n cap
        (arcList (source x y z)) observed isRep (logTable (n+L)) with
      | none =>
        rw [hs] at hbest
        intro D hd
        have hm := hd.1
        rw [hg] at hm
        obtain ⟨h,hh,hd'⟩ := Finset.mem_biUnion.mp hm
        exact hbest h (by have := Finset.mem_range.mp hh; omega) D ⟨hd',hd.2⟩
      | some p =>
        obtain ⟨h,s⟩ := p
        rw [hs] at hbest
        obtain ⟨hcap',D,hd,hscore,hmax⟩ := hbest
        obtain ⟨hlen,hcount,_⟩ := atLength_spec _ _ _ _ _ _ D hd.1
        refine ⟨D,⟨?_,hd.2⟩,hlen,hscore,hcount,?_⟩
        · rw [hg]
          exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_range.mpr (by omega),hd.1⟩
        · intro T ht
          have hm := ht.1
          rw [hg] at hm
          obtain ⟨j,hj,ht'⟩ := Finset.mem_biUnion.mp hm
          exact hmax j (by have := Finset.mem_range.mp hj; omega) T ⟨ht',ht.2⟩
  · rw [ite_eq_right hc]
    intro D hd
    have he := hreject hc
    exact Finset.notMem_empty _ (he ▸ hd.1)

#print axioms guarded_cap_cases
#print axioms disconnected_empty
#print axioms unrealizable_empty
#print axioms runAccepted_spec
end AssemblyP1.CleanLargeScanSpec
