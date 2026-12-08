import AssemblyP1.CleanLargeEvaluation
import AssemblyP1.CleanStreamSelection

/-! The large branch streams only lengths and scores. A valid length
is realized by an Euler word only after the winner is selected. -/
namespace AssemblyP1.CleanLargeLengthSelection
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanObservedIndex CleanGraphBalance CleanLargeCountVector
open CleanIntegerArithmetic CleanIntegerFilter CleanCandidateFilter CleanLargeGenerator
open CleanHistogramScore CleanCertifiedScore CleanLogPrecision
open CleanAllLengthsStructure CleanLargeScore CleanLargeEvaluation CleanGenomeFilter
open CleanStreamSelection

def lengthScore (L K n : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool)
    (logs : ℕ → ℕ) (h : ℕ) : Option ℤ :=
  (evaluateLength L K n h es observed isRep logs).map Prod.snd

def bestLength (L K n hmax : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool)
    (logs : ℕ → ℕ) : Option (ℕ × ℤ) :=
  scan (lengthScore L K n es observed isRep logs) (List.range (hmax+1))

theorem bestLength_valid (L K n hmax : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) (logs : ℕ → ℕ) :
    Valid (lengthScore L K n es observed isRep logs) (List.range (hmax+1))
      (bestLength L K n hmax es observed isRep logs) :=
  scan_valid _ _


open scoped Classical in
theorem score_realization (L n h : ℕ) (hL : 2≤L) (hn : 0<n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (D : DNAGenome) (hlen : D.len=h)
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hR : R (supportEdges D L)⊆supportEdges D L)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R (supportEdges D L))
    (hobs : ∀ e∈arcList (source x y z),observed e=
      CleanHistogramScore.multiplicity y (rep (supportEdges D L) e.word))
    (hcounts : readCount D L=counts L h (supportEdges D L) rep
      (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))) :
    lengthScore L (vertexDictionary (source x y z)).next n
      (arcList (source x y z)) observed isRep (logTable (n+L)) h =
    if keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
          (x ⟨0,hn⟩) D ∧
        tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (intScore L n D z)
    else none := by
  classical
  unfold lengthScore
  rw [eval_spec L n h hL hn x y z R rep observed isRep D hlen hE hR hRep hobs hcounts]
  split_ifs <;> rfl

open scoped Classical in
theorem score_sound (L n h : ℕ) (hL : 2≤L) (hn : 0<n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (E : Finset (DNARead L)) (he : ((source x y z).map Prod.fst).toFinset=E)
    (hR : R E⊆E)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R E)
    (hobs : ∀ e∈arcList (source x y z),observed e=
      CleanHistogramScore.multiplicity y (rep E e.word))
    (hc : WeakConn winPrefix winSuffix E)
    (s : ℤ) (hs : lengthScore L (vertexDictionary (source x y z)).next n
      (arcList (source x y z)) observed isRep (logTable (n+L)) h=some s) :
    ∃ D∈atLength L h E R rep (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)),
      keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)) (x ⟨0,hn⟩) D ∧
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 ∧ intScore L n D z = s := by
  classical
  let es := source x y z
  let f := fun w : DNARead L => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)
  have hv : validate L h (vertexDictionary es).next
      (vector (n/3) h (arcList es) observed)=true := by
    unfold lengthScore at hs
    cases ht : evaluateLength L (vertexDictionary es).next n h
        (arcList es) observed isRep (logTable (n+L)) with
    | none => simp [es,ht] at hs
    | some p =>
      obtain ⟨xs,q⟩ := p
      obtain ⟨heq,hv,_,_,_⟩ := eval_valid _ _ _ _ _ _ ht
      rw [←heq]
      exact hv
  have hv' := (rounded_valid_iff es h (n/3) hn (source_nodup x y z)
    rep (CleanHistogramScore.multiplicity y) observed
    (by rw [he]; exact hobs) (by rw [he]; exact hc)).mp hv
  rw [he] at hv'
  change ValidCounts L h E (counts L h E rep f) at hv'
  obtain ⟨D,hlen,hcounts⟩ := realize_counts L h E _ hv'
  have hE : E=supportEdges D L := by
    ext w
    rw [mem_supportEdges,hcounts]
    exact hv'.2.2.2.2.1 w
  have hsp := score_realization L n h hL hn x y z R rep observed isRep D hlen
    (he.trans hE) (by rw [←hE]; exact hR)
    (by rw [←hE]; exact hRep) (by rw [←hE]; exact hobs)
    (by rw [←hE]; exact hcounts)
  rw [hs] at hsp
  split_ifs at hsp with hk
  · have hp := hk.1.2.2
    have hcond : ValidCounts L h E (counts L h E rep f) ∧
        (0.9:ℝ)/minimum (R E) f≤h ∧ (h:ℝ)≤(1.1:ℝ)/minimum (R E) f ∧
        0 < minimum (R E) f := by
      refine ⟨hv',?_,?_,?_⟩
      · rw [hE,←hlen]; exact hp.2.1
      · rw [hE,←hlen]; exact hp.2.2.1
      · rw [hE]; exact hp.1
    let T := Classical.choose (realize_counts L h E _ hcond.1)
    have hT : T∈atLength L h E R rep f := by
      unfold atLength
      rw [dite_eq_left hcond]
      exact Finset.mem_singleton_self _
    obtain ⟨htlen,htcounts,htv⟩ := atLength_spec L h E R rep f T hT
    have hEt : E=supportEdges T L := by
      ext w
      rw [mem_supportEdges,htcounts]
      exact htv.2.2.2.2.1 w
    have ht := score_realization L n h hL hn x y z R rep observed isRep T htlen
      (he.trans hEt) (by rw [←hEt]; exact hR)
      (by rw [←hEt]; exact hRep) (by rw [←hEt]; exact hobs)
      (by rw [←hEt]; exact htcounts)
    rw [hs] at ht
    split_ifs at ht with hkeep
    · exact ⟨T,hT,hkeep.1,hkeep.2,(Option.some.inj ht).symm⟩

open scoped Classical in
theorem score_complete (L n h : ℕ) (hL : 2≤L) (hn : 0<n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (E : Finset (DNARead L)) (he : ((source x y z).map Prod.fst).toFinset=E)
    (hR : R E⊆E)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R E)
    (hobs : ∀ e∈arcList (source x y z),observed e=
      CleanHistogramScore.multiplicity y (rep E e.word))
    (D : DNAGenome)
    (hd : D∈atLength L h E R rep (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)))
    (hk : keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)) (x ⟨0,hn⟩) D)
    (hp : tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0) :
    lengthScore L (vertexDictionary (source x y z)).next n
      (arcList (source x y z)) observed isRep (logTable (n+L)) h=some (intScore L n D z) := by
  classical
  obtain ⟨hlen,hcounts,hv⟩ := atLength_spec L h E R rep _ D hd
  have hE : E=supportEdges D L := by
    ext w
    rw [mem_supportEdges,hcounts]
    exact hv.2.2.2.2.1 w
  rw [score_realization L n h hL hn x y z R rep observed isRep D hlen
      (he.trans hE) (by rw [←hE]; exact hR)
      (by rw [←hE]; exact hRep) (by rw [←hE]; exact hobs)
      (by rw [←hE]; exact hcounts),ite_eq_left ⟨hk,hp⟩]

/-- A general transfer lemma: maximization over lengths suffices when
the score of each length represents exactly the eligible candidates at
that length. The witnesses are mathematical, not computed in the scan. -/
theorem scan_candidate_transfer {D : Type*} (hmax : ℕ)
    (score : ℕ → Option ℤ) (eligible : ℕ → D → Prop) (value : D → ℤ)
    (sound : ∀ h s, score h=some s → ∃ d,eligible h d ∧ value d=s)
    (complete : ∀ h d,eligible h d → score h=some (value d)) :
    (match scan score (List.range (hmax+1)) with
    | none => ∀ (h : ℕ), h ≤ hmax → ∀ (d : D), ¬ eligible h d
    | some (h,s) => h ≤ hmax ∧ ∃ (d : D), eligible h d ∧ value d = s ∧
        ∀ (j : ℕ), j ≤ hmax → ∀ (other : D), eligible j other → value other ≤ s) := by
  have hv := scan_valid score (List.range (hmax+1))
  cases he : scan score (List.range (hmax+1)) with
  | none =>
    rw [he] at hv
    intro h hh d hd
    have hnone := hv h (List.mem_range.mpr (by omega))
    rw [complete h d hd] at hnone
    contradiction
  | some p =>
    obtain ⟨h,s⟩ := p
    rw [he] at hv
    obtain ⟨hm,hs,hmx⟩ := hv
    obtain ⟨d,hd,hval⟩ := sound h s hs
    refine ⟨by have := List.mem_range.mp hm; omega,d,hd,hval,?_⟩
    intro j hj d' hd'
    exact hmx j (List.mem_range.mpr (by omega)) _ (complete j d' hd')

open scoped Classical in
theorem bestLength_candidates (L n hmax : ℕ) (hL : 2≤L) (hn : 0<n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (E : Finset (DNARead L)) (he : ((source x y z).map Prod.fst).toFinset=E)
    (hR : R E⊆E)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R E)
    (hobs : ∀ e∈arcList (source x y z),observed e=
      CleanHistogramScore.multiplicity y (rep E e.word))
    (hc : WeakConn winPrefix winSuffix E) :
    let f := fun w : DNARead L => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)
    let eligible := fun h D => D∈atLength L h E R rep f ∧
      keep L R f (x ⟨0,hn⟩) D ∧
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    (match bestLength L (vertexDictionary (source x y z)).next n hmax
      (arcList (source x y z)) observed isRep (logTable (n+L)) with
    | none => ∀ (h : ℕ), h ≤ hmax → ∀ (D : DNAGenome), ¬ eligible h D
    | some (h,s) => h ≤ hmax ∧ ∃ (D : DNAGenome), eligible h D ∧ intScore L n D z = s ∧
      ∀ (j : ℕ), j ≤ hmax → ∀ (other : DNAGenome), eligible j other → intScore L n other z ≤ s) := by
  dsimp only
  unfold bestLength
  apply scan_candidate_transfer
  · intro h s hs
    obtain ⟨D,hd,hk,hp,hscore⟩ :=
      score_sound L n h hL hn x y z R rep observed isRep E he hR hRep hobs hc s hs
    exact ⟨D,⟨hd,hk,hp⟩,hscore⟩
  · intro h D hd
    exact score_complete L n h hL hn x y z R rep observed isRep E he hR hRep hobs D hd.1 hd.2.1 hd.2.2

#print axioms bestLength_valid
#print axioms score_realization
#print axioms score_sound
#print axioms score_complete
#print axioms scan_candidate_transfer
#print axioms bestLength_candidates
end AssemblyP1.CleanLargeLengthSelection
