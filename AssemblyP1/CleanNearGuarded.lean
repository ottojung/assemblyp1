import AssemblyP1.CleanNearEnumerator
import AssemblyP1.CleanPairFlatten
import AssemblyP1.CleanGuardSuccess

/-! Connect the executable near placement enumeration to the iid observed
read experiment. The guard and height cap depend only on the input. -/
namespace AssemblyP1.CleanNearGuarded
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome
open CleanLinearRuntime CleanNearEnumerator CleanPairFlatten CleanPairObservation
open CleanGuardSuccess CleanGenomeSelection
open scoped Classical BigOperators

def asGenome (p : Σ h : ℕ, Fin h → DNA) : Option DNAGenome :=
  if hh : 0<p.1 then some ⟨p.1,hh,p.2⟩ else none

noncomputable def candidates (L r q : ℕ) (x : Fin q → DNARead L × DNARead L) :
    Finset DNAGenome :=
  Finset.univ.biUnion (fun i => ((nearCandidates L r (x i).1 (x i).2).filterMap asGenome).toFinset)

theorem candidates_cap (L r q : ℕ) (x : Fin q → DNARead L × DNARead L) :
    ∀ D∈candidates L r q x,D.len≤L+r := by
  classical
  intro D hD
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hD
  obtain ⟨p,hp,hpD⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
  unfold asGenome at hpD
  split_ifs at hpD with hh
  · have hD' := Option.some.inj hpD
    subst D
    unfold nearCandidates at hp
    obtain ⟨hd,hhd,he⟩ := List.mem_filterMap.mp hp
    have hlen : p.1=hd.1 := by
      cases hh : placePair? L hd.1 hd.2 (x i).1 (x i).2 with
      | none => simp [hh] at he
      | some w =>
        have he' : (⟨hd.1,w⟩ : Σ h : ℕ, Fin h → DNA)=p := by simpa [hh] using he
        rw [←he']
    unfold nearPairList at hhd
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hhd
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hj'
    have hjl := List.mem_range.mp hj
    have hk' := congrArg Prod.fst hk
    change p.1≤L+r
    omega

theorem pair_coverage (S : DNAGenome) (L r q : ℕ) (hLG : L<S.len)
    (hr : S.len≤L+r) (a : Fin q → Fin S.len × Fin S.len) (i : Fin q)
    (hi : CleanNearPair.coversNear S.len_pos L (a i).1 (a i).2) :
    ∃ D∈candidates L r q (fun j => observePair S L (a j)),IsRotation D S := by
  classical
  obtain ⟨d,hd1,hd2,he⟩ := hi
  let D : DNAGenome := ⟨S.len,S.len_pos,shift S.len_pos S.sym (a i).1⟩
  refine ⟨D,?_,?_⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨⟨S.len,D.sym⟩,?_,?_⟩
    · change ⟨S.len,D.sym⟩ ∈ nearCandidates L r (S.window L (a i).1) (S.window L (a i).2)
      rw [he]
      exact nearCandidates_coverage S.len_pos S.sym (a i).1 hd2 (by omega) (by omega) hr
    · simp [asGenome,D,S.len_pos]
  · refine ⟨rfl,?_⟩
    change PopulationReduction.RotEquiv S.len_pos D.sym S.sym
    apply CleanAnchorCount.shifted_eq_implies_rotation S.len_pos ⟨0,S.len_pos⟩ (a i).1
    funext j
    simp [CleanAnchorCount.shifted,D,shift,Nat.mod_eq_of_lt j.isLt]

noncomputable def guarded (L n t : ℕ) (x : Fin (n/3) → DNARead L) : Finset DNAGenome :=
  if h : nearQ t*2≤n/3 then
    candidates L (nearRmax L n t) (nearQ t)
      (pairs (fun i => x (Fin.castLE h i)))
  else ∅

theorem guarded_cap (S : DNAGenome) (L n t : ℕ) (hLG : L≤S.len)
    (x : Fin (n/3) → DNARead L) : ∀ D∈guarded L n t x,D.len≤2*S.len := by
  classical
  intro D hD
  unfold guarded at hD
  split_ifs at hD
  · have hc := candidates_cap _ _ _ _ D hD
    have hr : nearRmax L n t≤L := by unfold nearRmax; omega
    omega
  · exact False.elim (Finset.notMem_empty _ hD)

theorem guarded_failure (S : DNAGenome) (L n t : ℕ) (hL : 2≤L)
    (hLG : L<S.len) (hnear : 2*S.len≤3*L) (ht : 1≤t)
    (hn : sampleK*scale S.len L*(t:ℝ)≤n) :
    eventProb (circularReadPMF S L) (n/3)
      (fun x => ¬∃ D∈guarded L n t x,IsRotation D S)≤Real.exp (-(t:ℝ)) := by
  classical
  obtain ⟨hr,hq⟩ := near_guard_success S.len L n t hL hLG hnear ht hn
  have hq' : nearQ t*2≤n/3 := by omega
  let q := nearQ t
  let m := n/3-q*2
  let E := fun x : Fin q → DNARead L × DNARead L =>
    ¬∃ D∈candidates L (nearRmax L n t) q x,IsRotation D S
  have h := prefix_pair_failure S L q m hLG hnear (t:ℝ)
    (by dsimp [q,nearQ]; push_cast; nlinarith [show (0:ℝ)≤t by positivity]) E
    (by
      intro a ha i hi
      exact ha (pair_coverage S L _ q hLG (by omega) a i hi))
  have he : q*2+m=n/3 := by dsimp [q,m]; omega
  -- Reindex the flat prefix through the equality of sample lengths.
  unfold eventProb at h ⊢
  let e : (Fin (q*2+m) → DNARead L) ≃ (Fin (n/3) → DNARead L) :=
    Equiv.arrowCongr (finCongr he) (Equiv.refl _)
  rw [← e.sum_comp]
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro x _
  have hx : guarded L n t (e x)=
      candidates L (nearRmax L n t) q (pairs (fun i => x (Fin.castAdd m i))) := by
    unfold guarded
    rw [dite_eq_left hq']
    congr 2
  have hw : tupleLikelihood (circularReadPMF S L) (n/3) (e x)=
      tupleLikelihood (circularReadPMF S L) (q*2+m) x := by
    unfold tupleLikelihood
    rw [← (finCongr he).prod_comp]
    rfl
  dsimp only at ⊢
  rw [hw]
  by_cases hf : ¬∃ D∈guarded L n t (e x),IsRotation D S
  · have hh : E (pairs (fun i => x (Fin.castAdd m i))) := by simpa only [E,←hx] using hf
    rw [ite_eq_left hf,ite_eq_left hh]
  · have hh : ¬E (pairs (fun i => x (Fin.castAdd m i))) := by simpa only [E,←hx] using hf
    rw [ite_eq_right hf,ite_eq_right hh]

#print axioms candidates_cap
#print axioms pair_coverage
#print axioms guarded_cap
#print axioms guarded_failure
end AssemblyP1.CleanNearGuarded
