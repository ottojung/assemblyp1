import AssemblyP1.CleanRAMNearDriver

/-! The concrete successful placement belongs to the source near list. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPlacementMember
open CleanRAMNearSource CleanNearLengthScan CleanLinearRuntime
open CleanNearEnumerator CleanPlacementScan CleanNearGuarded ResearchQuestions

theorem member {n L t h d : ℕ} (x : Fin (n/3) → DNARead L)
    (hg : nearQ t*2≤n/3) (p : DNARead L × DNARead L)
    (hp : p∈pairList L (n/3) (nearQ t) x hg)
    (hh : L<h) (hc : h≤L+nearRmax L n t) (hd : h≤d+L) (hd' : d≤L)
    (f : DNARead h) (hf : placeScan? L h d p.1 p.2=some f) :
    (⟨h,by omega,f⟩ : DNAGenome)∈nearList L n t x := by
  unfold nearList
  rw [dite_eq_left hg]
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨⟨h,f⟩,?_,?_⟩
  · unfold nearCandidatesScan
    apply List.mem_filterMap.mpr
    exact ⟨(h,d),mem_nearPairList (by omega) hc (by omega) hd',by simp [hf]⟩
  · simp [asGenome,show 0<h by omega]

theorem step_bound (score : DNAGenome → Option ℤ)
    (a : Option (DNAGenome×ℤ)) (D : DNAGenome) (L : ℕ)
    (hD : D.len≤2*L) (ha : ∀ E v,a=some (E,v) → E.len≤2*L) :
    ∀ E v,CleanStreamSelection.step score a D=some (E,v) → E.len≤2*L := by
  intro E v he
  unfold CleanStreamSelection.step at he
  split at he
  · exact ha E v he
  · unfold CleanStreamSelection.pick at he
    split at he
    · have he' := Option.some.inj he
      have hEq : D = E := congrArg Prod.fst he'
      subst E
      exact hD
    · split at he
      · have he' := Option.some.inj he
        have hEq : D = E := congrArg Prod.fst he'
        subst E
        exact hD
      · exact ha E v (by assumption)

end AssemblyP1.CleanRAMNearPlacementMember
