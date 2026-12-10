import AssemblyP1.CleanSharedLogScan

/-! Compare certified branch scores before invoking the large realizer.
The realizer is a function, not an eagerly constructed genome. -/
namespace AssemblyP1.CleanDeferredWinner
open SourceFaithfulIs ResearchQuestions CleanCandidateKeys

def choose (fallback : DNAGenome) (spell : ℕ → DNAGenome)
    (near : Option (DNAGenome × ℤ)) (large : Option (ℕ × ℤ)) : DNAGenome :=
  match near,large with
  | none,none => fallback
  | some (D,_),none => D
  | none,some (h,_) => spell h
  | some (D,s),some (h,v) => if v ≤ s then D else spell h

theorem choose_spec (L : ℕ) (score : DNAGenome → ℤ)
    (N M : DNAGenome → Prop) (fallback : DNAGenome) (spell : ℕ → DNAGenome)
    (near : Option (DNAGenome × ℤ)) (large : Option (ℕ × ℤ))
    (hn : match near with
      | none => ∀ D, ¬N D
      | some (D,s) => N D ∧ score D=s ∧ ∀ T,N T → score T ≤ s)
    (hm : match large with
      | none => ∀ D, ¬M D
      | some (h,s) => ∃ D,M D ∧ key L (spell h)=key L D ∧ score D=s ∧
          ∀ T,M T → score T ≤ s) :
    ∀ T,N T ∨ M T → ∃ D,(N D ∨ M D) ∧
      key L (choose fallback spell near large)=key L D ∧ score T ≤ score D := by
  intro T hT
  cases near with
  | none =>
    cases large with
    | none => exact False.elim (hT.elim (hn T) (hm T))
    | some p =>
      obtain ⟨h,s⟩ := p
      obtain ⟨D,hD,hk,hs,hmax⟩ := hm
      refine ⟨D,Or.inr hD,hk,?_⟩
      rw [hs]
      exact hT.elim (fun ht => False.elim (hn T ht)) (hmax T)
  | some p =>
    obtain ⟨D,s⟩ := p
    obtain ⟨hD,hs,hmax⟩ := hn
    cases large with
    | none =>
      refine ⟨D,Or.inl hD,rfl,?_⟩
      rw [hs]
      exact hT.elim (hmax T) (fun ht => False.elim (hm T ht))
    | some q =>
      obtain ⟨h,v⟩ := q
      obtain ⟨E,hE,hk,hv,hmax'⟩ := hm
      simp only [choose]
      split_ifs with hc
      · refine ⟨D,Or.inl hD,rfl,?_⟩
        rw [hs]
        exact hT.elim (hmax T) (fun ht => (hmax' T ht).trans hc)
      · refine ⟨E,Or.inr hE,hk,?_⟩
        rw [hv]
        exact hT.elim (fun ht => (hmax T ht).trans (le_of_lt (lt_of_not_ge hc))) (hmax' T)

#print axioms choose_spec
end AssemblyP1.CleanDeferredWinner
