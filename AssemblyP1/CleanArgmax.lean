import AssemblyP1.CleanCandidateFilter

/-! A mathematical specification of held-out selection. Classical
choice is used to specify a maximizer; the actual runtime algorithm uses
a streaming comparison of bounded-word approximate scores. -/
namespace AssemblyP1.CleanArgmax
open Finset SourceFaithfulIs ResearchQuestions
open FiniteReadRecovery FiniteReadRecoveryGenome
open CleanCandidateKeys CleanCandidateFilter CleanGenomeSelection
open scoped Classical BigOperators

noncomputable def positiveCandidates (L n : ℕ) (r : Fin n → DNARead L)
    (C : Finset DNAGenome) : Finset DNAGenome :=
  C.filter (fun D => tupleLikelihood (circularReadPMF D L) n r≠0)

theorem exists_best {W : Type*} (C : Finset W) (hC : C.Nonempty) (x : W → ℝ) :
    ∃ w∈C,∀ v∈C,x v≤x w := by
  classical
  let m := (C.image x).max' (hC.image x)
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (Finset.max'_mem (C.image x) (hC.image x))
  refine ⟨w,hw,fun v hv => ?_⟩
  rw [show x w=m from he]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

noncomputable def best (L n : ℕ) (C : Finset DNAGenome)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (fallback : DNAGenome) (r : Fin n → DNARead L) : DNAGenome :=
  if h : (positiveCandidates L n r C).Nonempty then
    Classical.choose (exists_best _ h (fun D => approx D r))
  else fallback

/-- When the truth is present, the maximizer cannot have zero likelihood,
nor can its approximate score be below that of a truth rotation. -/
theorem best_valid (S T : DNAGenome) (L n : ℕ) (C : Finset DNAGenome)
    (hT : T∈C) (hrot : IsRotation T S)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (fallback : DNAGenome) (r : Fin n → DNARead L)
    (hr : tupleLikelihood (circularReadPMF S L) n r≠0) :
    best L n C approx fallback r∈C ∧
    tupleLikelihood (circularReadPMF (best L n C approx fallback r) L) n r≠0 ∧
    approx T r≤approx (best L n C approx fallback r) r := by
  classical
  have hTpos : T∈positiveCandidates L n r C := by
    apply Finset.mem_filter.mpr
    refine ⟨hT,?_⟩
    rwa [rotation_law S T L hrot]
  have hnon : (positiveCandidates L n r C).Nonempty := ⟨T,hTpos⟩
  unfold best
  rw [dite_eq_left hnon]
  have hspec := Classical.choose_spec (exists_best _ hnon (fun D => approx D r))
  exact ⟨(Finset.mem_filter.mp hspec.1).1,(Finset.mem_filter.mp hspec.1).2,
    hspec.2 T hTpos⟩

#print axioms exists_best
#print axioms best_valid
end AssemblyP1.CleanArgmax
