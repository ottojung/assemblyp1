import AssemblyP1.CleanGuardSuccess

/-! The length-blind large generator, with the input-derived statistical
and work guards. It shares the representative-accuracy event with the
near generator; global coordinate accuracy is not needed separately. -/
namespace AssemblyP1.CleanLargeGuarded
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter CleanGenomeSelection CleanCandidateFilter
open CleanLargeGenerator CleanLinearRuntime CleanGuardSuccess
open GenomeSpectrumFibre EmpiricalDivergence
open scoped Classical BigOperators

def observedSupport (L a : ℕ) (x : Fin a → DNARead L) : Finset (DNARead L) :=
  Finset.univ.image x

def Covered (S : DNAGenome) (L a : ℕ) (x : Fin a → DNARead L) : Prop :=
  ∀ w∈supportEdges S L,∃ i,x i=w

theorem observed_eq (S : DNAGenome) (L a : ℕ) (x : Fin a → DNARead L)
    (hx : tupleLikelihood (circularReadPMF S L) a x≠0)
    (hc : Covered S L a x) : observedSupport L a x=supportEdges S L := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (mem_supportEdges S L _).mpr ((pmf_pos_iff_count S L _).mp
      (positive_observations _ (circularReadPMF_isPmf S L) a x hx i))
  · intro h
    obtain ⟨i,hi⟩ := hc w h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem covered_budget (S : DNAGenome) (L a : ℕ) (t : ℝ) (ht : 1≤t)
    (hn : 2*(S.len:ℝ)^2*t≤a) :
    eventProb (circularReadPMF S L) a (fun x => ¬Covered S L a x) ≤ Real.exp (-t) := by
  classical
  have h := CleanCoverageBudget.coverage_budget S L a t ht hn
  refine le_trans ?_ h
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases he : ¬Covered S L a r
  · have he' : ∃ w∈supportEdges S L,∀ i,r i≠w := by
      unfold Covered at he
      push Not at he
      exact he
    rw [ite_eq_left he,ite_eq_left he']
  · rw [ite_eq_right he]
    split_ifs
    · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
    · rfl

noncomputable def inferredMax (L : ℕ) (E : Finset (DNARead L))
    (R : RepFamily L) (x : DNARead L → ℝ) : ℕ :=
  ⌊(1.1:ℝ)/minimum (R E) x⌋₊

theorem inferredMax_bounds (S : DNAGenome) (L : ℕ) (R : RepFamily L)
    (x : DNARead L → ℝ) (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) x) :
    S.len≤ inferredMax L (supportEdges S L) R x ∧
      inferredMax L (supportEdges S L) R x≤2*S.len ∧
      0 < minimum (R (supportEdges S L)) x := by
  let E := supportEdges S L
  let m := minimum (R E) x
  have hnon : (R E).Nonempty := by
    obtain ⟨w,hw,_⟩ := hunit
    exact ⟨w,hw⟩
  have hmin := minimum_spec (R E) x hnon
  have hpass := truth_passes S L (R E) x m hR hunit hmin hacc
  have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  obtain ⟨hmlo,_⟩ := minimum_accuracy S L (R E) x m hR hunit hmin hacc
  have hmul : (0.99:ℝ)≤ m*(S.len:ℝ) := (div_le_iff₀ hg).mp hmlo
  have hup : (1.1:ℝ)/m≤2*(S.len:ℝ) := by
    apply (div_le_iff₀ hpass.1).mpr
    nlinarith
  refine ⟨Nat.le_floor hpass.2.2.1,?_,hpass.1⟩
  have h := Nat.floor_le (show 0≤(1.1:ℝ)/m from div_nonneg (by norm_num) hpass.1.le)
  have hh : (inferredMax L E R x:ℝ)≤2*(S.len:ℝ) := h.trans hup
  exact_mod_cast hh

noncomputable def guarded (L n t : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x y : Fin (n/3) → DNARead L) : Finset DNAGenome :=
  let E := observedSupport L (n/3) x
  let f := fun w => freq w (n/3) y
  let hmax := inferredMax L E R f
  if largeStatGuard n L t statK ∧ 0 < minimum (R E) f ∧
      largeWorkGuard hmax E.card (Nat.log 2 (n+L+2)+1) n L workK
  then generate L hmax E R rep f else ∅

theorem guarded_disabled (L n t : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x y : Fin (n/3) → DNARead L) (hg : ¬largeStatGuard n L t statK) :
    guarded L n t R rep x y=∅ := by
  unfold guarded
  simp [hg]

theorem guarded_support (S : DNAGenome) (L n t : ℕ)
    (R : RepFamily L) (rep : RepMap L) (x y : Fin (n/3) → DNARead L)
    (he : observedSupport L (n/3) x=supportEdges S L) :
    ∀ D∈guarded L n t R rep x y,supportEdges D L=supportEdges S L := by
  classical
  intro D hD
  unfold guarded at hD
  dsimp only at hD
  split_ifs at hD
  · exact (generate_support _ _ _ _ _ _ D hD).trans he
  · exact False.elim (Finset.notMem_empty _ hD)

theorem guarded_contains_truth (S : DNAGenome) (L n t : ℕ) (hL : 2≤L)
    (hLG : L≤S.len) (hfibre : spectrumFibreCard S L=1)
    (R : RepFamily L) (rep : RepMap L) (x y : Fin (n/3) → DNARead L)
    (he : observedSupport L (n/3) x=supportEdges S L)
    (hg : largeStatGuard n L t statK) (hGn : S.len^2≤n)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) (fun w => freq w (n/3) y))
    (hrep : ∀ w∈supportEdges S L,rep (supportEdges S L) w∈R (supportEdges S L) ∧
      readCount S L w=readCount S L (rep (supportEdges S L) w)) :
    ∃ D∈guarded L n t R rep x y,IsRotation D S := by
  classical
  let E := supportEdges S L
  let f := fun w => freq w (n/3) y
  let hmax := inferredMax L E R f
  obtain ⟨hlo,hhi,hm⟩ := inferredMax_bounds S L R f hR hunit hacc
  have hw := large_work_success S.len L n hmax E.card hL hLG hGn hhi (card_le_len S L)
  obtain ⟨D,hD,hrot⟩ := generate_contains_truth S L hmax hL hlo hfibre R rep f hR hunit hacc hrep
  refine ⟨D,?_,hrot⟩
  unfold guarded
  dsimp only
  rw [he]
  rw [ite_eq_left ⟨hg,hm,hw⟩]
  exact hD

#print axioms observed_eq
#print axioms covered_budget
#print axioms inferredMax_bounds
#print axioms guarded_support
#print axioms guarded_contains_truth
end AssemblyP1.CleanLargeGuarded
