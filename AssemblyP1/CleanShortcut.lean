import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.CleanPairProbability
import AssemblyP1.CleanPenaltyScore
import AssemblyP1.HeavyCycleSpectrum

/-! The early full-length shortcut: for a primitive longer circle the
read compositions cannot all agree. This proves a uniform error bound
without assuming the candidate generator has seen the full support. -/
namespace AssemblyP1.CleanShortcut
open Finset FiniteReadRecovery FiniteReadRecoveryGenome
open SourceFaithfulIs GenomeSpectrumFibre PopulationReduction CleanPairProbability
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

def composition {L : ℕ} (w : Fin L → α) (a : α) : ℕ :=
  ∑ i : Fin L, if w i = a then 1 else 0

omit [Fintype α] in
/-- Rotation preserves each symbol multiplicity. -/
theorem rot_preserves_composition {L : ℕ} (hL : 0<L)
    (u v : Fin L → α) (h : RotEquiv hL u v) (a : α) :
    composition u a = composition v a := by
  obtain ⟨s, hs⟩ := h
  let e : Fin L ≃ Fin L := Equiv.ofBijective
    (fun i => ⟨(i.val+s)%L,Nat.mod_lt _ hL⟩) (by
      apply Finite.injective_iff_bijective.mp
      intro i j hij
      have hh := congrArg Fin.val hij
      change (i.val+s)%L=(j.val+s)%L at hh
      have hi : (((i.val+s)%L)+(L-s%L))%L=i.val := by
        rw [Nat.add_mod i.val s L]
        have hs' : s%L < L := Nat.mod_lt _ hL
        have he : i.val%L+s%L+(L-s%L)=i.val%L+L := by omega
        rw [Nat.mod_add_mod,he,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
        exact Nat.mod_eq_of_lt i.isLt
      have hj : (((j.val+s)%L)+(L-s%L))%L=j.val := by
        rw [Nat.add_mod j.val s L]
        have hs' : s%L < L := Nat.mod_lt _ hL
        have he : j.val%L+s%L+(L-s%L)=j.val%L+L := by omega
        rw [Nat.mod_add_mod,he,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
        exact Nat.mod_eq_of_lt j.isLt
      apply Fin.ext
      rw [←hi,←hj,hh])
  unfold composition
  calc
    _ = ∑ i : Fin L, if u (e i)=a then 1 else 0 :=
      (Equiv.sum_comp e (fun i => if u i=a then (1:ℕ) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show u (e i)=v i from hs i]

omit [Fintype α] in
/-- The telescoping boundary identity for two consecutive windows.
Uses the cyclic group so there are no special cases at the wrap point. -/
theorem consecutive_comp {G k : ℕ} (S : ZMod G → α) (z : ZMod G) (a : α) :
    composition (GenomeOrbitAdapter.window (L:=k+1) S z) a +
      (if S (z+((k+1:ℕ):ZMod G))=a then 1 else 0) =
    composition (GenomeOrbitAdapter.window (L:=k+1) S (z+1)) a +
      (if S z=a then 1 else 0) := by
  unfold composition GenomeOrbitAdapter.window
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  have he : (∑ i : Fin k, if S (z+(i.succ.val:ZMod G))=a then (1:ℕ) else 0) =
      ∑ i : Fin k, if S (z+1+(i.castSucc.val:ZMod G))=a then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hz : z+(i.succ.val:ZMod G)=z+1+(i.castSucc.val:ZMod G) := by
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      ring
    simp only [hz]
  rw [he]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last]
  have hs : z+1+(k:ZMod G)=z+((k+1:ℕ):ZMod G) := by push_cast; ring
  simp only [hs]
  omega

/-- A primitive circle has a pair of length-L windows with different
composition whenever the read is shorter than the circle. -/
theorem distinct_window_compositions {G L : ℕ} [NeZero G]
    (S : ZMod G → α) (hL : 0<L) (hLG : L<G)
    (hp : PopulationReduction.IsPrimitive (GeometricMAPConsistency.finSpelling S)) :
    ∃ z t : ZMod G, ∃ a : α,
      composition (GenomeOrbitAdapter.window (L:=L) S z) a ≠
        composition (GenomeOrbitAdapter.window (L:=L) S t) a := by
  by_contra! hall
  have hfix : GenomeOrbitAdapter.rotWord S (L:ZMod G)=S := by
    funext z
    change S (z+(L:ZMod G))=S z
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
    have h := consecutive_comp (k:=k) S z (S z)
    rw [hall z (z+1) (S z)] at h
    by_contra hne
    apply hne
    simpa [Nat.cast_succ] using h
  have hz := (primitive_iff_free_rotations S).mp hp _ hfix
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hLG] at hv
  omega

/-- A read class of common composition always omits a positive true
read type when L is shorter than the primitive genome. -/
theorem exists_other_composition (S : Genome α) (L : ℕ)
    (hL : 0<L) (hLG : L<S.len) (hp : PopulationReduction.IsPrimitive S.sym)
    (u : Fin L → α) :
    ∃ w : Fin L → α, 1/(S.len:ℝ) ≤ circularReadPMF S L w ∧
      ¬ (∀ a, composition w a=composition u a) := by
  let : NeZero S.len := ⟨S.len_pos.ne'⟩
  let T := zWord S.sym
  have ht : PopulationReduction.IsPrimitive (GeometricMAPConsistency.finSpelling T) := by
    rw [show GeometricMAPConsistency.finSpelling T=S.sym from finSpelling_zWord _]
    exact hp
  obtain ⟨z,t,a,hne⟩ := distinct_window_compositions T hL hLG ht
  have hwin (z : ZMod S.len) : GenomeOrbitAdapter.window (L:=L) T z =
      S.window L ⟨z.val,ZMod.val_lt z⟩ := by
    rw [GeometricMAPConsistency.zmod_window_eq S.len_pos T z]
    rw [show GeometricMAPConsistency.finSpelling T=S.sym from finSpelling_zWord _]
    rfl
  have hpos (z : ZMod S.len) : 1/(S.len:ℝ) ≤
      circularReadPMF S L (GenomeOrbitAdapter.window (L:=L) T z) := by
    rw [hwin z]
    apply CleanPenaltyScore.positive_genome_mass
    unfold circularReadPMF
    have he := Finset.single_le_sum
      (f:=fun j : Fin S.len => if S.window L j = S.window L ⟨z.val,ZMod.val_lt z⟩
        then 1/(S.len:ℝ) else 0)
      (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ ⟨z.val,ZMod.val_lt z⟩)
    simp only [ite_true] at he
    exact lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast S.len_pos)) he
  by_cases h : composition (GenomeOrbitAdapter.window (L:=L) T z) a=composition u a
  · refine ⟨GenomeOrbitAdapter.window T t,hpos t,?_⟩
    exact fun hh => hne (h.trans (hh a).symm)
  · exact ⟨GenomeOrbitAdapter.window T z,hpos z,fun hh => h (hh a)⟩

/-- The conditional mass of all reads having the same composition as
a specified anchor is at most (1-1/G)^m. -/
theorem same_composition_tail (S : Genome α) (L m : ℕ)
    (hL : 0<L) (hLG : L<S.len) (hp : PopulationReduction.IsPrimitive S.sym)
    (u : Fin L → α) :
    eventProb (circularReadPMF S L) m
      (fun r => ∀ i, ∀ a, composition (r i) a=composition u a)
      ≤ (1-1/(S.len:ℝ))^m := by
  classical
  let p := circularReadPMF S L
  let A : (Fin L → α) → Prop := fun w => ¬ ∀ a, composition w a=composition u a
  obtain ⟨w,hw,ha⟩ := exists_other_composition S L hL hLG hp u
  have hmass : 1/(S.len:ℝ) ≤ ∑ v, if A v then p v else 0 := by
    have hs := Finset.single_le_sum
      (f:=fun v => if A v then p v else 0)
      (fun v _ => by split_ifs; exact (circularReadPMF_isPmf S L).1 v; exact le_refl _)
      (Finset.mem_univ w)
    have hw' : A w := ha
    rw [ite_eq_left hw'] at hs
    exact hw.trans hs
  have hmass' : 1/(S.len:ℝ) ≤ ∑ v, @ite ℝ (A v) (Classical.propDecidable _) (p v) 0 := by
    convert hmass using 1
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : A v <;> simp [hv]
  have h := avoid_event_bound p m (circularReadPMF_isPmf S L) A _ hmass'
  refine le_trans ?_ h
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : ∀ i, ∀ a, composition (r i) a=composition u a
  · have hh : ∀ i, ¬ A (r i) := fun i hi => hi (hr i)
    rw [ite_eq_left hr,ite_eq_left hh]
  · have hnon := tupleLikelihood_nonneg p m r (circularReadPMF_isPmf S L).1
    simp only [hr,ite_false]
    split_ifs <;> linarith

/-- Unconditional iid shortcut error bound, using the first read
as anchor and the remaining m independent reads as comparisons. -/
theorem rotation_shortcut_tail (S : Genome α) (L m : ℕ)
    (hL : 0<L) (hLG : L<S.len) (hp : PopulationReduction.IsPrimitive S.sym) :
    eventProb (circularReadPMF S L) (1+m)
      (fun r => ∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0)))
      ≤ (1-1/(S.len:ℝ))^m := by
  classical
  let p := circularReadPMF S L
  let b := (1-1/(S.len:ℝ))^m
  have hbound (u : Fin L → α) :
      eventProb p m (fun r => ∀ i, RotEquiv hL (r i) u) ≤ b := by
    have hm := same_composition_tail S L m hL hLG hp u
    refine le_trans ?_ hm
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : ∀ i, RotEquiv hL (r i) u
    · have hh : ∀ i, ∀ a, composition (r i) a=composition u a :=
        fun i a => rot_preserves_composition hL _ _ (hr i) a
      rw [ite_eq_left hr,ite_eq_left hh]
    · rw [ite_eq_right hr]
      split_ifs
      · exact tupleLikelihood_nonneg p m r (circularReadPMF_isPmf S L).1
      · exact le_refl _
  have hs := CleanSplitProbability.eventProb_split p 1 m
    (fun a r => ∀ i, RotEquiv hL (r i) (a 0))
  have hsplit : eventProb p (1+m)
      (fun r => ∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) =
      ∑ a : Fin 1 → (Fin L → α), tupleLikelihood p 1 a *
        eventProb p m (fun r => ∀ i, RotEquiv hL (r i) (a 0)) := by
    convert hs using 1
    · unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
  change eventProb p (1+m) _ ≤ b
  rw [hsplit]
  calc
    _ ≤ ∑ a : Fin 1 → (Fin L → α), tupleLikelihood p 1 a * b :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (hbound (a 0)) (tupleLikelihood_nonneg p 1 a (circularReadPMF_isPmf S L).1))
    _ = b := by rw [← Finset.sum_mul, sum_tupleLikelihood,
      (circularReadPMF_isPmf S L).2, one_pow, one_mul]

#print axioms rotation_shortcut_tail
#print axioms rot_preserves_composition
#print axioms consecutive_comp
#print axioms distinct_window_compositions
#print axioms exists_other_composition
#print axioms same_composition_tail
end AssemblyP1.CleanShortcut
