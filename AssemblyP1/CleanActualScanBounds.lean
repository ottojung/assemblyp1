import AssemblyP1.CleanMainComposition
import AssemblyP1.CleanWorkAccounting

/-! Bounds on the sizes of the concrete scans and the one shared table.
The extra zero-height iteration is charged explicitly. These are bounds
on iteration counts, not a claim that the remaining primitives have been
implemented in linear time. -/
namespace AssemblyP1.CleanActualScanBounds
open Finset SourceFaithfulIs ResearchQuestions
open CleanFixedTrie CleanObservedIndex CleanObservedGraph CleanVertexIndex
open CleanLargeScore CleanLargeGuarded CleanGuardedLengthScan CleanSharedLogScan
open CleanLinearRuntime CleanGuardSuccess CleanNearEnumerator CleanIntegerArithmetic
open CleanNearLengthScan CleanPairFlatten CleanWorkAccounting

variable {L K : ℕ}

theorem cap_some (n t : ℕ) (es : List (Arc L K))
    (isRep : Arc L K → Bool) (accepted : Bool) (h : ℕ)
    (hh : capForLarge n t es isRep accepted=some h) :
    h≤ n ∧ largeWorkGuard h es.length (Nat.log 2 (n+L+2)+1) n L workK := by
  unfold capForLarge cap? at hh
  split_ifs at hh with ha hg
  · dsimp only at hh
    split_ifs at hh with hb
    · have hc := Option.some.inj hh
      subst h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      refine ⟨?_,(largeWorkGuardB_eq_true_iff _ _ _ _ _ _).mp hb.2⟩
      exact largeHmax_split_le n _ (by omega)

theorem arc_length_le {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) : (arcList (source x y z)).length≤ a := by
  classical
  rw [arcList_length]
  unfold source
  rw [sample_edges_card]
  unfold observedSupport
  exact Finset.card_image_le.trans (by simp)

def iterations (cap : Option ℕ) : ℕ :=
  match cap with
  | none => 0
  | some h => h+1

theorem iterations_le (n t : ℕ) (es : List (Arc L K))
    (isRep : Arc L K → Bool) (accepted : Bool) (he : es.length≤ n)
    (hL : 2≤ L) (hn : L≤ n) :
    iterations (capForLarge n t es isRep accepted)*(es.length+1) ≤ (workK+2)*n*L := by
  cases hh : capForLarge n t es isRep accepted with
  | none => simp [iterations]
  | some h =>
    obtain ⟨hc,hg⟩ := cap_some n t es isRep accepted h hh
    unfold largeWorkGuard at hg
    have hi : h*(es.length+1)≤ workK*n*L := by
      apply le_trans (Nat.mul_le_mul_left h _) hg
      omega
    simp only [iterations]
    have he' : es.length+1≤ 2*n*L := by nlinarith
    calc
      (h+1)*(es.length+1) = h*(es.length+1)+(es.length+1) := by ring
      _ ≤ workK*n*L+2*n*L := Nat.add_le_add hi he'
      _ = (workK+2)*n*L := by ring

theorem large_cap_log_le (n t : ℕ) (es : List (Arc L K))
    (isRep : Arc L K → Bool) (accepted : Bool) :
    (capForLarge n t es isRep accepted).getD 0*(Nat.log 2 (n+L+2)+1)≤ workK*n*L := by
  cases hh : capForLarge n t es isRep accepted with
  | none => simp
  | some h =>
    obtain ⟨_,hg⟩ := cap_some n t es isRep accepted h hh
    unfold largeWorkGuard at hg
    simp only [Option.getD_some]
    exact (Nat.mul_le_mul_left h (by omega)).trans hg

theorem shared_table_work_le (n t : ℕ) (es : List (Arc L K))
    (isRep : Arc L K → Bool) (accepted : Bool) (hL : 2≤ L) (hn : L≤ n) :
    CleanLogArray.work n L (sharedCap L n t (capForLarge n t es isRep accepted)) ≤
      513*(workK+6)*n*L := by
  let cap := capForLarge n t es isRep accepted
  let lg := Nat.log 2 (n+L+2)+1
  have hl : lg≤ 3*n := by
    dsimp [lg]
    rw [←Nat.log2_eq_log_two]
    have := Nat.log2_le_self (n+L+2)
    have hn4 : 4≤ n ∨ n=2 ∨ n=3 := by omega
    rcases hn4 with h|h|h
    · omega
    · subst n
      have hL' : L=2 := by omega
      subst L
      decide
    · subst n
      interval_cases L <;> decide
  have hnear : L+nearRmax L n t+1≤ 2*L := by
    have := nearRmax_le_half L n t
    omega
  have hcap := large_cap_log_le n t es isRep accepted
  have hsz : max 2 (sharedCap L n t cap)+1 ≤ 2*L+cap.getD 0 := by
    unfold sharedCap
    omega
  calc
    _ ≤ (max 2 (sharedCap L n t cap)+1)*(513*lg) := CleanLogArray.work_le _ _ _
    _ ≤ (2*L+cap.getD 0)*(513*lg) := Nat.mul_le_mul_right _ hsz
    _ = 513*(2*L*lg+cap.getD 0*lg) := by ring
    _ ≤ 513*(6*n*L+workK*n*L) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · nlinarith
      · exact hcap
    _ = _ := by ring

theorem flatMap_length_le {A B : Type} (xs : List A) (f : A → List B) (k : ℕ)
    (hf : ∀ x∈xs,(f x).length≤ k) : (xs.flatMap f).length≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h1 := hf x (List.mem_cons_self)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul]
    omega

theorem nearList_length_le (L n t : ℕ) (x : Fin (n/3) → DNARead L) :
    (nearList L n t x).length≤ nearAttempts L n t := by
  unfold nearList nearAttempts
  simp only [CleanPlacementScan.nearCandidatesScan_eq]
  by_cases h : nearQ t*2≤ n/3
  · rw [dite_eq_left h,ite_eq_left (by omega : 2*nearQ t≤ n/3)]
    apply le_trans (flatMap_length_le _ _ (nearPairList L (nearRmax L n t)).length _)
    · simp
    · intro p hp
      apply (List.length_filterMap_le _ _).trans
      unfold nearCandidates
      exact List.length_filterMap_le _ _
  · rw [dite_eq_right h,ite_eq_right (by omega : ¬2*nearQ t≤ n/3)]
    simp

#print axioms cap_some
#print axioms arc_length_le
#print axioms iterations_le
#print axioms shared_table_work_le
#print axioms nearList_length_le
end AssemblyP1.CleanActualScanBounds
