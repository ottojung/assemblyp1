import AssemblyP1.GenomeOrbitAdapter
import AssemblyP1.OrientedRigidity

namespace AssemblyP1.SingleExceptionalEdge

open GenomeOrbitAdapter
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G L : ℕ} [NeZero G]

omit [Fintype α] in
/-- An edge of multiplicity one has a unique start in each spelling. -/
theorem unique_start (S : ZMod G → α) (e : Fin L → α)
    (he : mult S e = 1) :
    ∃ z : ZMod G, ∀ i, window S i = e ↔ i = z := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp he
  refine ⟨z, fun i => ?_⟩
  have hh : i ∈ (Finset.univ.filter (fun s : ZMod G => window S s = e)) ↔
      i ∈ ({z} : Finset (ZMod G)) := by rw [hz]
  simpa using hh

omit [Fintype α] in theorem window_mult_pos (S : ZMod G → α) (i : ZMod G) :
    0 < mult (L:=L) S (window S i) := by
  unfold mult
  apply Finset.card_pos.mpr
  exact ⟨i, by simp⟩

omit [Fintype α] [DecidableEq α] [NeZero G] in theorem prefix_next (S : ZMod G → α)
    (i : ZMod G) :
    OrientedRigidity.winPrefix (window (L:=L) S (i+1)) =
      OrientedRigidity.winSuffix (window (L:=L) S i) := by
  funext d
  simp only [OrientedRigidity.winPrefix, OrientedRigidity.winSuffix,
    window, Nat.cast_add, Nat.cast_one]
  congr 1
  abel

omit [Fintype α] in
/-- A complete spectrum with one exceptional edge used once, and a
functional graph after removing that edge, has a singleton cyclic fibre.
The proof cuts at the exceptional edge and follows forced successors. -/
theorem rotation_of_one_exception (S T : ZMod G → α)
    (hL : 0 < L) (e : Fin L → α) (he : mult S e = 1)
    (hdet : ∀ a b, a ≠ e → b ≠ e → 0 < mult S a → 0 < mult S b →
      OrientedRigidity.winPrefix a = OrientedRigidity.winPrefix b → a = b)
    (hspec : mult (L:=L) S = mult T) :
    ∃ j : ZMod G, S = rotWord T j := by
  obtain ⟨s,hs⟩ := unique_start S e he
  obtain ⟨t,ht⟩ := unique_start T e ((congrFun hspec e).symm.trans he)
  have hagree : ∀ j : ℕ, j < G →
      window (L:=L) S (s + (j:ZMod G)) =
        window T (t + (j:ZMod G)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using ((hs s).2 rfl).trans (((ht t).2 rfl).symm)
    | succ j ih =>
      intro hj
      have hne : ((j+1:ℕ):ZMod G) ≠ 0 := by
        intro hz
        have hh := congrArg ZMod.val hz
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj, ZMod.val_zero] at hh
        omega
      have hS : window (L:=L) S (s+((j+1:ℕ):ZMod G)) ≠ e := by
        intro h
        have hh := (hs _).1 h
        exact hne (add_left_cancel (hh.trans (add_zero s).symm))
      have hT : window (L:=L) T (t+((j+1:ℕ):ZMod G)) ≠ e := by
        intro h
        have hh := (ht _).1 h
        exact hne (add_left_cancel (hh.trans (add_zero t).symm))
      apply hdet _ _ hS hT
      · exact window_mult_pos _ _
      · rw [hspec]
        exact window_mult_pos _ _
      · simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, prefix_next]
        rw [ih (by omega)]
  refine ⟨t-s, funext fun z => ?_⟩
  let j : ZMod G := z-s
  have h := congrFun (hagree j.val j.val_lt) (⟨0,hL⟩ : Fin L)
  simp only [window, Nat.cast_zero, add_zero,
    ZMod.natCast_zmod_val] at h
  have hs' : s+j = z := by dsimp [j]; abel
  have ht' : t+j = z+(t-s) := by dsimp [j]; abel
  rw [hs',ht'] at h
  exact h


omit [Fintype α] in
/-- A count-one edge implies that no nonidentity rotation fixes the word. -/
theorem free_rotations_of_one_exception
    (S : ZMod G → α) (e : Fin L → α) (he : mult S e = 1)
    (j : ZMod G) (hfix : rotWord S j = S) : j = 0 := by
  obtain ⟨s,hs⟩ := unique_start S e he
  have hw : window (L:=L) S (s+j) = window S s := by
    funext d
    have h := congrFun hfix (s+(d.val:ZMod G))
    unfold rotWord at h
    unfold window
    convert h using 2; abel
  have hj := (hs (s+j)).mp (hw.trans ((hs s).mpr rfl))
  exact add_left_cancel (hj.trans (add_zero s).symm)

#print axioms rotation_of_one_exception
#print axioms free_rotations_of_one_exception

end AssemblyP1.SingleExceptionalEdge
