import AssemblyP1.CleanArrayPropagation

/-! Exact write-counter bound for the shared single-pass assignment (#506).

Partial result: `assignReps` threads one shared representative table and a
counter.  The counter is exactly the number of assigned entries, hence at
most `arcs.size`.  This is pure array combinatorics over the `succ`/`seed`
arrays supplied by the caller (built once, no per-edge reconstruction);
no graph, seed, uniqueness, or realizability hypothesis is used.

Explicitly NOT claimed here: degree/`firstOut` table costs, outer-fold
visit counts, unsuccessful chain-visit costs, length-`L` lexicographic
comparison costs, or any end-to-end `graphPrep` runtime bound.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphAssignmentCost

open AssemblyP1.CleanArrayPropagation
open AssemblyP1.CleanObservedGraph

variable {L K : ℕ}

variable (arcs : Array (Arc L K))

abbrev Idx := Fin arcs.size
abbrev Table := Array (Option (Idx arcs))

/-- Assigned arc indices of a representative table. -/
def assigned (a : Table arcs) : Finset (Idx arcs) :=
  Finset.univ.filter (fun i => (a.getD i.val none).isSome)

theorem mem_assigned {a : Table arcs} {i : Idx arcs} :
    i ∈ assigned arcs a ↔ (a.getD i.val none).isSome := by
  unfold assigned
  simp

theorem assigned_replicate_none :
    assigned arcs (Array.replicate arcs.size none) = ∅ := by
  unfold assigned
  rw [Finset.filter_eq_empty_iff]
  intro i _
  rw [getD_replicate_none]
  simp

theorem assigned_setIfInBounds {a : Table arcs} (hsize : a.size = arcs.size)
    (i : Idx arcs) (_hi : a.getD i.val none = none) (s : Idx arcs) :
    assigned arcs (a.setIfInBounds i.val (some s))
      = insert i (assigned arcs a) := by
  ext j
  rw [mem_assigned, Finset.mem_insert, mem_assigned]
  have hlt : i.val < a.size := by rw [hsize]; exact i.isLt
  rw [getD_setIfInBounds _ _ _ _ hlt]
  by_cases h : i.val = j.val
  · have hji : j = i := (Fin.ext h).symm
    subst j
    rw [ite_eq_left rfl]
    simp
  · rw [ite_eq_right h]
    constructor
    · intro hsome; exact Or.inr hsome
    · rintro (heq | hsome)
      · exact absurd (congrArg Fin.val heq) (Ne.symm h)
      · exact hsome

theorem assigned_card_setIfInBounds {a : Table arcs}
    (hsize : a.size = arcs.size) (i : Idx arcs)
    (hi : a.getD i.val none = none) (_s : Idx arcs) :
    (assigned arcs (a.setIfInBounds i.val (some _s))).card
      = (assigned arcs a).card + 1 := by
  rw [assigned_setIfInBounds arcs hsize i hi _s]
  have hnot : i ∉ assigned arcs a := by
    rw [mem_assigned]
    simp [hi]
  rw [Finset.card_insert_of_notMem hnot]

/-- Every write of `markChain` is a fresh assignment, so the returned
counter is exactly the increase of the assigned-entry count. -/
theorem markChain_assigned_card (succ : Array (Option (Idx arcs))) :
    ∀ (fuel : ℕ) (x : Option (Idx arcs)) (s : Idx arcs) (r : Table arcs),
    r.size = arcs.size →
    (assigned arcs (markChain arcs succ fuel x s r).1).card
      = (assigned arcs r).card + (markChain arcs succ fuel x s r).2 := by
  intro fuel
  induction fuel with
  | zero => intro x s r _; rfl
  | succ k ih =>
    intro x s r hsize
    cases x with
    | none => rfl
    | some p =>
      cases hp : r.getD p.val none with
      | some _q => simp only [markChain, hp]; omega
      | none =>
        simp only [markChain, hp]
        let r' := r.setIfInBounds p.val (some s)
        have hsize' : r'.size = arcs.size := by
          unfold r'
          rw [Array.size_setIfInBounds]
          exact hsize
        have hcard : (assigned arcs r').card = (assigned arcs r).card + 1 :=
          assigned_card_setIfInBounds arcs hsize p hp s
        have hrec := ih (succ.getD p.val none) s r' hsize'
        unfold r' at hcard hrec
        omega

/-- A single chain walk writes at most one entry per arc. -/
theorem markChain_writes_le (succ : Array (Option (Idx arcs)))
    (fuel : ℕ) (x : Option (Idx arcs)) (s : Idx arcs) (r : Table arcs)
    (hsize : r.size = arcs.size) :
    (markChain arcs succ fuel x s r).2 ≤ arcs.size := by
  have h := markChain_assigned_card arcs succ fuel x s r hsize
  have hle : (assigned arcs (markChain arcs succ fuel x s r).1).card ≤ arcs.size := by
    have hsub : assigned arcs (markChain arcs succ fuel x s r).1
        ⊆ (Finset.univ : Finset (Idx arcs)) := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- One fold step of the single assignment pass. -/
def assignStep (succ : Array (Option (Idx arcs))) (seed : Array Bool)
    (acc : Table arcs × ℕ) (i : Idx arcs) : Table arcs × ℕ :=
  if seed.getD i.val false then
    let w := markChain arcs succ arcs.size (some i) i acc.1
    (w.1, acc.2 + w.2)
  else acc

theorem assignReps_eq_foldl (succ : Array (Option (Idx arcs)))
    (seed : Array Bool) :
    assignReps arcs succ seed =
      (List.finRange arcs.size).foldl (assignStep arcs succ seed)
        (Array.replicate arcs.size none, 0) := rfl

/-- The fold maintains the exact identity between its counter and the
number of assigned entries in the shared table. -/
theorem fold_assigned_card (succ : Array (Option (Idx arcs)))
    (seed : Array Bool) :
    ∀ (l : List (Idx arcs)) (acc : Table arcs × ℕ),
    acc.1.size = arcs.size →
    (assigned arcs acc.1).card = acc.2 →
    (assigned arcs (l.foldl (assignStep arcs succ seed) acc).1).card
      = (l.foldl (assignStep arcs succ seed) acc).2 := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons x xs ih =>
    intro acc hsize hcard
    rw [List.foldl_cons]
    apply ih
    · unfold assignStep
      by_cases hx : seed.getD x.val false
      · rw [ite_eq_left hx]
        exact markChain_size arcs succ arcs.size (some x) x acc.1 ▸ hsize
      · rw [ite_eq_right hx]
        exact hsize
    · unfold assignStep
      by_cases hx : seed.getD x.val false
      · rw [ite_eq_left hx]
        have hm := markChain_assigned_card arcs succ arcs.size (some x) x acc.1 hsize
        dsimp only
        omega
      · rw [ite_eq_right hx]
        exact hcard

/-- The returned write counter is exactly the assigned-entry count of the
final shared table. -/
theorem assignReps_counter_eq_card (succ : Array (Option (Idx arcs)))
    (seed : Array Bool) :
    (assignReps arcs succ seed).2
      = (assigned arcs (assignReps arcs succ seed).1).card := by
  rw [assignReps_eq_foldl]
  exact (fold_assigned_card arcs succ seed (List.finRange arcs.size)
    (Array.replicate arcs.size none, 0)
    (by rw [Array.size_replicate])
    (by rw [assigned_replicate_none]; rfl)).symm

/-- **Exact counter bound, independent of all semantic assumptions:**
the single-pass assignment performs at most one write per arc. -/
theorem assignReps_writes_le (succ : Array (Option (Idx arcs)))
    (seed : Array Bool) :
    (assignReps arcs succ seed).2 ≤ arcs.size := by
  rw [assignReps_counter_eq_card]
  have hsub : assigned arcs (assignReps arcs succ seed).1
      ⊆ (Finset.univ : Finset (Idx arcs)) := Finset.filter_subset _ _
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_univ, Fintype.card_fin] at hc

/-- Potential form: writes plus remaining unassigned entries is the total. -/
theorem assignReps_counter_add_unassigned (succ : Array (Option (Idx arcs)))
    (seed : Array Bool) :
    (assignReps arcs succ seed).2
      + (arcs.size - (assigned arcs (assignReps arcs succ seed).1).card)
      = arcs.size := by
  rw [assignReps_counter_eq_card]
  exact Nat.add_sub_of_le (by
    have hsub : assigned arcs (assignReps arcs succ seed).1
        ⊆ (Finset.univ : Finset (Idx arcs)) := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_univ, Fintype.card_fin] at hc)

end AssemblyP1.CleanGraphAssignmentCost
