import AssemblyP1.CleanGraphAssignmentCost

/-! Count every invocation of the actual chain recursion, including
its final unsuccessful invocation, and every visit of the outer fold.
This is a loop-visit bound, not the entire graph preprocessing cost. -/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphAssignmentVisits
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignmentCost
variable {L K : ℕ} (arcs : Array (Arc L K))

def chainVisits (succ : Array (Option (Idx arcs))) :
    ℕ → Option (Idx arcs) → Idx arcs → Table arcs → ℕ
  | 0, _, _, _ => 1
  | _+1, none, _, _ => 1
  | k+1, some i, s, r =>
    match r.getD i.val none with
    | some _ => 1
    | none => 1 + chainVisits succ k (succ.getD i.val none) s
        (r.setIfInBounds i.val (some s))

theorem chainVisits_eq (succ : Array (Option (Idx arcs))) :
    ∀ fuel x s r, chainVisits arcs succ fuel x s r =
      (markChain arcs succ fuel x s r).2+1 := by
  intro fuel
  induction fuel with
  | zero => intro x s r; rfl
  | succ k ih =>
    intro x s r
    cases x with
    | none => rfl
    | some i =>
      cases h : r.getD i.val none with
      | some j => simp [chainVisits,markChain,h]
      | none => simp only [chainVisits,markChain,h]; rw [ih]; omega

def foldVisits (succ : Array (Option (Idx arcs))) (seed : Array Bool) :
    List (Idx arcs) → Table arcs × ℕ → ℕ
  | [], _ => 0
  | i::l, acc =>
      1 + (if seed.getD i.val false then
        chainVisits arcs succ arcs.size (some i) i acc.1 else 0) +
      foldVisits succ seed l (assignStep arcs succ seed acc i)

theorem foldVisits_le (succ : Array (Option (Idx arcs))) (seed : Array Bool) :
    ∀ l acc, foldVisits arcs succ seed l acc + acc.2 ≤
      2*l.length + (l.foldl (assignStep arcs succ seed) acc).2 := by
  intro l
  induction l with
  | nil => intro acc; simp [foldVisits]
  | cons i l ih =>
    intro acc
    have h := ih (assignStep arcs succ seed acc i)
    simp only [foldVisits,List.foldl_cons,List.length_cons]
    by_cases hs : seed.getD i.val false
    · rw [ite_eq_left hs,chainVisits_eq]
      simp only [assignStep,ite_eq_left hs] at h ⊢
      omega
    · rw [ite_eq_right hs]
      simp only [assignStep,ite_eq_right hs] at h ⊢
      omega

/-- Every chain invocation and every outer-loop visit is counted, even
when the graph is not realizable. -/
theorem assignment_visits_le (succ : Array (Option (Idx arcs))) (seed : Array Bool) :
    foldVisits arcs succ seed (List.finRange arcs.size)
      (Array.replicate arcs.size none,0) ≤ 3*arcs.size := by
  have h := foldVisits_le arcs succ seed (List.finRange arcs.size)
    (Array.replicate arcs.size none,0)
  rw [←assignReps_eq_foldl] at h
  simp only [List.length_finRange,Nat.add_zero] at h
  have hw := assignReps_writes_le arcs succ seed
  omega

#print axioms chainVisits_eq
#print axioms assignment_visits_le
end AssemblyP1.CleanGraphAssignmentVisits
