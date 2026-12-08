import AssemblyP1.CleanNearEnumerator

/-! Replace the proof-level universal overlap predicate by a bounded
scan of exactly L-d comparisons. Preserve the previously proved near
candidate family (including harmless extra placements from the
non-wrapping overlap convention). -/
namespace AssemblyP1.CleanPlacementScan
open CleanNearEnumerator

variable {A : Type} [DecidableEq A]

def agreeScan (L d : ℕ) (u v : Fin L → A) : Bool :=
  (List.finRange (L-d)).all (fun k =>
    decide (u ⟨d+k.val,by have := k.isLt; omega⟩ =
      v ⟨k.val,by have := k.isLt; omega⟩))

theorem agreeScan_iff (L d : ℕ) (u v : Fin L → A) :
    agreeScan L d u v=true ↔
      ∀ (i : Fin L) (hi : d≤ i.val), u i=v ⟨i.val-d,by have := i.isLt; omega⟩ := by
  unfold agreeScan
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    let k : Fin (L-d) := ⟨i.val-d,by have := i.isLt; omega⟩
    have hk := h k (List.mem_finRange k)
    have he : (⟨d+k.val,by have := k.isLt; omega⟩ : Fin L)=i := by
      apply Fin.ext
      dsimp [k]
      omega
    rw [decide_eq_true_eq,he] at hk
    exact hk
  · intro h k _
    rw [decide_eq_true_eq]
    have he := h ⟨d+k.val,by have := k.isLt; omega⟩ (by change d ≤ d+k.val; omega)
    have hk : (⟨d+k.val-d,by have := k.isLt; omega⟩ : Fin L)=⟨k.val,by have := k.isLt; omega⟩ := by
      apply Fin.ext
      simp
    simpa only [hk] using he

def placeScan? (L h d : ℕ) (u v : Fin L → A) : Option (Fin h → A) :=
  if hd : d≤ L then
    if hc : h≤ d+L then
      if agreeScan L d u v then
        some (fun i => if hi : i.val< L then u ⟨i.val,hi⟩
          else v ⟨i.val-d,by have := i.isLt; omega⟩)
      else none
    else none
  else none

theorem placeScan_eq (L h d : ℕ) (u v : Fin L → A) :
    placeScan? L h d u v=placePair? L h d u v := by
  unfold placeScan? placePair?
  split
  · split
    · split
      · rename_i hs
        rw [dite_eq_left ((agreeScan_iff L d u v).mp hs)]
      · rename_i hs
        rw [dite_eq_right (fun ha => hs ((agreeScan_iff L d u v).mpr ha))]
    · rfl
  · rfl

/-- The successful word is materialized only on demand. Its output scan
has h entries, and the overlap scan has L-d entries. -/
def materialize? (L h d : ℕ) (u v : Fin L → A) : Option (Array A) :=
  (placeScan? L h d u v).map (fun w => (List.ofFn w).toArray)

theorem materialize_size (L h d : ℕ) (u v : Fin L → A) (w : Array A)
    (hw : materialize? L h d u v=some w) : w.size=h := by
  unfold materialize? at hw
  cases he : placeScan? L h d u v with
  | none => simp [he] at hw
  | some f =>
    simp [he] at hw
    rw [←hw]
    simp

theorem placement_scan_budget (L h d : ℕ) (hh : h≤3*L/2) :
    (List.finRange (L-d)).length+h≤3*L := by
  simp
  omega

/-- Use the explicit overlap scan for every attempted placement. -/
def nearCandidatesScan (L rmax : ℕ) (u v : Fin L → A) :
    List (Σ h : ℕ, Fin h → A) :=
  (nearPairList L rmax).filterMap fun p =>
    (placeScan? L p.1 p.2 u v).map fun w => ⟨p.1, w⟩

theorem nearCandidatesScan_eq (L rmax : ℕ) (u v : Fin L → A) :
    nearCandidatesScan L rmax u v = nearCandidates L rmax u v := by
  unfold nearCandidatesScan nearCandidates
  simp only [placeScan_eq]

#print axioms nearCandidatesScan_eq
#print axioms agreeScan_iff
#print axioms placeScan_eq
#print axioms materialize_size
#print axioms placement_scan_budget
end AssemblyP1.CleanPlacementScan
