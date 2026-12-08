import AssemblyP1.CleanReadDictionary

/-! One-pass candidate-local aggregation. A window indexer supplies an
integer type ID per genome start, and the shared dictionary scan supplies
a payload at the same position. Only the integer indexer is a contract;
the fold itself is an executable array update. -/
namespace AssemblyP1.CleanCandidateHistogram
open CleanFixedTrie CleanACBuild CleanCircularMatcher

structure Cell where
  count : ℕ := 0
  payload : Option Entry := none
  deriving Inhabited

abbrev Item := ℕ × Option Entry

def update (a : Array Cell) (e : Item) : Array Cell :=
  a.modify e.1 (fun old => ⟨old.count+1,e.2⟩)

@[simp] theorem update_size (a : Array Cell) (e : Item) :
    (update a e).size=a.size := by simp [update]

theorem update_at (a : Array Cell) (e : Item) (i : ℕ) (hi : i < a.size) :
    (update a e)[i]! =
      if e.1=i then ⟨a[i]!.count+1,e.2⟩ else a[i]! := by
  have hj : i<(update a e).size := by simpa using hi
  rw [getElem!_pos (update a e) i hj,getElem!_pos a i hi]
  unfold update at hj ⊢
  rw [Array.getElem_modify]

def aggregate (K : ℕ) (xs : List Item) : Array Cell :=
  xs.foldl update (Array.replicate K default)

theorem fold_size (a : Array Cell) (xs : List Item) :
    (xs.foldl update a).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons,ih,update_size]

@[simp] theorem aggregate_size (K : ℕ) (xs : List Item) :
    (aggregate K xs).size=K := by simp [aggregate,fold_size]

theorem fold_count (a : Array Cell) (xs : List Item) (i : ℕ) (hi : i < a.size) :
    ((xs.foldl update a)[i]!).count =
      a[i]!.count+xs.countP (fun e => e.1=i) := by
  induction xs generalizing a with
  | nil => simp
  | cons e xs ih =>
    rw [List.foldl_cons,ih _ (by simpa using hi),update_at _ _ _ hi,List.countP_cons]
    by_cases he : e.1=i <;> simp [he] <;> omega

theorem aggregate_count (K : ℕ) (xs : List Item) (i : ℕ) (hi : i < K) :
    ((aggregate K xs)[i]!).count=xs.countP (fun e => e.1=i) := by
  unfold aggregate
  rw [fold_count _ _ _ (by simpa using hi)]
  rw [getElem!_pos (Array.replicate K (default : Cell)) i (by simpa using hi)]
  simp [Array.getElem_replicate]
  rfl

/-- If payloads of every occurrence of an ID agree, updating the cell
never replaces a correct payload with an incorrect one. -/
theorem fold_payload_preserved (a : Array Cell) (xs : List Item) (i : ℕ)
    (hi : i < a.size) (p : Option Entry) (hinit : a[i]!.payload=p)
    (hconsistent : ∀ e∈xs,e.1=i → e.2=p) :
    ((xs.foldl update a)[i]!).payload=p := by
  induction xs generalizing a with
  | nil => exact hinit
  | cons e xs ih =>
    rw [List.foldl_cons]
    apply ih _ (by simpa using hi)
    · rw [update_at a e i hi]
      by_cases he : e.1=i
      · rw [ite_eq_left he]
        exact hconsistent e List.mem_cons_self he
      · rw [ite_eq_right he]
        exact hinit
    · exact fun e he => hconsistent e (List.mem_cons_of_mem _ he)

theorem fold_payload_seen (a : Array Cell) (xs : List Item) (i : ℕ)
    (hi : i < a.size) (p : Option Entry)
    (hconsistent : ∀ e∈xs,e.1=i → e.2=p)
    (hseen : ∃ e∈xs,e.1=i) :
    ((xs.foldl update a)[i]!).payload=p := by
  induction xs generalizing a with
  | nil => simp at hseen
  | cons e xs ih =>
    rw [List.foldl_cons]
    have hi' : i<(update a e).size := by simpa using hi
    have hc : ∀ e∈xs,e.1=i → e.2=p := fun e he => hconsistent e (List.mem_cons_of_mem _ he)
    by_cases he : e.1=i
    · apply fold_payload_preserved _ _ _ hi' p _ hc
      rw [update_at a e i hi,ite_eq_left he]
      exact hconsistent e List.mem_cons_self he
    · apply ih _ hi' hc
      obtain ⟨e',hm,hid⟩ := hseen
      rcases List.mem_cons.mp hm with h|h
      · subst e'
        contradiction
      · exact ⟨e',h,hid⟩

theorem aggregate_payload (K : ℕ) (xs : List Item) (i : ℕ) (hi : i < K)
    (p : Option Entry) (hconsistent : ∀ e∈xs,e.1=i → e.2=p)
    (hseen : ∃ e∈xs,e.1=i) :
    ((aggregate K xs)[i]!).payload=p := by
  exact fold_payload_seen _ _ _ (by simpa using hi) p hconsistent hseen

/-- The number of updates is exactly the number of windows, including
unmatched windows; initialization and the final cell scan cost K each. -/
def aggregateVisits (K : ℕ) (xs : List Item) : ℕ := K+xs.length+K

theorem aggregateVisits_le (K h C : ℕ) (xs : List Item)
    (hK : K≤ C*h) (hx : xs.length=h) :
    aggregateVisits K xs≤(2*C+1)*h := by
  unfold aggregateVisits
  rw [hx]
  nlinarith

#print axioms fold_count
#print axioms aggregate_count
#print axioms aggregate_payload
#print axioms aggregateVisits_le
end AssemblyP1.CleanCandidateHistogram
