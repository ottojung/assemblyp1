import AssemblyP1.CleanReadDictionary

/-! A direct-index last-write array. Used for the observed-support
dictionary: repeated read records overwrite the same cell and never
introduce another distinct support edge. -/
namespace AssemblyP1.CleanIndexedOverwrite

variable {A : Type}

def update (a : Array (Option A)) (p : ℕ × A) : Array (Option A) :=
  a.modify p.1 (fun _ => some p.2)

@[simp] theorem update_size (a : Array (Option A)) (p : ℕ × A) :
    (update a p).size=a.size := by simp [update]

theorem update_at (a : Array (Option A)) (p : ℕ × A) (i : ℕ) (hi : i < a.size) :
    (update a p)[i]! = if p.1=i then some p.2 else a[i]! := by
  have hj : i<(update a p).size := by simpa using hi
  rw [getElem!_pos (update a p) i hj,getElem!_pos a i hi]
  unfold update at hj ⊢
  rw [Array.getElem_modify]

def collect (K : ℕ) (xs : List (ℕ × A)) : Array (Option A) :=
  xs.foldl update (Array.replicate K none)

theorem fold_size (a : Array (Option A)) (xs : List (ℕ × A)) :
    (xs.foldl update a).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,ih,update_size]

@[simp] theorem collect_size (K : ℕ) (xs : List (ℕ × A)) :
    (collect K xs).size=K := by simp [collect,fold_size]

theorem fold_sound (a : Array (Option A)) (xs : List (ℕ × A)) (i : ℕ)
    (hi : i < a.size) (v : A)
    (h : (xs.foldl update a)[i]! = some v) :
    a[i]! = some v ∨ (i,v)∈xs := by
  induction xs generalizing a with
  | nil => exact Or.inl h
  | cons p ps ih =>
    rw [List.foldl_cons] at h
    rcases ih (update a p) (by simpa using hi) h with h|h
    · rw [update_at a p i hi] at h
      split at h
      · rename_i he
        have hv := Option.some.inj h
        exact Or.inr (List.mem_cons.mpr (Or.inl (by cases p; simp_all)))
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem fold_preserved (a : Array (Option A)) (xs : List (ℕ × A))
    (i : ℕ) (hi : i < a.size) (v : A) (h : a[i]! = some v)
    (hc : ∀ p∈xs,p.1=i → p.2=v) :
    (xs.foldl update a)[i]! = some v := by
  induction xs generalizing a with
  | nil => exact h
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih _ (by simpa using hi)
    · rw [update_at a p i hi]
      split
      · rename_i he
        rw [hc p List.mem_cons_self he]
      · exact h
    · exact fun p hp => hc p (List.mem_cons_of_mem _ hp)

theorem fold_complete (a : Array (Option A)) (xs : List (ℕ × A))
    (i : ℕ) (hi : i < a.size) (v : A)
    (hv : (i,v)∈xs) (hc : ∀ p∈xs,p.1=i → p.2=v) :
    (xs.foldl update a)[i]! = some v := by
  induction xs generalizing a with
  | nil => simp at hv
  | cons p ps ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with he|he
    · subst p
      apply fold_preserved _ _ _ (by simpa using hi)
      · rw [update_at a (i,v) i hi,ite_eq_left rfl]
      · exact fun p hp => hc p (List.mem_cons_of_mem _ hp)
    · exact ih _ (by simpa using hi) he (fun p hp => hc p (List.mem_cons_of_mem _ hp))

/-- Soundness needs no uniqueness assumption; completeness needs only
that two records with the same key have the same payload. -/
theorem collect_iff (K : ℕ) (xs : List (ℕ × A)) (i : ℕ) (hi : i < K)
    (v : A) (hc : ∀ p∈xs,p.1=i → p.2=v) :
    (collect K xs)[i]! = some v ↔ (i,v)∈xs := by
  constructor
  · intro h
    rcases fold_sound (Array.replicate K none) xs i (by simpa using hi) v h with h|h
    · rw [getElem!_pos (Array.replicate K (none : Option A)) i (by simpa using hi)] at h
      simp at h
    · exact h
  · intro h
    exact fold_complete (Array.replicate K none) xs i (by simpa using hi) v h hc

theorem collect_sound (K : ℕ) (xs : List (ℕ × A)) (i : ℕ) (hi : i < K) (v : A)
    (h : (collect K xs)[i]! = some v) : (i,v)∈xs := by
  rcases fold_sound (Array.replicate K none) xs i (by simpa using hi) v h with h|h
  · rw [getElem!_pos (Array.replicate K (none : Option A)) i (by simpa using hi)] at h
    simp at h
  · exact h

theorem collect_complete (K : ℕ) (xs : List (ℕ × A)) (i : ℕ) (hi : i < K) (v : A)
    (h : (i,v)∈xs) (hc : ∀ p∈xs,p.1=i → p.2=v) :
    (collect K xs)[i]! = some v :=
  (collect_iff K xs i hi v hc).mpr h

#print axioms collect_sound
#print axioms collect_complete
end AssemblyP1.CleanIndexedOverwrite
