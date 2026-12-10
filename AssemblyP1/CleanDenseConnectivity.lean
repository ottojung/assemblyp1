import AssemblyP1.CleanDenseReachability

/-! The actual bounded-degree connectivity decision for dense edge arrays. -/
namespace AssemblyP1.CleanDenseConnectivity
open Finset PopulationReduction CleanDenseAdjacency CleanDenseReachability
variable {m E : ℕ}

def neighbors (tail head : Fin E → Fin m) : Fin m → List (Fin m) :=
  let out := rows tail
  let inc := rows head
  fun v => (row out v).map head ++ (row inc v).map tail

theorem mem_neighbors (tail head : Fin E → Fin m) (v w : Fin m) :
    w∈neighbors tail head v ↔
      (∃ e,tail e=v ∧ head e=w) ∨ (∃ e,head e=v ∧ tail e=w) := by
  unfold neighbors
  simp only [List.mem_append,List.mem_map,mem_row]

theorem neighbors_length (tail head : Fin E → Fin m)
    (ht : ∀ v : Fin m,(row (rows tail) v).length≤ 4)
    (hh : ∀ v : Fin m,(row (rows head) v).length≤ 4) (v : Fin m) :
    (neighbors tail head v).length≤ 8 := by
  unfold neighbors
  simp only [List.length_append,List.length_map]
  have := ht v
  have := hh v
  omega

theorem neighbor_symm (tail head : Fin E → Fin m) {v w : Fin m}
    (h : w∈neighbors tail head v) : v∈neighbors tail head w := by
  rw [mem_neighbors] at h ⊢
  rcases h with ⟨e,ht,hh⟩|⟨e,hh,ht⟩
  · exact Or.inr ⟨e,hh,ht⟩
  · exact Or.inl ⟨e,ht,hh⟩

theorem reach_symm (tail head : Fin E → Fin m) {u v : Fin m}
    (h : Reach (neighbors tail head) u v) : Reach (neighbors tail head) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hreach hstep ih =>
    exact (Relation.ReflTransGen.single (neighbor_symm tail head hstep)).trans ih

theorem reach_upath (tail head : Fin E → Fin m) {u v : Fin m} :
    Reach (neighbors tail head) u v ↔ ∃ P, UPath tail head Finset.univ P u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[],UPath.nil _⟩
    | tail hreach hstep ih =>
      obtain ⟨P,hP⟩ := ih
      rcases (mem_neighbors tail head _ _).mp hstep with ⟨e,ht,hh⟩|⟨e,hh,ht⟩
      · refine ⟨P++[e],upath_append tail head hP ?_⟩
        rw [←hh]
        exact UPath.fwd e [] _ _ (Finset.mem_univ _) ht (UPath.nil _)
      · refine ⟨P++[e],upath_append tail head hP ?_⟩
        rw [←ht]
        exact UPath.bwd e [] _ _ (Finset.mem_univ _) hh (UPath.nil _)
  · rintro ⟨P,h⟩
    induction h with
    | nil => exact Relation.ReflTransGen.refl
    | fwd e P u v he ht hP ih =>
      exact (Relation.ReflTransGen.single ((mem_neighbors tail head u (head e)).mpr
        (Or.inl ⟨e,ht,rfl⟩))).trans ih
    | bwd e P u v he hh hP ih =>
      exact (Relation.ReflTransGen.single ((mem_neighbors tail head u (tail e)).mpr
        (Or.inr ⟨e,hh,rfl⟩))).trans ih

def connected (tail head : Fin E → Fin m) : Bool :=
  if h : 0< E then
    let start := tail ⟨0,h⟩
    let out := rows tail
    let inc := rows head
    let ns := fun v => (row out v).map head ++ (row inc v).map tail
    let result := visit ns 8 start
    (List.finRange E).all (fun e => seen result (tail e) && seen result (head e))
  else true

theorem connected_iff (tail head : Fin E → Fin m)
    (ht : ∀ v : Fin m,(row (rows tail) v).length≤ 4)
    (hh : ∀ v : Fin m,(row (rows head) v).length≤ 4) :
    connected tail head=true ↔ WeakConn tail head (Finset.univ : Finset (Fin E)) := by
  unfold connected
  by_cases he : 0< E
  · rw [dite_eq_left he]
    dsimp only
    let start := tail ⟨0,he⟩
    let ns := neighbors tail head
    let s := visit ns 8 start
    have hs (v : Fin m) : seen s v=true ↔ Reach ns start v :=
      visit_correct ns 8 (neighbors_length tail head ht hh) start v
    change (List.finRange E).all (fun e => seen s (tail e) && seen s (head e))=true ↔ _
    rw [List.all_eq_true]
    constructor
    · intro h u v hu hv
      obtain ⟨e,_,hte|hhe⟩ := hu
      all_goals obtain ⟨f,_,htf|hhf⟩ := hv
      all_goals
        have h1 := Bool.and_eq_true_iff.mp (h e (List.mem_finRange e))
        have h2 := Bool.and_eq_true_iff.mp (h f (List.mem_finRange f))
        have hu' : Reach ns start u := by
          first | exact hs u |>.mp (hte ▸ h1.1) | exact hs u |>.mp (hhe ▸ h1.2)
        have hv' : Reach ns start v := by
          first | exact hs v |>.mp (htf ▸ h2.1) | exact hs v |>.mp (hhf ▸ h2.2)
        exact (reach_upath tail head).mp ((reach_symm tail head hu').trans hv')
    · intro hc e _
      rw [Bool.and_eq_true_iff]
      have hstart : ∃ f∈(Finset.univ : Finset (Fin E)),tail f=start ∨ head f=start :=
        ⟨⟨0,he⟩,Finset.mem_univ _,Or.inl rfl⟩
      constructor
      · exact (hs _).mpr ((reach_upath tail head).mpr
          (hc start (tail e) hstart ⟨e,Finset.mem_univ _,Or.inl rfl⟩))
      · exact (hs _).mpr ((reach_upath tail head).mpr
          (hc start (head e) hstart ⟨e,Finset.mem_univ _,Or.inr rfl⟩))
  · rw [dite_eq_right he]
    constructor
    · intro _ u v hu _
      obtain ⟨e,_,_⟩ := hu
      exact False.elim (he (Nat.zero_lt_of_lt e.isLt))
    · intro _; rfl

#print axioms reach_upath
#print axioms connected_iff
end AssemblyP1.CleanDenseConnectivity
