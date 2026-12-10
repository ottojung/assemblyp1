import AssemblyP1.CleanDenseAdjacency

/-! Bounded-degree reachability using a mark array and a work stack.
Every pop decreases the remaining budget, including duplicates. -/
namespace AssemblyP1.CleanDenseReachability
open Finset
variable {m : ℕ}

structure State (m : ℕ) where
  marks : Array Bool
  size_eq : marks.size=m
  todo : List (Fin m)

def seen (s : State m) (v : Fin m) : Bool := s.marks[v.val]!

def mark (s : State m) (v : Fin m) (todo : List (Fin m)) : State m :=
  ⟨s.marks.modify v.val (fun _ => true),by simp [s.size_eq],todo⟩

theorem seen_mark (s : State m) (v u : Fin m) (todo : List (Fin m)) :
    seen (mark s v todo) u = (if v=u then true else seen s u) := by
  unfold seen mark
  dsimp only
  have hu : u.val < s.marks.size := by rw [s.size_eq]; exact u.isLt
  rw [getElem!_pos (s.marks.modify v.val (fun _ => true)) u.val (by simpa using hu),
    getElem!_pos s.marks u.val hu,Array.getElem_modify]
  simp only [Fin.ext_iff]

def step (ns : Fin m → List (Fin m)) (s : State m) : State m :=
  match s.todo with
  | [] => s
  | v::vs => if seen s v then ⟨s.marks,s.size_eq,vs⟩
    else mark s v (ns v++vs)

def run (ns : Fin m → List (Fin m)) : ℕ → State m → State m
  | 0,s => s
  | k+1,s => if s.todo.isEmpty then s else run ns k (step ns s)

def init (start : Fin m) : State m := ⟨Array.replicate m false,by simp,[start]⟩

def SeenSet (s : State m) : Finset (Fin m) :=
  Finset.univ.filter (fun v => seen s v=true)

theorem seen_mem (s : State m) (v : Fin m) :
    v∈SeenSet s ↔ seen s v=true := by simp [SeenSet]

theorem seenSet_mark (s : State m) (v : Fin m) (todo : List (Fin m)) :
    SeenSet (mark s v todo)=insert v (SeenSet s) := by
  ext u
  rw [seen_mem,Finset.mem_insert,seen_mem,seen_mark]
  by_cases h : v=u
  · subst u; simp
  · simp [h,Ne.symm h]

def budget (d : ℕ) (s : State m) : ℕ :=
  s.todo.length+d*(m-(SeenSet s).card)

theorem card_le (s : State m) : (SeenSet s).card≤ m := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem step_budget (ns : Fin m → List (Fin m)) (d : ℕ)
    (hd : ∀ v,(ns v).length≤ d) (s : State m) (hne : s.todo≠[]) :
    budget d (step ns s)< budget d s := by
  unfold step
  cases ht : s.todo with
  | nil => contradiction
  | cons v vs =>
    dsimp only
    split_ifs with h
    · unfold budget SeenSet seen
      rw [ht]
      simp only [List.length_cons]
      omega
    · have hnot : v∉SeenSet s := fun hh => h ((seen_mem s v).mp hh)
      have hs := seenSet_mark s v (ns v++vs)
      have hc : (SeenSet (mark s v (ns v++vs))).card=(SeenSet s).card+1 := by
        rw [hs,Finset.card_insert_of_notMem hnot]
      have hcap := card_le (mark s v (ns v++vs))
      rw [hc] at hcap
      unfold budget
      rw [hc,ht]
      change (ns v++vs).length+d*(m-((SeenSet s).card+1)) <
        (v::vs).length+d*(m-(SeenSet s).card)
      simp only [List.length_append,List.length_cons]
      have hdiff : m-(SeenSet s).card=(m-((SeenSet s).card+1))+1 := by omega
      rw [hdiff,Nat.mul_add]
      have := hd v
      omega

theorem run_drained (ns : Fin m → List (Fin m)) (d : ℕ)
    (hd : ∀ v,(ns v).length≤ d) (fuel : ℕ) (s : State m)
    (hf : budget d s≤ fuel) : (run ns fuel s).todo=[] := by
  induction fuel generalizing s with
  | zero =>
    unfold budget at hf
    have h : s.todo.length=0 := by omega
    exact List.length_eq_zero_iff.mp h
  | succ k ih =>
    unfold run
    by_cases he : s.todo=[]
    · simp [he]
    · have hi := step_budget ns d hd s he
      rw [ite_eq_right (by simpa using he)]
      exact ih _ (by omega)

/-- A proof-only reachability predicate on the indexed neighbors. -/
def Reach (ns : Fin m → List (Fin m)) (a b : Fin m) : Prop :=
  Relation.ReflTransGen (fun u v => v∈ns u) a b

def Inv (ns : Fin m → List (Fin m)) (start : Fin m) (s : State m) : Prop :=
  (∀ v,seen s v=true ∨ v∈s.todo → Reach ns start v) ∧
  (seen s start=true ∨ start∈s.todo) ∧
  ∀ v,seen s v=true → ∀ w∈ns v,seen s w=true ∨ w∈s.todo

theorem seen_init (start v : Fin m) : seen (init start) v=false := by
  unfold seen init
  rw [getElem!_pos _ _ (by simpa only [Array.size_replicate] using v.isLt)]
  simp

theorem init_inv (ns : Fin m → List (Fin m)) (start : Fin m) : Inv ns start (init start) := by
  refine ⟨?_,Or.inr (by simp [init]),?_⟩
  · intro v h
    rw [seen_init] at h
    have he : v=start := by simpa [init] using h
    subst v
    exact Relation.ReflTransGen.refl
  · intro v hv
    rw [seen_init] at hv
    contradiction

theorem step_inv (ns : Fin m → List (Fin m)) (start : Fin m) (s : State m)
    (hi : Inv ns start s) : Inv ns start (step ns s) := by
  obtain ⟨hs,hstart,hclosed⟩ := hi
  unfold step
  cases ht : s.todo with
  | nil => exact ⟨hs,hstart,hclosed⟩
  | cons v vs =>
    rw [ht] at hs hstart hclosed
    have hr : Reach ns start v := hs v (Or.inr (by simp))
    dsimp only
    split_ifs with hv
    · refine ⟨?_,?_,?_⟩
      · intro u hu
        exact hs u (hu.imp id (List.mem_cons_of_mem _))
      · rcases hstart with h|h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h|h
          · exact Or.inl (h ▸ hv)
          · exact Or.inr h
      · intro u hu w hw
        rcases hclosed u hu w hw with h|h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h|h
          · exact Or.inl (h ▸ hv)
          · exact Or.inr h
    · have hseen (u : Fin m) : seen (mark s v (ns v++vs)) u=true ↔ v=u ∨ seen s u=true := by
        rw [seen_mark]
        by_cases h : v=u <;> simp [h]
      refine ⟨?_,?_,?_⟩
      · intro u hu
        rcases hu with h|h
        · rcases (hseen u).mp h with h|h
          · exact h ▸ hr
          · exact hs u (Or.inl h)
        · change u∈ns v++vs at h
          rcases List.mem_append.mp h with h|h
          · exact Relation.ReflTransGen.tail hr h
          · exact hs u (Or.inr (List.mem_cons_of_mem _ h))
      · rcases hstart with h|h
        · exact Or.inl ((hseen start).mpr (Or.inr h))
        · rcases List.mem_cons.mp h with h|h
          · exact Or.inl ((hseen start).mpr (Or.inl h.symm))
          · exact Or.inr (List.mem_append.mpr (Or.inr h))
      · intro u hu w hw
        rcases (hseen u).mp hu with h|h
        · subst u
          exact Or.inr (List.mem_append.mpr (Or.inl hw))
        · rcases hclosed u h w hw with h|h
          · exact Or.inl ((hseen w).mpr (Or.inr h))
          · rcases List.mem_cons.mp h with h|h
            · exact Or.inl ((hseen w).mpr (Or.inl h.symm))
            · exact Or.inr (List.mem_append.mpr (Or.inr h))

theorem run_inv (ns : Fin m → List (Fin m)) (start : Fin m) (s : State m)
    (fuel : ℕ) (hi : Inv ns start s) : Inv ns start (run ns fuel s) := by
  induction fuel generalizing s with
  | zero => exact hi
  | succ k ih =>
    unfold run
    split_ifs
    · exact hi
    · exact ih _ (step_inv ns start s hi)

def visit (ns : Fin m → List (Fin m)) (d : ℕ) (start : Fin m) : State m :=
  run ns (1+d*m) (init start)

theorem visit_empty (ns : Fin m → List (Fin m)) (d : ℕ)
    (hd : ∀ v,(ns v).length≤ d) (start : Fin m) : (visit ns d start).todo=[] := by
  apply run_drained ns d hd
  unfold budget init
  simp only [List.length_cons,List.length_nil,Nat.zero_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

theorem visit_correct (ns : Fin m → List (Fin m)) (d : ℕ)
    (hd : ∀ v,(ns v).length≤ d) (start v : Fin m) :
    seen (visit ns d start) v=true ↔ Reach ns start v := by
  have he := visit_empty ns d hd start
  have hi := run_inv ns start (init start) (1+d*m) (init_inv ns start)
  change Inv ns start (visit ns d start) at hi
  obtain ⟨hs,hstart,hclosed⟩ := hi
  constructor
  · intro h
    exact hs v (Or.inl h)
  · intro h
    induction h with
    | refl => simpa [he] using hstart
    | tail hreach hstep ih =>
      have hh := hclosed _ ih _ hstep
      simpa [he] using hh

#print axioms visit_empty
#print axioms visit_correct
end AssemblyP1.CleanDenseReachability
