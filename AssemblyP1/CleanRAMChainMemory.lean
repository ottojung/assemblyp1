import AssemblyP1.CleanRAMObservedTableReady
import AssemblyP1.CleanGraphAssignmentCost

/-! One-word representative records, zero for unassigned and
edge-ID+1 otherwise. The source arrays are proof-only witnesses. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainMemory
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphSuccessor (succWord)
open CleanRAMGraphSeedSucc (TablesAt)
open CleanRAMReachMarks (boolWord)
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

abbrev Idx (a : Array (Arc L K)) := Fin a.size
abbrev Table (a : Array (Arc L K)) := Array (Option (Idx a))

def RepAt (s : State w) (base : ℕ) (a : Array (Arc L K)) (r : Table a) : Prop :=
  ∀ i : Idx a,s.mem (encode w (base+i.val))=encode w (succWord (r.getD i.val none))

def SuccAt (s : State w) (base : ℕ) (a : Array (Arc L K)) (succ : Table a) : Prop :=
  ∀ i : Idx a,s.mem (encode w (base+2*i.val+1))=encode w (succWord (succ.getD i.val none))

def SeedAt (s : State w) (base : ℕ) (a : Array (Arc L K)) (seed : Array Bool) : Prop :=
  ∀ i : Idx a,s.mem (encode w (base+2*i.val))=encode w (boolWord (seed.getD i.val false))

theorem succ_fit (a : Array (Arc L K)) (x : Option (Idx a)) :
    succWord x≤ a.size := by
  cases x with
  | none => simp [succWord]
  | some i => have := i.isLt; simp [succWord]

theorem tables_split (s : State w) (base : ℕ) (a : Array (Arc L K))
    (h : TablesAt s base a) :
    SeedAt s base a (sharedTables a).seed ∧ SuccAt s base a (sharedTables a).succ :=
  ⟨fun i=>(h i).1,fun i=>(h i).2⟩

theorem rep_frame (s t : State w) (base : ℕ) (a : Array (Arc L K)) (r : Table a)
    (h : RepAt s base a r)
    (hf : ∀ i : Idx a,t.mem (encode w (base+i.val))=s.mem (encode w (base+i.val))) :
    RepAt t base a r := fun i=>(hf i).trans (h i)

theorem rep_zero (s : State w) (base : ℕ) (a : Array (Arc L K))
    (h : ∀ j< a.size,s.mem (encode w (base+j))=encode w 0) :
    RepAt s base a (Array.replicate a.size none) := by
  intro i
  rw [getD_replicate_none]
  exact h i.val i.isLt

theorem rep_set (s t : State w) (base : ℕ) (a : Array (Arc L K)) (r : Table a)
    (i seed : Idx a) (hsize : r.size=a.size) (hr : RepAt s base a r)
    (hv : t.mem (encode w (base+i.val))=encode w (seed.val+1))
    (hf : ∀ j : Idx a,j≠i → t.mem (encode w (base+j.val))=s.mem (encode w (base+j.val))) :
    RepAt t base a (r.setIfInBounds i.val (some seed)) := by
  intro j
  have hi : i.val< r.size := by rw [hsize]; exact i.isLt
  rw [getD_setIfInBounds _ _ _ _ hi]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact hv
  · have hn : i.val≠j.val := fun h=>he (Fin.ext h)
    rw [ite_eq_right hn,hf j (Ne.symm he),hr j]

theorem succ_before (s t : State w) (base dst len : ℕ) (a : Array (Arc L K)) (succ : Table a)
    (h : SuccAt s base a succ) (hsep : base+2*a.size≤ dst) (hfit : dst<2^w)
    (hm : ∀ p,Outside p dst len → t.mem p=s.mem p) :
    SuccAt t base a succ := by
  intro i
  rw [hm _ (by left; rw [encode_exact _ _ (by have := i.isLt; omega)]; have := i.isLt; omega)]
  exact h i

theorem seed_before (s t : State w) (base dst len : ℕ) (a : Array (Arc L K)) (seed : Array Bool)
    (h : SeedAt s base a seed) (hsep : base+2*a.size≤ dst) (hfit : dst<2^w)
    (hm : ∀ p,Outside p dst len → t.mem p=s.mem p) :
    SeedAt t base a seed := by
  intro i
  rw [hm _ (by left; rw [encode_exact _ _ (by have := i.isLt; omega)]; have := i.isLt; omega)]
  exact h i

#print axioms rep_set
end AssemblyP1.CleanRAMChainMemory
