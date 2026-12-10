import AssemblyP1.CleanTrieContract

/-! Proof-only FIFO formulation of the existing breadth-first
flattening algorithm. It produces the same row IDs as expandLevel.
The operational queue will contain subtree pointers, not Lean trees. -/
set_option autoImplicit false
namespace AssemblyP1.CleanTrieFIFO
open CleanFixedTrie CleanTrieFlatten CleanTrieChildIndex CleanTrieTrace CleanACBuild

variable {A : Type}

def fifo : ℕ → List (Job A) → ℕ → List (Node × Option A)
  | 0,_,_ => []
  | _+1,[],_ => []
  | f+1,j::js,i =>
    row j i (i+(j::js).length)::fifo f (js++children j i) (i+1)

theorem fifo_level (fuel : ℕ) (xs ys : List (Job A)) (i : ℕ)
    (hf : xs.length≤fuel) :
    let next := i+xs.length+ys.length
    fifo fuel (xs++ys) i=
      (expandLevel xs i next).1++
        fifo (fuel-xs.length) (ys++(expandLevel xs i next).2) (i+xs.length) := by
  dsimp only
  induction xs generalizing fuel ys i with
  | nil => simp [expandLevel]
  | cons j js ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hf' : js.length≤f := by simp at hf; omega
      have h := ih f (ys++children j i) (i+1) hf'
      have hn : i+(j::js).length+ys.length = i+(j::(js++ys)).length := by simp; omega
      have he : i+1+js.length+(ys++children j i).length =
          i+(j::js).length+ys.length+(children j i).length := by simp; omega
      rw [he] at h
      have hi : i+1+js.length=i+(j::js).length := by simp; omega
      rw [hi] at h
      simp only [List.cons_append,fifo,expandLevel]
      rw [←hn]
      rw [List.append_assoc,h]
      simp [List.append_assoc,Nat.succ_sub_succ_eq_sub]

theorem fifo_flattenFuel (f k : ℕ) (xs : List (Job A)) (i : ℕ)
    (hf : weight xs≤f) (hk : weight xs≤k)
    (hn : ∀ j∈xs,nonempty j.tree) :
    fifo k xs i=flattenFuel f xs i := by
  induction f generalizing k xs i with
  | zero =>
    have hx : xs.length=0 := by have := nonempty_le_weight xs hn; omega
    have he : xs=[] := List.length_eq_zero_iff.mp hx
    subst xs
    cases k <;> rfl
  | succ f ih =>
    cases xs with
    | nil => cases k <;> rfl
    | cons j js =>
      let xs := j::js
      let next := i+xs.length
      let p := expandLevel xs i next
      have hw : weight p.2+xs.length=weight xs := expandWeight xs i next hn
      have hn' : ∀ j∈p.2,nonempty j.tree := expandNonempty xs i next
      have hx : 0<xs.length := by simp [xs]
      have hlen : xs.length≤k := (nonempty_le_weight xs hn).trans hk
      change weight xs≤f+1 at hf
      change weight xs≤k at hk
      have hrec := ih (k-xs.length) p.2 next (by omega) (by omega) hn'
      have hlev := fifo_level k xs [] i hlen
      simp only [List.append_nil,List.length_nil,Nat.add_zero,List.nil_append] at hlev
      change fifo k xs i=p.1++fifo (k-xs.length) p.2 next at hlev
      rw [hlev,hrec]
      rfl

theorem fifo_flatten (r : Trie A) (hr : nonempty r) :
    fifo (nodeCount r) [⟨r,0,0⟩] 0=flatten r := by
  have hn : nodeCount r≠0 := by unfold nonempty at hr; omega
  simp only [flatten,hn,ite_false]
  exact fifo_flattenFuel _ _ _ _ (by simp) (by simp) (by
    intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact hr)

def before (j : Job A) (i : ℕ) (a : Letter) : List (Job A) :=
  if a.val=0 then []
  else if a.val=1 then oneChild j.tree i 0
  else if a.val=2 then oneChild j.tree i 0++oneChild j.tree i 1
  else oneChild j.tree i 0++oneChild j.tree i 1++oneChild j.tree i 2

theorem before_zero (j : Job A) (i : ℕ) : before j i 0=[] := rfl
theorem before_one (j : Job A) (i : ℕ) : before j i 1=oneChild j.tree i 0 := rfl
theorem before_two (j : Job A) (i : ℕ) : before j i 2=oneChild j.tree i 0++oneChild j.tree i 1 := rfl
theorem before_three (j : Job A) (i : ℕ) : before j i 3=oneChild j.tree i 0++oneChild j.tree i 1++oneChild j.tree i 2 := rfl

theorem row_child_formula (j : Job A) (i next : ℕ) (a : Letter) :
    (row j i next).1.child.get a=
      if nodeCount (child j.tree a)=0 then none else some (next+(before j i a).length) := by
  rw [show (row j i next).1.child.get a=
      ((children j i).findIdx? (fun x=>x.last=a)).map (next+·) by simp [row]]
  fin_cases a <;>
    cases h0 : child j.tree 0 <;> cases h1 : child j.tree 1 <;>
    cases h2 : child j.tree 2 <;> cases h3 : child j.tree 3 <;>
    simp [children,oneChild,before,h0,h1,h2,h3,List.findIdx?,List.findIdx?.go,nodeCount]

#print axioms fifo_flatten
#print axioms row_child_formula
end AssemblyP1.CleanTrieFIFO

