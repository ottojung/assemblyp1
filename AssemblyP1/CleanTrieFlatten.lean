import AssemblyP1.CleanFixedTrie
import AssemblyP1.CleanACBuild

/-! Breadth-first trie materialization without storing path strings.
Each job stores a subtree pointer and a constant number of indices.
The weight proof bounds all visits, including processing internal nodes.
The full label/child contract of CleanACBuild remains a separate link. -/
namespace AssemblyP1.CleanTrieFlatten
open CleanFixedTrie CleanACBuild
variable {A : Type}

def nodeCount : Trie A → ℕ
  | .empty => 0
  | .node _ a c g t => 1+nodeCount a+nodeCount c+nodeCount g+nodeCount t

theorem nodeCount_setValue (r : Trie A) (v : A) :
    nodeCount (setValue r v)≤ nodeCount r+1 := by
  cases r <;> simp [setValue,child,nodeCount]

theorem nodeCount_setChild (r s : Trie A) (b : Fin 4) :
    nodeCount (setChild r b s)+nodeCount (child r b)≤ nodeCount r+nodeCount s+1 := by
  cases r <;> fin_cases b <;> simp [setChild,child,nodeCount] <;> omega

theorem nodeCount_insert (r : Trie A) (v : A) (w : List (Fin 4)) :
    nodeCount (CleanFixedTrie.insert r v w)≤ nodeCount r+w.length+1 := by
  induction w generalizing r with
  | nil => exact nodeCount_setValue r v
  | cons b w ih =>
    have h := nodeCount_setChild r (CleanFixedTrie.insert (child r b) v w) b
    have h' := ih (child r b)
    simp only [CleanFixedTrie.insert,List.length_cons]
    omega

theorem nodeCount_add (d : Dictionary) (b : Block) (w : List (Fin 4)) :
    nodeCount (d.add b w).1.root≤ nodeCount d.root+w.length+1 := by
  unfold Dictionary.add
  split <;> exact nodeCount_insert _ _ _

theorem nodeCount_fold (xs : List (Block × List (Fin 4))) (d : Dictionary) :
    nodeCount (xs.foldl (fun d e => (d.add e.1 e.2).1) d).root≤
      nodeCount d.root+(xs.map (fun e => e.2.length+1)).sum := by
  induction xs generalizing d with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    have h := ih (d.add e.1 e.2).1
    have he := nodeCount_add d e.1 e.2
    omega

theorem nodeCount_build (xs : List (Block × List (Fin 4))) (L : ℕ)
    (h : ∀ e∈xs,e.2.length=L) : nodeCount (build xs).root≤ xs.length*(L+1) := by
  have hsum : (xs.map (fun e => e.2.length+1)).sum=xs.length*(L+1) := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have he := h e List.mem_cons_self
      have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.sum_cons,List.length_cons,he,hh]
      ring
  have h := nodeCount_fold xs ⟨.empty,0⟩
  simpa [build,nodeCount,hsum] using h

structure Job (A : Type) where
  tree : Trie A
  parent : ℕ
  last : Fin 4

def nonempty (r : Trie A) : Prop := nodeCount r>0

def weight (jobs : List (Job A)) : ℕ :=
  (jobs.map (fun j => nodeCount j.tree)).sum

@[simp] theorem weight_nil : weight ([] : List (Job A))=0 := rfl
@[simp] theorem weight_cons (j : Job A) (js : List (Job A)) :
    weight (j::js)=nodeCount j.tree+weight js := rfl

theorem weight_append (xs ys : List (Job A)) :
    weight (xs++ys)=weight xs+weight ys := by simp [weight]

def oneChild (r : Trie A) (i : ℕ) (a : Fin 4) : List (Job A) :=
  match child r a with
  | .empty => []
  | .node v c0 c1 c2 c3 => [⟨.node v c0 c1 c2 c3,i,a⟩]

theorem oneChild_weight (r : Trie A) (i : ℕ) (a : Fin 4) :
    weight (oneChild r i a)=nodeCount (child r a) := by
  unfold oneChild
  split <;> rename_i he <;> simp [nodeCount,he]

theorem oneChild_nonempty (r : Trie A) (i : ℕ) (a : Fin 4) :
    ∀ j∈oneChild r i a, nonempty j.tree := by
  unfold oneChild
  split <;> simp [nonempty,nodeCount]

def children (j : Job A) (i : ℕ) : List (Job A) :=
  oneChild j.tree i 0++oneChild j.tree i 1++oneChild j.tree i 2++oneChild j.tree i 3

theorem children_weight (j : Job A) (i : ℕ) (h : nonempty j.tree) :
    weight (children j i)+1=nodeCount j.tree := by
  unfold children
  simp only [weight_append,oneChild_weight]
  rcases j with ⟨r,p,a⟩
  cases r with
  | empty => simp [nonempty,nodeCount] at h
  | node v c0 c1 c2 c3 => simp [nodeCount,child]; omega

theorem children_nonempty (j : Job A) (i : ℕ) :
    ∀ x∈children j i,nonempty x.tree := by
  intro x hx
  simp only [children,List.mem_append] at hx
  rcases hx with ((h|h)|h)|h <;> exact oneChild_nonempty _ _ _ x h

def row (j : Job A) (i next : ℕ) : Node × Option A :=
  let cs := children j i
  (⟨j.parent,j.last,Quad.tabulate (fun a => (cs.findIdx? (fun x => x.last=a)).map (next+·))⟩,
    value j.tree)

/-- Produce all nodes at the current depth, and the pending jobs at the
next depth. Child IDs start after the current level. -/
def expandLevel : List (Job A) → ℕ → ℕ → List (Node × Option A) × List (Job A)
  | [],_,_ => ([],[])
  | j::js,i,next =>
    let cs := children j i
    let rest := expandLevel js (i+1) (next+cs.length)
    (row j i next::rest.1,cs++rest.2)

theorem expandLength (xs : List (Job A)) (i next : ℕ) :
    (expandLevel xs i next).1.length=xs.length := by
  induction xs generalizing i next with
  | nil => rfl
  | cons j js ih => simp [expandLevel,ih]

theorem expandWeight (xs : List (Job A)) (i next : ℕ)
    (h : ∀ j∈xs,nonempty j.tree) :
    weight (expandLevel xs i next).2+xs.length=weight xs := by
  induction xs generalizing i next with
  | nil => rfl
  | cons j js ih =>
    have hj := children_weight j i (h j List.mem_cons_self)
    have hr := ih (i+1) (next+(children j i).length)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [expandLevel,weight_append,weight_cons,List.length_cons]
    omega

theorem expandNonempty (xs : List (Job A)) (i next : ℕ) :
    ∀ j∈(expandLevel xs i next).2,nonempty j.tree := by
  induction xs generalizing i next with
  | nil => simp [expandLevel]
  | cons j js ih =>
    intro x hx
    simp only [expandLevel,List.mem_append] at hx
    rcases hx with h|h
    · exact children_nonempty j i x h
    · exact ih _ _ x h

def flattenFuel : ℕ → List (Job A) → ℕ → List (Node × Option A)
  | 0,_,_ => []
  | fuel+1,js,i =>
    if js.isEmpty then [] else
      let p := expandLevel js i (i+js.length)
      p.1++flattenFuel fuel p.2 (i+js.length)

theorem flattenLength (fuel : ℕ) (js : List (Job A)) (i : ℕ)
    (hf : weight js≤ fuel) (hj : ∀ j∈js,nonempty j.tree) :
    (flattenFuel fuel js i).length=weight js := by
  induction fuel generalizing js i with
  | zero => simp [flattenFuel]; omega
  | succ f ih =>
    cases js with
    | nil => simp [flattenFuel]
    | cons j js =>
      have hw := expandWeight (j::js) i (i+(j::js).length) hj
      have hn := expandNonempty (j::js) i (i+(j::js).length)
      have hlen := expandLength (j::js) i (i+(j::js).length)
      have hfw : weight (expandLevel (j::js) i (i+(j::js).length)).2≤ f := by
        have hlen : 1 ≤ (j::js).length := by simp
        omega
      have hrec := ih _ (i+(j::js).length) hfw hn
      simp only [flattenFuel,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.length_append]
      rw [hlen,hrec]
      omega

def flatten (r : Trie A) : List (Node × Option A) :=
  if nodeCount r=0 then [] else flattenFuel (nodeCount r) [⟨r,0,0⟩] 0

theorem flatten_count (r : Trie A) : (flatten r).length=nodeCount r := by
  unfold flatten
  split_ifs with h
  · simp [h]
  · apply flattenLength
    · simp
    · intro j hj
      simp only [List.mem_singleton] at hj
      subst j
      exact Nat.pos_of_ne_zero h

#print axioms nodeCount_build
#print axioms expandWeight
#print axioms flatten_count
end AssemblyP1.CleanTrieFlatten
