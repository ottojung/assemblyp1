import AssemblyP1.CleanPrimitiveInvocation
import AssemblyP1.CleanDictionaryMatcher

/-! Explicit breadth-first flattening visit accounting. The traversal
uses bounded-degree records, not path strings, and the potential is the
number of nodes in the unprocessed forest. -/
set_option autoImplicit false
namespace AssemblyP1.CleanTrieRuntime
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanDictionaryMatcher
variable {A : Type}

/-- Count the visits of nodeCount, including empty child slots. -/
def countVisits : Trie A → ℕ
  | .empty => 1
  | .node _ a c g t => 1+countVisits a+countVisits c+countVisits g+countVisits t

theorem countVisits_eq (r : Trie A) :
    countVisits r=4*nodeCount r+1 := by
  induction r with
  | empty => rfl
  | node v a c g t ha hc hg ht =>
    simp only [countVisits,nodeCount,ha,hc,hg,ht]
    omega

/-- Each child inspection yields at most one constant-size job. -/
theorem oneChild_length (r : Trie A) (i : ℕ) (a : Fin 4) :
    (oneChild r i a).length≤1 := by
  unfold oneChild
  split <;> simp

theorem children_length (j : Job A) (i : ℕ) :
    (children j i).length≤4 := by
  unfold children
  simp only [List.length_append]
  have h0 := oneChild_length j.tree i 0
  have h1 := oneChild_length j.tree i 1
  have h2 := oneChild_length j.tree i 2
  have h3 := oneChild_length j.tree i 3
  omega

/-- Expand visits count the recursion, child-job copying, and the
four bounded scans of a child list in row. Both calls to children
are included, with eight child inspections and copying at most
a fixed number of records. The constant 64 is a visit envelope,
not a count of native machine instructions. -/
def expandVisits : List (Job A) → ℕ → ℕ → ℕ
  | [],_,_ => 1
  | j::js,i,next =>
    let cs := children j i
    32+7*cs.length+expandVisits js (i+1) (next+cs.length)

theorem expandVisits_le (js : List (Job A)) (i next : ℕ) :
    expandVisits js i next≤64*js.length+1 := by
  induction js generalizing i next with
  | nil => simp [expandVisits]
  | cons j js ih =>
    simp only [expandVisits,List.length_cons]
    have h := children_length j i
    have h' := ih (i+1) (next+(children j i).length)
    omega

/-- Count level visits, the actual expandLevel recursion, level length
scan and output concatenation. Each level's output is copied only
once by flattenFuel. -/
def flattenVisits : ℕ → List (Job A) → ℕ → ℕ
  | 0,_,_ => 1
  | f+1,js,i =>
    if js.isEmpty then 1 else
      let p := expandLevel js i (i+js.length)
      1+2*js.length+expandVisits js i (i+js.length)+p.1.length+
        flattenVisits f p.2 (i+js.length)

theorem flattenVisits_le (f : ℕ) (js : List (Job A)) (i : ℕ)
    (hj : ∀ j∈js,nonempty j.tree) :
    flattenVisits f js i≤70*weight js+1 := by
  induction f generalizing js i with
  | zero => simp [flattenVisits]
  | succ f ih =>
    cases js with
    | nil => simp [flattenVisits]
    | cons j js =>
      have hw := expandWeight (j::js) i (i+(j::js).length) hj
      have hn := expandNonempty (j::js) i (i+(j::js).length)
      have he := expandVisits_le (j::js) i (i+(j::js).length)
      have hr := ih (expandLevel (j::js) i (i+(j::js).length)).2
        (i+(j::js).length) (hn)
      simp only [flattenVisits,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      rw [expandLength]
      have hlen : 1≤(j::js).length := by simp
      omega

/-- flatten computes nodeCount twice on the nonempty path. -/
def flattenWork (r : Trie A) : ℕ :=
  2*countVisits r+flattenVisits (nodeCount r) [⟨r,0,0⟩] 0

theorem flattenWork_le (r : Trie A) :
    flattenWork r≤78*nodeCount r+3 := by
  unfold flattenWork
  rw [countVisits_eq]
  by_cases h : nodeCount r=0
  · rw [h]
    simp [flattenVisits]
  · have hj : ∀ j∈([⟨r,0,0⟩] : List (Job A)),nonempty j.tree := by
      intro j hj
      simp only [List.mem_singleton] at hj
      subst j
      exact Nat.pos_of_ne_zero h
    have hv := flattenVisits_le (nodeCount r) [⟨r,0,0⟩] 0 hj
    simp only [weight_cons,weight_nil,Nat.add_zero] at hv
    omega

/-- Count flattening, list-to-array materialization, row construction
and terminal extraction. The row budget includes both fail lookups,
the four bounded lookups of the transition row and array push. -/
def matcherVisits (d : Dictionary) : ℕ :=
  flattenWork d.root+16*(flatten d.root).length+1

theorem matcherVisits_le (d : Dictionary) :
    matcherVisits d≤94*nodeCount d.root+4 := by
  unfold matcherVisits
  rw [flatten_count]
  have h := flattenWork_le d.root
  omega

#print axioms countVisits_eq
#print axioms flattenVisits_le
#print axioms matcherVisits_le
end AssemblyP1.CleanTrieRuntime
