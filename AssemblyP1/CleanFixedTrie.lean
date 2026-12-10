import Mathlib.Tactic

/-! Executable fixed-alphabet trie. A path lookup/update visits at most one
node per symbol; each node has exactly four child pointers, not a map whose
cost depends on the number of distinct words. -/
namespace AssemblyP1.CleanFixedTrie

inductive Trie (A : Type) where
  | empty
  | node (value : Option A) (a c g t : Trie A)
  deriving Inhabited

variable {A : Type}

def value : Trie A → Option A
  | .empty => none
  | .node v _ _ _ _ => v

def child (r : Trie A) (b : Fin 4) : Trie A :=
  match r with
  | .empty => .empty
  | .node _ a c g t =>
    if b.val=0 then a else if b.val=1 then c else if b.val=2 then g else t

def setValue (r : Trie A) (v : A) : Trie A :=
  .node (some v) (child r 0) (child r 1) (child r 2) (child r 3)

def setChild (r : Trie A) (b : Fin 4) (s : Trie A) : Trie A :=
  .node (value r)
    (if b=0 then s else child r 0)
    (if b=1 then s else child r 1)
    (if b=2 then s else child r 2)
    (if b=3 then s else child r 3)

@[simp] theorem value_setValue (r : Trie A) (v : A) :
    value (setValue r v)=some v := rfl

@[simp] theorem child_setValue (r : Trie A) (v : A) (b : Fin 4) :
    child (setValue r v) b=child r b := by
  fin_cases b <;> rfl

@[simp] theorem value_setChild (r s : Trie A) (b : Fin 4) :
    value (setChild r b s)=value r := rfl

theorem child_setChild (r s : Trie A) (b c : Fin 4) :
    child (setChild r b s) c=if b=c then s else child r c := by
  fin_cases c <;> rfl

def lookup (r : Trie A) : List (Fin 4) → Option A
  | [] => value r
  | b::bs => lookup (child r b) bs

def insert (r : Trie A) (v : A) : List (Fin 4) → Trie A
  | [] => setValue r v
  | b::bs => setChild r b (insert (child r b) v bs)

@[simp] theorem lookup_empty (xs : List (Fin 4)) :
    lookup (.empty : Trie A) xs=none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem lookup_insert (r : Trie A) (v : A) (xs ys : List (Fin 4)) :
    lookup (insert r v xs) ys=if xs=ys then some v else lookup r ys := by
  induction xs generalizing r ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [lookup,insert]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lookup,insert]
    | cons y ys =>
      simp only [lookup,insert,child_setChild]
      by_cases h : x=y
      · subst y
        simp [ih]
      · simp [h]

/-- Explicit node-visit counts for lookup and insertion. These are the
recursion counts of the definitions above, including the terminal. -/
def pathVisits : List (Fin 4) → ℕ
  | [] => 1
  | _::xs => 1+pathVisits xs

@[simp] theorem pathVisits_eq (xs : List (Fin 4)) : pathVisits xs=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pathVisits,ih]; omega

/-- Three histograms share the same dictionary and terminal IDs. -/
structure Entry where
  id : ℕ
  first : ℕ := 0
  second : ℕ := 0
  third : ℕ := 0
  deriving DecidableEq, Inhabited

inductive Block where | first | second | third
  deriving DecidableEq

def Entry.bump (e : Entry) (b : Block) : Entry :=
  match b with
  | .first => {e with first := e.first+1}
  | .second => {e with second := e.second+1}
  | .third => {e with third := e.third+1}

structure Dictionary where
  root : Trie Entry := .empty
  next : ℕ := 0

/-- Intern a word and increment one histogram, using two trie traversals.
An existing terminal keeps its ID; a new terminal gets the next ID. -/
def Dictionary.add (d : Dictionary) (b : Block) (w : List (Fin 4)) : Dictionary × ℕ :=
  match lookup d.root w with
  | some e => (⟨insert d.root (e.bump b) w,d.next⟩,e.id)
  | none => (⟨insert d.root ((⟨d.next,0,0,0⟩ : Entry).bump b) w,d.next+1⟩,d.next)

theorem add_lookup (d : Dictionary) (b : Block) (w : List (Fin 4)) :
    lookup (d.add b w).1.root w =
      some ((lookup d.root w).getD ⟨d.next,0,0,0⟩ |>.bump b) := by
  unfold Dictionary.add
  split <;> rename_i he <;> simp [lookup_insert,he]

theorem add_other (d : Dictionary) (b : Block) (w v : List (Fin 4)) (h : w≠v) :
    lookup (d.add b w).1.root v=lookup d.root v := by
  unfold Dictionary.add
  split <;> simp [lookup_insert,h]

def Dictionary.Valid (d : Dictionary) : Prop :=
  (∀ w e,lookup d.root w=some e → e.id<d.next) ∧
  ∀ w v e f,lookup d.root w=some e → lookup d.root v=some f →
    e.id=f.id → w=v

@[simp] theorem bump_id (e : Entry) (b : Block) : (e.bump b).id=e.id := by cases b <;> rfl

theorem empty_valid : (⟨.empty,0⟩ : Dictionary).Valid := by
  simp [Dictionary.Valid]

theorem add_valid (d : Dictionary) (b : Block) (w : List (Fin 4)) (h : d.Valid) :
    (d.add b w).1.Valid := by
  unfold Dictionary.add
  split
  · rename_i e he
    constructor
    · intro v f hf
      simp only [lookup_insert] at hf
      split_ifs at hf with hw
      · have hf' := Option.some.inj hf
        subst f
        simpa using h.1 w e he
      · exact h.1 v f hf
    · intro v u f g hf hg hid
      simp only [lookup_insert] at hf hg
      by_cases hv : w=v
      · subst v
        simp at hf
        subst f
        by_cases hu : w=u
        · exact hu
        · rw [ite_eq_right hu] at hg
          exact h.2 w u e g he hg (by simpa using hid)
      · rw [ite_eq_right hv] at hf
        by_cases hu : w=u
        · subst u
          simp at hg
          subst g
          exact h.2 v w f e hf he (by simpa using hid)
        · rw [ite_eq_right hu] at hg
          exact h.2 v u f g hf hg hid
  · rename_i he
    constructor
    · intro v f hf
      simp only [lookup_insert] at hf
      split_ifs at hf with hw
      · have hf' := Option.some.inj hf
        subst f
        simp
      · have hh := h.1 v f hf
        change f.id < d.next+1
        omega
    · intro v u f g hf hg hid
      simp only [lookup_insert] at hf hg
      by_cases hv : w=v
      · subst v
        simp at hf
        subst f
        by_cases hu : w=u
        · exact hu
        · rw [ite_eq_right hu] at hg
          have hh := h.1 u g hg
          simp at hid
          omega
      · rw [ite_eq_right hv] at hf
        by_cases hu : w=u
        · subst u
          simp at hg
          subst g
          have hh := h.1 v f hf
          simp at hid
          omega
        · rw [ite_eq_right hu] at hg
          exact h.2 v u f g hf hg hid

/-- The fold constructs the dictionary without any sorting or hashing. -/
def build (xs : List (Block × List (Fin 4))) : Dictionary :=
  xs.foldl (fun d e => (d.add e.1 e.2).1) ⟨.empty,0⟩

theorem build_valid_from (xs : List (Block × List (Fin 4))) (d : Dictionary) (h : d.Valid) :
    (xs.foldl (fun d e => (d.add e.1 e.2).1) d).Valid := by
  induction xs generalizing d with
  | nil => exact h
  | cons e xs ih => exact ih _ (add_valid d e.1 e.2 h)

theorem build_valid (xs : List (Block × List (Fin 4))) : (build xs).Valid :=
  build_valid_from xs _ empty_valid

def buildVisits (xs : List (Block × List (Fin 4))) : ℕ :=
  (xs.map (fun e => 2*pathVisits e.2)).sum

theorem buildVisits_uniform (xs : List (Block × List (Fin 4))) (L : ℕ)
    (h : ∀ e∈xs,e.2.length=L) : buildVisits xs=2*xs.length*(L+1) := by
  induction xs with
  | nil => simp [buildVisits]
  | cons e xs ih =>
    have he := h e (List.mem_cons_self)
    have hx := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [buildVisits,List.map_cons,List.sum_cons,List.length_cons,pathVisits_eq,he] at *
    rw [hx]
    ring

#print axioms lookup_insert
#print axioms add_valid
#print axioms build_valid
#print axioms buildVisits_uniform
end AssemblyP1.CleanFixedTrie
