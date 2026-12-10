import AssemblyP1.CleanACSemantics

/-! Breadth-first Aho–Corasick table construction. The input is a fixed
alphabet trie with integer node IDs in nondecreasing depth order. Labels
and prefix-language propositions occur only in the correctness contract;
the algorithm uses parent/child IDs and four materialized transitions. -/
namespace AssemblyP1.CleanACBuild
open CleanACSemantics
abbrev Letter := Fin 4

structure Quad (A : Type) where
  a : A
  c : A
  g : A
  t : A
  deriving Inhabited

def Quad.get {A : Type} (q : Quad A) (a : Letter) : A :=
  if a.val=0 then q.a else if a.val=1 then q.c else if a.val=2 then q.g else q.t

def Quad.tabulate {A : Type} (f : Letter → A) : Quad A :=
  ⟨f 0,f 1,f 2,f 3⟩

@[simp] theorem Quad.get_tabulate {A : Type} (f : Letter → A) (a : Letter) :
    (Quad.tabulate f).get a=f a := by
  fin_cases a <;> rfl

structure Node where
  parent : ℕ
  last : Letter
  child : Quad (Option ℕ)
  deriving Inhabited

structure Row where
  fail : ℕ
  go : Quad ℕ
  deriving Inhabited

structure TrieContract (N : ℕ) (nodes : ℕ → Node)
    (P : List Letter → Prop) (label : ℕ → List Letter) : Prop where
  root : 0< N
  root_label : label 0=[]
  prefix_closed : PrefixClosed P
  valid_label : ∀ i,i< N → P (label i)
  depth_order : ∀ i j,i< N → j< N → (label i).length<(label j).length → i< j
  parent_lt : ∀ i,0< i → i< N → (nodes i).parent< i
  parent_label : ∀ i,0< i → i< N →
    label i=label (nodes i).parent++[(nodes i).last]
  child_some : ∀ i a j,i< N → (nodes i).child.get a=some j →
    j< N ∧ label j=label i++[a]
  child_none : ∀ i a,i< N → (nodes i).child.get a=none → ¬P (label i++[a])

def failFor (nodes : ℕ → Node) (rows : Array Row) (i : ℕ) : ℕ :=
  if i=0 then 0 else
    let p := (nodes i).parent
    if p=0 then 0 else (rows[rows[p]!.fail]!).go.get (nodes i).last

def rowFor (nodes : ℕ → Node) (rows : Array Row) (i : ℕ) : Row :=
  let f := failFor nodes rows i
  ⟨f, Quad.tabulate (fun a =>
    match (nodes i).child.get a with
    | some j => j
    | none => if i=0 then 0 else rows[f]!.go.get a)⟩

def GoodRow (N : ℕ) (P : List Letter → Prop) (label : ℕ → List Letter)
    (i : ℕ) (r : Row) : Prop :=
  r.fail< N ∧ (i=0 → r.fail=0) ∧ (0< i → Failure P (label i) (label r.fail)) ∧
  ∀ a, r.go.get a< N ∧ Longest P (label i++[a]) (label (r.go.get a))

theorem failFor_correct {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (rows : Array Row) (i : ℕ) (hi : i< N)
    (hprev : ∀ j,j< i → GoodRow N P label j rows[j]!) :
    failFor nodes rows i< N ∧ (i=0 → failFor nodes rows i=0) ∧
      (0< i → Failure P (label i) (label (failFor nodes rows i))) := by
  by_cases hz : i=0
  · subst i
    simp [failFor,hT.root]
  · have hip : 0< i := Nat.pos_of_ne_zero hz
    have hp := hT.parent_lt i hip hi
    let p := (nodes i).parent
    change p< i at hp
    have hpN := hp.trans hi
    have hlabel : label i=label p++[(nodes i).last] := hT.parent_label i hip hi
    by_cases hpz : p=0
    · have hfail : failFor nodes rows i=0 := by simp [failFor,hz,p,hpz]
      refine ⟨by rw [hfail]; exact hT.root,fun h => False.elim (hz h),fun _ => ?_⟩
      rw [hfail,hlabel,hpz,hT.root_label]
      exact failure_root_child P (hT.root_label ▸ hT.valid_label 0 hT.root) _
    · have hpr := hprev p hp
      let f := rows[p]!.fail
      have hf := hpr.2.2.1 (Nat.pos_of_ne_zero hpz)
      have hfN : f< N := hpr.1
      have hfl : f< p := hT.depth_order f p hfN hpN hf.2.2.1
      have hfr := hprev f (hfl.trans hp)
      obtain ⟨hu,hl⟩ := hfr.2.2.2 (nodes i).last
      have he : failFor nodes rows i=rows[f]!.go.get (nodes i).last := by
        unfold failFor
        rw [ite_eq_right hz]
        change (if p=0 then 0 else rows[rows[p]!.fail]!.go.get (nodes i).last)=_
        rw [ite_eq_right hpz]
      refine ⟨he ▸ hu,fun h => False.elim (hz h),fun _ => ?_⟩
      rw [he,hlabel]
      exact child_failure P hT.prefix_closed (label p) (label f) _ _ hf hl

theorem rowFor_correct {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (rows : Array Row) (i : ℕ) (hi : i< N)
    (hprev : ∀ j,j< i → GoodRow N P label j rows[j]!) :
    GoodRow N P label i (rowFor nodes rows i) := by
  have hf := failFor_correct hT rows i hi hprev
  refine ⟨hf.1,hf.2.1,hf.2.2,?_⟩
  intro a
  unfold rowFor
  dsimp only
  rw [Quad.get_tabulate]
  cases hc : (nodes i).child.get a with
  | some j =>
    obtain ⟨hj,he⟩ := hT.child_some i a j hi hc
    exact ⟨hj,he.symm ▸ direct_longest P (label i) a (he ▸ hT.valid_label j hj)⟩
  | none =>
    have hn := hT.child_none i a hi hc
    by_cases hz : i=0
    · subst i
      rw [ite_eq_left rfl,hT.root_label]
      exact ⟨hT.root,root_missing P (hT.root_label ▸ hT.valid_label 0 hT.root) a
        (by simpa [hT.root_label] using hn)⟩
    · rw [ite_eq_right hz]
      let f := failFor nodes rows i
      have hfail := hf.2.2 (Nat.pos_of_ne_zero hz)
      have hfl : f< i := hT.depth_order f i hf.1 hi hfail.2.2.1
      have hfr := hprev f hfl
      obtain ⟨hj,hl⟩ := hfr.2.2.2 a
      exact ⟨hj,missing_transition P hT.prefix_closed (label i) (label f) _ a hfail hn hl⟩

/-- Exactly one row is built per node, each materializing four transitions.
The induction is over the number of processed trie nodes. -/
def buildRows (nodes : ℕ → Node) : ℕ → Array Row
  | 0 => #[]
  | k+1 =>
    let rs := buildRows nodes k
    rs.push (rowFor nodes rs k)

@[simp] theorem buildRows_size (nodes : ℕ → Node) (k : ℕ) :
    (buildRows nodes k).size=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildRows,ih]

theorem push_get_old {A : Type} [Inhabited A] (rs : Array A) (r : A) (i : ℕ)
    (hi : i< rs.size) : (rs.push r)[i]! =rs[i]! := by
  rw [getElem!_pos (rs.push r) i (by simp; omega),getElem!_pos rs i hi,Array.getElem_push_lt hi]

theorem push_get_new {A : Type} [Inhabited A] (rs : Array A) (r : A) :
    (rs.push r)[rs.size]! =r := by
  rw [getElem!_pos (rs.push r) rs.size (by simp),Array.getElem_push_eq]

theorem buildRows_correct {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (k : ℕ) (hk : k≤ N) :
    ∀ i,i< k → GoodRow N P label i (buildRows nodes k)[i]! := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk' : k≤ N := by omega
    have hprev := ih hk'
    have hnew := rowFor_correct hT (buildRows nodes k) k (by omega) hprev
    unfold buildRows
    by_cases hik : i< k
    · rw [push_get_old _ _ _ (by simpa using hik)]
      exact hprev i hik
    · have he : i=k := by omega
      subst i
      have he' := push_get_new (buildRows nodes k) (rowFor nodes (buildRows nodes k) k)
      rw [buildRows_size] at he'
      rw [he']
      exact hnew

def buildTable {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label) : Table Letter where
  states := N
  root := ⟨0,hT.root⟩
  label := fun i => label i.val
  next := fun i a => ⟨(buildRows nodes N)[i.val]!.go.get a,
    ((buildRows_correct hT N le_rfl i.val i.isLt).2.2.2 a).1⟩

theorem buildTable_valid {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label) :
    (buildTable hT).Valid P := by
  refine ⟨hT.root_label,hT.root_label ▸ hT.valid_label 0 hT.root,hT.prefix_closed,?_⟩
  intro s a _
  exact ((buildRows_correct hT N le_rfl s.val s.isLt).2.2.2 a).2

/-- Runtime scan of an already-materialized table, without rebuilding it
at every transition. -/
def scanRows (rows : Array Row) (s : ℕ) (text : List Letter) : ℕ :=
  text.foldl (fun i a => rows[i]!.go.get a) s

theorem scanRows_eq {N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : Fin N) (text : List Letter) :
    scanRows (buildRows nodes N) s.val text=((buildTable hT).scan s text).val := by
  induction text generalizing s with
  | nil => rfl
  | cons a text ih =>
    exact ih ((buildTable hT).next s a)

#print axioms failFor_correct
#print axioms buildRows_correct
#print axioms buildTable_valid
#print axioms scanRows_eq
end AssemblyP1.CleanACBuild
