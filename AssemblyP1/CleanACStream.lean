import AssemblyP1.CleanACBuild
import AssemblyP1.CleanTrieFlatten

/-! Single-pass terminal reporting, without rerunning a prefix scan.
At each text position exactly one transition and one terminal lookup
are needed. The semantic contract is the same BFS trie contract as in
CleanACBuild. -/
namespace AssemblyP1.CleanACStream
open CleanACSemantics CleanACBuild

def statesFrom (rows : Array Row) (s : ℕ) : List Letter → List ℕ
  | [] => []
  | a::xs => let j := rows[s]!.go.get a
             j::statesFrom rows j xs

@[simp] theorem statesFrom_length (rows : Array Row) (s : ℕ) (xs : List Letter) :
    (statesFrom rows s xs).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [statesFrom,ih]

theorem statesFrom_prefix (rows : Array Row) (s : ℕ) (xs : List Letter)
    (i : ℕ) (hi : i< xs.length) :
    (statesFrom rows s xs)[i]'(by simpa using hi)=scanRows rows s (xs.take (i+1)) := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i< xs.length := by simpa using hi
      exact ih (rows[s]!.go.get a) i hi'

def matchesFrom {A : Type} [Inhabited A] (rows : Array Row) (terminal : Array (Option A))
    (s : ℕ) : List Letter → List (Option A)
  | [] => []
  | a::xs => let j := rows[s]!.go.get a
             terminal[j]!::matchesFrom rows terminal j xs

theorem matchesFrom_eq {A : Type} [Inhabited A] (rows : Array Row) (terminal : Array (Option A))
    (s : ℕ) (xs : List Letter) :
    matchesFrom rows terminal s xs=(statesFrom rows s xs).map (fun i => terminal[i]!) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [matchesFrom,statesFrom,ih]

/-- A terminal table associates payloads to the length-L dictionary
words; absence is encoded by none. It is proof data, not a runtime map. -/
def TerminalContract {A : Type} (N L : ℕ) (P : List Letter → Prop)
    (label : ℕ → List Letter) (payload : List Letter → Option A)
    (terminal : Array (Option A)) : Prop :=
  (∀ w,P w → w.length≤ L) ∧
  (∀ w v,payload w=some v → P w ∧ w.length=L) ∧
  ∀ i,i< N → terminal[i]! =payload (label i)

theorem reports_match {A : Type} [Inhabited A] {N L : ℕ}
    {nodes : ℕ → Node} {P : List Letter → Prop} {label : ℕ → List Letter}
    (hT : TrieContract N nodes P label)
    (payload : List Letter → Option A) (terminal : Array (Option A))
    (ht : TerminalContract N L P label payload terminal)
    (text : List Letter) (i : ℕ) (hi : i< text.length) (v : A) :
    (matchesFrom (buildRows nodes N) terminal 0 text)[i]! = some v ↔
      ∃ w,payload w=some v ∧ w <:+ text.take (i+1) := by
  classical
  have hs := statesFrom_prefix (buildRows nodes N) 0 text i hi
  let T := buildTable hT
  let q := T.scan T.root (text.take (i+1))
  have hq : scanRows (buildRows nodes N) 0 (text.take (i+1))=q.val :=
    scanRows_eq hT T.root (text.take (i+1))
  have hlen : (matchesFrom (buildRows nodes N) terminal 0 text).length=text.length := by
    rw [matchesFrom_eq]
    simp
  have he : (matchesFrom (buildRows nodes N) terminal 0 text)[i]! = terminal[q.val]! := by
    have he' : (statesFrom (buildRows nodes N) 0 text)[i]'(by simpa using hi)=q.val := hs.trans hq
    have hmap := matchesFrom_eq (buildRows nodes N) terminal 0 text
    rw [hmap]
    rw [getElem!_pos _ i (by simpa using hi)]
    simp only [List.getElem_map,he']
  rw [he,ht.2.2 q.val q.isLt]
  constructor
  · intro h
    refine ⟨label q.val,h,?_⟩
    exact (scan_root_longest T P (buildTable_valid hT) (text.take (i+1))).2.1
  · rintro ⟨w,hw,hsuf⟩
    obtain ⟨hP,hlen⟩ := ht.2.1 w v hw
    have h := (equal_length_match T P (buildTable_valid hT) L ht.1
      (text.take (i+1)) w hP hlen).mp hsuf
    change label q.val=w at h
    rw [h]
    exact hw

/-- A materialized transition table and terminal table perform one
transition and one terminal lookup per scanned symbol. -/
def scanVisits (text : List Letter) : ℕ := 2*text.length

theorem scanVisits_cons (a : Letter) (xs : List Letter) :
    scanVisits (a::xs)=2+scanVisits xs := by simp [scanVisits]; omega

#print axioms statesFrom_prefix
#print axioms reports_match
#print axioms scanVisits_cons
end AssemblyP1.CleanACStream
