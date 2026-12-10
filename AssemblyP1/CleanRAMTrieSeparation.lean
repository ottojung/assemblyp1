import AssemblyP1.CleanRAMTrieInsert

/-! Recursive sibling separation for the existing eight-word trie
representation. Packing prevents overlap of *distinct* row addresses,
while recursive separation prevents two different tree branches
from sharing one address. Only proof predicates are added here. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieSeparation
open CleanRAMMachine CleanRAMArithmetic CleanRAMTrieLookup
open CleanFixedTrie CleanRAMTrieLink
open CleanRAMTrieInsert (AgreesOn treeAt_agrees nodes_agrees parent_not_mem)

abbrev Mem (w : ℕ) := Word w → Word w

def Separated {w : ℕ} (mem : Mem w) (p : ℕ) : Trie Entry → Prop
  | .empty => True
  | .node v a c g t =>
    SiblingDisjoint mem p (.node v a c g t) ∧
    Separated mem (cell mem p) a ∧ Separated mem (cell mem (p+1)) c ∧
    Separated mem (cell mem (p+2)) g ∧ Separated mem (cell mem (p+3)) t

theorem siblings {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : Separated mem p r) : SiblingDisjoint mem p r := by
  cases r with
  | empty => intro b c _ x hx; simp [child,Nodes] at hx
  | node v a c g t => exact h.1

theorem child_sep {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : Separated mem p r) (b : Fin 4) :
    Separated mem (cell mem (p+b.val)) (child r b) := by
  cases r with
  | empty => trivial
  | node v a c g t =>
    fin_cases b
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2

theorem sep_node {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (hs : SiblingDisjoint mem p r)
    (hc : ∀ b : Fin 4,Separated mem (cell mem (p+b.val)) (child r b)) :
    Separated mem p r := by
  cases r with
  | empty => trivial
  | node v a c g t => exact ⟨hs,hc 0,hc 1,hc 2,hc 3⟩

theorem tree_node {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (hne : r≠.empty) (hp0 : p≠0) (hp8 : p+8<2^w)
    (hv : TerminalAt mem p (value r))
    (hc : ∀ b : Fin 4,TreeAt mem (cell mem (p+b.val)) (child r b)) :
    TreeAt mem p r := by
  cases r with
  | empty => exact False.elim (hne rfl)
  | node v a c g t => exact ⟨hp0,hp8,hv,hc 0,hc 1,hc 2,hc 3⟩

theorem nodes_subset {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (S : Finset ℕ)
    (hp : p∈S)
    (hc : ∀ b : Fin 4,Nodes mem (cell mem (p+b.val)) (child r b)⊆S) :
    Nodes mem p r⊆S := by
  cases r with
  | empty => simp [Nodes]
  | node v a c g t =>
    intro x hx
    simp only [Nodes,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with rfl|((ha|hc')|hg)|ht
    · exact hp
    · exact hc 0 ha
    · exact hc 1 hc'
    · exact hc 2 hg
    · exact hc 3 ht

theorem terminal_agrees {w : ℕ} (mem mem' : Mem w) (p : ℕ) (v : Option Entry)
    (hv : TerminalAt mem p v)
    (h : ∀ i<8,cell mem' (p+i)=cell mem (p+i)) :
    TerminalAt mem' p v := by
  cases v with
  | none => exact (h 4 (by decide)).trans hv
  | some e =>
    exact ⟨(h 4 (by decide)).trans hv.1,(h 5 (by decide)).trans hv.2.1,
      (h 6 (by decide)).trans hv.2.2.1,(h 7 (by decide)).trans hv.2.2.2⟩

/-- Agreement on all owned rows preserves the recursive separation
property, as well as the previously verified TreeAt and Nodes facts. -/
theorem sep_agrees {w : ℕ} (mem mem' : Mem w) (S : Finset ℕ)
    (h : AgreesOn mem mem' S) :
    ∀ (p : ℕ) (r : Trie Entry),TreeAt mem p r → Nodes mem p r⊆S →
      Separated mem p r → Separated mem' p r := by
  intro p r
  induction r generalizing p with
  | empty => intro _ _ _; trivial
  | node v a c g t ihA ihC ihG ihT =>
    intro ht hsub hsep
    let r := Trie.node v a c g t
    have hpS : p∈S := hsub (by simp [Nodes])
    have hpCell (b : Fin 4) : cell mem' (p+b.val)=cell mem (p+b.val) := by
      unfold cell
      rw [h p hpS b.val (by have := b.isLt; omega)]
    have hnode (b : Fin 4) :
        Nodes mem' (cell mem' (p+b.val)) (child r b)=
        Nodes mem (cell mem (p+b.val)) (child r b) := by
      rw [hpCell]
      exact nodes_agrees mem mem' S h _ _ (child_at mem p r ht ht.1 b)
        ((child_nodes_subset mem p r b).trans hsub)
    have hsib : SiblingDisjoint mem' p r := by
      intro b c hbc x hx
      rw [hnode] at hx
      rw [hnode]
      exact (siblings mem p r hsep) b c hbc x hx
    have hchild (b : Fin 4) :
        Separated mem' (cell mem' (p+b.val)) (child r b) := by
      rw [hpCell]
      have htree := child_at mem p r ht ht.1 b
      have hsub' := (child_nodes_subset mem p r b).trans hsub
      have hsep' := child_sep mem p r hsep b
      fin_cases b
      · exact ihA _ htree hsub' hsep'
      · exact ihC _ htree hsub' hsep'
      · exact ihG _ htree hsub' hsep'
      · exact ihT _ htree hsub' hsep'
    exact sep_node mem' p r hsib hchild

/-- A parent's row and its other children are disjoint from the selected
child's node set, including the case of a missing child. -/
def otherRows {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (b : Fin 4) : Finset ℕ :=
  insert p ((Finset.univ.erase b).biUnion (fun c : Fin 4 =>
    Nodes mem (cell mem (p+c.val)) (child r c)))

theorem parent_mem_other {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (b : Fin 4) :
    p∈otherRows mem p r b := by simp [otherRows]

theorem sibling_subset_other {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (b c : Fin 4) (hbc : c≠b) :
    Nodes mem (cell mem (p+c.val)) (child r c)⊆otherRows mem p r b := by
  intro x hx
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨c,by simp [hbc],hx⟩

theorem other_subset {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (b : Fin 4)
    (h : TreeAt mem p r) (hp : p≠0) :
    otherRows mem p r b⊆Nodes mem p r := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · cases r with
    | empty => exact False.elim (hp h)
    | node v a c g t => simp [Nodes]
  · obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hx
    exact child_nodes_subset mem p r c hc

theorem other_disjoint {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (b : Fin 4)
    (h : TreeAt mem p r) (hs : Separated mem p r) :
    Disjoint (otherRows mem p r b) (Nodes mem (cell mem (p+b.val)) (child r b)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact parent_not_mem mem _ r b h hx'
  · obtain ⟨c,hc,hmem⟩ := Finset.mem_biUnion.mp hx
    have hcb : c≠b := (Finset.mem_erase.mp hc).1
    exact (siblings mem p r hs) c b hcb x hmem hx'

#print axioms sep_agrees
#print axioms other_disjoint
end AssemblyP1.CleanRAMTrieSeparation

