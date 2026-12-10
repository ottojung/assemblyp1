import AssemblyP1.CleanRAMTrieSeparation

/-! Reconstruct a parent from a modified selected child, with the
other children and the nonselected parent words framed. The node
set identity is essential for composing the operational recursion. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieRebuild
open CleanRAMMachine CleanRAMArithmetic CleanFixedTrie CleanRAMTrieLookup
open CleanRAMTrieLink CleanRAMTrieSeparation
open CleanRAMTrieInsert (AgreesOn treeAt_agrees nodes_agrees parent_not_mem)

abbrev Mem (w : ℕ) := Word w → Word w

theorem mem_nodes_iff {w : ℕ} (mem : Mem w) (p x : ℕ) (r : Trie Entry)
    (hr : r≠.empty) :
    x∈Nodes mem p r ↔ x=p ∨ ∃ c : Fin 4,x∈Nodes mem (cell mem (p+c.val)) (child r c) := by
  cases r with
  | empty => exact False.elim (hr rfl)
  | node v a c g t =>
    constructor
    · intro hx
      simp only [Nodes,Finset.mem_insert,Finset.mem_union] at hx
      rcases hx with h|((h|h)|h)|h
      · exact Or.inl h
      · exact Or.inr ⟨0,h⟩
      · exact Or.inr ⟨1,h⟩
      · exact Or.inr ⟨2,h⟩
      · exact Or.inr ⟨3,h⟩
    · rintro (h|⟨b,hb⟩)
      · rw [h]; simp [Nodes]
      · fin_cases b <;> simp [Nodes,child] at hb ⊢ <;> tauto

theorem mem_other_iff {w : ℕ} (mem : Mem w) (p x : ℕ) (r : Trie Entry) (b : Fin 4) :
    x∈otherRows mem p r b ↔ x=p ∨ ∃ c : Fin 4,c≠b ∧
      x∈Nodes mem (cell mem (p+c.val)) (child r c) := by
  simp [otherRows,Finset.mem_biUnion]

theorem not_empty {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : TreeAt mem p r) (hp : p≠0) : r≠.empty := by
  intro he
  rw [he] at h
  exact hp h

theorem setChild_same (r : Trie Entry) (b : Fin 4) (hne : r≠.empty) :
    setChild r b (child r b)=r := by
  cases r with
  | empty => exact False.elim (hne rfl)
  | node v a c g t => fin_cases b <;> rfl

theorem replace_child {w : ℕ} (mem mem' : Mem w) (p q : ℕ)
    (r v : Trie Entry) (b : Fin 4)
    (ht : TreeAt mem p r) (hp : p≠0) (hs : Separated mem p r)
    (hrow : ∀ i<8,i≠b.val → cell mem' (p+i)=cell mem (p+i))
    (hptr : cell mem' (p+b.val)=q)
    (hframe : ∀ c : Fin 4,c≠b →
      AgreesOn mem mem' (Nodes mem (cell mem (p+c.val)) (child r c)))
    (hv : TreeAt mem' q v) (hvs : Separated mem' q v)
    (hdisj : Disjoint (otherRows mem p r b) (Nodes mem' q v)) :
    TreeAt mem' p (setChild r b v) ∧ Separated mem' p (setChild r b v) ∧
      Nodes mem' p (setChild r b v)=otherRows mem p r b ∪ Nodes mem' q v := by
  let R := setChild r b v
  have hb := b.isLt
  have hp8 := nonnull_node mem p r ht hp
  have hcell (c : Fin 4) (hc : c≠b) : cell mem' (p+c.val)=cell mem (p+c.val) :=
    hrow c.val (by have := c.isLt; omega) (fun h=>hc (Fin.ext h))
  have hvt : TerminalAt mem' p (value R) := by
    rw [show value R=value r from value_setChild _ _ _]
    have hterm := terminal_at mem p r ht hp
    cases he : value r with
    | none =>
      rw [he] at hterm
      exact (hrow 4 (by decide) (by omega)).trans hterm
    | some e =>
      rw [he] at hterm
      exact ⟨(hrow 4 (by decide) (by omega)).trans hterm.1,
        (hrow 5 (by decide) (by omega)).trans hterm.2.1,
        (hrow 6 (by decide) (by omega)).trans hterm.2.2.1,
        (hrow 7 (by decide) (by omega)).trans hterm.2.2.2⟩
  have hct (c : Fin 4) : TreeAt mem' (cell mem' (p+c.val)) (child R c) := by
    by_cases he : c=b
    · subst c
      simpa [R,child_setChild,hptr] using hv
    · rw [hcell c he,show child R c=child r c by simp [R,child_setChild,Ne.symm he]]
      exact treeAt_agrees mem mem' _ (hframe c he) _ _ (child_at mem p r ht hp c) (by intro x hx; exact hx)
  have hcs (c : Fin 4) : Separated mem' (cell mem' (p+c.val)) (child R c) := by
    by_cases he : c=b
    · subst c
      simpa [R,child_setChild,hptr] using hvs
    · rw [hcell c he,show child R c=child r c by simp [R,child_setChild,Ne.symm he]]
      exact sep_agrees mem mem' _ (hframe c he) _ _ (child_at mem p r ht hp c)
        (by intro x hx; exact hx) (child_sep mem p r hs c)
  have hn0 : Nodes mem' (cell mem' (p+b.val)) (child R b)=Nodes mem' q v := by
    simp [R,child_setChild,hptr]
  have hn1 (c : Fin 4) (hc : c≠b) :
      Nodes mem' (cell mem' (p+c.val)) (child R c)=Nodes mem (cell mem (p+c.val)) (child r c) := by
    rw [hcell c hc,show child R c=child r c by simp [R,child_setChild,Ne.symm hc]]
    exact nodes_agrees mem mem' _ (hframe c hc) _ _ (child_at mem p r ht hp c) (by intro x hx; exact hx)
  have hsib : SiblingDisjoint mem' p R := by
    intro c d hcd x hx hd
    by_cases hc : c=b
    · subst c
      rw [hn0] at hx
      rw [hn1 d (Ne.symm hcd)] at hd
      exact Finset.disjoint_left.mp hdisj (sibling_subset_other mem p r b d (Ne.symm hcd) hd) hx
    · by_cases he : d=b
      · subst d
        rw [hn1 c hc] at hx
        rw [hn0] at hd
        exact Finset.disjoint_left.mp hdisj (sibling_subset_other mem p r b c hc hx) hd
      · rw [hn1 c hc] at hx
        rw [hn1 d he] at hd
        exact (siblings mem p r hs) c d hcd x hx hd
  have hne : R≠.empty := by simp [R,setChild]
  refine ⟨tree_node mem' p R hne hp hp8 hvt hct,sep_node mem' p R hsib hcs,?_⟩
  ext x
  rw [mem_nodes_iff mem' p x R hne,Finset.mem_union,mem_other_iff]
  constructor
  · rintro (he|⟨c,hc⟩)
    · exact Or.inl (Or.inl he)
    · by_cases he : c=b
      · subst c
        rw [hn0] at hc
        exact Or.inr hc
      · rw [hn1 c he] at hc
        exact Or.inl (Or.inr ⟨c,he,hc⟩)
  · rintro ((he|⟨c,hc,hmem⟩)|hm)
    · exact Or.inl he
    · exact Or.inr ⟨c,(hn1 c hc).symm ▸ hmem⟩
    · exact Or.inr ⟨b,hn0.symm ▸ hm⟩

/-- Updating only the terminal words preserves every child subtree
and all node addresses. The parent is nonnull. -/
theorem replace_value {w : ℕ} (mem mem' : Mem w) (p : ℕ) (r : Trie Entry)
    (e : Entry) (ht : TreeAt mem p r) (hp : p≠0) (hs : Separated mem p r)
    (hval : TerminalAt mem' p (some e))
    (hptr : ∀ c : Fin 4,cell mem' (p+c.val)=cell mem (p+c.val))
    (hframe : ∀ c : Fin 4,AgreesOn mem mem' (Nodes mem (cell mem (p+c.val)) (child r c))) :
    TreeAt mem' p (setValue r e) ∧ Separated mem' p (setValue r e) ∧
      Nodes mem' p (setValue r e)=Nodes mem p r := by
  let R := setValue r e
  have hp8 := nonnull_node mem p r ht hp
  have hne : R≠.empty := by simp [R,setValue]
  have hct (c : Fin 4) : TreeAt mem' (cell mem' (p+c.val)) (child R c) := by
    rw [hptr,show child R c=child r c from child_setValue r e c]
    exact treeAt_agrees mem mem' _ (hframe c) _ _ (child_at mem p r ht hp c) (by intro x hx; exact hx)
  have hcs (c : Fin 4) : Separated mem' (cell mem' (p+c.val)) (child R c) := by
    rw [hptr,show child R c=child r c from child_setValue r e c]
    exact sep_agrees mem mem' _ (hframe c) _ _ (child_at mem p r ht hp c)
      (by intro x hx; exact hx) (child_sep mem p r hs c)
  have hn (c : Fin 4) :
      Nodes mem' (cell mem' (p+c.val)) (child R c)=Nodes mem (cell mem (p+c.val)) (child r c) := by
    rw [hptr,show child R c=child r c from child_setValue r e c]
    exact nodes_agrees mem mem' _ (hframe c) _ _ (child_at mem p r ht hp c) (by intro x hx; exact hx)
  have hsib : SiblingDisjoint mem' p R := by
    intro c d hcd x hx
    rw [hn] at hx
    rw [hn]
    exact (siblings mem p r hs) c d hcd x hx
  refine ⟨tree_node mem' p R hne hp hp8 hval hct,sep_node mem' p R hsib hcs,?_⟩
  ext x
  rw [mem_nodes_iff mem' p x R hne,mem_nodes_iff mem p x r (not_empty mem p r ht hp)]
  simp only [hn]

#print axioms replace_child
#print axioms replace_value
end AssemblyP1.CleanRAMTrieRebuild

