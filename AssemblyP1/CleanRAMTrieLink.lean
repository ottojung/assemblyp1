import AssemblyP1.CleanRAMTrieAllocate

/-! Fresh child linking and the tree ownership/frame relation.

`Nodes` is the finite set of node addresses reachable from a root through
`TreeAt`. `Packed` says the eight-word rows of those addresses are inside the
word range and pairwise disjoint. The frame theorem shows that a memory write
outside every owned row preserves both the represented tree and its node set.
The link theorem writes a freshly allocated child pointer into an existing
parent row and proves the resulting `setChild` representation.

Remaining unproved: the set-level ownership update after linking (the reachable
set is contained in `insert q S` with `S` packed) and a full insert/add loop.
-/

set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieLink
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMTrieLookup CleanFixedTrie CleanRAMTrieAllocate

abbrev Mem (w : ℕ) := Word w → Word w

/-- Node addresses reachable from `p`. -/
def Nodes {w : ℕ} (mem : Mem w) (p : ℕ) : Trie Entry → Finset ℕ
  | .empty => ∅
  | .node _ a c g t =>
      insert p (Nodes mem (cell mem p) a ∪ Nodes mem (cell mem (p+1)) c ∪
        Nodes mem (cell mem (p+2)) g ∪ Nodes mem (cell mem (p+3)) t)

/-- The address `a` lies outside every eight-word row in `S`. -/
def Avoid (a : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, a < q ∨ q+8 ≤ a

/-- Owned rows are in range and pairwise disjoint. -/
def Packed {w : ℕ} (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, q+8 < 2^w) ∧
  (∀ q ∈ S, ∀ q' ∈ S, q < q' → q+8 ≤ q')

/-- A fresh row is disjoint from every owned row. -/
def FreshBlock (q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, q+8 ≤ x ∨ x+8 ≤ q

/-- Ownership of a represented tree: all its rows lie in a packed region. -/
def Owns {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (S : Finset ℕ) : Prop :=
  TreeAt mem p r ∧ Nodes mem p r ⊆ S ∧ Packed (w:=w) S

theorem cell_update_ne_word {w : ℕ} (mem : Mem w) (a q : ℕ) (v : Word w)
    (ha : a<2^w) (hq : q<2^w) (hne : q≠a) :
    cell (Function.update mem (encode w a) v) q=cell mem q := by
  unfold cell
  rw [Function.update_of_ne]
  intro h
  apply hne
  have hv := congrArg Fin.val h
  rwa [encode_exact _ _ hq,encode_exact _ _ ha] at hv

/-- A write outside every owned row preserves the represented tree and its
node set. -/
theorem frame {w : ℕ} (mem : Mem w) (a : ℕ) (v : Word w) (ha : a<2^w) :
    ∀ (p : ℕ) (r : Trie Entry), TreeAt mem p r → Avoid a (Nodes mem p r) →
      TreeAt (Function.update mem (encode w a) v) p r ∧
      Nodes (Function.update mem (encode w a) v) p r=Nodes mem p r := by
  intro p r
  induction r generalizing p with
  | empty =>
      intro h _
      have hp : p=0 := h
      subst hp
      exact ⟨rfl,rfl⟩
  | node v0 a0 c0 g0 t0 ihA ihC ihG ihT =>
      intro h hav
      obtain ⟨hp0,hp8,ht,vA,vC,vG,vT⟩ := h
      have hne (i : ℕ) (hi : i<8) : p+i≠a := by
        intro he
        have hh := hav p (by simp [Nodes])
        omega
      have hcell (i : ℕ) (hi : i<8) :
          cell (Function.update mem (encode w a) v) (p+i)=cell mem (p+i) :=
        cell_update_ne_word mem a (p+i) v ha (by omega) (hne i hi)
      have ht' : TerminalAt (Function.update mem (encode w a) v) p
          (CleanFixedTrie.value (.node v0 a0 c0 g0 t0)) := by
        cases v0 with
        | none =>
            change cell mem (p+4)=0 at ht
            change cell (Function.update mem (encode w a) v) (p+4)=0
            rw [hcell 4 (by decide)]
            exact ht
        | some e =>
            change cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
              cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third at ht
            refine ⟨?_,?_,?_,?_⟩
            · rw [hcell 4 (by decide)]; exact ht.1
            · rw [hcell 5 (by decide)]; exact ht.2.1
            · rw [hcell 6 (by decide)]; exact ht.2.2.1
            · rw [hcell 7 (by decide)]; exact ht.2.2.2
      have hsub (b : Fin 4) :
          Avoid a (Nodes mem (cell mem (p+b.val)) (child (.node v0 a0 c0 g0 t0) b)) := by
        intro q hq
        apply hav q
        fin_cases b <;> simp [Nodes, child] at hq ⊢ <;> tauto
      have hA := ihA (cell mem p) vA (hsub 0)
      have hC := ihC (cell mem (p+1)) vC (hsub 1)
      have hG := ihG (cell mem (p+2)) vG (hsub 2)
      have hT := ihT (cell mem (p+3)) vT (hsub 3)
      have hc0 : cell (Function.update mem (encode w a) v) p=cell mem p := by
        simpa using hcell 0 (by decide)
      have hc1 : cell (Function.update mem (encode w a) v) (p+1)=cell mem (p+1) := hcell 1 (by decide)
      have hc2 : cell (Function.update mem (encode w a) v) (p+2)=cell mem (p+2) := hcell 2 (by decide)
      have hc3 : cell (Function.update mem (encode w a) v) (p+3)=cell mem (p+3) := hcell 3 (by decide)
      refine ⟨⟨hp0,hp8,ht',?_,?_,?_,?_⟩,?_⟩
      · rw [hc0]; exact hA.1
      · rw [hc1]; exact hC.1
      · rw [hc2]; exact hG.1
      · rw [hc3]; exact hT.1
      · simp only [Nodes]
        rw [hc0,hc1,hc2,hc3,hA.2,hC.2,hG.2,hT.2]

theorem child_nodes_subset {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (b : Fin 4) :
    Nodes mem (cell mem (p+b.val)) (child r b) ⊆ Nodes mem p r := by
  cases r with
  | empty => simp [Nodes, child]
  | node v a c g t =>
      intro x hx
      fin_cases b <;> simp [Nodes, child] at hx ⊢ <;> tauto

/-- A write to a parent child word links a fresh empty node, preserving the
represented tree. `hsep` rules out a back pointer from another child subtree
to the parent; `hqtree` is the representation of the freshly allocated row. -/
theorem link_tree {w : ℕ} (mem : Mem w) (p q : ℕ) (b : Fin 4) (r : Trie Entry)
    (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hq8 : q+8<2^w) (hqtree : TreeAt mem q emptyNode)
    (hqdisj : q+8≤p ∨ p+8≤q)
    (hsep : ∀ c : Fin 4, c≠b →
      Avoid (p+b.val) (Nodes mem (cell mem (p+c.val)) (child r c))) :
    let mem' := Function.update mem (encode w (p+b.val)) (encode w q)
    TreeAt mem' p (setChild r b emptyNode) := by
  intro mem'
  have hp8 : p+8<2^w := nonnull_node mem p r hrep hp0
  have hb4 : b.val<4 := b.isLt
  have ha8 : p+b.val<2^w := by omega
  have hcellb : cell mem' (p+b.val)=q := by
    unfold mem' cell
    rw [Function.update_self,encode_exact _ _ (by omega : q<2^w)]
  have hcellne (i : ℕ) (hi : i<8) (hib : i≠b.val) :
      cell mem' (p+i)=cell mem (p+i) :=
    cell_update_ne_word mem (p+b.val) (p+i) (encode w q) ha8
      (by omega) (by omega)
  have hqcell (i : ℕ) (hi : i<8) : cell mem' (q+i)=cell mem (q+i) := by
    apply cell_update_ne_word mem (p+b.val) (q+i) (encode w q) ha8 (by omega)
    intro h
    rcases hqdisj with h | h <;> omega
  -- the fresh empty row is unchanged
  have hnew : TreeAt mem' q emptyNode := by
    obtain ⟨h0,h8,ht,he1,he2,he3,he4⟩ := hqtree
    refine ⟨h0,h8,?_,?_,?_,?_,?_⟩
    · change cell mem' (q+4)=0
      rw [hqcell 4 (by decide)]
      exact ht
    · change cell mem' (q+0)=0
      rw [hqcell 0 (by decide)]
      exact he1
    · change cell mem' (q+1)=0
      rw [hqcell 1 (by decide)]
      exact he2
    · change cell mem' (q+2)=0
      rw [hqcell 2 (by decide)]
      exact he3
    · change cell mem' (q+3)=0
      rw [hqcell 3 (by decide)]
      exact he4
  have hterm : TerminalAt mem' p (CleanFixedTrie.value (setChild r b emptyNode)) := by
    rw [value_setChild]
    have ht := terminal_at mem p r hrep hp0
    cases hv : CleanFixedTrie.value r with
    | none =>
        rw [hv] at ht
        change cell mem (p+4)=0 at ht
        change cell mem' (p+4)=0
        rw [hcellne 4 (by decide) (by omega)]
        exact ht
    | some e =>
        rw [hv] at ht
        change cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
          cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third at ht
        refine ⟨?_,?_,?_,?_⟩
        · rw [hcellne 4 (by decide) (by omega)]; exact ht.1
        · rw [hcellne 5 (by decide) (by omega)]; exact ht.2.1
        · rw [hcellne 6 (by decide) (by omega)]; exact ht.2.2.1
        · rw [hcellne 7 (by decide) (by omega)]; exact ht.2.2.2
  have hchild : ∀ c : Fin 4, TreeAt mem' (cell mem' (p+c.val))
      (child (setChild r b emptyNode) c) := by
    intro c
    by_cases hc : c=b
    · rw [hc, hcellb, child_setChild]
      simp [hnew]
    · rw [child_setChild, ite_eq_right (fun h => hc h.symm)]
      have hcell' : cell mem' (p+c.val)=cell mem (p+c.val) :=
        hcellne c.val (by omega) (fun h => hc (Fin.ext h))
      rw [hcell']
      exact (frame mem (p+b.val) (encode w q) ha8 (cell mem (p+c.val)) (child r c)
        (child_at mem p r hrep hp0 c) (hsep c hc)).1
  exact ⟨hp0,hp8,hterm,hchild 0,hchild 1,hchild 2,hchild 3⟩

end AssemblyP1.CleanRAMTrieLink
