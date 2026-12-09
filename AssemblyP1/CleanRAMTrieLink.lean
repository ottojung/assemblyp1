import AssemblyP1.CleanRAMTrieAllocate

/-! Fresh child linking and the tree ownership/frame relation.

`Nodes` is the finite set of node addresses reachable from a root through
`TreeAt`. `Packed` says the eight-word rows of those addresses are inside the
word range and pairwise disjoint. The frame theorem shows that a memory write
outside every owned row preserves both the represented tree and its node set.
The link theorem writes a freshly allocated child pointer into an existing
parent row and proves the resulting `setChild` representation.
The ownership update shows the new node set lies in `insert q S` with packing
preserved. `Packed` alone does not forbid two sibling subtrees aliasing the
same address (the shared address appears once in `S`); alias freedom is
tracked separately by `SiblingDisjoint`/`ParentDisjoint`. The actual fresh
child store is the single-word update
`Function.update mem (encode w (p+b.val)) (encode w q)`.

Remaining unproved: a full insert/add loop over a path (iterated
allocate-link plus terminal bump with ownership threading), and preservation
of the full `SiblingDisjoint` conjunction across a link (old-old pairs are
preserved in `link_preserves_old_disjoint`; new-old disjointness is in
`link_new_disjoint_old`). No statistical model, estimator, manuscript, or
noisy work is included here. Register 31 is untouched (no new controller
code uses it).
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

/-- Injectivity of the word encoding on the in-range naturals. Distinct
row addresses map to distinct words, so disjoint rows stay disjoint. -/
theorem encode_inj {w x y : ℕ} (hx : x<2^w) (hy : y<2^w)
    (h : encode w x=encode w y) : x=y := by
  have hx' := encode_exact w x hx
  have hy' := encode_exact w y hy
  have hv := congrArg Fin.val h
  rw [hx',hy'] at hv
  exact hv

/-- Distinct owned rows are disjoint. This is the injective address layout:
`Packed` orders rows, so any two different starts are 8 apart. -/
theorem packed_disjoint {w : ℕ} {S : Finset ℕ} (hP : Packed (w:=w) S)
    {q q' : ℕ} (hq : q∈S) (hq' : q'∈S) (hne : q≠q') :
    q+8≤q' ∨ q'+8≤q := by
  by_cases hlt : q<q'
  · exact Or.inl (hP.2 q hq q' hq' hlt)
  · have hgt : q'<q := by omega
    exact Or.inr (hP.2 q' hq' q hq hgt)

/-- A child-pointer word inside `p`'s row avoids a different owned row. -/
theorem mem_avoid_of_packed {w : ℕ} {S : Finset ℕ} (hP : Packed (w:=w) S)
    {p q' : ℕ} (hp : p∈S) (hq' : q'∈S) (hne : q'≠p) (b : Fin 4) :
    p+b.val<q' ∨ q'+8≤p+b.val := by
  have hdisj := packed_disjoint hP hq' hp hne
  have hb : b.val<4 := b.isLt
  omega

/-- Alias separation: if `T` is owned and does not contain the parent start,
every word of the parent row avoids `T`. The hypothesis `p ∉ T` is the
explicit no-back-pointer assumption for that child subtree. -/
theorem avoid_of_packed_subset {w : ℕ} {S : Finset ℕ} (hP : Packed (w:=w) S)
    {p : ℕ} (hp : p∈S) (b : Fin 4) {T : Finset ℕ} (hT : T⊆S) (hnot : p∉T) :
    Avoid (p+b.val) T := by
  intro q hq
  have hqS : q∈S := hT hq
  by_cases heq : q=p
  · subst heq
    exact absurd hq hnot
  · exact mem_avoid_of_packed hP hp hqS heq b

/-- A fresh block is never already owned. -/
theorem fresh_not_mem {S : Finset ℕ} {q : ℕ} (hF : FreshBlock q S) : q∉S := by
  intro hm
  have h := hF q hm
  omega

/-- Adding a fresh disjoint row preserves the packed layout. -/
theorem packed_insert {w : ℕ} {S : Finset ℕ} (hP : Packed (w:=w) S)
    {q : ℕ} (hq8 : q+8<2^w) (hF : FreshBlock q S) :
    Packed (w:=w) (insert q S) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hq8
    · exact hP.1 x hxS
  · intro x hx y hy hlt
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · omega
    · have h := hF y hyS
      omega
    · have h := hF x hxS
      omega
    · exact hP.2 x hxS y hyS hlt

/-- The freshly allocated node owns exactly its own row. -/
theorem nodes_emptyNode {w : ℕ} (mem : Mem w) (q : ℕ) :
    Nodes mem q emptyNode=insert q ∅ := by
  simp [emptyNode, Nodes]

/-- The parent start is owned whenever a nonempty tree is represented. -/
theorem mem_p_of_subset {w : ℕ} {mem : Mem w} {p : ℕ} {r : Trie Entry}
    {S : Finset ℕ} (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hsub : Nodes mem p r⊆S) : p∈S := by
  cases r with
  | empty =>
      simp [TreeAt] at hrep
      exact absurd hrep hp0
  | node v a c g t =>
      apply hsub
      simp [Nodes]

/-- No-back-pointer separation implies the link-write avoidance for every
other child. This turns the injective layout plus `p ∉ child` into `hsep`. -/
theorem sep_of_packed {w : ℕ} {mem : Mem w} {p : ℕ} {r : Trie Entry}
    {S : Finset ℕ} (hP : Packed (w:=w) S)
    (hsub : Nodes mem p r⊆S) (hpS : p∈S) (b : Fin 4)
    (hno : ∀ c : Fin 4, c≠b → p∉Nodes mem (cell mem (p+c.val)) (child r c)) :
    ∀ c : Fin 4, c≠b → Avoid (p+b.val) (Nodes mem (cell mem (p+c.val)) (child r c)) := by
  intro c hc
  exact avoid_of_packed_subset hP hpS b
    ((child_nodes_subset mem p r c).trans hsub) (hno c hc)

/-- Set-level ownership update after linking a fresh child. The new node set
is contained in `insert q S`: the parent plus the preserved siblings plus
the fresh row. `hsep` is the per-sibling avoidance (alias separation);
`hqdisj` is freshness of the child row against the parent row. -/
theorem link_nodes_subset {w : ℕ} {mem : Mem w} {p q : ℕ} {b : Fin 4}
    {r : Trie Entry} {S : Finset ℕ}
    (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hq8 : q+8<2^w) (_hqtree : TreeAt mem q emptyNode)
    (hqdisj : q+8≤p ∨ p+8≤q)
    (hsep : ∀ c : Fin 4, c≠b →
      Avoid (p+b.val) (Nodes mem (cell mem (p+c.val)) (child r c)))
    (hsub : Nodes mem p r⊆S) :
    let mem' := Function.update mem (encode w (p+b.val)) (encode w q)
    Nodes mem' p (setChild r b emptyNode)⊆insert q S := by
  intro mem'
  cases r with
  | empty =>
      simp [TreeAt] at hrep
      exact absurd hrep hp0
  | node v0 a0 c0 g0 t0 =>
      have hp8 : p+8<2^w := nonnull_node mem p _ hrep hp0
      have hb4 : b.val<4 := b.isLt
      have ha8 : p+b.val<2^w := by omega
      have hcellb : cell mem' (p+b.val)=q := by
        unfold mem' cell
        rw [Function.update_self,encode_exact _ _ (by omega : q<2^w)]
      have hcellne : ∀ i : ℕ, i<8 → i≠b.val →
          cell mem' (p+i)=cell mem (p+i) :=
        fun i hi hib =>
          cell_update_ne_word mem (p+b.val) (p+i) (encode w q) ha8
            (by omega) (by omega)
      have hpS : p∈S := mem_p_of_subset hp0 hrep hsub
      have hqS : q∈insert q S := Finset.mem_insert_self q S
      -- cells of the three non-linked positions are unchanged
      have hframe_eq : ∀ c : Fin 4, c≠b →
          cell mem' (p+c.val)=cell mem (p+c.val) := by
        intro c hc
        exact hcellne c.val (by have := c.isLt; omega)
          (fun h => hc (Fin.ext h))
      have hframe_nodes : ∀ c : Fin 4, c≠b →
          Nodes mem' (cell mem (p+c.val)) (child (.node v0 a0 c0 g0 t0) c)=
          Nodes mem (cell mem (p+c.val)) (child (.node v0 a0 c0 g0 t0) c) := by
        intro c hc
        exact (frame mem (p+b.val) (encode w q) ha8 (cell mem (p+c.val))
          (child (.node v0 a0 c0 g0 t0) c)
          (child_at mem p _ hrep hp0 c) (hsep c hc)).2
      -- fresh versus preserved children, unified via the `if` from `setChild`
      have hsub_if : ∀ c : Fin 4,
          Nodes mem' (cell mem' (p+c.val))
            (if b=c then emptyNode else child (.node v0 a0 c0 g0 t0) c)⊆insert q S := by
        intro c
        by_cases hc : b=c
        · have hval : p+c.val=p+b.val := by rw [hc]
          have hif : (if b=c then emptyNode
            else child (.node v0 a0 c0 g0 t0) c)=emptyNode := by simp [hc]
          rw [hif, hval, hcellb, nodes_emptyNode]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self q S)
        · simp only [hc, ite_false]
          rw [hframe_eq c (fun h => hc h.symm),
            hframe_nodes c (fun h => hc h.symm)]
          intro x hx
          apply Finset.mem_insert_of_mem
          exact hsub (child_nodes_subset mem p _ c hx)
      intro x hx
      simp only [setChild, Nodes] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact Finset.mem_insert_of_mem hpS
      · rcases Finset.mem_union.mp hxU with hxABC | hx3
        · rcases Finset.mem_union.mp hxABC with hxAB | hx2
          · rcases Finset.mem_union.mp hxAB with hx0 | hx1
            · exact hsub_if 0 hx0
            · exact hsub_if 1 hx1
          · exact hsub_if 2 hx2
        · exact hsub_if 3 hx3

/-- Full link ownership: representation plus set inclusion plus packing.
Freshness is the caller-provided `FreshBlock`; per-sibling avoidance comes
from the injective layout plus explicit no-back-pointer hypotheses. -/
theorem link_owns {w : ℕ} {mem : Mem w} {p q : ℕ} {b : Fin 4}
    {r : Trie Entry} {S : Finset ℕ}
    (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hq8 : q+8<2^w) (hqtree : TreeAt mem q emptyNode)
    (hP : Packed (w:=w) S) (hF : FreshBlock q S)
    (hsub : Nodes mem p r⊆S)
    (hno : ∀ c : Fin 4, c≠b → p∉Nodes mem (cell mem (p+c.val)) (child r c)) :
    let mem' := Function.update mem (encode w (p+b.val)) (encode w q)
    TreeAt mem' p (setChild r b emptyNode) ∧
    Nodes mem' p (setChild r b emptyNode)⊆insert q S ∧
    Packed (w:=w) (insert q S) := by
  intro mem'
  have hpS : p∈S := mem_p_of_subset hp0 hrep hsub
  have hqdisj : q+8≤p ∨ p+8≤q := hF p hpS
  have hsep := sep_of_packed hP hsub hpS b hno
  exact ⟨link_tree mem p q b r hp0 hrep hq8 hqtree hqdisj hsep,
    link_nodes_subset hp0 hrep hq8 hqtree hqdisj hsep hsub,
    packed_insert hP hq8 hF⟩

/-- Explicit parent-disjointness: the parent start never lies inside one of
its own child subtrees. `Packed` plus `Nodes ⊆ S` does not imply this when a
child pointer cycles back to the parent, so it is tracked separately. -/
def ParentDisjoint {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) : Prop :=
  ∀ b : Fin 4, p∉Nodes mem (cell mem (p+b.val)) (child r b)

/-- Explicit sibling-disjointness: different child subtrees share no node
addresses. `Packed` alone allows two siblings to alias the same address (the
shared address appears once in `S`), so this is a separate invariant. -/
def SiblingDisjoint {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) : Prop :=
  ∀ b c : Fin 4, b≠c →
    ∀ x ∈ Nodes mem (cell mem (p+b.val)) (child r b),
      x∉Nodes mem (cell mem (p+c.val)) (child r c)

/-- A freshly allocated singleton row is disjoint from every owned subset.
This is the actual fresh child store separation: `q ∉ S` from `FreshBlock`. -/
theorem fresh_singleton_disjoint {S : Finset ℕ} {q : ℕ} (hF : FreshBlock q S)
    {T : Finset ℕ} (hT : T⊆S) : ∀ x ∈ insert q (∅ : Finset ℕ), x∉T := by
  intro x hx hxT
  rcases Finset.mem_insert.mp hx with rfl | hxE
  · exact fresh_not_mem hF (hT hxT)
  · exact Finset.notMem_empty x hxE

/-- After the actual fresh child store, the new child `{q}` is disjoint from
each preserved sibling subtree. Uses only `FreshBlock` plus old inclusion;
no assumption that `Packed` alone separates same-address aliases. -/
theorem link_new_disjoint_old {w : ℕ} {mem : Mem w} {p q : ℕ} {b : Fin 4}
    {r : Trie Entry} {S : Finset ℕ}
    (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hq8 : q+8<2^w)
    (hsep : ∀ c : Fin 4, c≠b →
      Avoid (p+b.val) (Nodes mem (cell mem (p+c.val)) (child r c)))
    (hsub : Nodes mem p r⊆S) (hF : FreshBlock q S) :
    let mem' := Function.update mem (encode w (p+b.val)) (encode w q)
    ∀ c : Fin 4, c≠b →
      ∀ x ∈ Nodes mem' (cell mem' (p+b.val))
        (child (setChild r b emptyNode) b),
        x∉Nodes mem' (cell mem' (p+c.val))
          (child (setChild r b emptyNode) c) := by
  intro mem' c hc x hx hxC
  cases r with
  | empty =>
      simp [TreeAt] at hrep
      exact absurd hrep hp0
  | node v0 a0 c0 g0 t0 =>
      have hp8 : p+8<2^w := nonnull_node mem p _ hrep hp0
      have ha8 : p+b.val<2^w := by
        have hb : b.val<4 := b.isLt
        omega
      have hcellb : cell mem' (p+b.val)=q := by
        unfold mem' cell
        rw [Function.update_self,encode_exact _ _ (by omega : q<2^w)]
      have hcellne : ∀ i : ℕ, i<8 → i≠b.val →
          cell mem' (p+i)=cell mem (p+i) :=
        fun i hi hib =>
          cell_update_ne_word mem (p+b.val) (p+i) (encode w q) ha8
            (by omega) (by omega)
      have hframe_eq : cell mem' (p+c.val)=cell mem (p+c.val) := by
        exact hcellne c.val (by have := c.isLt; omega)
          (fun h => hc (Fin.ext h))
      have hframe_nodes : Nodes mem' (cell mem (p+c.val))
          (child (.node v0 a0 c0 g0 t0) c)=
          Nodes mem (cell mem (p+c.val))
            (child (.node v0 a0 c0 g0 t0) c) := by
        exact (frame mem (p+b.val) (encode w q) ha8 (cell mem (p+c.val))
          (child (.node v0 a0 c0 g0 t0) c)
          (child_at mem p _ hrep hp0 c) (hsep c hc)).2
      have hb_child : child (setChild (.node v0 a0 c0 g0 t0) b emptyNode) b=
          emptyNode := by simp [child_setChild]
      have hne : b≠c := fun h => hc h.symm
      have hc_child : child (setChild (.node v0 a0 c0 g0 t0) b emptyNode) c=
          child (.node v0 a0 c0 g0 t0) c := by simp [child_setChild, hne]
      have hval : p+b.val=p+b.val := rfl
      rw [hb_child, hcellb, nodes_emptyNode] at hx
      rw [hc_child, hframe_eq, hframe_nodes] at hxC
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact fresh_not_mem hF
          (hsub (child_nodes_subset mem p _ c hxC))
      · exact Finset.notMem_empty x hxE

/-- Old-old sibling disjointness survives the fresh child store, via the
frame equalities. This uses the explicit `SiblingDisjoint` hypothesis; it is
not derived from `Packed` alone. -/
theorem link_preserves_old_disjoint {w : ℕ} {mem : Mem w} {p q : ℕ} {b : Fin 4}
    {r : Trie Entry}
    (hp0 : p≠0) (hrep : TreeAt mem p r)
    (hsep : ∀ c : Fin 4, c≠b →
      Avoid (p+b.val) (Nodes mem (cell mem (p+c.val)) (child r c)))
    (hold : SiblingDisjoint mem p r) :
    let mem' := Function.update mem (encode w (p+b.val)) (encode w q)
    ∀ c₁ c₂ : Fin 4, c₁≠b → c₂≠b → c₁≠c₂ →
      ∀ x ∈ Nodes mem' (cell mem' (p+c₁.val))
        (child (setChild r b emptyNode) c₁),
        x∉Nodes mem' (cell mem' (p+c₂.val))
          (child (setChild r b emptyNode) c₂) := by
  intro mem' c₁ c₂ h1 h2 h12 x hx hx2
  cases r with
  | empty =>
      simp [TreeAt] at hrep
      exact absurd hrep hp0
  | node v0 a0 c0 g0 t0 =>
      have hp8 : p+8<2^w := nonnull_node mem p _ hrep hp0
      have ha8 : p+b.val<2^w := by
        have hb : b.val<4 := b.isLt
        omega
      have hcellne : ∀ i : ℕ, i<8 → i≠b.val →
          cell mem' (p+i)=cell mem (p+i) :=
        fun i hi hib =>
          cell_update_ne_word mem (p+b.val) (p+i) (encode w q) ha8
            (by omega) (by omega)
      have hf1 : cell mem' (p+c₁.val)=cell mem (p+c₁.val) := by
        exact hcellne c₁.val (by have := c₁.isLt; omega)
          (fun h => h1 (Fin.ext h))
      have hf2 : cell mem' (p+c₂.val)=cell mem (p+c₂.val) := by
        exact hcellne c₂.val (by have := c₂.isLt; omega)
          (fun h => h2 (Fin.ext h))
      have hn1 : Nodes mem' (cell mem (p+c₁.val))
          (child (.node v0 a0 c0 g0 t0) c₁)=
          Nodes mem (cell mem (p+c₁.val))
            (child (.node v0 a0 c0 g0 t0) c₁) := by
        exact (frame mem (p+b.val) (encode w q) ha8 (cell mem (p+c₁.val))
          (child (.node v0 a0 c0 g0 t0) c₁)
          (child_at mem p _ hrep hp0 c₁) (hsep c₁ h1)).2
      have hn2 : Nodes mem' (cell mem (p+c₂.val))
          (child (.node v0 a0 c0 g0 t0) c₂)=
          Nodes mem (cell mem (p+c₂.val))
            (child (.node v0 a0 c0 g0 t0) c₂) := by
        exact (frame mem (p+b.val) (encode w q) ha8 (cell mem (p+c₂.val))
          (child (.node v0 a0 c0 g0 t0) c₂)
          (child_at mem p _ hrep hp0 c₂) (hsep c₂ h2)).2
      have hne1 : b≠c₁ := fun h => h1 h.symm
      have hne2 : b≠c₂ := fun h => h2 h.symm
      have hc1 : child (setChild (.node v0 a0 c0 g0 t0) b emptyNode) c₁=
          child (.node v0 a0 c0 g0 t0) c₁ := by simp [child_setChild, hne1]
      have hc2 : child (setChild (.node v0 a0 c0 g0 t0) b emptyNode) c₂=
          child (.node v0 a0 c0 g0 t0) c₂ := by simp [child_setChild, hne2]
      rw [hc1, hf1, hn1] at hx
      rw [hc2, hf2, hn2] at hx2
      exact hold c₁ c₂ h12 x hx hx2

end AssemblyP1.CleanRAMTrieLink
