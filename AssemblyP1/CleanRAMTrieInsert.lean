import AssemblyP1.CleanRAMTrieLink
import AssemblyP1.CleanRAMTrieBump
import AssemblyP1.CleanTrieInsert

/-! Fixed-program dictionary insertion for the existing eight-cell trie layout.

The descent loop walks the text from the current node. If a child pointer is
present it moves down; if it is zero it allocates one fresh eight-word row
(`CleanRAMTrieAllocate`), links it at the parent child word
(`CleanRAMTrieLink`), and continues from the fresh empty node. Terminal creation and restoration of the whole-root invariant remain
separate obligations; this module verifies only the allocation and descent
phase, including its lookup context.

Loop invariant: the current node represents a subtree `u`; ownership `S` is
packed and contains every reachable row; `alloc` is fresh for `S`; and the
lookup context says that `u` agrees with the original tree `s0` on all words
with the consumed prefix.

No statistical model, estimator, manuscript or noisy-model change. -/

set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieInsert
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMTrieLookup CleanFixedTrie CleanRAMTrieAllocate CleanRAMTrieBump
open CleanRAMTrieLink CleanTrieInsert CleanRAMOutput CleanRAMRegisterFrame CleanRAMCopy

abbrev Mem (w : ℕ) := Word w → Word w

theorem lookup_emptyNode (ys : List (Fin 4)) :
    lookup (emptyNode : Trie Entry) ys=none := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hc : child emptyNode y=Trie.empty := by fin_cases y <;> rfl
    show lookup (child emptyNode y) ys=none
    rw [hc]
    exact lookup_empty ys

theorem regVal_write {w : ℕ} (s : State w) (a v : Word w) (r : Reg) :
    regVal (s.write a v) r=regVal s r := rfl

-- Registers: 0 node pointer, 1 text pointer, 2 remaining symbols,
-- 3 symbol, 4 one, 5 child address, 6 child word, 16 free pointer,
-- 17 advanced free pointer, 21/22 saved text pointer and count.

def stepRead : List Instr := [.load 3 1, .bin .add 5 0 3, .load 6 5]
def stepNext : List Instr := [.bin .add 1 1 4, .bin .sub 2 2 4]
def saveText : List Instr := [.mov 21 1, .mov 22 2]
def restoreText : List Instr := [.mov 1 21, .mov 2 22, .imm 4 1]
def linkNode : List Instr := [.store 5 16, .mov 0 16, .mov 16 17]
def stepExisting : Code := .seq (block [.mov 0 6]) (block stepNext)
def stepCreate : Code :=
  .seq (block saveText)
    (.seq CleanRAMTrieAllocate.code
      (.seq (block restoreText) (.seq (block linkNode) (block stepNext))))
def descendBody : Code := .seq (block stepRead) (.branch 6 stepExisting stepCreate)

/-- Descent loop; the counter is the remaining text length. -/
def ensureLoop : Code := .loop 2 descendBody

structure Ready {w : ℕ} (s : State w) (p base count alloc : ℕ) : Prop where
  ptr : regVal s 0=p
  text : regVal s 1=base
  count : regVal s 2=count
  one : regVal s 4=1
  free : regVal s 16=alloc

/-- Loop invariant of the descent. -/
structure Inv {w : ℕ} (mem : Mem w) (s0 u : Trie Entry) (pre : List (Fin 4))
    (p : ℕ) (S : Finset ℕ) (alloc : ℕ) : Prop where
  tree : TreeAt mem p u
  nonnull : p≠0
  ctx : CtxLookup s0 u pre
  nodesSub : Nodes mem p u⊆S
  packed : Packed (w:=w) S
  below : ∀ x∈S, x+8≤alloc

theorem child_eq_empty_of_cell_zero {w : ℕ} (mem : Mem w) (p : ℕ) (u : Trie Entry)
    (b : Fin 4) (h : TreeAt mem p u) (hz : cell mem (p+b.val)=0) : child u b=.empty := by
  cases u with
  | empty => rfl
  | node v a c g t =>
    have hp0 : p≠0 := h.1
    have hc := child_at mem p (.node v a c g t) h hp0 b
    cases hchild : child (.node v a c g t) b with
    | empty => rfl
    | node v' a' c' g' t' =>
      rw [hchild] at hc
      exact absurd hz hc.1

-- Source size and functionality of the representation by address. A node is
-- never reachable from one of its own children: a strictly smaller
-- represented subtree at the same address would have the same size.

def size : Trie Entry → ℕ
  | .empty => 0
  | .node _ a c g t => 1+size a+size c+size g+size t

theorem size_child_lt (r : Trie Entry) (b : Fin 4) : size (child r b)<size r+1 := by
  cases r with
  | empty => simp [size,child]
  | node v a c g t => fin_cases b <;> simp [size,child] <;> omega

theorem size_child_lt_node (v : Option Entry) (a c g t : Trie Entry) (b : Fin 4) :
    size (child (.node v a c g t) b)<size (.node v a c g t) := by
  fin_cases b <;> simp [size,child] <;> omega

theorem treeAt_size_eq {w : ℕ} (mem : Mem w) (p : ℕ) :
    ∀ r₁ r₂ : Trie Entry, TreeAt mem p r₁ → TreeAt mem p r₂ → size r₁=size r₂ := by
  intro r₁
  induction r₁ generalizing p with
  | empty =>
    intro r₂ h₁ h₂
    have hp : p=0 := h₁
    rw [hp] at h₂
    rw [null_tree mem r₂ h₂]
  | node v a c g t ihA ihC ihG ihT =>
    intro r₂ h₁ h₂
    cases r₂ with
    | empty =>
      have hp : p=0 := h₂
      rw [hp] at h₁
      exact absurd h₁.1 (by decide)
    | node v₂ a₂ c₂ g₂ t₂ =>
      have hp0 : p≠0 := h₁.1
      have vA := h₁.2.2.2.1
      have vC := h₁.2.2.2.2.1
      have vG := h₁.2.2.2.2.2.1
      have vT := h₁.2.2.2.2.2.2
      have e1 := ihA (cell mem p) a₂ vA (child_at mem p _ h₂ hp0 ⟨0,by decide⟩)
      have e2 := ihC (cell mem (p+1)) c₂ vC (child_at mem p _ h₂ hp0 ⟨1,by decide⟩)
      have e3 := ihG (cell mem (p+2)) g₂ vG (child_at mem p _ h₂ hp0 ⟨2,by decide⟩)
      have e4 := ihT (cell mem (p+3)) t₂ vT (child_at mem p _ h₂ hp0 ⟨3,by decide⟩)
      simp [size,e1,e2,e3,e4]

theorem nodes_size {w : ℕ} (mem : Mem w) :
    ∀ (q : ℕ) (r : Trie Entry), TreeAt mem q r → ∀ x : ℕ, x∈Nodes mem q r →
      ∃ r' : Trie Entry, TreeAt mem x r' ∧ size r' ≤ size r := by
  intro q r
  induction r generalizing q with
  | empty => intro h x hx; exact absurd hx (Finset.notMem_empty x)
  | node v a c g t ihA ihC ihG ihT =>
    intro h x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨.node v a c g t, h, by simp [size]⟩
    · have hp0 : q≠0 := h.1
      rcases Finset.mem_union.mp hx with hxABC | hxT
      · rcases Finset.mem_union.mp hxABC with hxAB | hxG
        · rcases Finset.mem_union.mp hxAB with hxA | hxC
          · obtain ⟨r',hr',hs⟩ := ihA (cell mem q) (child_at mem q _ h hp0 ⟨0,by decide⟩) x hxA
            exact ⟨r',hr',by simp [size]; omega⟩
          · obtain ⟨r',hr',hs⟩ := ihC (cell mem (q+1)) (child_at mem q _ h hp0 ⟨1,by decide⟩) x hxC
            exact ⟨r',hr',by simp [size]; omega⟩
        · obtain ⟨r',hr',hs⟩ := ihG (cell mem (q+2)) (child_at mem q _ h hp0 ⟨2,by decide⟩) x hxG
          exact ⟨r',hr',by simp [size]; omega⟩
      · obtain ⟨r',hr',hs⟩ := ihT (cell mem (q+3)) (child_at mem q _ h hp0 ⟨3,by decide⟩) x hxT
        exact ⟨r',hr',by simp [size]; omega⟩

theorem parent_not_mem {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry) (b : Fin 4)
    (h : TreeAt mem p r) : p∉Nodes mem (cell mem (p+b.val)) (child r b) := by
  intro hmem
  cases r with
  | empty =>
    have hp : p=0 := h
    subst hp
    simp [Nodes,child] at hmem
  | node v a c g t =>
    have hp0 : p≠0 := h.1
    obtain ⟨r',hr',hs⟩ := nodes_size mem (cell mem (p+b.val)) (child (.node v a c g t) b)
      (child_at mem p _ h hp0 b) p hmem
    have he := treeAt_size_eq mem p r' (.node v a c g t) hr' h
    have hlt := size_child_lt_node v a c g t b
    omega

/-- Agreement of two memories on every word of every row in `S`. -/
def AgreesOn {w : ℕ} (mem mem' : Mem w) (S : Finset ℕ) : Prop :=
  ∀ q∈S, ∀ i<8, mem' (encode w (q+i))=mem (encode w (q+i))

theorem agreesOn_update {w : ℕ} (mem : Mem w) (a : ℕ) (v : Word w) (S : Finset ℕ)
    (ha : a<2^w) (hbound : ∀ q∈S, q+8<2^w)
    (hS : ∀ q∈S, a<q ∨ q+8≤a) :
    AgreesOn mem (Function.update mem (encode w a) v) S := by
  intro q hq i hi
  apply Function.update_of_ne
  intro he
  have hv := congrArg Fin.val he
  rw [encode_exact _ _ ha,encode_exact _ _ (by have := hbound q hq; omega)] at hv
  rcases hS q hq with h | h <;> omega

/-- A memory that agrees with `mem` on the rows of `S` represents the same
tree on any subtree whose rows are owned by `S`. -/
theorem treeAt_agrees {w : ℕ} (mem mem' : Mem w) (S : Finset ℕ) (h : AgreesOn mem mem' S) :
    ∀ (p : ℕ) (r : Trie Entry), TreeAt mem p r → Nodes mem p r⊆S → TreeAt mem' p r := by
  intro p r
  induction r generalizing p with
  | empty => intro ht _; exact ht
  | node v a c g t ihA ihC ihG ihT =>
    intro ht hsub
    obtain ⟨hp0,hp8,htm,vA,vC,vG,vT⟩ := ht
    have hpS : p∈S := hsub (by simp [Nodes])
    have hcell : ∀ i<8, cell mem' (p+i)=cell mem (p+i) := by
      intro i hi
      unfold cell
      rw [h p hpS i hi]
    have hsubA : Nodes mem (cell mem p) a⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨0,by decide⟩ hx)
    have hsubC : Nodes mem (cell mem (p+1)) c⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨1,by decide⟩ hx)
    have hsubG : Nodes mem (cell mem (p+2)) g⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨2,by decide⟩ hx)
    have hsubT : Nodes mem (cell mem (p+3)) t⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨3,by decide⟩ hx)
    refine ⟨hp0,hp8,?_,?_,?_,?_,?_⟩
    · cases v with
      | none =>
        change cell mem (p+4)=0 at htm
        change cell mem' (p+4)=0
        rw [hcell 4 (by decide)]
        exact htm
      | some e =>
        change cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
          cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third at htm
        refine ⟨?_,?_,?_,?_⟩
        · rw [hcell 4 (by decide)]; exact htm.1
        · rw [hcell 5 (by decide)]; exact htm.2.1
        · rw [hcell 6 (by decide)]; exact htm.2.2.1
        · rw [hcell 7 (by decide)]; exact htm.2.2.2
    · have h0 : cell mem' p=cell mem p := by simpa using hcell 0 (by decide)
      rw [h0]; exact ihA (cell mem p) vA hsubA
    · have h1 : cell mem' (p+1)=cell mem (p+1) := hcell 1 (by decide)
      rw [h1]; exact ihC (cell mem (p+1)) vC hsubC
    · have h2 : cell mem' (p+2)=cell mem (p+2) := hcell 2 (by decide)
      rw [h2]; exact ihG (cell mem (p+2)) vG hsubG
    · have h3 : cell mem' (p+3)=cell mem (p+3) := hcell 3 (by decide)
      rw [h3]; exact ihT (cell mem (p+3)) vT hsubT

/-- Node-set equality under row agreement. -/
theorem nodes_agrees {w : ℕ} (mem mem' : Mem w) (S : Finset ℕ) (h : AgreesOn mem mem' S) :
    ∀ (p : ℕ) (r : Trie Entry), TreeAt mem p r → Nodes mem p r⊆S →
      Nodes mem' p r=Nodes mem p r := by
  intro p r
  induction r generalizing p with
  | empty => intro _ _; rfl
  | node v a c g t ihA ihC ihG ihT =>
    intro ht hsub
    have hpS : p∈S := hsub (by simp [Nodes])
    have hcell : ∀ i<8, cell mem' (p+i)=cell mem (p+i) := by
      intro i hi
      unfold cell
      rw [h p hpS i hi]
    have hsubA : Nodes mem (cell mem p) a⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨0,by decide⟩ hx)
    have hsubC : Nodes mem (cell mem (p+1)) c⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨1,by decide⟩ hx)
    have hsubG : Nodes mem (cell mem (p+2)) g⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨2,by decide⟩ hx)
    have hsubT : Nodes mem (cell mem (p+3)) t⊆S := fun x hx =>
      hsub (child_nodes_subset mem p (.node v a c g t) ⟨3,by decide⟩ hx)
    have vA := child_at mem p _ ht ht.1 ⟨0,by decide⟩
    have vC := child_at mem p _ ht ht.1 ⟨1,by decide⟩
    have vG := child_at mem p _ ht ht.1 ⟨2,by decide⟩
    have vT := child_at mem p _ ht ht.1 ⟨3,by decide⟩
    have ihA' : Nodes mem' (cell mem p) a=Nodes mem (cell mem p) a := by
      simpa using ihA (cell mem p) vA hsubA
    have ihC' : Nodes mem' (cell mem (p+1)) c=Nodes mem (cell mem (p+1)) c := by
      simpa using ihC (cell mem (p+1)) vC hsubC
    have ihG' : Nodes mem' (cell mem (p+2)) g=Nodes mem (cell mem (p+2)) g := by
      simpa using ihG (cell mem (p+2)) vG hsubG
    have ihT' : Nodes mem' (cell mem (p+3)) t=Nodes mem (cell mem (p+3)) t := by
      simpa using ihT (cell mem (p+3)) vT hsubT
    have h0 : cell mem' p=cell mem p := by simpa using hcell 0 (by decide)
    simp only [Nodes]
    rw [h0,hcell 1 (by decide),hcell 2 (by decide),hcell 3 (by decide),ihA',ihC',ihG',ihT']

-- The allocate code writes only registers 1,2,3,4,16,17.
theorem allocate_preserves0 : preserves 0 CleanRAMTrieAllocate.code := by
  simp [CleanRAMTrieAllocate.code,prepare,advanceAlloc,fillCode,fillInit,fillLoop,
    fillBody,fillInstrs,block,preserves,preservesInstr]

theorem allocate_preserves5 : preserves 5 CleanRAMTrieAllocate.code := by
  simp [CleanRAMTrieAllocate.code,prepare,advanceAlloc,fillCode,fillInit,fillLoop,
    fillBody,fillInstrs,block,preserves,preservesInstr]

theorem allocate_preserves21 : preserves 21 CleanRAMTrieAllocate.code := by
  simp [CleanRAMTrieAllocate.code,prepare,advanceAlloc,fillCode,fillInit,fillLoop,
    fillBody,fillInstrs,block,preserves,preservesInstr]

theorem allocate_preserves22 : preserves 22 CleanRAMTrieAllocate.code := by
  simp [CleanRAMTrieAllocate.code,prepare,advanceAlloc,fillCode,fillInit,fillLoop,
    fillBody,fillInstrs,block,preserves,preservesInstr]

/-- Missing child: allocate one fresh row at `alloc`, link it, and continue at
the fresh empty node. Ownership grows exactly by the fresh row. -/
theorem create_runs {w : ℕ} (s : State w) (p base left alloc : ℕ) (b : Fin 4)
    (s0 u : Trie Entry) (pre : List (Fin 4)) (S : Finset ℕ)
    (hr : Ready s p base (left+1) alloc)
    (hinv : Inv s.mem s0 u pre p S alloc)
    (h5 : regVal s 5=p+b.val)
    (hzero : regVal s 6=0)
    (hq : regVal s 6=cell s.mem (p+b.val))
    (halloc0 : alloc≠0) (halloc : alloc+8<2^w) (hbase1 : base+1<2^w) :
    ∃ t, Runs stepCreate s t 111 ∧ Ready t alloc (base+1) left (alloc+8) ∧
      Inv t.mem s0 emptyNode (pre++[b]) alloc (insert alloc S) (alloc+8) ∧
      Nodes s.mem p u⊆insert alloc S ∧ t.bits=s.bits ∧
      (∀ addr : Word w, addr≠encode w (p+b.val) → Outside addr alloc 8 →
        t.mem addr=s.mem addr) ∧
      TreeAt t.mem p (setChild u b emptyNode) ∧
      Nodes t.mem p (setChild u b emptyNode)⊆insert alloc S ∧
      cell t.mem (p+b.val)=alloc := by
  have hpS : p∈S := mem_p_of_subset hinv.nonnull hinv.tree hinv.nodesSub
  -- save the text registers
  let sv := execBlock saveText s
  have hsv1 : regVal sv 1=base := by
    simp [sv,saveText,execBlock,Instr.exec,at_put_other,hr.text]
  have hsv2 : regVal sv 2=left+1 := by
    simp [sv,saveText,execBlock,Instr.exec,at_put_other,hr.count]
  have hsv16 : regVal sv 16=alloc := by
    simp [sv,saveText,execBlock,Instr.exec,at_put_other,hr.free]
  have hsv0 : regVal sv 0=p := by
    simp [sv,saveText,execBlock,Instr.exec,at_put_other,hr.ptr]
  have hsv5 : regVal sv 5=p+b.val := by
    simp [sv,saveText,execBlock,Instr.exec,at_put_other,h5]
  have hsv21 : regVal sv 21=base := by
    change regVal ((s.put 21 (s.get 1)).put 22 ((s.put 21 (s.get 1)).get 2)) 21=base
    rw [at_put_other _ _ _ _ (by decide)]
    rw [at_put_same]
    exact hr.text
  have hsv22 : regVal sv 22=left+1 := by
    change regVal ((s.put 21 (s.get 1)).put 22 ((s.put 21 (s.get 1)).get 2)) 22=left+1
    rw [at_put_same]
    exact hr.count
  -- allocate the fresh row
  obtain ⟨a,harun,ha16,ha17,hatree,hazero,haframe,habits⟩ :=
    allocate_runs sv alloc halloc0 halloc hsv16
  have ha0 : regVal a 0=p :=
    (congrArg Fin.val (run_frame harun allocate_preserves0)).trans hsv0
  have ha5 : regVal a 5=p+b.val :=
    (congrArg Fin.val (run_frame harun allocate_preserves5)).trans hsv5
  have ha21 : regVal a 21=base :=
    (congrArg Fin.val (run_frame harun allocate_preserves21)).trans hsv21
  have ha22 : regVal a 22=left+1 :=
    (congrArg Fin.val (run_frame harun allocate_preserves22)).trans hsv22
  -- the old tree still holds outside the fresh row
  have havoid : ∀ q∈Nodes s.mem p u, alloc+8≤q ∨ q+8≤alloc := by
    intro q hq
    exact Or.inr (hinv.below q (hinv.nodesSub hq))
  have hagreeS : AgreesOn s.mem a.mem S := by
    intro q hq i hi
    have ho : Outside (encode w (q+i)) alloc 8 := by
      unfold Outside
      rw [encode_exact _ _ (by have := hinv.packed.1 q hq; omega)]
      have h := hinv.below q hq
      exact Or.inl (by omega)
    have hh := haframe _ ho
    rwa [show sv.mem=s.mem from rfl] at hh
  have hatree_old : TreeAt a.mem p u :=
    treeAt_agrees s.mem a.mem S hagreeS p u hinv.tree hinv.nodesSub
  have hanodes : Nodes a.mem p u=Nodes s.mem p u :=
    nodes_agrees s.mem a.mem S hagreeS p u hinv.tree hinv.nodesSub
  -- restore text registers
  let rv := execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a
  have hrveq : execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a=
      ((a.put 1 (a.get 21)).put 2 ((a.put 1 (a.get 21)).get 22)).put 4 (encode w 1) := rfl
  have hrv1 : regVal rv 1=base := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 1=base
    rw [hrveq]
    simp [at_put_same,at_put_other]
    exact ha21
  have hrv2 : regVal rv 2=left+1 := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 2=left+1
    rw [hrveq]
    simp [at_put_same,at_put_other]
    exact ha22
  have hrv4 : regVal rv 4=1 := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 4=1
    rw [hrveq]
    simp [at_put_same]
    exact encode_exact _ _ (show 1<2^w by omega)
  have hrv0 : regVal rv 0=p := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 0=p
    rw [hrveq]
    simp [at_put_other]
    exact ha0
  have hrv5 : regVal rv 5=p+b.val := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 5=p+b.val
    rw [hrveq]
    simp [at_put_other]
    exact ha5
  have hrv16 : regVal rv 16=alloc := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 16=alloc
    rw [hrveq]
    simp [at_put_other]
    exact ha16
  have hrv17 : regVal rv 17=alloc+8 := by
    change regVal (execBlock [.mov 1 21,.mov 2 22,.imm 4 1] a) 17=alloc+8
    rw [hrveq]
    simp [at_put_other]
    exact ha17
  have hrvmem : rv.mem=a.mem := rfl
  -- link the fresh row at the parent child word
  let lk := execBlock linkNode rv
  have hlkmem : lk.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) := by
    change Function.update rv.mem (rv.get 5) (rv.get 16)=_
    rw [get_of_regVal rv 5 _ hrv5 (by have := hinv.packed.1 p hpS; omega),
      get_of_regVal rv 16 _ hrv16 (by omega),hrvmem]
  have hlkeq : execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv=
      (((rv.write (rv.get 5) (rv.get 16)).put 0 ((rv.write (rv.get 5) (rv.get 16)).get 16)).put 16
        (((rv.write (rv.get 5) (rv.get 16)).put 0 ((rv.write (rv.get 5) (rv.get 16)).get 16)).get 17)) := rfl
  have hlk0 : regVal lk 0=alloc := by
    change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 0=alloc
    rw [hlkeq]
    simp [at_put_same,at_put_other]
    exact hrv16
  have hlk16 : regVal lk 16=alloc+8 := by
    change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 16=alloc+8
    rw [hlkeq]
    simp [at_put_same]
    exact hrv17
  -- separation for the link
  have hP : Packed (w:=w) S := hinv.packed
  have hF : FreshBlock alloc S := fun x hx => Or.inr (hinv.below x hx)
  have hno : ∀ c : Fin 4, c≠b →
      p∉Nodes a.mem (cell a.mem (p+c.val)) (child u c) := by
    intro c hc
    have hpc : cell a.mem (p+c.val)=cell s.mem (p+c.val) := by
      unfold cell
      have hpS : p∈S := mem_p_of_subset hinv.nonnull hinv.tree hinv.nodesSub
      have hh := haframe (encode w (p+c.val)) (by
        unfold Outside
        rw [encode_exact _ _ (by have := hinv.packed.1 p hpS; omega)]
        have h := hinv.below p hpS
        exact Or.inl (by omega))
      simpa [show sv.mem=s.mem from rfl] using congrArg Fin.val hh
    have hchildTree : TreeAt s.mem (cell s.mem (p+c.val)) (child u c) :=
      child_at s.mem p u hinv.tree hinv.nonnull c
    have hsubc : Nodes s.mem (cell s.mem (p+c.val)) (child u c)⊆S := fun x hx =>
      hinv.nodesSub (child_nodes_subset s.mem p u c hx)
    have heq : Nodes a.mem (cell a.mem (p+c.val)) (child u c)=
        Nodes s.mem (cell s.mem (p+c.val)) (child u c) := by
      rw [hpc]
      exact nodes_agrees s.mem a.mem S hagreeS _ _ hchildTree hsubc
    rw [heq]
    exact parent_not_mem s.mem p u c hinv.tree
  obtain ⟨htree,hsub,hpacked⟩ := link_owns hinv.nonnull hatree_old halloc
    hatree hP hF (by rw [hanodes]; exact hinv.nodesSub) hno
  -- final register moves and text advance
  let t := execBlock stepNext lk
  have htree_fresh : TreeAt (Function.update a.mem (encode w (p+b.val)) (encode w alloc)) alloc emptyNode := by
    have hc := child_at _ p _ htree hinv.nonnull b
    rw [show cell (Function.update a.mem (encode w (p+b.val)) (encode w alloc)) (p+b.val)=alloc from by
      unfold cell
      rw [Function.update_self,encode_exact _ _ (by omega : alloc<2^w)]] at hc
    simp only [child_setChild] at hc
    simpa using hc
  have httree : TreeAt t.mem alloc emptyNode := by
    rw [show t.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) from hlkmem.symm ▸ rfl]
    exact htree_fresh
  have ht0 : regVal t 0=alloc := by
    change regVal (execBlock [.bin .add 1 1 4,.bin .sub 2 2 4] lk) 0=alloc
    simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hlk0
  have ht16 : regVal t 16=alloc+8 := by
    change regVal (execBlock [.bin .add 1 1 4,.bin .sub 2 2 4] lk) 16=alloc+8
    simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hlk16
  have ht1 : regVal t 1=base+1 := by
    change regVal (execBlock [.bin .add 1 1 4,.bin .sub 2 2 4] lk) 1=base+1
    change (CleanRAMArithmetic.add (lk.get 1) (lk.get 4)).val=_
    have hl1 : regVal lk 1=base := by
      change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 1=base
      simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hrv1
    have hl4 : regVal lk 4=1 := by
      change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 4=1
      simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hrv4
    rw [add_exact _ _ (by change regVal lk 1+regVal lk 4<2^w; rw [hl1,hl4]; omega)]
    change regVal lk 1+regVal lk 4=_
    rw [hl1,hl4]
  have ht2 : regVal t 2=left := by
    change regVal (execBlock [.bin .add 1 1 4,.bin .sub 2 2 4] lk) 2=left
    change (CleanRAMArithmetic.sub (((Instr.bin .add 1 1 4).exec lk).get 2)
      (((Instr.bin .add 1 1 4).exec lk).get 4)).val=_
    rw [sub_exact]
    have hl2 : regVal ((Instr.bin .add 1 1 4).exec lk) 2=left+1 := by
      rw [show regVal ((Instr.bin .add 1 1 4).exec lk) 2=regVal lk 2 from by
        simp [Instr.exec,at_put_other]]
      change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 2=left+1
      simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hrv2
    have hl4 : regVal ((Instr.bin .add 1 1 4).exec lk) 4=1 := by
      rw [show regVal ((Instr.bin .add 1 1 4).exec lk) 4=regVal lk 4 from by
        simp [Instr.exec,at_put_other]]
      change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 4=1
      simpa [execBlock,Instr.exec,at_put_other,regVal_write] using hrv4
    change regVal ((Instr.bin .add 1 1 4).exec lk) 2-regVal ((Instr.bin .add 1 1 4).exec lk) 4=_
    rw [hl2,hl4]
    omega
  have ht4 : regVal t 4=1 := by
    change regVal (execBlock [.bin .add 1 1 4,.bin .sub 2 2 4] lk) 4=1
    have hl4 : regVal lk 4=1 := by
      change regVal (execBlock [.store 5 16,.mov 0 16,.mov 16 17] rv) 4=1
      simp [execBlock,Instr.exec,at_put_other,regVal_write]
      exact hrv4
    simp [execBlock,Instr.exec,at_put_other,hl4]
  -- assemble
  have hzcell : cell s.mem (p+b.val)=0 := by rw [← hq]; exact hzero
  have hchild0 : child u b=.empty := child_eq_empty_of_cell_zero s.mem p u b hinv.tree hzcell
  have hctx : CtxLookup s0 emptyNode (pre++[b]) := by
    intro ys
    rw [ctxLookup_create hinv.ctx hchild0 ys]
    rw [lookup_empty,lookup_emptyNode]
  have hfresh' : ∀ x∈insert alloc S, x+8≤alloc+8 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · omega
    · have := hinv.below x hxS; omega
  have hnsub : Nodes t.mem alloc emptyNode⊆insert alloc S := by
    rw [nodes_emptyNode]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  refine ⟨t,?_,⟨ht0,ht1,ht2,ht4,ht16⟩,⟨httree,halloc0,hctx,hnsub,hpacked,hfresh'⟩,?_,?_,?_,?_,?_,?_⟩
  · -- run length
    have h1 := Runs.seq (block_runs saveText s)
      (Runs.seq harun (Runs.seq (block_runs restoreText a)
        (Runs.seq (block_runs linkNode rv) (block_runs stepNext lk))))
    simpa [stepCreate,sv,rv,lk,t,saveText,restoreText,linkNode,stepNext] using h1
  · intro x hx
    exact Finset.mem_insert_of_mem (hinv.nodesSub hx)
  · exact habits
  · intro addr hne hout
    have htmem : t.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) := by
      show lk.mem=_
      rw [hlkmem]
    rw [htmem,Function.update_of_ne hne]
    exact haframe addr hout
  · rw [show t.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) from hlkmem.symm ▸ rfl]
    exact htree
  · rw [show t.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) from hlkmem.symm ▸ rfl]
    exact hsub
  · rw [show t.mem=Function.update a.mem (encode w (p+b.val)) (encode w alloc) from hlkmem.symm ▸ rfl]
    exact cell_update_eq a.mem _ _ (by omega)

/-- Read block: loads the symbol, the child address and the child word. -/
theorem read_runs {w : ℕ} (s : State w) (p base left alloc : ℕ) (b : Fin 4)
    (hr : Ready s p base (left+1) alloc) (hp : p+8<2^w) (hb : base+1<2^w)
    (htext : cell s.mem base=b.val) :
    ∃ t, Runs (block stepRead) s t 7 ∧ Ready t p base (left+1) alloc ∧
      regVal t 3=b.val ∧ regVal t 5=p+b.val ∧ regVal t 6=cell s.mem (p+b.val) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.load 3 1).exec s
  have haddr := get_of_regVal s 1 base hr.text (by omega)
  have ha3 : regVal a 3=b.val := by
    change (s.mem (s.get 1)).val=_
    rw [haddr]
    exact htext
  have ha0 : regVal a 0=p := by simpa [a,Instr.exec,at_put_other] using hr.ptr
  have ha1 : regVal a 1=base := by simpa [a,Instr.exec,at_put_other] using hr.text
  have ha2 : regVal a 2=left+1 := by simpa [a,Instr.exec,at_put_other] using hr.count
  have ha4 : regVal a 4=1 := by simpa [a,Instr.exec,at_put_other] using hr.one
  have ha16 : regVal a 16=alloc := by simpa [a,Instr.exec,at_put_other] using hr.free
  let c := (Instr.bin .add 5 0 3).exec a
  have hc5 : regVal c 5=p+b.val := by
    change (CleanRAMArithmetic.add (a.get 0) (a.get 3)).val=_
    rw [add_exact _ _ (by change regVal a 0+regVal a 3<2^w; rw [ha0,ha3]; have := b.isLt; omega)]
    change regVal a 0+regVal a 3=_
    rw [ha0,ha3]
  let t := (Instr.load 6 5).exec c
  have ht6 : regVal t 6=cell s.mem (p+b.val) := by
    change (c.mem (c.get 5)).val=_
    rw [get_of_regVal c 5 (p+b.val) hc5 (by have := b.isLt; omega)]
    rfl
  refine ⟨t,block_runs stepRead s,⟨?_,?_,?_,?_,?_⟩,?_,?_,ht6,rfl,rfl⟩
  · simpa [t,c,a,Instr.exec,at_put_other] using ha0
  · simpa [t,c,a,Instr.exec,at_put_other] using ha1
  · simpa [t,c,a,Instr.exec,at_put_other] using ha2
  · simpa [t,c,a,Instr.exec,at_put_other] using ha4
  · simpa [t,c,a,Instr.exec,at_put_other] using ha16
  · simpa [t,c,a,Instr.exec,at_put_other] using ha3
  · simpa [t,c,Instr.exec,at_put_other] using hc5

/-- Existing child: move down and consume one symbol. -/
theorem existing_runs {w : ℕ} (s : State w) (p base left alloc : ℕ) (b : Fin 4)
    (s0 u : Trie Entry) (pre : List (Fin 4)) (S : Finset ℕ)
    (hr : Ready s p base (left+1) alloc)
    (hinv : Inv s.mem s0 u pre p S alloc)
    (hb : base+1<2^w)
    (hq : regVal s 6=cell s.mem (p+b.val)) (hq0 : regVal s 6≠0) :
    ∃ t, Runs stepExisting s t 9 ∧ Ready t (cell s.mem (p+b.val)) (base+1) left alloc ∧
      Inv t.mem s0 (child u b) (pre++[b]) (cell s.mem (p+b.val)) S alloc ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.mov 0 6).exec s
  have ha0 : regVal a 0=cell s.mem (p+b.val) := by
    change (s.get 6).val=_
    exact hq
  have ha1 : regVal a 1=base := by simpa [a,Instr.exec,at_put_other] using hr.text
  have ha2 : regVal a 2=left+1 := by simpa [a,Instr.exec,at_put_other] using hr.count
  have ha4 : regVal a 4=1 := by simpa [a,Instr.exec,at_put_other] using hr.one
  have ha16 : regVal a 16=alloc := by simpa [a,Instr.exec,at_put_other] using hr.free
  have hb1 : regVal ((Instr.bin .add 1 1 4).exec a) 1=base+1 := by
    change (CleanRAMArithmetic.add (a.get 1) (a.get 4)).val=_
    rw [add_exact _ _ (by change regVal a 1+regVal a 4<2^w; rw [ha1,ha4]; omega)]
    change regVal a 1+regVal a 4=_
    rw [ha1,ha4]
  have hb2 : regVal ((Instr.bin .add 1 1 4).exec a) 2=left+1 := by
    simpa [Instr.exec,at_put_other] using ha2
  have hb4 : regVal ((Instr.bin .add 1 1 4).exec a) 4=1 := by
    simpa [Instr.exec,at_put_other] using ha4
  have ht1 : regVal (execBlock stepNext a) 1=base+1 := by
    change regVal ((Instr.bin .sub 2 2 4).exec ((Instr.bin .add 1 1 4).exec a)) 1=_
    rw [show regVal ((Instr.bin .sub 2 2 4).exec ((Instr.bin .add 1 1 4).exec a)) 1=
      regVal ((Instr.bin .add 1 1 4).exec a) 1 from by simp [Instr.exec,at_put_other]]
    exact hb1
  have ht2 : regVal (execBlock stepNext a) 2=left := by
    change (CleanRAMArithmetic.sub (((Instr.bin .add 1 1 4).exec a).get 2)
      (((Instr.bin .add 1 1 4).exec a).get 4)).val=_
    rw [sub_exact]
    change regVal ((Instr.bin .add 1 1 4).exec a) 2-regVal ((Instr.bin .add 1 1 4).exec a) 4=_
    rw [hb2,hb4]
    omega
  have hrun : Runs stepExisting s (execBlock stepNext a) 9 := by
    have h := Runs.seq (block_runs [.mov 0 6] s) (block_runs stepNext a)
    simpa [stepExisting,stepNext] using h
  refine ⟨execBlock stepNext a,hrun,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,hinv.packed,hinv.below⟩,rfl,rfl⟩
  · exact ha0
  · exact ht1
  · exact ht2
  · exact ha4
  · exact ha16
  · exact child_at s.mem p u hinv.tree hinv.nonnull b
  · rw [← hq]; exact hq0
  · exact ctxLookup_step hinv.ctx
  · exact (child_nodes_subset s.mem p u b).trans hinv.nodesSub

/-- Parent-side effect of one actual descent iteration. No global
tree reconstruction is hidden in the loop invariant. -/
def afterChild {w : ℕ} (s : State w) (p : ℕ) (u : Trie Entry) (b : Fin 4) : Trie Entry :=
  if cell s.mem (p+b.val)=0 then setChild u b emptyNode else u

structure ParentStep {w : ℕ} (s t : State w) (p : ℕ) (u : Trie Entry)
    (b : Fin 4) (p' : ℕ) (u' : Trie Entry) (S S' : Finset ℕ) (alloc alloc' : ℕ) : Prop where
  tree : TreeAt t.mem p (afterChild s p u b)
  nodes : Nodes t.mem p (afterChild s p u b)⊆S'
  child : child (afterChild s p u b) b=u'
  pointer : cell t.mem (p+b.val)=p'
  oldRows : S⊆S'
  shape : if cell s.mem (p+b.val)=0 then
      p'=alloc ∧ S'=insert alloc S ∧ alloc'=alloc+8
    else p'=cell s.mem (p+b.val) ∧ S'=S ∧ alloc'=alloc
  frame : ∀ a : Word w,a≠encode w (p+b.val) → Outside a alloc (alloc'-alloc) → t.mem a=s.mem a

/-- One iteration of the descent loop. In both branches the lookup context
advances by one symbol and the ownership invariant is preserved; the create
branch adds exactly the fresh row. -/
theorem body_runs {w : ℕ} (s : State w) (base : ℕ) (b : Fin 4) (rest : List (Fin 4))
    (s0 u : Trie Entry) (pre : List (Fin 4)) (p : ℕ) (S : Finset ℕ) (alloc : ℕ)
    (hr : Ready s p base (rest.length+1) alloc)
    (hinv : Inv s.mem s0 u pre p S alloc)
    (htext : TextAt s.mem base (b::rest))
    (halloc0 : alloc≠0) (halloc : alloc+8<2^w) (hbase : base+1<2^w)
    (htextsep : ∀ q∈S, base+(b::rest).length≤q) :
    ∃ t p' u' S' alloc' k, Runs descendBody s t k ∧ k≤120 ∧
      Ready t p' (base+1) rest.length alloc' ∧ alloc≤alloc' ∧ alloc'≤alloc+8 ∧
      Inv t.mem s0 u' (pre++[b]) p' S' alloc' ∧ t.bits=s.bits ∧
      TextAt t.mem (base+1) rest ∧ (∀ q∈S', (base+1)+rest.length≤q) ∧
      ParentStep s t p u b p' u' S S' alloc alloc' := by
  have hp : p+8<2^w := nonnull_node s.mem p u hinv.tree hinv.nonnull
  have hpS : p∈S := mem_p_of_subset hinv.nonnull hinv.tree hinv.nodesSub
  obtain ⟨a,harun,hra,ha3,ha5,ha6,ham,hab⟩ :=
    read_runs s p base rest.length alloc b hr hp hbase (text_head s.mem base b rest htext)
  have hp0 : p≠0 := hinv.nonnull
  have hinv' : Inv a.mem s0 u pre p S alloc := by rwa [← ham] at hinv
  by_cases hz : regVal a 6=0
  · have hcell0 : cell s.mem (p+b.val)=0 := by rw [← ha6]; exact hz
    have ha6' : regVal a 6=cell a.mem (p+b.val) := by rw [ham]; exact ha6
    obtain ⟨t,htrun,htr,hti,htold,htb,htframe,htparent,htnodes,htptr⟩ :=
      create_runs a p base rest.length alloc b s0 u pre S hra hinv' ha5 hz ha6' halloc0 halloc hbase
    have hbranch : Runs (.branch 6 stepExisting stepCreate) a t (1+111) := Runs.no hz htrun
    have hseq := Runs.seq harun hbranch
    have htextTail : TextAt s.mem (base+1) rest := text_tail s.mem base b rest htext
    have htext' : TextAt t.mem (base+1) rest := by
      intro i
      have hi8 : base+1+i.val<alloc := by
        have h1 := htextsep p hpS
        have h2 := hinv.below p hpS
        simp only [List.length_cons] at h1
        omega
      have hne : encode w (base+1+i.val)≠encode w (p+b.val) := by
        intro he
        have hv := congrArg Fin.val he
        rw [encode_exact _ _ (by omega),
          encode_exact _ _ (by have := hinv.packed.1 p hpS; omega)] at hv
        have h3 := htextsep p hpS
        have h4 := b.isLt
        simp only [List.length_cons] at h3
        omega
      have hout : Outside (encode w (base+1+i.val)) alloc 8 := by
        unfold Outside
        rw [encode_exact _ _ (by omega)]
        left; exact hi8
      change (t.mem (encode w (base+1+i.val))).val=(rest.get i).val
      rw [htframe _ hne hout,ham]
      exact htextTail i
    have hsep' : ∀ q∈insert alloc S, (base+1)+rest.length≤q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · have h1 := htextsep p hpS
        have h2 := hinv.below p hpS
        simp only [List.length_cons] at h1 ⊢
        omega
      · have h1 := htextsep q hqS
        simp only [List.length_cons] at h1 ⊢
        omega
    refine ⟨t,alloc,emptyNode,insert alloc S,alloc+8,120,?_,by decide,htr,by omega,by omega,hti,htb.trans hab,htext',hsep',?_⟩
    · simpa [descendBody] using hseq
    · refine ⟨?_,?_,?_,htptr,?_,?_,?_⟩
      · simpa [afterChild,hcell0] using htparent
      · simpa [afterChild,hcell0] using htnodes
      · simp [afterChild,hcell0,child_setChild]
      · exact fun x hx=>Finset.mem_insert_of_mem hx
      · simp [hcell0]
      · intro a ha hout
        exact (htframe a ha (by simpa using hout)).trans (congrFun ham a)
  · have hq0 : regVal a 6≠0 := hz
    have ha6' : regVal a 6=cell a.mem (p+b.val) := by rw [ham]; exact ha6
    obtain ⟨t,htrun,htr,hti,htm,htb⟩ :=
      existing_runs a p base rest.length alloc b s0 u pre S hra hinv' hbase ha6' hq0
    rw [ham] at htr hti
    have hbranch : Runs (.branch 6 stepExisting stepCreate) a t (1+9) := Runs.yes hz htrun
    have hseq := Runs.seq harun hbranch
    have htext' : TextAt t.mem (base+1) rest := by
      intro i
      have h := text_tail s.mem base b rest htext i
      simpa [cell,ham,htm] using h
    have hsep' : ∀ q∈S, (base+1)+rest.length≤q := by
      intro q hq
      have h1 := htextsep q hq
      simp only [List.length_cons] at h1 ⊢
      omega
    refine ⟨t,cell s.mem (p+b.val),child u b,S,alloc,18,?_,by decide,htr,by omega,by omega,hti,htb.trans hab,htext',hsep',?_⟩
    · simpa [descendBody] using hseq
    · have hcell : cell s.mem (p+b.val)≠0 := by rw [←ha6]; exact hz
      have hm : t.mem=s.mem := htm.trans ham
      refine ⟨?_,?_,?_,?_,fun _ hx=>hx,?_,fun a _ _=>congrFun hm a⟩
      · simpa [afterChild,hcell,hm] using hinv.tree
      · simpa [afterChild,hcell,hm] using hinv.nodesSub
      · simp [afterChild,hcell]
      · rw [hm]
      · simp [hcell]

/-- The descent loop. Starting at a node representing `u` inside `s0` after
prefix `pre`, after `rest` symbols the current node represents `u'` with
`CtxLookup s0 u' (pre++rest)`; packed ownership grows only by fresh rows
below the free pointer, and the cost is at most one bounded iteration per
symbol. -/
theorem ensure_runs {w : ℕ} (s : State w) (base : ℕ) (rest : List (Fin 4))
    (s0 u : Trie Entry) (pre : List (Fin 4)) (p : ℕ) (S : Finset ℕ) (alloc : ℕ)
    (hr : Ready s p base rest.length alloc)
    (hinv : Inv s.mem s0 u pre p S alloc)
    (htext : TextAt s.mem base rest)
    (halloc0 : alloc≠0) (hspace : alloc+8*rest.length<2^w)
    (hbase : base+rest.length<2^w)
    (htextsep : ∀ q∈S, base+rest.length≤q) :
    ∃ t p' u' S' alloc' k, Runs ensureLoop s t k ∧ k≤121*rest.length+1 ∧
      Ready t p' (base+rest.length) 0 alloc' ∧
      Inv t.mem s0 u' (pre++rest) p' S' alloc' ∧ t.bits=s.bits := by
  induction rest generalizing p u S alloc pre base s with
  | nil =>
    exact ⟨s,p,u,S,alloc,1,Runs.done hr.count,by omega,
      ⟨hr.ptr,hr.text,hr.count,hr.one,hr.free⟩,by simpa using hinv,rfl⟩
  | cons b rest ih =>
    obtain ⟨t,p',u',S',alloc',k,hk,hk120,htr,ha0,ha8,hti,htb,htext',hsep',_⟩ :=
      body_runs s base b rest s0 u pre p S alloc hr hinv htext halloc0
        (by have := hspace; simp at this; omega) (by simp at hbase ⊢; omega) htextsep
    obtain ⟨q,pq,uq,Sq,aq,kq,hq,hkq,hqr,hqi,hqb⟩ :=
      ih (s := t) (p := p') (u := u') (S := S') (alloc := alloc') (pre := pre++[b]) (base := base+1)
        htr hti htext'
        (by omega)
        (by have := hspace; simp only [List.length_cons,Nat.mul_succ] at this; omega)
        (by simp at hbase ⊢; omega)
        hsep'
    have hqr' : Ready q pq (base + (b::rest).length) 0 aq := by
      simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hqr
    have hqi' : Inv q.mem s0 uq (pre ++ b::rest) pq Sq aq := by
      rw [List.append_assoc,List.singleton_append] at hqi
      exact hqi
    refine ⟨q,pq,uq,Sq,aq,1+k+kq,?_,?_,hqr',hqi',hqb.trans htb⟩
    · exact Runs.more (by change regVal s 2 ≠ 0; rw [hr.count]; simp) hk hq
    · simp only [List.length_cons] at *
      omega

#print axioms ensure_runs
#print axioms create_runs
#print axioms parent_not_mem
end AssemblyP1.CleanRAMTrieInsert
