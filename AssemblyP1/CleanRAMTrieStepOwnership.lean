import AssemblyP1.CleanRAMTrieRebuild
import AssemblyP1.CleanRAMTrieFinish

/-! Ownership/frame algebra used by the exact trie-insertion induction.
These are proof-only relations about existing machine states. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieStepOwnership
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanFixedTrie
open CleanRAMTrieLookup CleanRAMTrieLink CleanRAMTrieInsert
open CleanRAMTrieSeparation CleanRAMTrieRebuild
open CleanRAMCopy (Outside)

def Growth (old new : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ q∈new,q∈old ∨ lo≤q ∧ q+8≤hi

def MemFrame {w : ℕ} (s t : State w) (rows : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ a : Word w,Avoid a.val rows → Outside a lo (hi-lo) → t.mem a=s.mem a

theorem avoid_row {w : ℕ} {S T : Finset ℕ} {q i : ℕ}
    (hp : Packed (w:=w) S) (hq : q∈S) (ht : T⊆S) (hne : q∉T) (hi : i<8) :
    Avoid (q+i) T := by
  intro x hx
  have hne' : q≠x := fun he=>hne (he.symm ▸ hx)
  rcases packed_disjoint hp hq (ht hx) hne' with h|h <;> omega

theorem frame_row {w : ℕ} {s t : State w} {S T : Finset ℕ} {lo hi q i : ℕ}
    (hf : MemFrame s t T lo hi) (hp : Packed (w:=w) S)
    (hq : q∈S) (ht : T⊆S) (hne : q∉T) (hlo : q+8≤lo) (hi8 : i<8) :
    t.mem (encode w (q+i))=s.mem (encode w (q+i)) := by
  have hq8 := hp.1 q hq
  apply hf
  · rw [encode_exact _ _ (by omega)]
    exact avoid_row hp hq ht hne hi8
  · unfold Outside
    rw [encode_exact _ _ (by omega)]
    exact Or.inl (by omega)

theorem avoid_growth {T U : Finset ℕ} {lo hi a : ℕ}
    (hg : Growth T U lo hi) (ht : Avoid a T)
    (ha : a<lo ∨ hi≤a) : Avoid a U := by
  intro q hq
  rcases hg q hq with h|⟨hlo,hhi⟩
  · exact ht q h
  · omega

theorem step_cell {w : ℕ} {s t : State w} {p : ℕ} {u : Trie Entry}
    {b : Fin 4} {p' : ℕ} {u' : Trie Entry} {S S' : Finset ℕ} {alloc alloc' : ℕ}
    (hs : ParentStep s t p u b p' u' S S' alloc alloc')
    (hp : Packed (w:=w) S) (hpS : p∈S) (hbelow : ∀ q∈S,q+8≤alloc)
    {q i : ℕ} (hq : q∈S) (hi : i<8) (hne : q+i≠p+b.val) :
    t.mem (encode w (q+i))=s.mem (encode w (q+i)) := by
  have hq8 := hp.1 q hq
  have hp8 := hp.1 p hpS
  have hb := b.isLt
  apply hs.frame
  · intro he
    apply hne
    exact encode_inj (by omega) (by omega) he
  · unfold Outside
    rw [encode_exact _ _ (by omega)]
    exact Or.inl (by have := hbelow q hq; omega)

theorem step_agrees {w : ℕ} {s t : State w} {p : ℕ} {u : Trie Entry}
    {b : Fin 4} {p' : ℕ} {u' : Trie Entry} {S S' : Finset ℕ} {alloc alloc' : ℕ}
    (hs : ParentStep s t p u b p' u' S S' alloc alloc')
    (hp : Packed (w:=w) S) (hpS : p∈S) (hbelow : ∀ q∈S,q+8≤alloc)
    (T : Finset ℕ) (hT : T⊆S) (hnot : p∉T) :
    AgreesOn s.mem t.mem T := by
  intro q hq i hi
  have hb := b.isLt
  have hne : q≠p := fun he=>hnot (he ▸ hq)
  have hdis := packed_disjoint hp (hT hq) hpS hne
  exact step_cell hs hp hpS hbelow (hT hq) hi (by omega)

/-- In either branch, the selected subtree has recursively separated
rows. Its node set consists of old selected-child rows or the one
freshly allocated row. -/
theorem step_child {w : ℕ} {s t : State w} {p : ℕ} {u : Trie Entry}
    {b : Fin 4} {p' : ℕ} {u' : Trie Entry} {S S' : Finset ℕ} {alloc alloc' : ℕ}
    (hs : ParentStep s t p u b p' u' S S' alloc alloc')
    (ht : TreeAt s.mem p u) (hp0 : p≠0)
    (hsep : Separated s.mem p u) (hsub : Nodes s.mem p u⊆S)
    (hp : Packed (w:=w) S) (hbelow : ∀ q∈S,q+8≤alloc) :
    Separated t.mem p' u' ∧
      Growth (Nodes s.mem (cell s.mem (p+b.val)) (child u b))
        (Nodes t.mem p' u') alloc alloc' := by
  have hpS := mem_p_of_subset hp0 ht hsub
  by_cases hz : cell s.mem (p+b.val)=0
  · have hshape := hs.shape
    simp only [hz,ite_true] at hshape
    have hu' : u'=CleanRAMTrieAllocate.emptyNode := by
      simpa [afterChild,hz,child_setChild] using hs.child.symm
    rcases hshape with ⟨hp',_,ha'⟩
    subst p'
    subst u'
    refine ⟨?_,?_⟩
    · change SiblingDisjoint t.mem alloc CleanRAMTrieAllocate.emptyNode ∧ _
      constructor
      · intro c d _ x hx
        fin_cases c <;> simp [CleanRAMTrieAllocate.emptyNode,child,Nodes] at hx
      · exact ⟨trivial,trivial,trivial,trivial⟩
    · intro q hq
      simp [nodes_emptyNode] at hq
      right
      omega
  · have hshape := hs.shape
    simp only [hz,ite_false] at hshape
    have hu' : u'=child u b := by simpa [afterChild,hz] using hs.child.symm
    rcases hshape with ⟨hp',_,_⟩
    subst p'
    subst u'
    let T := Nodes s.mem (cell s.mem (p+b.val)) (child u b)
    have hT : T⊆S := (child_nodes_subset s.mem p u b).trans hsub
    have ha : AgreesOn s.mem t.mem T := step_agrees hs hp hpS hbelow T hT
      (parent_not_mem s.mem p u b ht)
    have hct := child_at s.mem p u ht hp0 b
    have he := nodes_agrees s.mem t.mem T ha _ _ hct (by intro q hq; exact hq)
    refine ⟨sep_agrees s.mem t.mem T ha _ _ hct (by intro q hq; exact hq)
      (child_sep s.mem p u hsep b),?_⟩
    intro q hq
    left
    rwa [he] at hq

theorem step_frame {w : ℕ} {s t : State w} {p : ℕ} {u : Trie Entry}
    {b : Fin 4} {p' : ℕ} {u' : Trie Entry} {S S' : Finset ℕ} {alloc alloc' : ℕ}
    (hs : ParentStep s t p u b p' u' S S' alloc alloc')
    (ht : TreeAt s.mem p u) (hp0 : p≠0) :
    MemFrame s t (Nodes s.mem p u) alloc alloc' := by
  have hp8 := nonnull_node s.mem p u ht hp0
  have hb := b.isLt
  have hpN : p∈Nodes s.mem p u := mem_p_of_subset hp0 ht (by intro q hq; exact hq)
  intro a ha hout
  apply hs.frame a _ hout
  intro he
  have hv := congrArg Fin.val he
  rw [encode_exact _ _ (by omega)] at hv
  have hav := ha p hpN
  omega

#print axioms step_child
#print axioms step_frame
end AssemblyP1.CleanRAMTrieStepOwnership

