import AssemblyP1.CleanRAMTrieStepOwnership

/-! Full trie insertion on a nonnull root, using the existing fixed
descent loop and terminal program. The recursion below is a proof
induction, not a recursively generated RAM program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieWholeInsert
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanFixedTrie
open CleanRAMTrieLookup CleanRAMTrieLink CleanRAMTrieInsert
open CleanRAMTrieSeparation CleanRAMTrieRebuild CleanRAMTrieStepOwnership
open CleanRAMTrieFinish (newEntry nextID returnedID)
open CleanRAMTrieBump (blockNo selected)
open CleanRAMRegisterFrame
open CleanRAMCopy (Outside)
open CleanTrieInsert

def code : Code := .seq ensureLoop CleanRAMTrieFinish.code

theorem descent_preserves (r : Reg) (hr : r=10 ∨ r=18) :
    preserves r descendBody := by
  rcases hr with rfl|rfl <;>
    simp [descendBody,stepRead,stepExisting,stepNext,stepCreate,saveText,restoreText,linkNode,
      CleanRAMTrieAllocate.code,CleanRAMTrieAllocate.prepare,CleanRAMTrieAllocate.advanceAlloc,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr]

theorem insert_emptyNode (e : Entry) (xs : List (Fin 4)) :
    CleanFixedTrie.insert CleanRAMTrieAllocate.emptyNode e xs=CleanFixedTrie.insert .empty e xs := by
  cases xs with
  | nil => rfl
  | cons b bs => fin_cases b <;> rfl

theorem finish_root_runs {w : ℕ} (s : State w) (p alloc next : ℕ)
    (r : Trie Entry) (b : Block) (S : Finset ℕ)
    (ht : TreeAt s.mem p r) (hp : p≠0) (hsep : Separated s.mem p r)
    (hsub : Nodes s.mem p r⊆S) (hpack : Packed (w:=w) S)
    (h0 : regVal s 0=p) (h10 : regVal s 10=blockNo b)
    (h18 : regVal s 18=next) (h16 : regVal s 16=alloc)
    (hn : next+1<2^w)
    (hfit : ∀ e,value r=some e → selected e b+1<2^w) :
    let e := newEntry (value r) next b
    ∃ t k,Runs CleanRAMTrieFinish.code s t k ∧ k≤78 ∧
      TreeAt t.mem p (setValue r e) ∧ Separated t.mem p (setValue r e) ∧
      Nodes t.mem p (setValue r e)=Nodes s.mem p r ∧
      regVal t 16=alloc ∧ regVal t 18=nextID (value r) next ∧
      regVal t 20=returnedID (value r) next ∧
      MemFrame s t (Nodes s.mem p r) alloc alloc ∧ t.bits=s.bits := by
  dsimp only
  have hp8 := nonnull_node s.mem p r ht hp
  have hpS := mem_p_of_subset hp ht hsub
  obtain ⟨t,k,hk,hkb,hval,ht18,ht20,hframe,htb⟩ :=
    CleanRAMTrieFinish.finish_runs s p next (value r) b hp8 hn hfit h0 h10 h18
      (terminal_at s.mem p r ht hp)
  have hptr (c : Fin 4) : cell t.mem (p+c.val)=cell s.mem (p+c.val) := by
    unfold cell
    rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by have := c.isLt; omega)]; have := c.isLt; omega)]
  have hchildren (c : Fin 4) :
      AgreesOn s.mem t.mem (Nodes s.mem (cell s.mem (p+c.val)) (child r c)) := by
    intro q hq i hi
    have hqS := hsub (child_nodes_subset s.mem p r c hq)
    have hq8 := hpack.1 q hqS
    have hne : q≠p := fun he=>parent_not_mem s.mem p r c ht (he ▸ hq)
    have hd := packed_disjoint hpack hqS hpS hne
    apply hframe
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  obtain ⟨htr,hts,htn⟩ := replace_value s.mem t.mem p r _ ht hp hsep hval hptr hchildren
  refine ⟨t,k,hk,hkb,htr,hts,htn,
    (congrArg Fin.val (run_frame hk CleanRAMTrieFinish.finish_preserves_free)).trans h16,
    ht18,ht20,?_,htb⟩
  intro a ha _
  apply hframe
  have hpN : p∈Nodes s.mem p r := mem_p_of_subset hp ht (by intro q hq; exact hq)
  have havo := ha p hpN
  unfold Outside
  omega

/-- Full fixed-loop insertion, with exact whole-root semantics and a
frame for every address outside the original subtree and new allocation
interval. The global row set may include unrelated live trie rows. -/
theorem insert_runs {w : ℕ} (s : State w) (base : ℕ) (xs : List (Fin 4))
    (r : Trie Entry) (p : ℕ) (S : Finset ℕ) (alloc next : ℕ) (b : Block)
    (hr : Ready s p base xs.length alloc)
    (ht : TreeAt s.mem p r) (hp : p≠0)
    (hsep : Separated s.mem p r) (hsub : Nodes s.mem p r⊆S)
    (hpack : Packed (w:=w) S) (hbelow : ∀ q∈S,q+8≤alloc)
    (htext : TextAt s.mem base xs)
    (halloc : alloc≠0) (hspace : alloc+8*xs.length<2^w)
    (hbase : base+xs.length<2^w) (htextsep : ∀ q∈S,base+xs.length≤q)
    (h10 : regVal s 10=blockNo b) (h18 : regVal s 18=next) (hn : next+1<2^w)
    (hfit : ∀ e,lookup r xs=some e → selected e b+1<2^w) :
    let v := lookup r xs
    let R := CleanFixedTrie.insert r (newEntry v next b) xs
    ∃ m t S' alloc' k1 k2,
      Runs ensureLoop s m k1 ∧ Runs CleanRAMTrieFinish.code m t k2 ∧
      k1≤121*xs.length+1 ∧ k2≤78 ∧
      TreeAt t.mem p R ∧ Separated t.mem p R ∧ Nodes t.mem p R⊆S' ∧
      Packed (w:=w) S' ∧ (∀ q∈S',q+8≤alloc') ∧ S⊆S' ∧
      alloc≤alloc' ∧ alloc'≤alloc+8*xs.length ∧
      regVal t 16=alloc' ∧ regVal t 18=nextID v next ∧ regVal t 20=returnedID v next ∧
      Growth (Nodes s.mem p r) (Nodes t.mem p R) alloc alloc' ∧
      MemFrame s t (Nodes s.mem p r) alloc alloc' ∧ t.bits=s.bits := by
  dsimp only
  induction xs generalizing s base r p S alloc with
  | nil =>
    obtain ⟨t,k,hk,hkb,htt,hts,htn,ht16,ht18,ht20,htf,htb⟩ :=
      finish_root_runs s p alloc next r b S ht hp hsep hsub hpack hr.ptr h10 h18 hr.free hn
        (by simpa [lookup] using hfit)
    refine ⟨s,t,S,alloc,1,k,Runs.done hr.count,?_,by simp,hkb,htt,hts,?_,
      hpack,hbelow,fun _ h=>h,le_rfl,by simp,ht16,ht18,ht20,?_,htf,htb⟩
    · exact hk
    · simpa only [CleanFixedTrie.insert,lookup,htn] using hsub
    · intro q hq
      left
      simpa only [CleanFixedTrie.insert,lookup,htn] using hq
  | cons c xs ih =>
    have hinv : Inv s.mem r r [] p S alloc :=
      ⟨ht,hp,ctxLookup_nil r,hsub,hpack,hbelow⟩
    have hpS := mem_p_of_subset hp ht hsub
    obtain ⟨u,p1,r1,S1,alloc1,k,hu,hkb,hur,hal,ha8,hui,hub,hutext,husep,hus⟩ :=
      body_runs s base c xs r r [] p S alloc hr hinv htext halloc
        (by simp at hspace; omega) (by simp at hbase; omega) htextsep
    obtain ⟨huSep,huGrowth⟩ := step_child hus ht hp hsep hsub hpack hbelow
    have hu10 : regVal u 10=blockNo b :=
      (congrArg Fin.val (run_frame hu (descent_preserves 10 (by simp)))).trans h10
    have hu18 : regVal u 18=next :=
      (congrArg Fin.val (run_frame hu (descent_preserves 18 (by simp)))).trans h18
    have hlookup : lookup r1 xs=lookup r (c::xs) := (hui.ctx xs).symm
    have hfit1 : ∀ e,lookup r1 xs=some e → selected e b+1<2^w := by
      intro e he
      exact hfit e (hlookup.symm.trans he)
    obtain ⟨m,t,S2,alloc2,k1,k2,hm,htail,hk1,hk2,htTree,htSep,htSub,htPack,htBelow,htOld,
      hal2,ha2,ht16,ht18,ht20,htGrowth,htFrame,htBits⟩ :=
      ih u (base+1) r1 p1 S1 alloc1 hur hui.tree hui.nonnull huSep hui.nodesSub hui.packed hui.below
        hutext (by omega) (by simp at hspace; omega) (by simp at hbase; omega) husep hu10 hu18 hfit1
    let e := newEntry (lookup r1 xs) next b
    let childFinal := CleanFixedTrie.insert r1 e xs
    let origChild := Nodes s.mem (cell s.mem (p+c.val)) (child r c)
    let midChild := Nodes u.mem p1 r1
    let finalChild := Nodes t.mem p1 childFinal
    have hg : Growth origChild finalChild alloc alloc2 := by
      intro q hq
      rcases htGrowth q hq with hq1|⟨hqa,hqb⟩
      · rcases huGrowth q hq1 with h|⟨ha,hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨ha,by omega⟩
      · exact Or.inr ⟨by omega,hqb⟩
    have hmidNot (q : ℕ) (hqS : q∈S) (hne : q∉origChild) : q∉midChild := by
      intro hq
      rcases huGrowth q hq with h|⟨ha,_⟩
      · exact hne h
      · have := hbelow q hqS
        omega
    have hpNot : p∉midChild := hmidNot p hpS (parent_not_mem s.mem p r c ht)
    have hparent (i : ℕ) (hi : i<8) :
        t.mem (encode w (p+i))=u.mem (encode w (p+i)) :=
      frame_row htFrame hui.packed (hus.oldRows hpS) hui.nodesSub hpNot (hui.below p (hus.oldRows hpS)) hi
    have hrow (i : ℕ) (hi : i<8) (hne : i≠c.val) :
        cell t.mem (p+i)=cell s.mem (p+i) := by
      unfold cell
      rw [hparent i hi,step_cell hus hpack hpS hbelow hpS hi (by omega)]
    have hptr : cell t.mem (p+c.val)=p1 := by
      unfold cell
      rw [hparent _ (by have := c.isLt; omega)]
      exact hus.pointer
    have hSib (d : Fin 4) (hd : d≠c) :
        AgreesOn s.mem t.mem (Nodes s.mem (cell s.mem (p+d.val)) (child r d)) := by
      let U := Nodes s.mem (cell s.mem (p+d.val)) (child r d)
      have hU : U⊆S := (child_nodes_subset s.mem p r d).trans hsub
      have hstep := step_agrees hus hpack hpS hbelow U hU (parent_not_mem s.mem p r d ht)
      intro q hq i hi
      have hqS := hU hq
      have hqN : q∉origChild := (siblings s.mem p r hsep) d c hd q hq
      exact (frame_row htFrame hui.packed (hus.oldRows hqS) hui.nodesSub
        (hmidNot q hqS hqN) (hui.below q (hus.oldRows hqS)) hi).trans (hstep q hq i hi)
    have hdisj : Disjoint (otherRows s.mem p r c) finalChild := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      have hqS := hsub (other_subset s.mem p r c ht hp hq)
      rcases hg q hq' with h|⟨ha,_⟩
      · exact Finset.disjoint_left.mp (other_disjoint s.mem p r c ht hsep) hq h
      · have := hbelow q hqS
        omega
    obtain ⟨hroot,hrootSep,hrootNodes⟩ :=
      replace_child s.mem t.mem p p1 r childFinal c ht hp hsep hrow hptr hSib htTree htSep hdisj
    have hchildEq : childFinal=CleanFixedTrie.insert (child r c)
        (newEntry (lookup r (c::xs)) next b) xs := by
      change CleanFixedTrie.insert r1 (newEntry (lookup r1 xs) next b) xs=_
      rw [hlookup]
      by_cases hz : cell s.mem (p+c.val)=0
      · have hr1 : r1=CleanRAMTrieAllocate.emptyNode := by
          simpa [afterChild,hz,child_setChild] using hus.child.symm
        have hc0 := child_eq_empty_of_cell_zero s.mem p r c ht hz
        rw [hr1,hc0,insert_emptyNode]
      · have hr1 : r1=child r c := by simpa [afterChild,hz] using hus.child.symm
        rw [hr1]
    have hrootEq : setChild r c childFinal=
        CleanFixedTrie.insert r (newEntry (lookup r (c::xs)) next b) (c::xs) := by
      rw [hchildEq]
      rfl
    rw [hrootEq] at hroot hrootSep hrootNodes
    have hrootSub : Nodes t.mem p
        (CleanFixedTrie.insert r (newEntry (lookup r (c::xs)) next b) (c::xs))⊆S2 := by
      rw [hrootNodes]
      intro q hq
      rcases Finset.mem_union.mp hq with h|h
      · exact htOld (hus.oldRows (hsub (other_subset s.mem p r c ht hp h)))
      · exact htSub h
    have hrootGrowth : Growth (Nodes s.mem p r) (Nodes t.mem p
        (CleanFixedTrie.insert r (newEntry (lookup r (c::xs)) next b) (c::xs))) alloc alloc2 := by
      rw [hrootNodes]
      intro q hq
      rcases Finset.mem_union.mp hq with h|h
      · exact Or.inl (other_subset s.mem p r c ht hp h)
      · rcases hg q h with h|h
        · exact Or.inl (child_nodes_subset s.mem p r c h)
        · exact Or.inr h
    have hrootFrame : MemFrame s t (Nodes s.mem p r) alloc alloc2 := by
      intro a ha hout
      have hRange : a.val<alloc ∨ alloc2≤a.val := by unfold Outside at hout; omega
      have hAvoid : Avoid a.val midChild := avoid_growth huGrowth
        (fun q hq=>ha q (child_nodes_subset s.mem p r c hq)) (by omega)
      exact (htFrame a hAvoid (by unfold Outside; omega)).trans
        (step_frame hus ht hp a ha (by unfold Outside; omega))
    have hrun : Runs ensureLoop s m (1+k+k1) :=
      Runs.more (by change regVal s 2≠0; rw [hr.count]; simp) hu hm
    refine ⟨m,t,S2,alloc2,1+k+k1,k2,hrun,htail,?_,hk2,hroot,hrootSep,hrootSub,
      htPack,htBelow,fun q hq=>htOld (hus.oldRows hq),by omega,?_,ht16,?_,?_,
      hrootGrowth,hrootFrame,htBits.trans hub⟩
    · simp; omega
    · simp; omega
    · rwa [hlookup] at ht18
    · rwa [hlookup] at ht20

#print axioms insert_runs
end AssemblyP1.CleanRAMTrieWholeInsert

