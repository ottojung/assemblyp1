import AssemblyP1.CleanRAMVertexEndpoint

/-! Insert an actual endpoint view into the independent vertex trie.
Only the vertex allocation region may be written. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexInsert
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMTrieLookup CleanRAMTrieInsert CleanRAMTrieLink
open CleanRAMTrieSeparation CleanRAMTrieStepOwnership CleanRAMDictionaryBlock
open CleanRAMVertexEndpoint CleanRAMGraphCompactEmit CleanFixedTrie CleanCircularMatcher
open CleanRAMTrieBump (blockNo)
open CleanRAMCopy (Outside)
open ResearchQuestions
variable {w L : ℕ}

structure Ready (s : State w) (root row L left alloc next : ℕ) : Prop where
  rootReg : regVal s 23=root
  rowReg : regVal s 25=row
  lenReg : regVal s 26=L-1
  countReg : regVal s 27=left
  allocReg : regVal s 16=alloc
  nextReg : regVal s 18=next

def code (suffix : Bool) : Code :=
  .seq (block (setup suffix)) CleanRAMTrieWholeInsert.code

theorem setup_preserves (suffix : Bool) (r : Reg)
    (hr : r∈[(16 : Reg),18,23,24,25,26,27,28,29,30,31]) :
    preserves r (block (setup suffix)) := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases suffix <;> simp [CleanRAMVertexEndpoint.setup,block,preserves,preservesInstr]

set_option maxHeartbeats 1000000 in
theorem insert_runs (s : State w) (root row left alloc lo readLo readHi m : ℕ)
    (p : DNARead L×Entry) (suffix : Bool) (d : Dictionary) (S : Finset ℕ)
    (hr : Ready s root row L left alloc d.next)
    (hd : DictAt s root lo alloc d S) (hcounts : CountsBound d m)
    (hc : EdgeAt s readLo readHi row p)
    (hL : 2≤L) (hsep : readHi≤lo) (hspace : alloc+8*(L-1)<2^w)
    (hm : m+1<2^w) :
    let v := readWord (endpoint suffix p.1)
    let d' := (d.add .first v).1
    ∃ t S' alloc' k,Runs (code suffix) s t k ∧ k≤121*(L-1)+94 ∧
      Ready t root row L left alloc' d'.next ∧
      DictAt t root lo alloc' d' S' ∧ CountsBound d' (m+1) ∧
      alloc≤alloc' ∧ alloc'≤alloc+8*(L-1) ∧
      (∀ a : Word w,Outside a lo (alloc'-lo) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  have hrA : root∈S := mem_p_of_subset hd.nonnull hd.tree hd.nodes
  have hlo : lo≤alloc := by have := hd.above root hrA; have := hd.below root hrA; omega
  obtain ⟨u,ptr,j,hu,hj,hur,hu10,htext,hptrlo,hptrhi,hum,hub⟩ :=
    setup_runs s row root alloc readLo readHi p suffix hc hr.rootReg hr.rowReg hr.lenReg hr.allocReg
      (by omega) (by omega) (by omega)
  have hu18 : regVal u 18=d.next :=
    (congrArg Fin.val (run_frame hu (setup_preserves suffix 18 (by decide)))).trans hr.nextReg
  let v := readWord (endpoint suffix p.1)
  have hvlen : v.length=L-1 := readWord_len _
  obtain ⟨hnext,hfit⟩ := counts_fit d m .first v hcounts hm
  obtain ⟨a,q,S1,alloc1,k1,k2,ha,hq,hk1,hk2,hqt,hqs,hqn,hqp,hqb,hqold,hal,ha8,
    hq16,hq18,hq20,hqGrowth,hqFrame,hqBits⟩ :=
    CleanRAMTrieWholeInsert.insert_runs u ptr v d.root root S alloc d.next .first
      (by rw [hvlen]; exact hur) (by rw [hum]; exact hd.tree) hd.nonnull
      (by rw [hum]; exact hd.sep) (by rw [hum]; exact hd.nodes) hd.packed hd.below
      htext (by have := hd.nonnull; have := hd.below root hrA; omega)
      (by rwa [hvlen]) (by rw [hvlen]; omega)
      (by intro x hx; rw [hvlen]; have := hd.above x hx; omega)
      hu10 hu18 hnext hfit
  have hsrc := CleanRAMTrieFinish.source_result d .first v
  have hrun : Runs CleanRAMTrieWholeInsert.code u q (1+k1+k2) := Runs.seq ha hq
  let d' := (d.add .first v).1
  have hqTree : TreeAt q.mem root d'.root := by rw [hsrc.1]; exact hqt
  have hqSep : Separated q.mem root d'.root := by rw [hsrc.1]; exact hqs
  have hqNodes : Nodes q.mem root d'.root⊆S1 := by rw [hsrc.1]; exact hqn
  have hqGrowth' : Growth (Nodes u.mem root d.root) (Nodes q.mem root d'.root) alloc alloc1 := by
    rw [hsrc.1]; exact hqGrowth
  let S2 := S ∪ Nodes q.mem root d'.root
  have hsub : S2⊆S1 := Finset.union_subset hqold hqNodes
  have hAbove : ∀ x∈S2,lo≤x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hd.above x h
    · rcases hqGrowth' x h with hh|⟨hh,_⟩
      · rw [hum] at hh
        exact hd.above x (hd.nodes hh)
      · omega
  have hPack : Packed (w:=w) S2 :=
    ⟨fun x hx=>hqp.1 x (hsub hx),fun x hx y hy hxy=>hqp.2 x (hsub hx) y (hsub hy) hxy⟩
  have hqDict : DictAt q root lo alloc1 d' S2 :=
    ⟨hqTree,hd.nonnull,hqSep,fun _ hx=>Finset.mem_union_right _ hx,hPack,
      fun x hx=>hqb x (hsub hx),hAbove⟩
  have hreg (r : Reg) (hh : r∈[(23 : Reg),25,26,27]) : regVal q r=regVal s r := by
    have h1 : r∈[(10 : Reg),23,24,25,26,27,28,29,30,31] := by simp at hh ⊢; tauto
    have h2 : r∈[(16 : Reg),18,23,24,25,26,27,28,29,30,31] := by simp at hh ⊢; tauto
    exact (congrArg Fin.val (run_frame hrun (CleanRAMDictionaryBlock.insert_preserves r h1))).trans
      (congrArg Fin.val (run_frame hu (setup_preserves suffix r h2)))
  have hqReady : Ready q root row L left alloc1 d'.next :=
    ⟨(hreg 23 (by decide)).trans hr.rootReg,(hreg 25 (by decide)).trans hr.rowReg,
      (hreg 26 (by decide)).trans hr.lenReg,(hreg 27 (by decide)).trans hr.countReg,
      hq16,hq18.trans hsrc.2.1.symm⟩
  have hqf (x : Word w) (hx : Outside x lo (alloc1-lo)) : q.mem x=s.mem x := by
    have hRange : x.val<lo ∨ alloc1≤x.val := by unfold Outside at hx; omega
    have hAvoid : Avoid x.val (Nodes u.mem root d.root) := by
      intro a ha'
      rw [hum] at ha'
      have haS := hd.nodes ha'
      have := hd.above a haS
      have := hd.below a haS
      omega
    exact (hqFrame x hAvoid (by unfold Outside; omega)).trans (congrFun hum x)
  refine ⟨q,S2,alloc1,1+j+(1+k1+k2),Runs.seq hu hrun,?_,hqReady,hqDict,
    add_counts d m .first v hcounts,hal,?_,hqf,hqBits.trans hub⟩
  · rw [hvlen] at hk1; omega
  · rwa [hvlen] at ha8

#print axioms insert_runs
end AssemblyP1.CleanRAMVertexInsert
