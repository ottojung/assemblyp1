import AssemblyP1.CleanRAMMatcherBuild
import AssemblyP1.CleanRAMDictionaryShifted
import AssemblyP1.CleanRAMLargeControlMem
import AssemblyP1.CleanRAMGraphLengthFrame
import AssemblyP1.CleanPrimitiveInvocation

/-! Concrete disjoint matcher allocation after dictionary construction.
The FIFO capacity and all addresses are calculated by fixed instructions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMatcherShifted
open ResearchQuestions CleanExplicitOutput CleanFullEstimator CleanTripleSplit
open CleanFixedTrie CleanReadDictionary CleanTrieFlatten CleanDictionaryMatcher
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMDictionaryBlock CleanRAMFlattenLayout
open CleanRAMStreamRows CleanRAMLocalItems
open CleanRAMLargeControlMem CleanRAMSpill
open CleanRAMTrieInsert CleanRAMTrieSeparation CleanRAMTrieLookup

def capacity (n L : ℕ) := n*(L+1)+1

theorem space_fit (n L alloc : ℕ) (hL : 2≤L)
    (ha : alloc≤n*L+33+8+8*(n*L)) :
    alloc+16*capacity n L<2^width n L := by
  have h := filter_bound_fit n L hL
  unfold capacity
  exact lt_of_le_of_lt (by nlinarith) h

def layout (n L alloc : ℕ) (ha : n*L+33≤alloc)
    (hf : alloc+16*capacity n L<2^width n L) : Layout (width n L) :=
  ⟨n*L+33,alloc,alloc,alloc+capacity n L,alloc+7*capacity n L,capacity n L,
    ha,le_rfl,by omega,by omega,by omega⟩

def setup : List Arith :=
  [.imm 0 1,.bin .add 18 26 0,.bin .mul 18 30 18,.bin .add 18 18 0,
   .imm 0 0,.bin .add 17 16 0,.bin .add 19 17 18,
   .imm 0 6,.bin .mul 0 18 0,.bin .add 29 19 0,
   .imm 0 4,.bin .mul 0 18 0,.bin .add 31 29 0,
   .imm 0 0,.bin .add 24 23 0]

theorem setup_runs {n L alloc : ℕ} (s : State (width n L))
    (hn : 0<n) (ha : n*L+33≤alloc) (hf : alloc+16*capacity n L<2^width n L)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L)
    (h16 : regVal s 16=alloc) (h23 : regVal s 23=n*L+33) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 31 ∧
      CleanRAMFlattenInit.Start t (layout n L alloc ha hf) (n*L+33) ∧
      regVal t 31=alloc+11*capacity n L ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hc := hf
  unfold capacity at hc
  have h0 : 0<2^width n L := by omega
  have h1 : 1<2^width n L := by omega
  have h4 : 4<2^width n L := by omega
  have h6 : 6<2^width n L := by omega
  have hlen : L+1<2^width n L := by
    have hh : L+1≤n*(L+1) := by nlinarith
    omega
  have hmul : n*(L+1)<2^width n L := by omega
  have hcap : n*(L+1)+1<2^width n L := by omega
  have hsafe : Safe (width n L) setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,h16,h23,
      h0,h1,h4,h6,hlen,hmul,hcap]
    all_goals omega
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,h16,h23,
      layout,capacity] <;> omega

#print axioms setup_runs

theorem dictionary_preserves30 : preserves 30 CleanRAMDictionaryShifted.code := by
  let _ := CleanRAMGraphLengthFrame.codeDec 30 CleanRAMDictionaryShifted.code
  decide

def saveDictionary : Code := .seq (block [.mov 9 30,.imm 31 0])
  (.seq (saveCode 4 [23,16,18]) (.prim (.mov 30 9)))

theorem save_dictionary_runs {w n root alloc next : ℕ} (s : State w)
    (h30 : regVal s 30=n) (h23 : regVal s 23=root) (h16 : regVal s 16=alloc)
    (h18 : regVal s 18=next) (hf : 7<2^w) :
    ∃ t,Runs saveDictionary s t 33 ∧ ValuesAt t 0 4 [root,alloc,next] ∧
      regVal t 30=n ∧ regVal t 26=regVal s 26 ∧
      regVal t 16=alloc ∧ regVal t 23=root ∧
      (∀ x : Word w,CleanRAMCopy.Outside x 4 3 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let u := execBlock [.mov 9 30,.imm 31 0] s
  have hu31 : regVal u 31=0 := by simp [u,execBlock,Instr.exec,at_put_same,encode_exact _ _ (by omega : 0<2^w)]
  have hu9 : regVal u 9=n := by
    change regVal ((Instr.imm 31 0).exec ((Instr.mov 9 30).exec s)) 9=n
    rw [show regVal ((Instr.imm 31 0).exec ((Instr.mov 9 30).exec s)) 9=regVal ((Instr.mov 9 30).exec s) 9 from by rfl]
    exact h30
  have hu (r : Reg) (h9 : r≠9) (h31 : r≠31) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame (block_runs [.mov 9 30,.imm 31 0] s)
      (by simp [block,preserves,preservesInstr,h9,h31]))
  have hvs : RegValues u [23,16,18] [root,alloc,next] := by
    change [regVal u 23,regVal u 16,regVal u 18]=_
    rw [hu 23 (by decide) (by decide),hu 16 (by decide) (by decide),hu 18 (by decide) (by decide),h23,h16,h18]
  obtain ⟨v,hv,hvm,hvf,hvb,hvr⟩ := store_runs u 0 4 [23,16,18] [root,alloc,next] hu31
    (by simpa using hf) (by decide) hvs
  let t := (Instr.mov 30 9).exec v
  have ht30 : regVal t 30=n := (hvr 9 (by decide)).trans hu9
  have htr (r : Reg) (h30 : r≠30) (h9 : r≠9) (h31 : r≠31) : regVal t r=regVal s r :=
    (congrArg Fin.val (instr_frame r (.mov 30 9) v h30)).trans
      ((hvr r h30).trans (hu r h9 h31))
  refine ⟨t,Runs.seq (block_runs _ _) (Runs.seq hv (Runs.prim _ _)),hvm,ht30,
    htr 26 (by decide) (by decide) (by decide),
    (htr 16 (by decide) (by decide) (by decide)).trans h16,
    (htr 23 (by decide) (by decide) (by decide)).trans h23,?_,hvb⟩
  intro x hx
  exact hvf x (by simpa using hx)

def code : Code := .seq CleanRAMDictionaryShifted.code
  (.seq saveDictionary (.seq (block (setup.map Arith.instr)) CleanRAMMatcherBuild.code))

theorem entry_runs {n L : ℕ} (s : State (width n L)) (r : Input n L)
    (hn : 0<n) (hL : 2≤L)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L)
    (hin : CleanRAMInput.InputRegion s 32 r) :
    let u := resize (splitLen_eq n) (readAt r)
    let d := build (sampleRecords (block1 u) (block2 u) (block3 u))
    ∃ t alloc S k,Runs code s t k ∧ k≤(510*L+486)*n+263 ∧
      RowsLay t.mem (alloc+11*capacity n L) (fromDictionary d).rows.size (fromDictionary d).rows ∧
      TerminalsAt t (alloc+7*capacity n L) (fromDictionary d).terminal ∧
      CleanRAMInput.InputRegion t 32 r ∧ t.bits=s.bits ∧
      n*L+33+8≤alloc ∧ alloc≤n*L+33+8+8*(n*L) ∧
      DictAt t (n*L+33) (n*L+33) alloc d S ∧ CountsBound d n ∧
      regVal t 25=nodeCount d.root ∧
      regVal t 29=alloc+7*capacity n L+4*nodeCount d.root ∧
      regVal t 31=alloc+11*capacity n L ∧
      ValuesAt t 0 4 [n*L+33,alloc,d.next] ∧
      (∀ x : Word (width n L),x.val<32 → CleanRAMCopy.Outside x 4 3 → t.mem x=s.mem x) := by
  dsimp only
  let u := resize (splitLen_eq n) (readAt r)
  let d := build (sampleRecords (block1 u) (block2 u) (block3 u))
  obtain ⟨a,S,alloc,j,hj,hjk,hr,hd,hc,ha,ha',haf,hai,hab⟩ :=
    CleanRAMDictionaryShifted.entry_runs s r hn hL h30 h26 hin
  have h30' : regVal a 30=n := (congrArg Fin.val (run_frame hj dictionary_preserves30)).trans h30
  have hfit := space_fit n L alloc hL ha'
  have ha0 : n*L+33≤alloc := by omega
  let l := layout n L alloc ha0 hfit
  obtain ⟨q,hq,hqsave,hq30,hq26,hq16,hq23,hqf,hqb⟩ :=
    save_dictionary_runs a h30' hr.root hr.free hr.nextReg (by omega)
  have hqa : AgreesOn a.mem q.mem S := by
    intro p hp i hi
    have hpa := hd.above p hp
    apply hqf
    right
    rw [encode_exact _ _ (by have := hd.below p hp; omega)]
    omega
  have hqt := treeAt_agrees a.mem q.mem S hqa _ _ hd.tree hd.nodes
  obtain ⟨b,hb,hbr,hb31,hbm,hbb⟩ :=
    setup_runs q hn ha0 hfit hq30 (hq26.trans hr.len) hq16 hq23
  have hnode : nodeCount d.root≤n*(L+1) := by
    have hh := CleanPrimitiveInvocation.dictNodes_le (block1 u) (block2 u) (block3 u)
    have he : n/3+n/3+(n-2*(n/3))=n := by omega
    rw [he] at hh
    exact hh
  have hjob : SourceJob b.mem l (n*L+33) ⟨d.root,0,0⟩ := by
    rw [hbm]
    refine ⟨hqt,hd.nonnull,?_⟩
    intro x hx
    rw [nodes_agrees a.mem q.mem S hqa _ _ hd.tree hd.nodes] at hx
    exact ⟨hd.above x (hd.nodes hx),hd.below x (hd.nodes hx)⟩
  have hncap : nodeCount d.root<capacity n L := by unfold capacity; omega
  obtain ⟨t,k,ht,hkt,hrows,hterm,htf,htb,ht25,ht29,ht31⟩ :=
    CleanRAMMatcherBuild.matcher_runs b l (n*L+33) (alloc+11*capacity n L) d
      hbr hb31 hncap hjob (by dsimp [l,layout]; omega) (by omega)
  have hagr : AgreesOn a.mem t.mem S := by
    intro p hp i hi
    have hpa := hd.below p hp
    rw [htf _ (by left; rw [encode_exact _ _ (by omega)]; change p+i< alloc; omega),hbm,hqf _ (by right; rw [encode_exact _ _ (by have := hd.below p hp; omega)]; have := hd.above p hp; omega)]
  have hdict : DictAt t (n*L+33) (n*L+33) alloc d S := by
    exact ⟨treeAt_agrees a.mem t.mem S hagr _ _ hd.tree hd.nodes,hd.nonnull,
      sep_agrees a.mem t.mem S hagr _ _ hd.tree hd.nodes hd.sep,
      by rw [nodes_agrees a.mem t.mem S hagr _ _ hd.tree hd.nodes]; exact hd.nodes,
      hd.packed,hd.below,hd.above⟩
  refine ⟨t,alloc,S,1+j+(1+33+(1+31+k)),Runs.seq hj (Runs.seq hq (Runs.seq hb ht)),?_,hrows,hterm,?_,
    htb.trans (hbb.trans (hqb.trans hab)),ha,ha',hdict,hc,ht25,ht29,ht31,?_,?_⟩
  · nlinarith
  · intro i m
    have hi := CleanRAMInput.row_bound i 32 (L:=L)
    have hm := m.isLt
    have hv : 32+i.val*L+m.val<2^width n L := by omega
    rw [htf _ (by left; simp only [encode_exact _ _ hv]; change 32+i.val*L+m.val<alloc; omega),hbm,hqf _ (by right; rw [encode_exact _ _ hv]; omega)]
    exact hai i m
  · apply values_before q t 0 4 alloc _ hqsave (by simp; omega) (by omega)
    intro x hx
    rw [htf x (Or.inl hx),hbm]
  · intro x hx hxout
    have hlt : x.val<l.queue := by change x.val<alloc; omega
    rw [htf x (Or.inl hlt),hbm,hqf x hxout,haf x (Or.inl (by omega))]

#print axioms entry_runs

end AssemblyP1.CleanRAMMatcherShifted
