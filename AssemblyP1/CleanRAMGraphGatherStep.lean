import AssemblyP1.CleanRAMGraphScatter
import AssemblyP1.CleanRAMDictionaryBlock
import AssemblyP1.CleanCircularMatcher

/-! A graph collection iteration performs a real read-dictionary lookup,
scatters its pointer and counts into the ID slot, and advances the input
cursor. The trie and read memory are read-only. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphGatherStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMTrieLookup CleanRAMTrieTerminal CleanRAMTrieInsert
open CleanRAMTrieSeparation CleanRAMDictionaryBlock CleanRAMGraphCells CleanRAMGraphScatter
open CleanFixedTrie CleanIndexedOverwrite CleanCircularMatcher ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def setup : List Instr := [.mov 0 23,.mov 1 24,.mov 2 26,.imm 4 1]
def advance : List Arith := [.imm 4 1,.bin .add 24 24 26,.bin .sub 27 27 4]
def body : Code := .seq (block setup)
  (.seq lookupCode (.seq CleanRAMGraphScatter.code (block (advance.map Arith.instr))))

structure Ready (s : State w) (root ptr base L left : ℕ) : Prop where
  rootReg : regVal s 23=root
  inputReg : regVal s 24=ptr
  baseReg : regVal s 25=base
  lenReg : regVal s 26=L
  countReg : regVal s 27=left

-- The actual text fit condition is used by the lookup proof, not an
-- implicit assumption about how small a word width may be.
theorem text_of_read (s : State w) (ptr : ℕ) (u : DNARead L) (h : ReadAt s ptr u)
    (hw : 4≤2^w) : TextAt s.mem ptr (readWord u) := by
  intro i
  have hi : i.val<L := by simpa [readWord] using i.isLt
  unfold cell
  rw [h ⟨i.val,hi⟩,encode_exact _ _ (by have := (u ⟨i.val,hi⟩).isLt; omega)]
  unfold readWord at i ⊢
  rw [List.get_ofFn]
  rfl

theorem setup_runs (s : State w) (root ptr base left : ℕ)
    (hr : Ready s root ptr base L left) (hw : 1<2^w) :
    ∃ t,Runs (block setup) s t 9 ∧ CleanRAMTrieLookup.Ready t root ptr L ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock setup s
  refine ⟨t,block_runs _ _,⟨?_,?_,?_,?_⟩,rfl,rfl⟩
  · exact hr.rootReg
  · exact hr.inputReg
  · exact hr.lenReg
  · exact encode_exact _ _ hw

theorem lookup_preserves (r : Reg) (hr : 10≤r.val) : preserves r lookupCode := by
  have hn (q : Reg) (hq : q.val< 10) : r≠q := by intro he; rw [he] at hr; omega
  simp [lookupCode,walkCode,CleanRAMTrieLookup.body,CleanRAMTrieLookup.step,terminalCode,startFields,readFields,
    block,preserves,preservesInstr,hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),
    hn 4 (by decide),hn 5 (by decide),hn 6 (by decide),hn 7 (by decide),hn 8 (by decide),hn 9 (by decide)]

theorem advance_runs (s : State w) (root ptr base left : ℕ)
    (hr : Ready s root ptr base L (left+1)) (hw : 1<2^w) (hf : ptr+L<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧ Ready t root (ptr+L) base L left ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.countReg] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.inputReg,hr.lenReg,hr.countReg,hw,hf,hl]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.rootReg,hr.inputReg,hr.baseReg,hr.lenReg,hr.countReg]

theorem body_runs (s : State w) (root ptr base left lo hi alloc : ℕ)
    (d : Dictionary) (S : Finset ℕ) (a : Array (Option (DNARead L×Entry)))
    (u : DNARead L) (e : Entry)
    (hr : Ready s root ptr base L (left+1)) (hL : 1≤L)
    (hlo : lo≤ptr) (hhi : ptr+L≤hi) (hinput : hi≤ base)
    (halloc : alloc≤ base) (hf : base+4*a.size<2^w) (hk : e.id< a.size)
    (hd : DictAt s root 0 alloc d S) (he : lookup d.root (readWord u)=some e)
    (hu : ReadAt s ptr u) (hm : CellsAt s lo hi base a) :
    ∃ t k,Runs body s t k ∧ k≤13*L+92 ∧ Ready t root (ptr+L) base L left ∧
      DictAt t root 0 alloc d S ∧ CellsAt t lo hi base (update a (e.id,(u,e))) ∧
      (∀ x,Outside x (base+4*e.id) 4 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hW : 4≤2^w := by omega
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := setup_runs s root ptr base left.succ hr (by omega)
  have hvreg (r : Reg) (hr : 10≤r.val) : regVal v r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hv
    have hn (q : Reg) (hq : q.val< 10) : r≠q := by intro he; rw [he] at hr; omega
    simp [setup,block,preserves,preservesInstr,hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 4 (by decide)]
  obtain ⟨q,j,hq,hqe,hqm,hqb,hj⟩ := lookup_runs v root ptr d.root (readWord u)
    (by simpa [readWord] using hvr) (by rw [hvm]; exact hd.tree)
    (by rw [hvm]; exact text_of_read s ptr u hu hW) (by simp [readWord]; omega)
  have hqreg (r : Reg) (hr : 10≤r.val) : regVal q r=regVal s r :=
    (congrArg Fin.val (run_frame hq (lookup_preserves r hr))).trans (hvreg r hr)
  have hqcells : CellsAt q lo hi base a := by
    intro i hi
    apply cell_frame s q lo _ _ _ (hm i hi)
    · intro j hj; rw [hqm,hvm]
    · intro j hj hji; rw [hqm,hvm]
  have hqu : ReadAt q ptr u := by intro i; rw [hqm,hvm]; exact hu i
  obtain ⟨z,hz,hzc,hzf,hzb⟩ := scatter_runs q lo hi base ptr a u e hL hlo hhi hinput hf hk
    ((hqreg 25 (by decide)).trans hr.baseReg) ((hqreg 24 (by decide)).trans hr.inputReg) (hqe.trans he) hqu hqcells
  have hzreg (r : Reg) (hr : 10≤r.val) (h30 : r≠30) (h31 : r≠31) :
      regVal z r=regVal s r :=
    (congrArg Fin.val (run_frame hz (scatter_preserves r hr h30 h31))).trans (hqreg r hr)
  have hzr : Ready z root ptr base L (left+1) :=
    ⟨(hzreg 23 (by decide) (by decide) (by decide)).trans hr.rootReg,
      (hzreg 24 (by decide) (by decide) (by decide)).trans hr.inputReg,
      (hzreg 25 (by decide) (by decide) (by decide)).trans hr.baseReg,
      (hzreg 26 (by decide) (by decide) (by decide)).trans hr.lenReg,
      (hzreg 27 (by decide) (by decide) (by decide)).trans hr.countReg⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z root ptr base left hzr (by omega) (by omega)
  have hframe (x : Word w) (hx : Outside x (base+4*e.id) 4) : t.mem x=s.mem x := by
    rw [htm,hzf _ hx,hqm,hvm]
  have hagr : AgreesOn s.mem t.mem S := by
    intro p hp i hi
    have hp' := hd.below p hp
    apply hframe
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have htd : DictAt t root 0 alloc d S :=
    ⟨treeAt_agrees s.mem t.mem S hagr _ _ hd.tree hd.nodes,hd.nonnull,
      sep_agrees s.mem t.mem S hagr _ _ hd.tree hd.nodes hd.sep,
      by rw [nodes_agrees s.mem t.mem S hagr _ _ hd.tree hd.nodes]; exact hd.nodes,
      hd.packed,hd.below,hd.above⟩
  have htc : CellsAt t lo hi base (update a (e.id,(u,e))) := by
    intro i hi
    apply cell_frame z t lo _ _ _ (hzc i hi)
    · intro j hj; rw [htm]
    · intro j hj hji; rw [htm]
  exact ⟨t,1+9+(1+j+(1+47+7)),Runs.seq hv (Runs.seq hq (Runs.seq hz ht)),by simp [readWord] at hj; omega,
    htr,htd,htc,hframe,htb.trans (hzb.trans (hqb.trans hvb))⟩

#print axioms body_runs
end AssemblyP1.CleanRAMGraphGatherStep
