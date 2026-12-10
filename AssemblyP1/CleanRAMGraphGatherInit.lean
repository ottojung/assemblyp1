import AssemblyP1.CleanRAMGraphGatherLoop
import AssemblyP1.CleanRAMOutput
import AssemblyP1.CleanSuffixRAMInit

/-! Initialize the ID-indexed observed-support table in arbitrary scratch,
then scan the first-block reads using the actual dictionary.
The allocation length is computed by the program from the terminal count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphGatherInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMGraphGatherLoop CleanRAMGraphCells CleanRAMGraphGatherStep
open CleanRAMDictionaryBlock CleanRAMTrieInsert CleanRAMTrieSeparation
open CleanFixedTrie CleanIndexedOverwrite CleanObservedIndex CleanReadDictionary ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def setup : List Arith := [.imm 3 0,.bin .add 1 25 3,.imm 3 4,.bin .mul 2 28 3]
def initCode : Code := .seq (block (setup.map Arith.instr)) CleanRAMOutput.fillCode
def code : Code := .seq initCode CleanRAMGraphGatherLoop.code

theorem init_runs (s : State w) (root ptr base left K : ℕ)
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L left)
    (hK : regVal s 28=K) (hf : base+4*K<2^w) (hw : 4<2^w) :
    ∃ t,Runs initCode s t (32*K+17) ∧
      CleanRAMGraphGatherStep.Ready t root ptr base L left ∧
      (∀ i<4*K,t.mem (encode w (base+i))=encode w 0) ∧
      (∀ x,Outside x base (4*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hm : K*4<2^w := by omega
  have hb : base<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.baseReg,hK,hw,hm,hb]
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := block_refines setup s hs
  have h1 : regVal v 1=base := by rw [hvr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.baseReg]
  have h2 : regVal v 2=4*K := by rw [hvr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hK,Nat.mul_comm]
  let z := execBlock CleanRAMOutput.fillInit v
  obtain ⟨t,ht,hzero,htf,htb⟩ := CleanRAMOutput.fill_loop_runs z base (4*K)
    (CleanRAMOutput.fill_init v base (4*K) (by omega) h1 h2) hf
  have hfill : Runs CleanRAMOutput.fillCode v t (32*K+7) := by
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show 1+5+(8*(4*K)+1)=32*K+7 by omega] using Runs.seq (block_runs CleanRAMOutput.fillInit v) ht
  have hrun : Runs initCode s t (32*K+17) := by
    simpa [initCode,setup,show 1+9+(32*K+7)=32*K+17 by omega] using Runs.seq hv hfill
  have hp (r : Reg) (h : 23≤r.val) : regVal t r=regVal s r := by
    have hn (q : Reg) (hq : q.val< 23) : r≠q := by intro he; rw [he] at h; omega
    exact (congrArg Fin.val (run_frame hfill
      (CleanSuffixRAMInit.fill_preserves r (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide)) (hn 4 (by decide))))).trans
      (congrArg Fin.val (run_frame hv (by simp [setup,block,preserves,preservesInstr,Arith.instr,hn 1 (by decide),hn 2 (by decide),hn 3 (by decide)])))
  refine ⟨t,hrun,⟨(hp 23 (by decide)).trans hr.rootReg,(hp 24 (by decide)).trans hr.inputReg,
    (hp 25 (by decide)).trans hr.baseReg,(hp 26 (by decide)).trans hr.lenReg,
    (hp 27 (by decide)).trans hr.countReg⟩,hzero,?_,htb.trans hvb⟩
  intro x hx
  rw [htf x hx]
  exact congrFun hvm x

theorem gather_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
    (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L)
    (S : Finset ℕ) (d : Dictionary) (heq : d=build (sampleRecords x y z))
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L A)
    (hK : regVal s 28=d.next) (hL : 1≤L)
    (hlo : lo≤ ptr) (hhi : ptr+L*A≤ hi) (hinput : hi≤ base) (halloc : alloc≤ base)
    (hf : base+4*d.next<2^w) (hw : 4<2^w)
    (hd : DictAt s root 0 alloc d S)
    (hu : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    ∃ t k,Runs code s t k ∧ k≤(13*L+93)*A+32*d.next+19 ∧
      CleanRAMGraphGatherStep.Ready t root (ptr+L*A) base L 0 ∧
      DictAt t root 0 alloc d S ∧ CellsAt t lo hi base (edgeCells d x) ∧
      (∀ p,Outside p base (4*d.next) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  subst d
  let d := build (sampleRecords x y z)
  obtain ⟨v,hv,hvr,hzero,hvf,hvb⟩ := init_runs s root ptr base A d.next hr hK hf hw
  have hagr : AgreesOn s.mem v.mem S := by
    intro p hp i hi'
    have hpa := hd.below p hp
    apply hvf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have hvd : DictAt v root 0 alloc d S :=
    ⟨treeAt_agrees s.mem v.mem S hagr _ _ hd.tree hd.nodes,hd.nonnull,
      sep_agrees s.mem v.mem S hagr _ _ hd.tree hd.nodes hd.sep,
      by rw [nodes_agrees s.mem v.mem S hagr _ _ hd.tree hd.nodes]; exact hd.nodes,
      hd.packed,hd.below,hd.above⟩
  have hread := ofFn_reads s ptr x hu
  have hvread : ReadsAt v ptr (List.ofFn x) := by
    apply reads_frame s v ptr _ hread
    intro i hi'
    simp only [List.length_ofFn] at hi'
    apply hvf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have hall : ∀ u∈List.ofFn x,∃ e,lookup d.root (CleanCircularMatcher.readWord u)=some e := by
    intro u h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact first_present x y z i
  obtain ⟨t,k,ht,hk,htr,htd,htc,htf,htb⟩ :=
    CleanRAMGraphGatherLoop.loop_runs v root ptr base lo hi alloc d S (Array.replicate d.next none) (List.ofFn x)
      (by simpa using hvr) hL hlo (by simpa using hhi) hinput halloc hf (by simp)
      hvd (CleanFixedTrie.build_valid _) hall hvread (empty_cells v lo hi base d.next hzero)
  refine ⟨t,1+(32*d.next+17)+k,Runs.seq hv ht,?_,?_,htd,?_,?_,htb.trans hvb⟩
  · simpa using (show 1+(32*d.next+17)+k≤(13*L+93)*(List.ofFn x).length+32*d.next+19 by omega)
  · simpa using htr
  · rw [record_eq] at htc
    exact htc
  · intro p hp
    rw [htf p hp,hvf p hp]

#print axioms init_runs
#print axioms gather_runs
end AssemblyP1.CleanRAMGraphGatherInit
