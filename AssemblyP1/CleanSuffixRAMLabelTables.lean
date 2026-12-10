import AssemblyP1.CleanSuffixRAMLabelLoop

/-! Use the same constructed buckets twice, for the vertex and edge
window lengths L-1 and L. The program computes both thresholds itself. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelTables
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixLinkThreshold CleanSuffixBatch CleanSuffixRAMForest CleanSuffixRAMBucketMem
open CleanSuffixRAMLabelChoice
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def nodeSetup : List Arith :=
  [.imm 6 1,.bin .sub 30 23 6,.imm 27 0,.bin .add 26 28 6]
def edgeSetup : List Arith :=
  [.imm 6 0,.bin .add 29 22 6,.bin .add 30 23 6,
   .imm 27 0,.imm 6 1,.bin .add 26 28 6]
def nodeCode : Code := .seq (block (nodeSetup.map Arith.instr)) CleanSuffixRAMLabelLoop.code
def edgeCode : Code := .seq (block (edgeSetup.map Arith.instr)) CleanSuffixRAMLabelLoop.code
def code : Code := .seq CleanSuffixRAMBucketBuild.code (.seq nodeCode edgeCode)

structure Input (s : State w) (base heads next nodes edges M L : ℕ) : Prop where
  baseReg : regVal s 13=base
  headsReg : regVal s 24=heads
  nextReg : regVal s 25=next
  nodeTable : regVal s 29=nodes
  edgeTable : regVal s 22=edges
  maxLen : regVal s 28=M
  readLen : regVal s 23=L

theorem node_setup_runs (s : State w) (base heads next nodes edges M L : ℕ)
    (hr : Input s base heads next nodes edges M L) (hf : M+1<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (nodeSetup.map Arith.instr)) s t 9 ∧
      CleanSuffixRAMLabelBucket.Ready t base heads next nodes (L-1) 0 (M+1) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hL : L<2^w := hr.readLen ▸ (s.get 23).isLt
  have hLm : L-1<2^w := by omega
  have hs : Safe w nodeSetup (regVal s) := by
    simp [nodeSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hw,h0,hLm,hf,hr.readLen,hr.maxLen]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines nodeSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [nodeSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.headsReg,hr.nextReg,hr.nodeTable,hr.readLen,hr.maxLen]

theorem edge_setup_runs (s : State w) (base heads next nodes edges M L : ℕ)
    (hr : Input s base heads next nodes edges M L) (hf : M+1<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (edgeSetup.map Arith.instr)) s t 13 ∧
      CleanSuffixRAMLabelBucket.Ready t base heads next edges L 0 (M+1) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hL : L<2^w := hr.readLen ▸ (s.get 23).isLt
  have he : edges<2^w := hr.edgeTable ▸ (s.get 22).isLt
  have hs : Safe w edgeSetup (regVal s) := by
    simp [edgeSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hw,h0,hL,he,hf,hr.edgeTable,hr.readLen,hr.maxLen]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines edgeSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [edgeSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.headsReg,hr.nextReg,hr.edgeTable,hr.readLen,hr.maxLen]

def keep (r : Reg) : Prop :=
  r=13 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=28 ∨ r=29 ∨ r=31

theorem bucket_preserves (r : Reg) (hr : keep r) : preserves r CleanSuffixRAMBucketBuild.code := by
  rcases hr with h|h|h|h|h|h|h|h <;> subst r <;>
    simp [CleanSuffixRAMBucketBuild.code,CleanSuffixRAMBucketBuild.setup,
      CleanSuffixRAMBucketLoop.code,CleanSuffixRAMBucketStep.body,CleanSuffixRAMBucketStep.setup,
      CleanSuffixRAMBucketStep.writes,CleanSuffixRAMBucketStep.advance,
      CleanSuffixRAMFinishRead.fieldCode,CleanSuffixRAMFinishRead.fieldSetup,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      block,preserves,preservesInstr,Arith.instr]

theorem node_preserves (r : Reg) (hr : keep r) : preserves r nodeCode := by
  rcases hr with h|h|h|h|h|h|h|h <;> subst r <;>
    simp [nodeCode,nodeSetup,CleanSuffixRAMLabelLoop.code,CleanSuffixRAMLabelBucket.body,
      CleanSuffixRAMLabelBucket.readHead,CleanSuffixRAMLabelBucket.advance,
      CleanSuffixRAMLabelChain.code,CleanSuffixRAMLabelStep.body,
      CleanSuffixRAMLabelStep.finishCode,CleanSuffixRAMLabelStep.addresses,CleanSuffixRAMLabelStep.finish,
      CleanSuffixRAMLabelRead.code,CleanSuffixRAMLabelRead.decode,
      CleanSuffixRAMFinishRead.fieldCode,CleanSuffixRAMFinishRead.fieldSetup,
      CleanSuffixRAMLabelChoice.code,flags,choose,rootCode,selfCode,parentCode,
      block,preserves,preservesInstr,Arith.instr]

theorem input_frame (s t : State w) (base heads next nodes edges M L : ℕ)
    (hr : Input s base heads next nodes edges M L)
    (hf : ∀ r,keep r → regVal t r=regVal s r) :
    Input t base heads next nodes edges M L :=
  ⟨(hf 13 (by simp [keep])).trans hr.baseReg,
    (hf 24 (by simp [keep])).trans hr.headsReg,
    (hf 25 (by simp [keep])).trans hr.nextReg,
    (hf 29 (by simp [keep])).trans hr.nodeTable,
    (hf 22 (by simp [keep])).trans hr.edgeTable,
    (hf 28 (by simp [keep])).trans hr.maxLen,
    (hf 23 (by simp [keep])).trans hr.readLen⟩

theorem node_runs (s : State w) (base heads next nodes edges M L : ℕ)
    (F : LinkForest K) (hr : Input s base heads next nodes edges M L)
    (hroot : F.root.val=0) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w) (hl : nodes+K<2^w)
    (hfl : base+8*K≤ nodes ∨ nodes+K≤ base)
    (hhl : heads+M+1≤ nodes ∨ nodes+K≤ heads)
    (hnl : next+K≤ nodes ∨ nodes+K≤ next)
    (hm : ForestAt s base F) (hb : BucketsAt s heads next (buckets F.len M)) :
    ∃ t k,Runs nodeCode s t k ∧ k≤59*K+16*M+27 ∧
      Input t base heads next nodes edges M L ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧ (∀ v,LabelAt t nodes F (L-1) v) ∧
      (∀ x,Outside x nodes K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hK := F.root.isLt
  obtain ⟨u,hu,hur,hum,hub⟩ := node_setup_runs s base heads next nodes edges M L hr (by omega) (by omega)
  have hbu : BucketsAt u heads next (buckets F.len M) := by
    intro i hi
    rw [hum]
    exact hb i hi
  obtain ⟨t,k,ht,hk,_,htm,htb,htlabels,htf,htbits⟩ :=
    CleanSuffixRAMLabelLoop.all_runs u base heads next nodes (L-1) M F hur hroot hlen hf hh hn hl hfl hhl hnl
      (frame s u base F hm (fun i _=>congrFun hum _)) hbu
  have hrun : Runs nodeCode s t (1+9+k) := Runs.seq hu ht
  exact ⟨t,_,hrun,by omega,input_frame s t _ _ _ _ _ _ _ hr
    (fun r h=>congrArg Fin.val (run_frame hrun (node_preserves r h))),
    htm,htb,htlabels,fun x hx=>(htf x hx).trans (congrFun hum x),htbits.trans hub⟩

theorem edge_runs (s : State w) (base heads next nodes edges M L : ℕ)
    (F : LinkForest K) (hr : Input s base heads next nodes edges M L)
    (hroot : F.root.val=0) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w) (hl : edges+K<2^w)
    (hfl : base+8*K≤ edges ∨ edges+K≤ base)
    (hhl : heads+M+1≤ edges ∨ edges+K≤ heads)
    (hnl : next+K≤ edges ∨ edges+K≤ next)
    (hm : ForestAt s base F) (hb : BucketsAt s heads next (buckets F.len M)) :
    ∃ t k,Runs edgeCode s t k ∧ k≤59*K+16*M+31 ∧
      ForestAt t base F ∧ BucketsAt t heads next (buckets F.len M) ∧
      (∀ v,LabelAt t edges F L v) ∧
      (∀ x,Outside x edges K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hK := F.root.isLt
  obtain ⟨u,hu,hur,hum,hub⟩ := edge_setup_runs s base heads next nodes edges M L hr (by omega) (by omega)
  have hbu : BucketsAt u heads next (buckets F.len M) := by
    intro i hi
    rw [hum]
    exact hb i hi
  obtain ⟨t,k,ht,hk,_,htm,htb,htlabels,htf,htbits⟩ :=
    CleanSuffixRAMLabelLoop.all_runs u base heads next edges L M F hur hroot hlen hf hh hn hl hfl hhl hnl
      (frame s u base F hm (fun i _=>congrFun hum _)) hbu
  exact ⟨t,1+13+k,Runs.seq hu ht,by omega,htm,htb,htlabels,
    fun x hx=>(htf x hx).trans (congrFun hum x),htbits.trans hub⟩

#print axioms node_runs
#print axioms edge_runs
end AssemblyP1.CleanSuffixRAMLabelTables
