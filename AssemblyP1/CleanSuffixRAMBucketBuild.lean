import AssemblyP1.CleanSuffixRAMBucketLoop

/-! Construct counting buckets from arbitrary memory. Only the head
array must be cleared: each live state's next word is overwritten. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBucketBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixBatch
open CleanSuffixRAMBucketMem CleanSuffixRAMBucketStep CleanSuffixRAMBucketLoop
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def setup : List Arith :=
  [.imm 6 0,.bin .add 1 24 6,.imm 27 0,.imm 6 1,.bin .add 2 28 6]
def code : Code := .seq (block (setup.map Arith.instr))
  (.seq CleanRAMOutput.fillCode CleanSuffixRAMBucketLoop.code)

structure Input (s : State w) (base heads next M K : ℕ) : Prop where
  baseReg : regVal s 13=base
  headsReg : regVal s 24=heads
  nextReg : regVal s 25=next
  count : regVal s 26=K
  maxLen : regVal s 28=M

theorem setup_runs (s : State w) (base heads next M K : ℕ)
    (hr : Input s base heads next M K) (hh : heads+M+1<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 11 ∧
      Ready t base heads next 0 K ∧ regVal t 1=heads ∧ regVal t 2=M+1 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hhead : heads<2^w := by omega
  have hm : M+1<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.headsReg,hr.maxLen,h0,hw,hhead,hm]
  obtain ⟨t,ht,hv,hm',hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,?_,?_,hm',hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.headsReg,hr.nextReg,hr.count,hr.maxLen]

theorem build_runs (s : State w) (base heads next M : ℕ) (F : LinkForest K)
    (hr : Input s base heads next M K) (hm : ForestAt s base F)
    (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K<2^w) (hh : heads+M+1<2^w) (hn : next+K<2^w)
    (hsep : heads+M+1≤ next ∨ next+K≤ heads)
    (hsh : base+8*K≤ heads ∨ heads+M+1≤ base)
    (hsn : base+8*K≤ next ∨ next+K≤ base) :
    ∃ t,Runs code s t (38*K+8*M+29) ∧
      Ready t base heads next K 0 ∧ ForestAt t base F ∧
      BucketsAt t heads next (buckets F.len M) ∧
      (∀ x,Outside x heads (M+1) → Outside x next K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hK : 0<K := by have := F.root.isLt; omega
  obtain ⟨u,hu,hur,hu1,hu2,hum,hub⟩ := setup_runs s base heads next M K hr hh (by omega)
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨z,hz,hzero,hzf,hzb⟩ := CleanRAMOutput.fill_loop_runs v heads (M+1)
    (CleanRAMOutput.fill_init u heads _ (by omega) hu1 hu2) (by omega)
  have hzrun : Runs CleanRAMOutput.fillCode u z (8*(M+1)+7) := by
    have h := Runs.seq (block_runs CleanRAMOutput.fillInit u) hz
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show ∀ c : ℕ,1+5+(8*c+1)=8*c+7 by omega] using h
  have hreg (r : Reg) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) :
      regVal z r=regVal u r :=
    congrArg Fin.val (run_frame hzrun (CleanSuffixRAMInit.fill_preserves r h1 h2 h3 h4))
  have hzr : Ready z base heads next 0 K :=
    ⟨(hreg 13 (by decide) (by decide) (by decide) (by decide)).trans hur.baseReg,
      (hreg 24 (by decide) (by decide) (by decide) (by decide)).trans hur.headsReg,
      (hreg 25 (by decide) (by decide) (by decide) (by decide)).trans hur.nextReg,
      (hreg 27 (by decide) (by decide) (by decide) (by decide)).trans hur.current,
      (hreg 26 (by decide) (by decide) (by decide) (by decide)).trans hur.count⟩
  have hzm : ForestAt z base F := by
    apply frame s z base F hm
    intro i hi
    rw [hzf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
    change u.mem (encode w (base+i))=_
    rw [hum]
  have hzbuckets : BucketsAt z heads next (Array.replicate (M+1) ([] : List (Fin K))) :=
    init_at z heads next M hzero
  obtain ⟨t,ht,htr,htm,htb,htf,htbits⟩ :=
    all_runs z base heads next M F hzr hzm hlen hzbuckets hf hh hn hsep hsh hsn
  have hrun := Runs.seq hu (Runs.seq hzrun ht)
  refine ⟨t,?_,htr,htm,htb,?_,htbits.trans (hzb.trans hub)⟩
  · have he : 1+11+(1+(8*(M+1)+7)+(38*K+1))=38*K+8*M+29 := by omega
    rw [←he]
    exact hrun
  · intro x hx hy
    rw [htf _ hx hy,hzf _ hx]
    exact congrFun hum x

#print axioms build_runs
end AssemblyP1.CleanSuffixRAMBucketBuild
