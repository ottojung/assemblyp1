import AssemblyP1.CleanRAMLargeTableSetup

/-! Spill the actual large-scan input registers, build the shared log table
using the five disjoint spill cells, and recover the input registers.
The table is built whether the large guard accepts or rejects. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeTable
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLargeScanInit
open CleanRAMLargeTableSetup CleanRAMSpill CleanRAMCopy
open CleanObservedGraph CleanSharedLogScan CleanGuardSuccess CleanCappedScore
variable {n L K : ℕ}

def regs : List Reg := staticRegs++[5,4]
def vals (d n L K arc p C E flag hmax : ℕ) : List ℕ :=
  [n,L,K,d+16,arc,p,C,E,n/3,flag,hmax]
def rebase : List Arith := [.imm 30 11,.bin .sub 31 31 30]
def rebaseCode : Code := block (rebase.map Arith.instr)
def code : Code := .seq (saveCode 0 regs)
  (.seq logSetupCode (.seq CleanRAMLogTable.buildCode
    (.seq rebaseCode (restoreCode 0 regs))))

set_option maxHeartbeats 1600000 in
theorem table_runs (s : State (width n L)) (d arc p C E flag hmax confidence : ℕ)
    (es : List (Arc L K)) (isRep : Arc L K → Bool) (accepted : Bool)
    (hL : 2≤L) (hn : L≤n)
    (hi : Inputs s d n L K arc p C E hmax) (h5 : regVal s 5=flag)
    (h13 : regVal s 13=sharedCap L n confidence (capForLarge n confidence es isRep accepted))
    (hf : d+16+max 2 (sharedCap L n confidence (capForLarge n confidence es isRep accepted))+1<2^width n L) :
    let cap := sharedCap L n confidence (capForLarge n confidence es isRep accepted)
    ∃ u k,Runs code s u k ∧ k≤(6*513*(workK+6))*n*L+200 ∧
      Inputs u d n L K arc p C E hmax ∧ regVal u 5=flag ∧
      (∀ j ≤ max 2 cap,u.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) ∧
      (∀ x : Word (width n L),Outside x d (16+max 2 cap+1) → u.mem x=s.mem x) ∧
      u.bits=s.bits := by
  dsimp only
  let cap := sharedCap L n confidence (capForLarge n confidence es isRep accepted)
  have hcap : 2≤cap := hL.trans ((Nat.le_add_right L _).trans (nearCap_le L n confidence _))
  have hmaxeq : max 2 cap=cap := max_eq_right hcap
  have hv : RegValues s regs (vals d n L K arc p C E flag hmax) := by
    change [regVal s 0,regVal s 1,regVal s 2,regVal s 3,regVal s 16,regVal s 14,
      regVal s 27,regVal s 28,regVal s 17,regVal s 5,regVal s 4]=_
    rw [hi.nReg,hi.LReg,hi.KReg,hi.logsReg,hi.arcReg,hi.payloadReg,hi.capacityReg,
      hi.edgeReg,hi.trainReg,h5,hi.capReg]
    rfl
  obtain ⟨a,ha,ham,haf,hab,har⟩ :=
    store_runs s d 0 regs (vals d n L K arc p C E flag hmax) hi.base
      (by simp [regs,staticRegs]; omega) (by decide) hv
  obtain ⟨b,hb,hb25,hb26,hb17,hb18,hb31,hbm,hbb⟩ :=
    log_setup_runs a d n L cap ((har 0 (by decide)).trans hi.nReg)
      ((har 1 (by decide)).trans hi.LReg) ((har 13 (by decide)).trans h13)
      ((har 3 (by decide)).trans hi.logsReg) ((har 31 (by decide)).trans hi.base) (by omega)
  obtain ⟨c,j,hc,hj,hclog,hcf,hcb⟩ :=
    CleanRAMLogTable.shared_build_runs n confidence (d+16) (d+11) es isRep accepted b hL hn
      hb25 hb26 (by rw [hmaxeq]; exact hb17) hb18 hb31 (by omega) (by omega) (Or.inr (by omega))
  have hc31 : regVal c 31=d+11 := (congrArg Fin.val (run_frame hc table_preserves31)).trans hb31
  have hs : Safe (width n L) rebase (regVal c) := by
    simp [rebase,Safe,Arith.result,Arith.update,Arith.dst,natEval,hc31,show 11<2^width n L by omega]
    omega
  obtain ⟨e,he,hev,hem,heb⟩ := block_refines rebase c hs
  have he31 : regVal e 31=d := by rw [hev]; simp [rebase,calculate,Arith.result,Arith.update,Arith.dst,natEval,hc31]
  have hei : ValuesAt e d 0 (vals d n L K arc p C E flag hmax) := by
    apply values_frame a e d 0 _ ham
    intro i hidx
    simp [vals] at hidx
    rw [hem,hcf _ ?_ ?_,hbm]
    · left
      rw [encode_exact _ _ (by omega)]
      omega
    · left
      rw [encode_exact _ _ (by omega)]
      omega
  have hfit : ∀ v∈vals d n L K arc p C E flag hmax,v<2^width n L := by
    rw [←hv]
    intro v hv'
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv'
    exact (s.get r).isLt
  obtain ⟨u,hu,hur,hum,hub,huf⟩ :=
    load_runs e d 0 regs (vals d n L K arc p C E flag hmax) he31
      (by simp [regs,staticRegs]; omega) (by decide) (by decide) (by rfl) hfit hei
  change [regVal u 0,regVal u 1,regVal u 2,regVal u 3,regVal u 16,regVal u 14,
    regVal u 27,regVal u 28,regVal u 17,regVal u 5,regVal u 4]=_ at hur
  simp only [vals,List.cons.injEq,and_true] at hur
  refine ⟨u,1+89+(1+13+(1+j+(1+5+89))),Runs.seq ha (Runs.seq hb (Runs.seq hc (Runs.seq he hu))),
    by omega,⟨(huf 31 (by decide) (by decide)).trans he31,hur.1,hur.2.1,hur.2.2.1,
      hur.2.2.2.1,hur.2.2.2.2.1,hur.2.2.2.2.2.1,hur.2.2.2.2.2.2.1,hur.2.2.2.2.2.2.2.1,
      hur.2.2.2.2.2.2.2.2.1,hur.2.2.2.2.2.2.2.2.2.2⟩,
    hur.2.2.2.2.2.2.2.2.2.1,?_,?_,hub.trans (heb.trans (hcb.trans (hbb.trans hab)))⟩
  · intro i hidx
    rw [hum,hem]
    exact hclog i hidx
  · intro x hx
    rw [hum,hem,hcf x (by unfold Outside at *; omega) (by unfold Outside at *; omega),hbm]
    apply haf
    unfold Outside at *
    simp [regs,staticRegs]
    omega

#print axioms table_runs
end AssemblyP1.CleanRAMLargeTable
