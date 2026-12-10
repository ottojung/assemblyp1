import AssemblyP1.CleanRAMLargeEvaluate
import AssemblyP1.CleanRAMSpill

/-! Reconstruct evaluation pointers from the actual vector layout.
The four-word outer descriptor carries the sample size, read length,
vertex count and shared log-table base across vector materialization. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeEvalSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMSpill CleanRAMLargeVectorInit
variable {w : ℕ}

def descRegs : List Reg := [0,1,2,3]
def Descriptor (s : State w) (d n L K logs : ℕ) : Prop :=
  s.mem (encode w d)=encode w n ∧
  s.mem (encode w (d+1))=encode w L ∧
  s.mem (encode w (d+2))=encode w K ∧
  s.mem (encode w (d+3))=encode w logs

def descCode : Code := .seq (.prim (.mov 31 24)) (restoreCode 0 descRegs)

theorem descriptor_runs (s : State w) (d n L K logs : ℕ)
    (h24 : regVal s 24=d) (hf : d+4<2^w)
    (hn : n<2^w) (hL : L<2^w) (hK : K<2^w) (hl : logs<2^w)
    (hm : Descriptor s d n L K logs) :
    ∃ t,Runs descCode s t 35 ∧
      regVal t 0=n ∧ regVal t 1=L ∧ regVal t 2=K ∧ regVal t 3=logs ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r,r∉[(0 : Reg),1,2,3,30,31] → regVal t r=regVal s r) := by
  let u := (Instr.mov 31 24).exec s
  have hu : regVal u 31=d := by change regVal s 24=d; exact h24
  obtain ⟨t,ht,hvals,htm,htb,hreg⟩ := restore_runs u d 0 descRegs hu
    (by simpa [descRegs] using hf) (by decide) (by decide)
  have h0 := congrArg Fin.val (hvals ⟨0,by decide⟩)
  have h1 := congrArg Fin.val (hvals ⟨1,by decide⟩)
  have h2 := congrArg Fin.val (hvals ⟨2,by decide⟩)
  have h3 := congrArg Fin.val (hvals ⟨3,by decide⟩)
  change regVal t 0=(s.mem (encode w d)).val at h0
  change regVal t 1=(s.mem (encode w (d+1))).val at h1
  change regVal t 2=(s.mem (encode w (d+2))).val at h2
  change regVal t 3=(s.mem (encode w (d+3))).val at h3
  rw [hm.1,encode_exact _ _ hn] at h0
  rw [hm.2.1,encode_exact _ _ hL] at h1
  rw [hm.2.2.1,encode_exact _ _ hK] at h2
  rw [hm.2.2.2,encode_exact _ _ hl] at h3
  refine ⟨t,Runs.seq (Runs.prim _ _) ht,h0,h1,h2,h3,htm,htb,?_⟩
  intro r hr
  have he : r≠30 ∧ r≠31 ∧ r∉descRegs := by
    simp only [descRegs,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr ⊢
    tauto
  exact (congrArg Fin.val (hreg r he.1 he.2.2)).trans (by change ((s.put 31 (s.get 24)).get r).val=regVal s r; rw [get_put_other _ _ _ _ he.2.1]; rfl)

def setup : List Arith :=
  [.imm 7 2,.bin .mul 5 27 7,.bin .add 5 14 5,.imm 7 1,.bin .add 5 5 7,
   .imm 7 3,.bin .mul 29 28 7,.bin .add 29 5 29,
   .imm 7 2,.bin .mul 26 28 7,.bin .add 26 29 26,
   .bin .mul 6 28 7,.bin .add 6 26 6,.imm 7 1,.bin .add 6 6 7,
   .imm 7 0,.bin .add 4 28 7,.bin .add 25 28 7,.bin .add 27 21 7,
   .bin .add 28 17 7,.bin .add 16 2 7,.bin .add 17 0 7,
   .bin .add 24 1 7,.bin .add 30 3 7,
   .imm 7 2,.bin .mul 31 28 7,.bin .sub 31 17 31,
   .imm 10 1,.imm 11 2,.imm 12 3]

def setupCode : Code := block (setup.map Arith.instr)
def code : Code := .seq descCode setupCode

structure Ready (s : State w) (p C E R n L K logs m : ℕ) : Prop where
  balance : CleanBalanceScanRAM.Ready s (endAddr p C E) (edgeBase p C) E
  vertices : regVal s 16=K
  samples : regVal s 17=n
  lengthReg : regVal s 24=L
  edges : regVal s 25=E
  repBaseReg : regVal s 26=repBase p C E
  reps : regVal s 27=R
  train : regVal s 28=m
  holdBaseReg : regVal s 29=holdBase p C E
  logBaseReg : regVal s 30=logs
  holdCount : regVal s 31=n-2*m

set_option maxHeartbeats 1200000 in
theorem setup_runs (s : State w) (p C E R n L K logs m : ℕ)
    (h0 : regVal s 0=n) (h1 : regVal s 1=L) (h2 : regVal s 2=K) (h3 : regVal s 3=logs)
    (h14 : regVal s 14=p) (h27 : regVal s 27=C) (h28 : regVal s 28=E)
    (h21 : regVal s 21=R) (h17 : regVal s 17=m)
    (hw : 3<2^w) (hf : endAddr p C E<2^w) (hm : 2*m≤n) :
    ∃ t,Runs setupCode s t 61 ∧ Ready t p C E R n L K logs m ∧
      regVal t 18=regVal s 18 ∧ regVal t 22=regVal s 22 ∧ regVal t 23=regVal s 23 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hn : n<2^w := h0 ▸ (s.get 0).isLt
  have hL : L<2^w := h1 ▸ (s.get 1).isLt
  have hK : K<2^w := h2 ▸ (s.get 2).isLt
  have hl : logs<2^w := h3 ▸ (s.get 3).isLt
  have hR : R<2^w := h21 ▸ (s.get 21).isLt
  have hfit : p+C*2+1+E*3+E*2+E*2+1<2^w := by
    unfold endAddr repBase holdBase edgeBase at hf
    omega
  have hw0 : w≠0 := by intro he; subst w; norm_num at hw
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      h0,h1,h2,h3,h14,h27,h28,h21,h17]
    repeat' apply And.intro
    all_goals first | exact hw0 | omega
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,?_,?_,htm,htb⟩
  · constructor
    · constructor <;> change regVal t _ = _ <;> rw [htr] <;>
        simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
          h0,h1,h2,h3,h14,h27,h28,h21,h17,edgeBase,holdBase,repBase,endAddr,
          CleanBalanceScanRAM.rRem,CleanBalanceScanRAM.rPtr,CleanBalanceScanRAM.rBase,
          CleanBalanceScanRAM.rOne,CleanBalanceScanRAM.rTwo,CleanBalanceScanRAM.rThree,Nat.mul_comm]
    all_goals (rw [htr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
        h0,h1,h2,h3,h14,h27,h28,h21,h17,edgeBase,holdBase,repBase,Nat.mul_comm])
  all_goals (rw [htr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval])

#print axioms descriptor_runs
#print axioms setup_runs
end AssemblyP1.CleanRAMLargeEvalSetup
