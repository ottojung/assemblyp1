import AssemblyP1.CleanRAMNearScoreSetup
import AssemblyP1.CleanRAMPassesPairs
import AssemblyP1.CleanRAMPreparedFrame

/-! The preparation routine supplies its array counts and pointers in
registers. Store the score descriptor, then reuse registers 16--19
for the representative filter. This is fixed code, not an abstract
initialization of the evaluator's state. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearEntry
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMNearScoreSetup
open CleanRAMCopy (Outside)

-- 20=representative count, 21=training size, 22=representative base.
-- 23=anchor flag is already computed by preparation. 12=height.
def filterSetup : List Instr :=
  [.mov 16 22,.mov 17 20,.mov 18 21,.mov 19 12,.mov 28 12]
def code : Code := .seq storeCode (block filterSetup)

theorem entry_runs {w : ℕ} (s : State w)
    (spill count cur logs m h src dst repBase repCount training : ℕ)
    (h31 : regVal s 31=spill) (hspill : spill+9<2^w)
    (h0 : regVal s 0=count) (h1 : regVal s 1=cur)
    (h2 : regVal s 2=logs) (h11 : regVal s 11=m)
    (h12 : regVal s 12=h) (h17 : regVal s 17=src)
    (h18 : regVal s 18=dst) (h20 : regVal s 20=repCount)
    (h21 : regVal s 21=training) (h22 : regVal s 22=repBase) :
    ∃ t,Runs code s t 69 ∧
      ConfigMem t spill count cur logs m h src dst ∧
      CleanRAMPassesPairs.Inputs t repBase repCount training h ∧
      regVal t 28=h ∧ regVal t 31=spill ∧
      (∀ a : Word w,a.val<spill+2 ∨ spill+9≤a.val → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧
      (∀ r : Reg,r≠30 → r≠16 → r≠17 → r≠18 → r≠19 → r≠28 →
        t.get r=s.get r) := by
  obtain ⟨u,hu,hcfg,hm,hbits,hr⟩ :=
    store_runs s spill count cur logs m h src dst h31 hspill h0 h1 h2 h11 h12 h17 h18
  let t := execBlock filterSetup u
  have ht : Runs (block filterSetup) u t 11 := block_runs filterSetup u
  have hmem : t.mem=u.mem := rfl
  have hbit : t.bits=u.bits := rfl
  have hv (r : Reg) (hne : r≠30) : regVal u r=regVal s r :=
    congrArg Fin.val (hr r hne)
  have h16 : regVal t 16=repBase := by
    simpa [t,filterSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using (hv 22 (by decide)).trans h22
  have h17' : regVal t 17=repCount := by
    simpa [t,filterSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using (hv 20 (by decide)).trans h20
  have h18' : regVal t 18=training := by
    simpa [t,filterSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using (hv 21 (by decide)).trans h21
  have h19 : regVal t 19=h := by
    simpa [t,filterSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using (hv 12 (by decide)).trans h12
  have h28 : regVal t 28=h := by
    simpa [t,filterSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update] using (hv 12 (by decide)).trans h12
  have hf (r : Reg) (a : r≠16) (b : r≠17) (c : r≠18) (d : r≠19) (e : r≠28) :
      t.get r=u.get r :=
    run_frame ht (by simp [filterSetup,block,preserves,preservesInstr,a,b,c,d,e])
  refine ⟨t,Runs.seq hu ht,?_,⟨h16,h17',h18',h19⟩,h28,?_,?_,hbit.trans hbits,?_⟩
  · intro i
    rw [hmem]
    exact hcfg i
  · exact (congrArg Fin.val (hf 31 (by decide) (by decide) (by decide) (by decide) (by decide))).trans ((hv 31 (by decide)).trans h31)
  · intro a ha
    rw [hmem]
    exact hm a ha
  · intro r h30 a b c d e
    exact (hf r a b c d e).trans (hr r h30)

#print axioms entry_runs

/-- The actual evaluation tail consists of the descriptor store and
register setup followed by the existing prepared evaluator. The
remaining preparation routine must establish its initial register and
array conditions. -/
def tailCode : Code := .seq code CleanRAMPreparedEval.code

theorem tail_runs {w : ℕ} (s : State w)
    (spill count cur logs m h src dst repBase repCount training L C : ℕ)
    (P : State w → Prop) (hL : 2≤L)
    (h31 : regVal s 31=spill) (hspill : spill+9<2^w)
    (h0 : regVal s 0=count) (h1 : regVal s 1=cur)
    (h2 : regVal s 2=logs) (h11 : regVal s 11=m)
    (h12 : regVal s 12=h) (h17 : regVal s 17=src)
    (h18 : regVal s 18=dst) (h20 : regVal s 20=repCount)
    (h21 : regVal s 21=training) (h22 : regVal s 22=repBase)
    (hbody : ∀ u : State w,
      ConfigMem u spill count cur logs m h src dst →
      CleanRAMPassesPairs.Inputs u repBase repCount training h →
      regVal u 28=h → regVal u 31=spill →
      (∀ a : Word w,a.val<spill+2 ∨ spill+9≤a.val → u.mem a=s.mem a) →
      u.bits=s.bits →
      (∀ r : Reg,r≠30 → r≠16 → r≠17 → r≠18 → r≠19 → r≠28 →
        u.get r=s.get r) →
      ∃ v k,Runs CleanRAMPreparedEval.code u v k ∧ P v ∧
        (∀ a : Word w,Outside a spill 2 → Outside a dst C → v.mem a=u.mem a) ∧
        v.bits=u.bits ∧ k≤400*L) :
    ∃ v k,Runs tailCode s v k ∧ P v ∧
      (∀ a : Word w,Outside a spill 9 → Outside a dst C → v.mem a=s.mem a) ∧
      v.bits=s.bits ∧ regVal v 31=spill ∧ k≤435*L := by
  obtain ⟨u,hu,hcfg,hi,h28,h31',hm,hbits,hr⟩ :=
    entry_runs s spill count cur logs m h src dst repBase repCount training
      h31 hspill h0 h1 h2 h11 h12 h17 h18 h20 h21 h22
  obtain ⟨v,k,hv,hP,hframe,hvb,hk⟩ := hbody u hcfg hi h28 h31' hm hbits hr
  refine ⟨v,1+69+k,Runs.seq hu hv,hP,?_,hvb.trans hbits,?_,by omega⟩
  · intro a ha hd
    exact (hframe a (by unfold Outside at *; omega) hd).trans
      (hm a (by unfold Outside at ha; omega))
  · exact (congrArg Fin.val (run_frame hv CleanRAMPreparedFrame.spill_base_preserved)).trans h31'

#print axioms tail_runs
end AssemblyP1.CleanRAMNearEntry
