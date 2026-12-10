import AssemblyP1.CleanSuffixRAMFinishDecision

/-! The complete decision stage starts from the stop state and symbol
returned by the missing-transition walk; no caller-supplied plan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMFinishPlan
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMFinishRead
open CleanSuffixRAMFinishDecision
variable {N : ℕ} [NeZero N] {w : ℕ}

theorem read_preserves (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠7) :
    preserves r (block readRow) := by
  simp [readRow,rAddr,rP,rStride,rBase,rTmp,rC,rTwo,rTmp2,
    block,preserves,preservesInstr,hr.1,hr.2.1,hr.2.2]

theorem decision_preserves (r : Reg)
    (hr : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠9 ∧ r≠11 ∧ r≠16 ∧ r≠17 ∧ r≠18) :
    preserves r CleanSuffixRAMFinishDecision.code := by
  refine ⟨read_preserves r ⟨hr.1,hr.2.1,hr.2.2.1⟩,
    ⟨some_preserves r ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,
      hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.1⟩,?_⟩,?_⟩
  · simp [someDecision,flags,choose,rootCode,linkTag,cloneTag,
      block,preserves,preservesInstr,Arith.instr,hr.2.1,hr.2.2.1,hr.2.2.2.1,
      hr.2.2.2.2.1,hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2]
  · simp [absentDecision,rootCode,preserves,preservesInstr,
      hr.2.2.2.2.2.2.1,hr.2.2.2.2.2.2.2.2]

theorem plan_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p cur : Fin N) (m : ℕ) (c : Fin 4)
    (hfit : base+8*N<2^w) (hm : MemFrame base a s.mem)
    (hlens : ∀ v : Fin N,(a.get v).len+1<2^w)
    (h0 : regVal s 0=p.val) (h1 : regVal s 1=c.val)
    (h13 : regVal s 13=base) (h15 : regVal s 15=cur.val)
    (h19 : regVal s 19=m+1) (h10 : regVal s 10=8) (h11 : regVal s 11=2) :
    ∃ t k,Runs CleanSuffixRAMFinishDecision.code s t k ∧ k≤94 ∧
      PlanAt t (plan a p cur m c) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hp := p.isLt
  let u := execBlock readRow s
  have hu : Runs (block readRow) s u 11 := block_runs _ _
  obtain ⟨_,_,hu6,hum,hu0,_,hu13,_,_,_,_,_,_,_,_,_⟩ :=
    readRow_spec s base a p c (by exact hfit.le) hm h0 h1 h13 h10 h11
  change regVal u 6=optVal ((a.get p).next c) at hu6
  have hu15 : regVal u 15=cur.val :=
    (congrArg Fin.val (run_frame hu (read_preserves 15 (by decide)))).trans h15
  have hu19 : regVal u 19=m+1 :=
    (congrArg Fin.val (run_frame hu (read_preserves 19 (by decide)))).trans h19
  cases he : (a.get p).next c with
  | none =>
    have hz : (u.get 6).val=0 := by change regVal u 6=0; rw [hu6,he]; rfl
    obtain ⟨t,k,ht,hk,hp',htm,htb⟩ := absent_runs u p (by omega) hu0
    exact ⟨t,1+11+(1+k),Runs.seq hu (Runs.no hz ht),by omega,
      by simpa [plan,he] using hp',htm.trans hum,htb⟩
  | some q =>
    have hu6' : regVal u 6=q.val+1 := by rw [hu6,he]; rfl
    have hg : (u.get 6).val≠0 := by change regVal u 6≠0; rw [hu6']; omega
    have hmem : MemFrame base a u.mem := hum.symm ▸ hm
    obtain ⟨v,hv,hvd,hvm,hvb⟩ :=
      some_runs u base a p q hfit hmem (hlens p) (by have := hlens q; omega)
        (by have := hlens (a.get q).link; omega) hu0 hu6' hu13
    have hv15 : regVal v 15=cur.val :=
      (congrArg Fin.val (run_frame hv (some_preserves 15 (by decide)))).trans hu15
    have hv19 : regVal v 19=m+1 :=
      (congrArg Fin.val (run_frame hv (some_preserves 19 (by decide)))).trans hu19
    obtain ⟨t,k,ht,hk,hp',htm,htb⟩ :=
      some_decision_runs v a p q cur m (by omega) hvd hv15 hv19
    refine ⟨t,1+11+(1+(1+65+k)),Runs.seq hu (Runs.yes hg (Runs.seq hv ht)),by omega,
      ?_,htm.trans (hvm.trans hum),htb.trans hvb⟩
    simpa [plan,he] using hp'

#print axioms plan_runs
end AssemblyP1.CleanSuffixRAMFinishPlan

