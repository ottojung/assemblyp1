import AssemblyP1.CleanSuffixRAMFinishClone

/-! Complete finishA refinement. The plan computed by the decision stage
is executed by the actual link/clone branches, not a supplied evaluator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMFinish
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixArrayStep
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMRows
open CleanSuffixRAMFinishDecision CleanSuffixRAMFinishPlan CleanSuffixRAMFinishClone
variable {N : ℕ} [NeZero N] {w : ℕ}

def simple : List Arith :=
  [.imm 6 0,.bin .add 22 15 6,.imm 4 0,.imm 9 1,.bin .add 15 15 9]
def simpleCode : Code := block (simple.map Arith.instr)
def test : List Arith := [.imm 6 1,.bin .eq 6 18 6]
def applyCode : Code := .branch 18
  (.seq (block (test.map Arith.instr))
    (.branch 6 (.seq linkCode simpleCode) CleanSuffixRAMFinishClone.code))
  simpleCode
def code : Code := .seq CleanSuffixRAMFinishDecision.code applyCode

omit [NeZero N] in
theorem simple_runs (s : CleanRAMMachine.State w) (cur : Fin N)
    (hfit : cur.val+1<2^w) (h15 : regVal s 15=cur.val) :
    ∃ t,Runs simpleCode s t 11 ∧ Exit t cur (cur.val+1) 0 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have hcur : cur.val<2^w := by omega
  have hs : Safe w simple (regVal s) := by
    simp [simple,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h1,h15,hcur,hfit]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines simple s hs
  refine ⟨t,ht,⟨?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [simple,calculate,Arith.result,Arith.update,Arith.dst,natEval,h15]

theorem test_runs (s : CleanRAMMachine.State w) (tag : ℕ)
    (hw : 2<2^w) (h18 : regVal s 18=tag) :
    ∃ t,Runs (block (test.map Arith.instr)) s t 5 ∧
      regVal t 6=(if tag=1 then 1 else 0) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg,r≠6 → regVal t r=regVal s r) := by
  have h1 : 1<2^w := by omega
  have hs : Safe w test (regVal s) := by
    simp [test,Safe,Arith.result,Arith.update,Arith.dst,natEval,h1,h18]
    split <;> omega
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines test s hs
  refine ⟨t,ht,?_,hm,hb,?_⟩
  · rw [hv]
    simp [test,calculate,Arith.result,Arith.update,Arith.dst,natEval,h18]
  · intro r hr
    rw [hv]
    simp [test,calculate,Arith.result,Arith.update,Arith.dst,hr]

set_option maxHeartbeats 1500000 in
theorem apply_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p cur clone : Fin N) (m : ℕ) (c : Fin 4) (pl : Plan N)
    (hfit : base+8*N<2^w) (hcl : clone.val=cur.val+1)
    (hm : MemFrame base a s.mem) (hplan : PlanAt s pl)
    (hclone : ∀ q len,pl=.clone q len → clone≠q ∧ len<2^w)
    (h0 : regVal s 0=p.val) (h1 : regVal s 1=c.val)
    (h13 : regVal s 13=base) (h15 : regVal s 15=cur.val)
    (h19 : regVal s 19=m+1) :
    let r := applyPlan a p cur clone cur.val c (m+1) pl
    ∃ t k,Runs applyCode s t k ∧ k≤30*r.2.2+241 ∧
      MemFrame base r.1 t.mem ∧ Exit t cur r.2.1 r.2.2 ∧
      (∀ x,¬ Region N base x → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hcur := cur.isLt
  have hcl' := clone.isLt
  cases pl with
  | noop =>
    obtain ⟨t,ht,htr,htm,htb⟩ := simple_runs s cur (by omega) h15
    have hz : (s.get 18).val=0 := hplan
    exact ⟨t,12,Runs.no hz ht,by simp [applyPlan],htm.symm ▸ hm,htr,fun x _=>congrFun htm x,htb⟩
  | link q =>
    have htag : regVal s 18=1 := hplan.1
    have h16 : regVal s 16=q.val := hplan.2
    obtain ⟨u,hu,hu6,hum,hub,huf⟩ := test_runs s 1 (by omega) htag
    obtain ⟨v,hv,hvm,hvf,hvb⟩ :=
      link_runs u base a cur q hfit (hum.symm ▸ hm)
        ((huf 13 (by decide)).trans h13) ((huf 15 (by decide)).trans h15)
        ((huf 16 (by decide)).trans h16)
    have hv15 : regVal v 15=cur.val :=
      (congrArg Fin.val (run_frame hv (link_preserves 15 (by decide) (by decide)))).trans
        ((huf 15 (by decide)).trans h15)
    obtain ⟨t,ht,htr,htm,htb⟩ := simple_runs v cur (by omega) hv15
    have hg : (s.get 18).val≠0 := by change regVal s 18≠0; rw [htag]; decide
    have huGo : (u.get 6).val≠0 := by change regVal u 6≠0; simp [hu6]
    have hrun : Runs applyCode s t 33 :=
      Runs.yes hg (Runs.seq hu (Runs.yes huGo (Runs.seq hv ht)))
    exact ⟨t,33,hrun,by simp [applyPlan],htm.symm ▸ hvm,htr,
      fun x hx=>(congrFun htm x).trans ((hvf x (outside_row cur x hx)).trans (congrFun hum x)),
      htb.trans (hvb.trans hub)⟩
  | clone q len =>
    have htag : regVal s 18=2 := hplan.1
    have h16 : regVal s 16=q.val := hplan.2.1
    have h17 : regVal s 17=len := hplan.2.2
    obtain ⟨hne,hlen⟩ := hclone q len rfl
    obtain ⟨u,hu,hu6,hum,hub,huf⟩ := test_runs s 2 (by omega) htag
    obtain ⟨t,k,ht,hk,htm,htr,htf,htb⟩ :=
      clone_branch_runs u base a p cur clone q c (m+1) len hfit hcl hne hlen (hum.symm ▸ hm)
        ((huf 0 (by decide)).trans h0) ((huf 1 (by decide)).trans h1)
        ((huf 13 (by decide)).trans h13) ((huf 15 (by decide)).trans h15)
        ((huf 16 (by decide)).trans h16) ((huf 17 (by decide)).trans h17)
        ((huf 19 (by decide)).trans h19)
    have hg : (s.get 18).val≠0 := by change regVal s 18≠0; rw [htag]; decide
    have huZero : (u.get 6).val=0 := by change regVal u 6=0; simpa using hu6
    exact ⟨t,1+(1+5+(1+k)),Runs.yes hg (Runs.seq hu (Runs.no huZero ht)),
      by dsimp [applyPlan]; omega,htm,htr,
      fun x hx=>(htf x hx).trans (congrFun hum x),htb.trans hub⟩

theorem plan_clone_info (a : Arr N) (p cur q : Fin N) (m len : ℕ) (c : Fin 4)
    (h : plan a p cur m c=.clone q len) :
    (a.get p).next c=some q ∧ len=(a.get p).len+1 := by
  unfold plan at h
  cases he : (a.get p).next c with
  | none => simp only [he] at h; split_ifs at h
  | some q' =>
    simp only [he,somePlan] at h
    (split_ifs at h; try contradiction)
    obtain ⟨rfl,rfl⟩ := Plan.clone.inj h
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem finish_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p cur clone : Fin N) (m : ℕ) (c : Fin 4)
    (hfit : base+8*N<2^w) (hcl : clone.val=cur.val+1)
    (hm : MemFrame base a s.mem)
    (hlens : ∀ v : Fin N,(a.get v).len+1<2^w)
    (hq : ∀ q,(a.get p).next c=some q → q≠clone)
    (h0 : regVal s 0=p.val) (h1 : regVal s 1=c.val)
    (h13 : regVal s 13=base) (h15 : regVal s 15=cur.val)
    (h19 : regVal s 19=m+1) (h10 : regVal s 10=8) (h11 : regVal s 11=2) :
    let r := finishA a p cur.val m cur clone c (m+1)
    ∃ t k,Runs code s t k ∧ k≤30*r.2.2+336 ∧
      MemFrame base r.1 t.mem ∧ Exit t cur r.2.1 r.2.2 ∧
      (∀ x,¬ Region N base x → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  rw [finish_plan]
  obtain ⟨u,j,hu,hj,hup,hum,hub⟩ :=
    plan_runs s base a p cur m c hfit hm hlens h0 h1 h13 h15 h19 h10 h11
  have hcl' : ∀ q len,plan a p cur m c=.clone q len → clone≠q ∧ len<2^w := by
    intro q len h
    obtain ⟨he,hl⟩ := plan_clone_info a p cur q m len c h
    exact ⟨(hq q he).symm,hl ▸ hlens p⟩
  have hr (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠9 ∧ r≠11 ∧ r≠16 ∧ r≠17 ∧ r≠18) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (decision_preserves r hr))
  obtain ⟨t,k,ht,hk,htm,htr,htf,htb⟩ :=
    apply_runs u base a p cur clone m c (plan a p cur m c) hfit hcl (hum.symm ▸ hm)
      hup hcl' ((hr 0 (by decide)).trans h0) ((hr 1 (by decide)).trans h1)
      ((hr 13 (by decide)).trans h13) ((hr 15 (by decide)).trans h15)
      ((hr 19 (by decide)).trans h19)
  exact ⟨t,1+j+k,Runs.seq hu ht,by omega,htm,htr,
    fun x hx=>(htf x hx).trans (congrFun hum x),htb.trans hub⟩

#print axioms apply_runs
#print axioms finish_runs
end AssemblyP1.CleanSuffixRAMFinish

