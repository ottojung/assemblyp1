import AssemblyP1.CleanSuffixRAMFinishRead
import AssemblyP1.CleanSuffixArrayStep

/-! Fixed branch decision for finishA. The plan is proof-only; the
machine keeps a tag in register 18 and a target/length in 16/17. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMFinishDecision
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk CleanSuffixArrayStep
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMFinishRead
variable {N : ℕ} [NeZero N] {w : ℕ}

inductive Plan (N : ℕ)
  | noop
  | link (q : Fin N)
  | clone (q : Fin N) (len : ℕ)

def somePlan (a : Arr N) (p q cur : Fin N) (m : ℕ) : Plan N :=
  if q=cur then .link 0
  else if (a.get p).len+1=(a.get q).len then .link q
  else if (a.get (a.get q).link).len < (a.get p).len+1 then
    if (a.get p).len+1 < m+1 then .clone q ((a.get p).len+1) else .link q
  else .link q

def plan (a : Arr N) (p cur : Fin N) (m : ℕ) (c : Fin 4) : Plan N :=
  match (a.get p).next c with
  | none => if p=0 then .link 0 else .noop
  | some q => somePlan a p q cur m

def applyPlan (a : Arr N) (p cur clone : Fin N) (n : ℕ) (c : Fin 4)
    (f : ℕ) : Plan N → Arr N×ℕ×ℕ
  | .noop => (a,n+1,0)
  | .link q => (setLinkA a cur q,n+1,0)
  | .clone q len =>
    let b := cloneA a clone q len
    let r := redirectA b clone q c f p
    (setLinkA (setLinkA r.1 q clone) cur clone,n+2,r.2.2)

theorem finish_plan (a : Arr N) (p : Fin N) (n m : ℕ) (cur clone : Fin N)
    (c : Fin 4) (f : ℕ) :
    finishA a p n m cur clone c f=applyPlan a p cur clone n c f (plan a p cur m c) := by
  unfold finishA plan
  cases (a.get p).next c <;> simp only [somePlan]
  all_goals split_ifs <;> rfl

def PlanAt (s : CleanRAMMachine.State w) : Plan N → Prop
  | .noop => regVal s 18=0
  | .link q => regVal s 18=1 ∧ regVal s 16=q.val
  | .clone q len => regVal s 18=2 ∧ regVal s 16=q.val ∧ regVal s 17=len

def flags : List Arith :=
  [.bin .eq 6 16 15,.bin .eq 7 17 8,.bin .lt 8 11 17,.bin .lt 9 17 19]
def rootCode : Code := .seq (.prim (.imm 16 0)) (.prim (.imm 18 1))
def linkTag : Code := .prim (.imm 18 1)
def cloneTag : Code := .prim (.imm 18 2)
def choose : Code :=
  .branch 6 rootCode (.branch 7 linkTag (.branch 8 (.branch 9 cloneTag linkTag) linkTag))
def someDecision : Code := .seq (block (flags.map Arith.instr)) choose
def absentDecision : Code := .branch 0 (.prim (.imm 18 0)) rootCode
def code : Code := .seq (block readRow) (.branch 6 (.seq someCode someDecision) absentDecision)

omit [NeZero N] in
theorem flags_runs (s : CleanRAMMachine.State w) (a : Arr N) (p q cur : Fin N) (m : ℕ)
    (hw : 2<2^w) (hd : SomeData s a p q) (h15 : regVal s 15=cur.val)
    (h19 : regVal s 19=m+1) :
    ∃ t,Runs (block (flags.map Arith.instr)) s t 9 ∧
      regVal t 6=(if q=cur then 1 else 0) ∧
      regVal t 7=(if (a.get p).len+1=(a.get q).len then 1 else 0) ∧
      regVal t 8=(if (a.get (a.get q).link).len < (a.get p).len+1 then 1 else 0) ∧
      regVal t 9=(if (a.get p).len+1 < m+1 then 1 else 0) ∧
      regVal t 16=q.val ∧ regVal t 17=(a.get p).len+1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have he : q.val=cur.val ↔ q=cur := Fin.ext_iff.symm
  have hsafe : Safe w flags (regVal s) := by
    simp [flags,Safe,Arith.result,Arith.update,Arith.dst,natEval,hd.target,hd.newLen,
      hd.qLen,hd.linkLen,h15,h19]
    all_goals split_ifs <;> omega
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines flags s hsafe
  have h16 : regVal t 16=q.val := by rw [hv]; simp [flags,calculate,Arith.update,Arith.dst,hd.target]
  have h17 : regVal t 17=(a.get p).len+1 := by rw [hv]; simp [flags,calculate,Arith.update,Arith.dst,hd.newLen]
  refine ⟨t,ht,?_,?_,?_,?_,h16,h17,hm,hb⟩
  all_goals rw [hv]; simp [flags,calculate,Arith.result,Arith.update,Arith.dst,natEval,
    hd.target,hd.newLen,hd.qLen,hd.linkLen,h15,h19,he]

theorem root_runs (s : CleanRAMMachine.State w) (hw : 1<2^w) :
    ∃ t,Runs rootCode s t 3 ∧ PlanAt t (.link (0 : Fin N)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 16 0).exec s
  let t := (Instr.imm 18 1).exec u
  have h18 : regVal t 18=1 := by simp [t,Instr.exec,encode_exact _ _ hw]
  have h16 : regVal t 16=0 := by simp [t,u,Instr.exec,at_put_other,encode_exact _ _ (by omega : 0<2^w)]
  exact ⟨t,Runs.seq (Runs.prim _ _) (Runs.prim _ _),⟨h18,h16⟩,rfl,rfl⟩

omit [NeZero N] in
theorem linkTag_runs (s : CleanRAMMachine.State w) (q : Fin N)
    (hw : 1<2^w) (h16 : regVal s 16=q.val) :
    ∃ t,Runs linkTag s t 1 ∧ PlanAt t (.link q) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := (Instr.imm 18 1).exec s
  exact ⟨t,Runs.prim _ _,⟨by simp [t,Instr.exec,encode_exact _ _ hw],
    by simpa [t,Instr.exec,at_put_other] using h16⟩,rfl,rfl⟩

omit [NeZero N] in
theorem cloneTag_runs (s : CleanRAMMachine.State w) (q : Fin N) (len : ℕ)
    (hw : 2<2^w) (h16 : regVal s 16=q.val) (h17 : regVal s 17=len) :
    ∃ t,Runs cloneTag s t 1 ∧ PlanAt t (.clone q len) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := (Instr.imm 18 2).exec s
  exact ⟨t,Runs.prim _ _,⟨by simp [t,Instr.exec,encode_exact _ _ hw],
    by simpa [t,Instr.exec,at_put_other] using h16,
    by simpa [t,Instr.exec,at_put_other] using h17⟩,rfl,rfl⟩

theorem choose_runs (s : CleanRAMMachine.State w) (a : Arr N) (p q cur : Fin N) (m : ℕ)
    (hw : 2<2^w)
    (h6 : regVal s 6=(if q=cur then 1 else 0))
    (h7 : regVal s 7=(if (a.get p).len+1=(a.get q).len then 1 else 0))
    (h8 : regVal s 8=(if (a.get (a.get q).link).len < (a.get p).len+1 then 1 else 0))
    (h9 : regVal s 9=(if (a.get p).len+1 < m+1 then 1 else 0))
    (h16 : regVal s 16=q.val) (h17 : regVal s 17=(a.get p).len+1) :
    ∃ t k,Runs choose s t k ∧ k≤5 ∧ PlanAt t (somePlan a p q cur m) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  by_cases hq : q=cur
  · obtain ⟨t,ht,hp,hm,hb⟩ := root_runs (N:=N) s (by omega)
    have hg : (s.get 6).val≠0 := by change regVal s 6≠0; simp [h6,hq]
    exact ⟨t,4,Runs.yes hg ht,by decide,by simpa [somePlan,hq] using hp,hm,hb⟩
  · have hg : (s.get 6).val=0 := by change regVal s 6=0; simp [h6,hq]
    by_cases he : (a.get p).len+1=(a.get q).len
    · obtain ⟨t,ht,hp,hm,hb⟩ := linkTag_runs s q (by omega) h16
      have hgo : (s.get 7).val≠0 := by change regVal s 7≠0; simp [h7,he]
      exact ⟨t,3,Runs.no hg (Runs.yes hgo ht),by decide,
        by simpa [somePlan,hq,he] using hp,hm,hb⟩
    · have hgo : (s.get 7).val=0 := by change regVal s 7=0; simp [h7,he]
      by_cases hl : (a.get (a.get q).link).len < (a.get p).len+1
      · have hlt : (s.get 8).val≠0 := by change regVal s 8≠0; simp [h8,hl]
        by_cases hm' : (a.get p).len+1 < m+1
        · obtain ⟨t,ht,hp,hm,hb⟩ := cloneTag_runs s q _ hw h16 h17
          have hlast : (s.get 9).val≠0 := by change regVal s 9≠0; simp [h9,hm']
          exact ⟨t,5,Runs.no hg (Runs.no hgo (Runs.yes hlt (Runs.yes hlast ht))),by decide,
            by simpa [somePlan,hq,he,hl,hm'] using hp,hm,hb⟩
        · obtain ⟨t,ht,hp,hm,hb⟩ := linkTag_runs s q (by omega) h16
          have hlast : (s.get 9).val=0 := by change regVal s 9=0; simp [h9,hm']
          exact ⟨t,5,Runs.no hg (Runs.no hgo (Runs.yes hlt (Runs.no hlast ht))),by decide,
            by simpa [somePlan,hq,he,hl,hm'] using hp,hm,hb⟩
      · obtain ⟨t,ht,hp,hm,hb⟩ := linkTag_runs s q (by omega) h16
        have hlt : (s.get 8).val=0 := by change regVal s 8=0; simp [h8,hl]
        exact ⟨t,4,Runs.no hg (Runs.no hgo (Runs.no hlt ht)),by decide,
          by simpa [somePlan,hq,he,hl] using hp,hm,hb⟩

theorem some_decision_runs (s : CleanRAMMachine.State w) (a : Arr N) (p q cur : Fin N) (m : ℕ)
    (hw : 2<2^w) (hd : SomeData s a p q) (h15 : regVal s 15=cur.val)
    (h19 : regVal s 19=m+1) :
    ∃ t k,Runs someDecision s t k ∧ k≤15 ∧ PlanAt t (somePlan a p q cur m) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,h6,h7,h8,h9,h16,h17,hum,hub⟩ := flags_runs s a p q cur m hw hd h15 h19
  obtain ⟨t,k,ht,hk,hp,htm,htb⟩ := choose_runs u a p q cur m hw h6 h7 h8 h9 h16 h17
  exact ⟨t,1+9+k,Runs.seq hu ht,by omega,hp,htm.trans hum,htb.trans hub⟩

theorem absent_runs (s : CleanRAMMachine.State w) (p : Fin N) (hw : 1<2^w)
    (h0 : regVal s 0=p.val) :
    ∃ t k,Runs absentDecision s t k ∧ k≤4 ∧
      PlanAt t (if p=0 then .link (0 : Fin N) else .noop) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  by_cases hp : p=0
  · obtain ⟨t,ht,hp',hm,hb⟩ := root_runs (N:=N) s hw
    have hg : (s.get 0).val=0 := by change regVal s 0=0; rw [h0,hp]; rfl
    exact ⟨t,4,Runs.no hg ht,by decide,by simpa [hp] using hp',hm,hb⟩
  · let t := (Instr.imm 18 0).exec s
    have hg : (s.get 0).val≠0 := by
      change regVal s 0≠0
      rw [h0]
      intro he
      exact hp (Fin.ext he)
    exact ⟨t,2,Runs.yes hg (Runs.prim _ _),by decide,
      by simp [hp,PlanAt,t,Instr.exec,encode_exact _ _ (by omega : 0<2^w)],rfl,rfl⟩

#print axioms finish_plan
#print axioms some_decision_runs
#print axioms absent_runs
end AssemblyP1.CleanSuffixRAMFinishDecision

