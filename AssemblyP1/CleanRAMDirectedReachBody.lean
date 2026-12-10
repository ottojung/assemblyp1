import AssemblyP1.CleanRAMDirectedReachExpand

/-! One source reachability step, realized by a real pop, mark test,
and (only for a new vertex) marking and neighbor expansion. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDirectedReachBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachStack CleanRAMReachMarks CleanRAMReachLayout CleanRAMDirectedReachExpand
open CleanDenseConnectivity
open CleanDenseReachability (seen mark budget step step_budget)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def freshCode (incoming : Bool) : Code := .seq writeCode (CleanRAMDirectedReachExpand.code incoming)
def body (incoming : Bool) : Code := .seq popCode (.seq readCode (.branch 22 .skip (freshCode incoming)))

theorem pop_regs (s t : State w) (l : Layout K E) (k : ℕ)
    (hr : Runs popCode s t k) (h : Regs s l) : Regs t l := by
  apply regs_frame s t l h
  intro r hr'
  apply congrArg Fin.val
  apply run_frame hr
  apply pop_preserves
  simp at hr'
  rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem read_regs (s t : State w) (l : Layout K E) (k : ℕ)
    (hr : Runs readCode s t k) (h : Regs s l) : Regs t l := by
  apply regs_frame s t l h
  intro r hr'
  apply congrArg Fin.val
  apply run_frame hr
  apply read_preserves
  simp at hr'
  rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem write_regs (s t : State w) (l : Layout K E) (k : ℕ)
    (hr : Runs writeCode s t k) (h : Regs s l) : Regs t l := by
  apply regs_frame s t l h
  intro r hr'
  apply congrArg Fin.val
  apply run_frame hr
  apply write_preserves
  simp at hr'
  rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1000000 in
theorem body_runs (incoming : Bool) (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (st : CleanDenseReachability.State K) (cap : ℕ)
    (hr : Ready s l st) (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hne : st.todo≠[]) (hb : budget 4 st≤ cap) (hf : l.stack+cap+1<2^w) :
    let ns := CleanRAMDirectedReachExpand.ns incoming tail head
    let st' := step ns st
    ∃ t k,Runs (body incoming) s t k ∧ k≤195 ∧ Ready t l st' ∧
      budget 4 st'< budget 4 st ∧
      (∀ p,Outside p l.marks (K+cap) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let ns := CleanRAMDirectedReachExpand.ns incoming tail head
  let st' := step ns st
  have hdec : budget 4 st'< budget 4 st := step_budget ns 4 (ns_bound incoming tail head hd) st hne
  have htodo : st.todo.length≤cap := by have h := hb; unfold budget at h; omega
  have htodo' : st'.todo.length≤cap := by
    have h : budget 4 st'≤ cap := by omega
    unfold budget at h
    omega
  obtain ⟨v,vs,htodoEq⟩ := List.exists_cons_of_ne_nil hne
  have hlen : st.todo.length=vs.length+1 := by rw [htodoEq]; rfl
  have hls := l.stackEq
  have hv := v.isLt
  obtain ⟨u,hu,hu19,hu23,hus,hum,hub⟩ :=
    pop_runs s l.stack vs v hr.regs.stackReg (hr.count.trans hlen)
      (by rw [←htodoEq]; exact hr.todoAt) (by omega) (by omega)
  have hur := pop_regs s u l 9 hu hr.regs
  have humarks : MarksAt u l.marks st := by
    intro x
    rw [hum]
    exact hr.marked x
  obtain ⟨q,hq,hq22,hqm,hqb⟩ := read_runs u l.marks st v hur.markReg hu23 humarks (by omega)
  have hqr := read_regs u q l 5 hq hur
  have hq19 : regVal q 19=vs.length :=
    (congrArg Fin.val (run_frame hq (read_preserves 19 (by decide)))).trans hu19
  have hq23 : regVal q 23=v.val :=
    (congrArg Fin.val (run_frame hq (read_preserves 23 (by decide)))).trans hu23
  have hqs : StackAt q l.stack vs := by
    intro j hj
    rw [hqm]
    exact hus j hj
  have hqmarks : MarksAt q l.marks st := by
    intro x
    rw [hqm]
    exact humarks x
  have hqg : FixedAt q l tail head :=
    fixed_frame s q l tail head hg hd (by omega) (fun p _=>by rw [hqm,hum])
  by_cases hs : seen st v=true
  · have hst' : st'=⟨st.marks,st.size_eq,vs⟩ := by
      unfold st' step
      rw [htodoEq]
      simp [hs]
    have hbranch : Runs (.branch 22 .skip (freshCode incoming)) q q 2 :=
      Runs.yes (by change regVal q 22≠0; rw [hq22,hs]; simp [boolWord]) (Runs.skip q)
    refine ⟨q,1+9+(1+5+2),Runs.seq hu (Runs.seq hq hbranch),by omega,?_,hdec,
      fun p _=>by rw [hqm,hum],hqb.trans hub⟩
    change Ready _ l st'
    rw [hst']
    exact ⟨hqr,hq19,hqmarks,hqs⟩
  · have hs' : seen st v=false := Bool.eq_false_of_not_eq_true hs
    have hst' : st'=mark st v (ns v++vs) := by
      unfold st' step
      rw [htodoEq]
      simp [hs]
    have hlen' : st'.todo.length=(ns v).length+vs.length := by rw [hst']; simp [mark]
    obtain ⟨z,hz,hzm,hzf,hzb⟩ := write_runs q l.marks st v (ns v++vs)
      hqr.markReg hq23 hqmarks (by omega)
    have hzr := write_regs q z l 7 hz hqr
    have hz19 : regVal z 19=vs.length :=
      (congrArg Fin.val (run_frame hz (write_preserves 19 (by decide)))).trans hq19
    have hz23 : regVal z 23=v.val :=
      (congrArg Fin.val (run_frame hz (write_preserves 23 (by decide)))).trans hq23
    have hzs : StackAt z l.stack vs := by
      apply frame_stack q z l.stack vs hqs
      intro i hi
      apply hzf
      right
      rw [encode_exact _ _ (by omega)]
      omega
    have hzg := fixed_frame q z l tail head hqg hd (by omega)
      (fun p hp=>hzf p (Or.inl (by omega)))
    obtain ⟨t,k,ht,hk,htr,ht19,hts,htf,htb⟩ :=
      expand_runs incoming z l tail head v vs hzr hz19 hz23 hzs hzg hd (by change l.stack+vs.length+(ns v).length+1<2^w; omega)
    have hbranch : Runs (.branch 22 .skip (freshCode incoming)) q t (1+(1+7+k)) :=
      Runs.no (by change regVal q 22=0; rw [hq22,hs']; rfl) (Runs.seq hz ht)
    refine ⟨t,1+9+(1+5+(1+(1+7+k))),Runs.seq hu (Runs.seq hq hbranch),by omega,?_,hdec,?_,
      htb.trans (hzb.trans (hqb.trans hub))⟩
    · change Ready t l st'
      rw [hst']
      refine ⟨htr,ht19,?_,hts⟩
      apply marks_frame z t l.marks _ hzm
      intro i hi
      apply htf
      left
      rw [encode_exact _ _ (by omega)]
      omega
    · intro p hp
      rw [htf _ (by unfold Outside at *; change _ < l.stack+vs.length ∨ l.stack+vs.length+(ns v).length≤_ ; omega),
        hzf _ (by unfold Outside at *; omega),hqm,hum]

#print axioms body_runs
end AssemblyP1.CleanRAMDirectedReachBody
