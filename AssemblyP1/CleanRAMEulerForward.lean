import AssemblyP1.CleanRAMEulerState
import AssemblyP1.CleanRAMEulerConsume

/-! Forward traversal refines exactly one source step: consume one edge,
push its head, and push its edge ID. The only writes are the residual
counter and two new stack cells. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerForward
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerRead CleanRAMEulerStack CleanRAMEulerState CleanStackEuler
open CleanRAMReachStack (StackAt frame_stack)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def code : Code := .seq CleanRAMEulerConsume.code
  (.seq (pushCode 11 12) (.seq (.prim (.mov 2 7)) (pushCode 13 14)))

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

set_option maxHeartbeats 1600000 in
theorem forward_runs (g : EGraph K E) (s : State w) (l : Layout K E (total g)) (q : EState g)
    (v : Fin K) (vs : List (Fin K)) (e : Fin E)
    (hvs : q.vStack=v::vs) (he : findLive g q v=some e)
    (h8 : regVal s 8=e.val+1)
    (hs : StateAt s l g q) (hfixed : FixedAt s l g) (hc : Conserved g q) (hrel : StackRel g q)
    (hdeg : ∀ v,(g.adj v).length≤4) (hfit : Fits l w)
    (hK : K<2^w) :
    ∃ t,Runs code s t 51 ∧ StateAt t l g (step g q) ∧ FixedAt t l g ∧
      Frame l s t ∧ t.bits=s.bits := by
  have hV : (step g q).vStack=g.head e::q.vStack := by rw [step_of_forward g q v vs e hvs he,hvs]
  have hE : (step g q).eStack=e::q.eStack := by rw [step_of_forward g q v vs e hvs he]
  have hO : (step g q).outRev=q.outRev := by rw [step_of_forward g q v vs e hvs he]
  obtain ⟨hel,hvl,hrem⟩ := state_bounds g q hc hrel
  obtain ⟨hel',hvl',_⟩ := state_bounds g (step g q) (step_conserved g q hc) (step_stackRel g q hrel)
  rw [hE,hO] at hel'
  rw [hV] at hvl'
  simp only [List.length_cons] at hel' hvl'
  have hrow := l.rowSep
  have hwsep := l.edgeSep
  have hvsep := l.vsSep
  have hesep := l.esSep
  have hword := hfit
  unfold Fits at hword
  have hei := e.isLt
  have hresfit : l.edge+3*e.val+2<2^w := by omega
  have hremval : getRem g q e<2^w := (hrem e).trans_lt (by omega)
  obtain ⟨u,hu,hu7,hu2,hur,huf,hub⟩ :=
    CleanRAMEulerConsume.consume_runs s l.edge e (g.head e) (getRem g q) hs.bases.weightReg
      h8 hs.rem (hfixed.heads e) (by omega) hK hremval
  have hureg (r : Reg) (hr : r∈[(11:Reg),12,13,14,15,16,17,18]) : regVal u r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hu
    apply CleanRAMEulerConsume.consume_preserves
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢
    tauto
  have huvs : StackAt u l.vs q.vStack := by
    apply frame_stack s u _ _ hs.vs
    intro i hi
    apply huf
    intro hx
    have h := congrArg Fin.val hx
    rw [encode_exact _ _ (by omega),encode_exact _ _ hresfit] at h
    omega
  obtain ⟨b,hb,hb12,hbvs,hbf,hbb⟩ :=
    push_runs u 11 12 l.vs q.vStack (g.head e)
      ((hureg 11 (by decide)).trans hs.bases.vertexReg)
      ((hureg 12 (by decide)).trans hs.vCount) hu2 (by decide) huvs (by omega)
  have hbreg (r : Reg) (hr : r∈[(11:Reg),13,14,15,16,17,18]) : regVal b r=regVal s r := by
    have h := hureg r (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr ⊢; tauto)
    apply Eq.trans _ h
    apply congrArg Fin.val
    apply run_frame hb
    apply push_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let c := (Instr.mov 2 7).exec b
  have hc2 : regVal c 2=e.val :=
    (congrArg Fin.val (run_frame hb (by decide : preserves 7 (pushCode 11 12)))).trans hu7
  have hces : StackAt c l.es q.eStack := by
    apply frame_stack s c _ _ hs.es
    intro i hi
    change b.mem _=_
    rw [hbf _ ?_]
    · apply huf
      intro hx
      have h := congrArg Fin.val hx
      rw [encode_exact _ _ (by omega),encode_exact _ _ hresfit] at h
      omega
    · right
      rw [encode_exact _ _ (by omega)]
      omega
  obtain ⟨t,ht,ht14,htes,htf,htb⟩ :=
    push_runs c 13 14 l.es q.eStack e (show regVal c 13=l.es from
      (hbreg 13 (by decide)).trans hs.bases.edgeReg)
      (show regVal c 14=q.eStack.length from (hbreg 14 (by decide)).trans hs.eCount)
      hc2 (by decide) hces (by omega)
  have hrun : Runs code s t 51 :=
    Runs.seq hu (Runs.seq hb (Runs.seq (Runs.prim _ _) ht))
  have hkeep (x : Word w) (h1 : x.val≠l.edge+3*e.val+2)
      (h2 : Outside x (l.vs+q.vStack.length) 1) (h3 : Outside x (l.es+q.eStack.length) 1) :
      t.mem x=s.mem x := by
    rw [htf x h3]
    change b.mem x=_
    rw [hbf x h2]
    apply huf
    intro hx
    apply h1
    rw [hx,encode_exact _ _ hresfit]
  have hframe : Frame l s t := by
    intro x hx
    apply hkeep x (by omega) (by unfold Outside; omega) (by unfold Outside; omega)
  have htr (r : Reg) (hr : r∈[(11:Reg),13,15,16,17,18]) : regVal t r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hrun
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ht12 : regVal t 12=q.vStack.length+1 :=
    (congrArg Fin.val (run_frame ht (by decide : preserves 12 (pushCode 13 14)))).trans hb12
  refine ⟨t,hrun,⟨bases_frame hs.bases (fun r hr=>htr r (by simp at hr ⊢; tauto)),
    by rw [hV,List.length_cons]; exact ht12,by rw [hE,List.length_cons]; exact ht14,
    by rw [hO]; exact (htr 17 (by decide)).trans hs.oCount,?_,?_,?_,?_⟩,
    ?_,hframe,htb.trans (hbb.trans hub)⟩
  · intro i
    rw [getRem_step_forward g q v vs e hvs he]
    have hi := i.isLt
    rw [htf _ ?_]
    change b.mem _=_
    rw [hbf _ ?_]
    · by_cases hiEq : i=e
      · subst i; simpa using hur e
      · simpa [hiEq] using hur i
    all_goals left; rw [encode_exact _ _ (by omega)]; omega
  · rw [hV]
    apply frame_stack b t _ _ hbvs
    intro i hi
    simp only [List.length_cons] at hi
    apply htf
    left
    rw [encode_exact _ _ (by omega)]
    omega
  · rw [hE]
    exact htes
  · rw [hO]
    apply frame_stack s t _ _ hs.out
    intro i hi
    apply hkeep
    · rw [encode_exact _ _ (by omega)]; omega
    · right; rw [encode_exact _ _ (by omega)]; omega
    · right; rw [encode_exact _ _ (by omega)]; omega
  · apply fixed_frame hfixed hdeg hfit (fun x hx=>hframe x (Or.inl hx))
    intro i
    have hi := i.isLt
    apply hkeep
    · rw [encode_exact _ _ (by omega)]; omega
    · left; rw [encode_exact _ _ (by omega)]; omega
    · left; rw [encode_exact _ _ (by omega)]; omega

#print axioms forward_runs
end AssemblyP1.CleanRAMEulerForward
