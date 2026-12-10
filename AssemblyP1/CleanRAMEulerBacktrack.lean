import AssemblyP1.CleanRAMEulerState

/-! Exact source backtracking, including the last vertex with an empty
edge stack. Emitted IDs are appended physically, which represents the
source's cons onto outRev. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerBacktrack
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerRead CleanRAMEulerStack CleanRAMEulerState CleanStackEuler
open CleanRAMReachStack (StackAt frame_stack stack_tail)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def decBlock (r : Reg) : List Arith := [.imm 6 1,.bin .sub r r 6]
def decCode (r : Reg) : Code := block ((decBlock r).map Arith.instr)

theorem dec_runs (s : State w) (r : Reg) (n : ℕ)
    (hr : r≠6) (hn : regVal s r=n+1) (hf : 1<2^w) :
    ∃ t,Runs (decCode r) s t 5 ∧ regVal t r=n ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hnf : n+1<2^w := hn ▸ (s.get r).isLt
  have hs : Safe w (decBlock r) (regVal s) := by
    simp [decBlock,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr,hn,hf]
    omega
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines (decBlock r) s hs
  refine ⟨t,ht,?_,hm,hb⟩
  rw [hv]
  simp [decBlock,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr,hn]

def emitCode : Code := .seq (peekCode 13 14 2)
  (.seq (decCode 14) (pushCode 15 17))
def code : Code := .seq (decCode 12) (.branch 14 emitCode .skip)

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

set_option maxHeartbeats 1600000 in
theorem backtrack_runs (g : EGraph K E) (s : State w) (l : Layout K E (total g)) (q : EState g)
    (v : Fin K) (vs : List (Fin K)) (hvs : q.vStack=v::vs) (he : findLive g q v=none)
    (hs : StateAt s l g q) (hfixed : FixedAt s l g) (hc : Conserved g q) (hrel : StackRel g q)
    (hdeg : ∀ v,(g.adj v).length≤4) (hfit : Fits l w) (hE : E<2^w) :
    ∃ t k,Runs code s t k ∧ k≤32 ∧ StateAt t l g (step g q) ∧ FixedAt t l g ∧
      Frame l s t ∧ t.bits=s.bits := by
  have hword := hfit
  unfold Fits at hword
  have hrow := l.rowSep
  have hwsep := l.edgeSep
  have hvsep := l.vsSep
  have hesep := l.esSep
  obtain ⟨hel,hvl,_⟩ := state_bounds g q hc hrel
  rw [hvs] at hvl
  simp only [List.length_cons] at hvl
  have h12 : regVal s 12=vs.length+1 := by rw [hs.vCount,hvs,List.length_cons]
  have hpow : 1<2^w := by omega
  obtain ⟨u,hu,hu12,hum,hub⟩ := dec_runs s 12 vs.length (by decide) h12 hpow
  have hureg (r : Reg) (hr : r∈[(11:Reg),13,14,15,16,17,18]) : regVal u r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hu
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hubases := bases_frame hs.bases (fun r hr=>hureg r (by simp at hr ⊢; tauto))
  have huvs : StackAt u l.vs vs := by
    have h : StackAt s l.vs (v::vs) := hvs ▸ hs.vs
    apply frame_stack s u _ _ (stack_tail s l.vs vs v h).1
    intro i hi
    rw [hum]
  cases hes : q.eStack with
  | nil =>
    have hz : regVal u 14=0 := by rw [hureg 14 (by decide),hs.eCount,hes]; rfl
    have hv : (step g q).vStack=vs := by rw [step_of_stuck_nil g q v vs hvs he hes]
    have hE' : (step g q).eStack=[] := by rw [step_of_stuck_nil g q v vs hvs he hes]
    have hO : (step g q).outRev=q.outRev := by rw [step_of_stuck_nil g q v vs hvs he hes]
    refine ⟨u,1+5+(1+1),Runs.seq hu (Runs.no hz (Runs.skip u)),by omega,
      ⟨hubases,by rw [hv]; exact hu12,by rw [hE']; exact hz,
        by rw [hO]; exact (hureg 17 (by decide)).trans hs.oCount,?_,?_,?_,?_⟩,
      fixed_mem hfixed hum,fun x _=>congrFun hum x,hub⟩
    · intro i
      rw [hum]
      rw [step_of_stuck_nil g q v vs hvs he hes]
      exact hs.rem i
    · rw [hv]; exact huvs
    · rw [hE']; intro i hi; simp at hi
    · rw [hO]; apply frame_stack s u _ _ hs.out; intro i hi; rw [hum]
  | cons e es =>
    have hu14 : regVal u 14=es.length+1 := by rw [hureg 14 (by decide),hs.eCount,hes,List.length_cons]
    have hunz : (u.get 14).val≠0 := by change regVal u 14≠0; omega
    have hues : StackAt u l.es (e::es) := by
      rw [←hes]; apply frame_stack s u _ _ hs.es; intro i hi; rw [hum]
    have hlen : es.length+1+q.outRev.length≤total g := by
      rw [hes,List.length_cons] at hel
      exact hel
    obtain ⟨a,ha,ha2,ham,hab⟩ :=
      peek_runs u 13 14 2 l.es es e hubases.edgeReg hu14 (by decide) hues (by omega) hE
    have hregA (r : Reg) (hr : r∈[(11:Reg),12,13,14,15,16,17,18]) :
        regVal a r=regVal u r := by
      apply congrArg Fin.val
      apply run_frame ha
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨b,hb,hb14,hbm,hbb⟩ :=
      dec_runs a 14 es.length (by decide) ((hregA 14 (by decide)).trans hu14) hpow
    have hbreg (r : Reg) (hr : r∈[(2:Reg),11,12,13,15,16,17,18]) : regVal b r=regVal a r := by
      apply congrArg Fin.val
      apply run_frame hb
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hbmem : b.mem=s.mem := hbm.trans (ham.trans hum)
    have hbout : StackAt b l.out q.outRev := by
      apply frame_stack s b _ _ hs.out
      intro i hi
      rw [hbmem]
    obtain ⟨t,ht,ht17,htout,htf,htb⟩ :=
      push_runs b 15 17 l.out q.outRev e
        ((hbreg 15 (by decide)).trans ((hregA 15 (by decide)).trans hubases.outReg))
        ((hbreg 17 (by decide)).trans ((hregA 17 (by decide)).trans ((hureg 17 (by decide)).trans hs.oCount)))
        ((hbreg 2 (by decide)).trans ha2) (by decide) hbout (by omega)
    have hrun : Runs code s t 32 :=
      Runs.seq hu (Runs.yes hunz (Runs.seq ha (Runs.seq hb ht)))
    have htr (r : Reg) (hr : r∈[(11:Reg),13,15,16,18]) : regVal t r=regVal s r := by
      apply congrArg Fin.val
      apply run_frame hrun
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have ht12 : regVal t 12=vs.length :=
      (congrArg Fin.val (run_frame ht (by decide : preserves 12 (pushCode 15 17)))).trans
        ((hbreg 12 (by decide)).trans ((hregA 12 (by decide)).trans hu12))
    have ht14 : regVal t 14=es.length :=
      (congrArg Fin.val (run_frame ht (by decide : preserves 14 (pushCode 15 17)))).trans hb14
    have hkeep (x : Word w) (hx : Outside x (l.out+q.outRev.length) 1) : t.mem x=s.mem x :=
      (htf x hx).trans (congrFun hbmem x)
    have hframe : Frame l s t := fun x hx=>hkeep x (by unfold Outside; omega)
    have hv : (step g q).vStack=vs := by rw [step_of_stuck_cons g q v vs e es hvs he hes]
    have hE' : (step g q).eStack=es := by rw [step_of_stuck_cons g q v vs e es hvs he hes]
    have hO : (step g q).outRev=e::q.outRev := by rw [step_of_stuck_cons g q v vs e es hvs he hes]
    refine ⟨t,32,hrun,le_rfl,⟨bases_frame hs.bases htr,by rw [hv]; exact ht12,
      by rw [hE']; exact ht14,by rw [hO,List.length_cons]; exact ht17,?_,?_,?_,?_⟩,
      ?_,hframe,htb.trans (hbb.trans (hab.trans hub))⟩
    · intro i
      rw [hkeep _ ?_]
      · rw [step_of_stuck_cons g q v vs e es hvs he hes]
        exact hs.rem i
      · left; rw [encode_exact _ _ (by have := i.isLt; omega)]; have := i.isLt; omega
    · rw [hv]
      apply frame_stack u t _ _ huvs
      intro i hi
      rw [hkeep _ ?_,hum]
      left; rw [encode_exact _ _ (by omega)]; omega
    · rw [hE']
      apply frame_stack u t _ _ (stack_tail u l.es es e hues).1
      intro i hi
      rw [hkeep _ ?_,hum]
      left; rw [encode_exact _ _ (by omega)]; omega
    · rw [hO]; exact htout
    · apply fixed_frame hfixed hdeg hfit (fun x hx=>hframe x (Or.inl hx))
      intro i
      apply hkeep
      left
      rw [encode_exact _ _ (by have := i.isLt; omega)]
      have := i.isLt
      omega

#print axioms backtrack_runs
end AssemblyP1.CleanRAMEulerBacktrack
