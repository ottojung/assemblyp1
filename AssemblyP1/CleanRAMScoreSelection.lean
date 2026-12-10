import AssemblyP1.CleanRAMSelection
import AssemblyP1.CleanRAMMachineStep

/-! Connect the shared-table score to the actual streaming winner
descriptor update. The score flags are proved canonical for all runs of
the final-score code, not assumed from the readOut specification. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMScoreSelection
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMMachineStep
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMSparseLoop (Ready)
open CleanRAMNumeric (Arith)

def Flags {w : ℕ} (s : State w) : Prop :=
  regVal s 22=0 ∨ regVal s 22=1 ∧ (regVal s 21=0 ∨ regVal s 21=1)

theorem final_flags {w : ℕ} {s t : State w} {k : ℕ}
    (hw : 1<2^w) (hr : Runs CleanRAMFinalScore.code s t k) : Flags t := by
  unfold CleanRAMFinalScore.code at hr
  cases hr with
  | @seq _ _ _ u _ j k hcheck hbranch =>
    obtain ⟨a,ha,h22,_,_,_⟩ := CleanRAMFinalScore.check_runs s (regVal s 3) (regVal s 11) hw rfl rfl
    have he := (runs_unique hcheck ha).2
    subst a
    cases hbranch with
    | no hz hskip =>
      cases hskip
      exact Or.inl hz
    | yes hg hbody =>
      have hu22 : regVal u 22=1 := by
        rw [h22]
        split_ifs with h
        · rfl
        · exfalso; exact hg (h22.trans (ite_eq_right h))
      cases hbody with
      | @seq _ _ _ v _ j k hcompute hsign =>
        have hv22 : regVal v 22=1 :=
          (congrArg Fin.val (run_frame hcompute (by
            simp [CleanRAMFinalScore.compute,Arith.instr,block,preserves,preservesInstr]))).trans hu22
        cases hsign with
        | yes _ hneg =>
          have hrun := block_runs (CleanRAMFinalScore.negative.map Arith.instr) v
          have ht := (runs_unique hneg hrun).2
          subst t
          have h21 : regVal (execBlock (CleanRAMFinalScore.negative.map Arith.instr) v) 21=1 := by
            simp [CleanRAMFinalScore.negative,Arith.instr,execBlock,Instr.exec,encode_exact _ _ hw]
          exact Or.inr ⟨(congrArg Fin.val (run_frame hrun (by
            simp [CleanRAMFinalScore.negative,Arith.instr,block,preserves,preservesInstr]))).trans hv22,Or.inr h21⟩
        | no _ hpos =>
          have hrun := block_runs (CleanRAMFinalScore.positive.map Arith.instr) v
          have ht := (runs_unique hpos hrun).2
          subst t
          have h21 : regVal (execBlock (CleanRAMFinalScore.positive.map Arith.instr) v) 21=0 := by
            simp [CleanRAMFinalScore.positive,Arith.instr,execBlock,Instr.exec,encode_exact _ _ (by omega : 0<2^w)]
          exact Or.inr ⟨(congrArg Fin.val (run_frame hrun (by
            simp [CleanRAMFinalScore.positive,Arith.instr,block,preserves,preservesInstr]))).trans hv22,Or.inl h21⟩

theorem score_flags {w : ℕ} {s t : State w} {k : ℕ}
    (hw : 1<2^w) (hr : Runs CleanRAMScoreReady.code s t k) : Flags t := by
  unfold CleanRAMScoreReady.code CleanRAMScoreCompose.scoreCode at hr
  cases hr with
  | seq _ hscore =>
    cases hscore with
    | seq _ hf => exact final_flags hw hf

theorem incoming_eq {w : ℕ} (s : State w) (hf : Flags s) :
    incoming s=(CleanRAMFinalScore.readOut s).map (fun z=>(regVal s 28,z)) := by
  rcases hf with hz|⟨h1,hs⟩
  · change regVal s 22=0 at hz
    have hz' : (s.get 22).val=0 := hz
    simp [incoming,candidateAt,CleanRAMFinalScore.readOut,hz,hz']
  · have h1' : (s.get 22).val=1 := h1
    rcases hs with h0|h1s
    · have h0' : (s.get 21).val=0 := h0
      simp [incoming,candidateAt,signedAt,CleanRAMFinalScore.readOut,h1',h0',regVal]
    · have h1s' : (s.get 21).val=1 := h1s
      simp [incoming,candidateAt,signedAt,CleanRAMFinalScore.readOut,h1',h1s',regVal]

theorem score_frame (r : Reg) (hr : 24≤r.val) :
    preserves r CleanRAMScoreReady.code := by
  have hne (j : Reg) (hj : j.val<24) : r≠j := by
    intro h; rw [h] at hr; omega
  simp [CleanRAMScoreReady.code,CleanRAMScoreReady.setup,
    CleanRAMScoreCompose.scoreCode,CleanRAMSparseAccum.code,CleanRAMSparseAccum.body,
    CleanRAMSparseAccum.step,CleanRAMFinalScore.code,CleanRAMFinalScore.check,
    CleanRAMFinalScore.compute,CleanRAMFinalScore.negative,CleanRAMFinalScore.positive,
    Arith.instr,block,preserves,preservesInstr,hne _ (by decide : (0:Reg).val<24)]
  all_goals repeat first | apply And.intro | exact hne _ (by decide) | trivial

def code : Code := .seq CleanRAMScoreReady.code CleanRAMSelection.code

theorem score_select {n L cap h m : ℕ}
    (s : State (width n L)) (cur logBase : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : h≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (h::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈h::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap h xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=h) :
    ∃ t k,Runs code s t k ∧
      incumbent t=(match sparseScore (tableLookup n L cap) m h xs with
        | none => incumbent s
        | some z => CleanStreamSelection.pick (incumbent s) (regVal s 28,z)) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤24*xs.length+61 := by
  have hw := (CleanRAMScoreReady.penalty_fits n L cap m h hn hL hc hm hh).2.1
  obtain ⟨u,ku,hu,hscore,hum,hub,hku⟩ :=
    CleanRAMScoreReady.score_from_table s cur logBase xs hn hL hc hm hh hr hf hl hcur haddr hfit h11 h12
  have hframe (r : Reg) (hr : 24≤r.val) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (score_frame r hr))
  have hinc : incumbent u=incumbent s :=
    candidate_frame s u 26 25 24 27 (hframe 26 (by decide)) (hframe 25 (by decide))
      (hframe 24 (by decide)) (hframe 27 (by decide))
  have hnew := incoming_eq u (score_flags (by omega) hu)
  rw [hscore,hframe 28 (by decide)] at hnew
  obtain ⟨t,kt,ht,hout,htm,htb,hkt⟩ := selection_runs u (by omega)
  refine ⟨t,1+ku+kt,Runs.seq hu ht,?_,htm.trans hum,htb.trans hub,by omega⟩
  rw [hout,hnew,hinc]
  cases sparseScore (tableLookup n L cap) m h xs <;> rfl

#print axioms final_flags
#print axioms score_select
end AssemblyP1.CleanRAMScoreSelection
