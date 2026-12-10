import AssemblyP1.CleanRAMScoreReady
import AssemblyP1.CleanStreamSelection

/-! Constant-time signed score comparison and winner descriptor update.
The descriptor can be a large-branch height or a pointer to persistent
candidate storage. The near branch still needs to copy an accepted
winner out of the reusable scratch region. Ties keep the old winner,
exactly as CleanStreamSelection.pick. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSelection
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanStreamSelection

-- Incoming: 20 magnitude, 21 sign, 22 valid, 28 descriptor.
-- Incumbent: 24 magnitude, 25 sign, 26 valid, 27 descriptor.
-- Scratch 29 comparison/selection flag, 30 zero.
def mixed : Code :=
  .seq (.prim (.bin .lt 29 30 24))
    (.branch 29 .skip (.prim (.bin .lt 29 30 20)))
def compareCode : Code :=
  .seq (.prim (.imm 30 0))
    (.branch 25
      (.branch 21 (.prim (.bin .lt 29 20 24)) mixed)
      (.branch 21 (.prim (.imm 29 0)) (.prim (.bin .lt 29 24 20))))
def chooseCode : Code :=
  .branch 22 (.branch 26 compareCode (.prim (.imm 29 1))) (.prim (.imm 29 0))
def replaceInstrs : List Instr := [.mov 24 20,.mov 25 21,.mov 26 22,.mov 27 28]
def code : Code := .seq chooseCode (.branch 29 (block replaceInstrs) .skip)

def signedAt {w : ℕ} (s : State w) (sg mag : Reg) : ℤ :=
  if regVal s sg=0 then regVal s mag else -(regVal s mag:ℤ)
def candidateAt {w : ℕ} (s : State w) (ok sg mag id : Reg) : Option (ℕ × ℤ) :=
  if regVal s ok=0 then none else some (regVal s id,signedAt s sg mag)
def incumbent {w : ℕ} (s : State w) := candidateAt s 26 25 24 27
def incoming {w : ℕ} (s : State w) := candidateAt s 22 21 20 28

theorem lt_value {w : ℕ} (s : State w) (r a b : Reg) (hw : 1<2^w) :
    regVal ((Instr.bin .lt r a b).exec s) r =
      (if regVal s a<regVal s b then 1 else 0) := by
  change regVal (s.put r (Bin.eval .lt (s.get a) (s.get b))) r=_
  rw [at_put_same]
  change (encode w (if regVal s a<regVal s b then 1 else 0)).val=_
  exact encode_exact _ _ (by split <;> omega)

theorem imm_value {w : ℕ} (s : State w) (r : Reg) (x : ℕ) (hx : x<2^w) :
    regVal ((Instr.imm r x).exec s) r=x := by
  change regVal (s.put r (encode w x)) r=x
  rw [at_put_same,encode_exact _ _ hx]

theorem compare_preserves (r : Reg) (h29 : r≠29) (h30 : r≠30) :
    preserves r compareCode := by
  simp [compareCode,mixed,preserves,preservesInstr,h29,h30]

theorem choose_preserves (r : Reg) (h29 : r≠29) (h30 : r≠30) :
    preserves r chooseCode := by
  simp [chooseCode,preserves,preservesInstr,h29,compare_preserves r h29 h30]

theorem compare_runs {w : ℕ} (s : State w) (hw : 1<2^w) :
    ∃ t k,Runs compareCode s t k ∧
      regVal t 29=(if signedAt s 25 24<signedAt s 21 20 then 1 else 0) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤8 := by
  let a := (Instr.imm 30 0).exec s
  have ha30 : regVal a 30=0 := imm_value s 30 0 (by omega)
  have ha (r : Reg) (h : r≠30) : regVal a r=regVal s r :=
    congrArg Fin.val (instr_frame r (.imm 30 0) s h)
  have ha25 := ha 25 (by decide)
  have ha21 := ha 21 (by decide)
  have ha24 := ha 24 (by decide)
  have ha20 := ha 20 (by decide)
  have hinit := Runs.prim (.imm 30 0) s
  by_cases ho : regVal s 25=0
  · have hzero : (a.get 25).val=0 := ha25.trans ho
    by_cases hn : regVal s 21=0
    · have hz : (a.get 21).val=0 := ha21.trans hn
      let t := (Instr.bin .lt 29 24 20).exec a
      have hr : Runs compareCode s t 5 := Runs.seq hinit
        (Runs.no hzero (Runs.no hz (Runs.prim (.bin .lt 29 24 20) a)))
      refine ⟨t,5,hr,?_,rfl,rfl,by decide⟩
      rw [lt_value a 29 24 20 hw,ha24,ha20]
      simp [signedAt,ho,hn]
    · have hz : (a.get 21).val≠0 := by change regVal a 21≠0; rwa [ha21]
      let t := (Instr.imm 29 0).exec a
      have hr : Runs compareCode s t 5 := Runs.seq hinit
        (Runs.no hzero (Runs.yes hz (Runs.prim (.imm 29 0) a)))
      refine ⟨t,5,hr,?_,rfl,rfl,by decide⟩
      rw [imm_value a 29 0 (by omega)]
      have he : ¬(regVal s 24:ℤ)< -(regVal s 20:ℤ) := by omega
      simp [signedAt,ho,hn,he]
  · have hpos : (a.get 25).val≠0 := by change regVal a 25≠0; rwa [ha25]
    by_cases hn : regVal s 21=0
    · have hz : (a.get 21).val=0 := ha21.trans hn
      let b := (Instr.bin .lt 29 30 24).exec a
      have hb29 : regVal b 29=(if 0<regVal s 24 then 1 else 0) := by
        rw [lt_value a 29 30 24 hw,ha30,ha24]
      by_cases hp : 0<regVal s 24
      · have hbpos : (b.get 29).val≠0 := by change regVal b 29≠0; rw [hb29,ite_eq_left hp]; decide
        have hr : Runs compareCode s b 8 := Runs.seq hinit
          (Runs.yes hpos (Runs.no hz (Runs.seq (Runs.prim (.bin .lt 29 30 24) a)
            (Runs.yes hbpos (Runs.skip b)))))
        have he : -(regVal s 24:ℤ)<(regVal s 20:ℤ) := by omega
        refine ⟨b,8,hr,?_,rfl,rfl,?_⟩
        · rw [hb29,ite_eq_left hp]; simp [signedAt,ho,hn,he]
        · omega
      · have hbzero : (b.get 29).val=0 := by change regVal b 29=0; rw [hb29,ite_eq_right hp]
        let t := (Instr.bin .lt 29 30 20).exec b
        have hr : Runs compareCode s t 8 := Runs.seq hinit
          (Runs.yes hpos (Runs.no hz (Runs.seq (Runs.prim (.bin .lt 29 30 24) a)
            (Runs.no hbzero (Runs.prim (.bin .lt 29 30 20) b)))))
        have hb30 : regVal b 30=0 := by simpa [b,Instr.exec,at_put_other] using ha30
        have hb20 : regVal b 20=regVal s 20 := by simpa [b,Instr.exec,at_put_other] using ha20
        refine ⟨t,8,hr,?_,rfl,rfl,?_⟩
        · rw [lt_value b 29 30 20 hw,hb30,hb20]
          have he : regVal s 24=0 := by omega
          simp [signedAt,ho,hn,he]
        · omega
    · have hz : (a.get 21).val≠0 := by change regVal a 21≠0; rwa [ha21]
      let t := (Instr.bin .lt 29 20 24).exec a
      have hr : Runs compareCode s t 5 := Runs.seq hinit
        (Runs.yes hpos (Runs.yes hz (Runs.prim (.bin .lt 29 20 24) a)))
      refine ⟨t,5,hr,?_,rfl,rfl,by decide⟩
      rw [lt_value a 29 20 24 hw,ha20,ha24]
      simp [signedAt,ho,hn]

def wants {w : ℕ} (s : State w) : Prop :=
  regVal s 22≠0 ∧ (regVal s 26=0 ∨ signedAt s 25 24<signedAt s 21 20)

instance {w : ℕ} (s : State w) : Decidable (wants s) := by
  unfold wants
  infer_instance

theorem choose_runs {w : ℕ} (s : State w) (hw : 1<2^w) :
    ∃ t k,Runs chooseCode s t k ∧
      regVal t 29=(if wants s then 1 else 0) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤10 := by
  classical
  by_cases hi : regVal s 22=0
  · let t := (Instr.imm 29 0).exec s
    refine ⟨t,2,Runs.no hi (Runs.prim (.imm 29 0) s),?_,rfl,rfl,by decide⟩
    rw [imm_value s 29 0 (by omega)]
    simp [wants,hi]
  · by_cases ho : regVal s 26=0
    · let t := (Instr.imm 29 1).exec s
      refine ⟨t,3,Runs.yes hi (Runs.no ho (Runs.prim (.imm 29 1) s)),?_,rfl,rfl,by decide⟩
      rw [imm_value s 29 1 hw]
      simp [wants,hi,ho]
    · obtain ⟨t,k,hr,hval,hm,hb,hk⟩ := compare_runs s hw
      refine ⟨t,1+(1+k),Runs.yes hi (Runs.yes ho hr),?_,hm,hb,by omega⟩
      simpa [wants,hi,ho] using hval

theorem candidate_frame {w : ℕ} (s t : State w) (ok sg mag id : Reg)
    (hok : regVal t ok=regVal s ok) (hsg : regVal t sg=regVal s sg)
    (hmag : regVal t mag=regVal s mag) (hid : regVal t id=regVal s id) :
    candidateAt t ok sg mag id=candidateAt s ok sg mag id := by
  simp [candidateAt,signedAt,hok,hsg,hmag,hid]

theorem wants_spec {w : ℕ} (s : State w) :
    (if wants s then incoming s else incumbent s)=
      match incoming s with
      | none => incumbent s
      | some b => pick (incumbent s) b := by
  classical
  by_cases hi : regVal s 22=0
  · simp [wants,incoming,candidateAt,hi]
  · by_cases ho : regVal s 26=0
    · simp [wants,incoming,incumbent,candidateAt,hi,ho,pick]
    · simp [wants,incoming,incumbent,candidateAt,hi,ho,pick]

theorem replace_values {w : ℕ} (s : State w) :
    let t := execBlock replaceInstrs s
    incumbent t=incoming s ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h24 : regVal (execBlock replaceInstrs s) 24=regVal s 20 := by
    simp [replaceInstrs,execBlock,Instr.exec,regVal,State.get,State.put,Function.update]
  have h25 : regVal (execBlock replaceInstrs s) 25=regVal s 21 := by
    simp [replaceInstrs,execBlock,Instr.exec,regVal,State.get,State.put,Function.update]
  have h26 : regVal (execBlock replaceInstrs s) 26=regVal s 22 := by
    simp [replaceInstrs,execBlock,Instr.exec,regVal,State.get,State.put,Function.update]
  have h27 : regVal (execBlock replaceInstrs s) 27=regVal s 28 := by
    simp [replaceInstrs,execBlock,Instr.exec,regVal,State.get,State.put,Function.update]
  exact ⟨by simp [incumbent,incoming,candidateAt,signedAt,h24,h25,h26,h27],rfl,rfl⟩

theorem selection_runs {w : ℕ} (s : State w) (hw : 1<2^w) :
    ∃ t k,Runs code s t k ∧
      incumbent t=(match incoming s with
        | none => incumbent s
        | some b => pick (incumbent s) b) ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤21 := by
  classical
  obtain ⟨u,k,hu,hval,hm,hb,hk⟩ := choose_runs s hw
  have hp (r : Reg) (h29 : r≠29) (h30 : r≠30) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (choose_preserves r h29 h30))
  have hnew : incoming u=incoming s :=
    candidate_frame s u 22 21 20 28
      (hp 22 (by decide) (by decide)) (hp 21 (by decide) (by decide))
      (hp 20 (by decide) (by decide)) (hp 28 (by decide) (by decide))
  have hold : incumbent u=incumbent s :=
    candidate_frame s u 26 25 24 27
      (hp 26 (by decide) (by decide)) (hp 25 (by decide) (by decide))
      (hp 24 (by decide) (by decide)) (hp 27 (by decide) (by decide))
  by_cases h : wants s
  · have hgo : (u.get 29).val≠0 := by change regVal u 29≠0; rw [hval,ite_eq_left h]; decide
    let t := execBlock replaceInstrs u
    obtain ⟨ht,htm,htb⟩ := replace_values u
    have hrun : Runs code s t (1+k+10) :=
      Runs.seq hu (Runs.yes hgo (block_runs replaceInstrs u))
    refine ⟨t,1+k+10,hrun,?_,htm.trans hm,htb.trans hb,by omega⟩
    rw [ht,hnew,←wants_spec s,ite_eq_left h]
  · have hzero : (u.get 29).val=0 := by change regVal u 29=0; rw [hval,ite_eq_right h]
    have hrun : Runs code s u (1+k+2) := Runs.seq hu (Runs.no hzero (Runs.skip u))
    refine ⟨u,1+k+2,hrun,?_,hm,hb,by omega⟩
    rw [hold,←wants_spec s,ite_eq_right h]

#print axioms compare_runs
#print axioms selection_runs
end AssemblyP1.CleanRAMSelection
