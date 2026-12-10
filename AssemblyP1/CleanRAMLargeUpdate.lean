import AssemblyP1.CleanRAMLargeUpdateInput

/-! Advance the large length scan by one candidate, using the exact
streaming score update. The only persistent writes are the six cursor
and incumbent cells, including when a candidate is rejected or tied. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeUpdate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMSpill CleanRAMSelection
open CleanRAMLargeUpdateInput (reloadRegs)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def advance : List Arith := [.imm 5 1,.bin .add 28 28 5,.bin .sub 23 23 5]
def advanceCode : Code := block (advance.map Arith.instr)

theorem advance_runs (s : State w) (d h left : ℕ)
    (h31 : regVal s 31=d) (h28 : regVal s 28=h) (h23 : regVal s 23=left)
    (hw : 1<2^w) (hh : h+1<2^w) :
    ∃ t,Runs advanceCode s t 7 ∧
      regVal t 31=d ∧ regVal t 28=h+1 ∧ regVal t 23=left-1 ∧
      Inc.fromRegs t=Inc.fromRegs s ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left-1<2^w := by
    have h : left<2^w := h23 ▸ (s.get 23).isLt
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h28,h23,hw,hh,hl]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines advance s hs
  refine ⟨t,ht,?_,?_,?_,?_,htm,htb⟩
  · rw [htr]
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,h31]
  · rw [htr]
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,h28]
  · rw [htr]
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,h23]
  · unfold Inc.fromRegs
    rw [htr]
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval]

def writeCode : Code := .seq (saveCode 9 reloadRegs) (saveCode 11 incRegs)

theorem write_runs (s : State w) (d h left : ℕ)
    (h31 : regVal s 31=d) (h28 : regVal s 28=h) (h23 : regVal s 23=left)
    (hf : d+16<2^w) :
    ∃ t,Runs writeCode s t 51 ∧ DynamicAt t d h left (Inc.fromRegs s) ∧
      (∀ x : Word w,Outside x (d+9) 6 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hr : RegValues s reloadRegs [h,left] := by
    change [regVal s 28,regVal s 23]=_
    rw [h28,h23]
  obtain ⟨u,hu,huc,huf,hub,hur⟩ :=
    store_runs s d 9 reloadRegs [h,left] h31 (by simp [reloadRegs]; omega) (by decide) hr
  have hu31 := (hur 31 (by decide)).trans h31
  have hui : RegValues u incRegs (Inc.fromRegs s).words := by
    change [regVal u 24,regVal u 25,regVal u 26,regVal u 27]=_
    simp [Inc.words,Inc.fromRegs,hur 24 (by decide),hur 25 (by decide),
      hur 26 (by decide),hur 27 (by decide)]
  obtain ⟨t,ht,hti,htf,htb,htr⟩ :=
    store_runs u d 11 incRegs (Inc.fromRegs s).words hu31 (by simp [incRegs]; omega) (by decide) hui
  have htc : ValuesAt t d 9 [h,left] := by
    apply values_frame u t d 9 _ huc
    intro j hj
    apply htf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  refine ⟨t,Runs.seq hu ht,⟨htc,hti,(htr 31 (by decide)).trans hu31,
    (htr 23 (by decide)).trans ((hur 23 (by decide)).trans h23)⟩,?_,htb.trans hub⟩
  intro x hx
  rw [htf x (by unfold Outside at *; simp [incRegs]; omega),
    huf x (by unfold Outside at *; simp [reloadRegs]; omega)]

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

def code : Code := .seq CleanRAMLargeUpdateInput.code
  (.seq CleanRAMSelection.code (.seq advanceCode writeCode))

theorem update_runs (s : State w) (d h left : ℕ) (a : Inc)
    (h30 : regVal s 30=d+16) (hf : d+16<2^w)
    (hh : h+1<2^w) (hl : left<2^w) (ha : a.Fits w)
    (hc : ValuesAt s d 9 [h,left]) (hi : ValuesAt s d 11 a.words) :
    ∃ t k b,Runs code s t k ∧ k≤145 ∧ DynamicAt t d (h+1) (left-1) b ∧
      b.Fits w ∧ b.value=(match CleanRAMFinalScore.readOut s with
        | none => a.value
        | some z => CleanStreamSelection.pick a.value (h,z)) ∧
      (∀ x : Word w,Outside x (d+9) 6 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu31,hu28,hu23,huinc,huin,hum,hub⟩ :=
    CleanRAMLargeUpdateInput.reload_runs s d h left a h30 hf (by omega) hl ha hc hi
  obtain ⟨v,j,hv,hvinc,hvm,hvb,hj⟩ := selection_runs u (by omega)
  have hv31 : regVal v 31=d :=
    (congrArg Fin.val (run_frame hv (by decide : preserves 31 CleanRAMSelection.code))).trans hu31
  have hv28 : regVal v 28=h :=
    (congrArg Fin.val (run_frame hv (by decide : preserves 28 CleanRAMSelection.code))).trans hu28
  have hv23 : regVal v 23=left :=
    (congrArg Fin.val (run_frame hv (by decide : preserves 23 CleanRAMSelection.code))).trans hu23
  obtain ⟨z,hz,hz31,hz28,hz23,hzinc,hzm,hzb⟩ := advance_runs v d h left hv31 hv28 hv23 (by omega) hh
  obtain ⟨t,ht,htr,htf,htb⟩ := write_runs z d (h+1) (left-1) hz31 hz28 hz23 hf
  refine ⟨t,1+63+(1+j+(1+7+51)),Inc.fromRegs z,Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),
    by omega,htr,inc_fits z,?_,?_,htb.trans (hzb.trans (hvb.trans hub))⟩
  · rw [hzinc,inc_fromRegs,hvinc,huin,huinc]
    cases CleanRAMFinalScore.readOut s <;> rfl
  · intro x hx
    rw [htf x hx,hzm,hvm,hum]

#print axioms update_runs
end AssemblyP1.CleanRAMLargeUpdate
