import AssemblyP1.CleanRAMNearMaterialize
import AssemblyP1.CleanRAMLocalCertificate

/-! Checked overlap and materialization in one fixed RAM code block.
For each enumerated height/displacement, both read bases and the output
base are retained in reserved registers. A rejected placement leaves
all memory unchanged. An accepted placement writes exactly the candidate
region and returns a flag. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPlacement
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMCopy CleanRAMRegisterFrame ResearchQuestions CleanPlacementScan
open CleanNearEnumerator CleanLinearRuntime CleanWorkAccounting CleanNearRuntime

-- Inputs 10=uBase, 11=dst, 12=vBase, 13=L, 14=h, 15=d.
def pre : List Instr :=
  [.bin .add 0 10 15,.mov 1 12,.bin .sub 2 13 15]
def flagCode : List Instr := [.imm 9 1,.bin .eq 9 3 9]
def matSetup : List Instr :=
  [.mov 0 10,.mov 1 11,.mov 2 13,.imm 4 1,
   .mov 5 12,.mov 6 13,.mov 7 14,.mov 8 15]
def scan : Code := .seq (block pre) CleanRAMPlacement.code
def accept : Code := .seq (block matSetup) CleanRAMNearMaterialize.code
def code : Code :=
  .seq scan (.seq (block flagCode) (.branch 9 accept .skip))

structure Inputs {w : ℕ} (s : State w) (uBase vBase dst L h d : ℕ) : Prop where
  first : regVal s 10=uBase
  output : regVal s 11=dst
  second : regVal s 12=vBase
  len : regVal s 13=L
  height : regVal s 14=h
  disp : regVal s 15=d

theorem scan_preserves (r : Reg) (hr : 10≤r.val) : preserves r scan := by
  have h0 : r≠0 := by intro h; have e : r.val=0 := congrArg Fin.val h; omega
  have h1 : r≠1 := by intro h; have e : r.val=1 := congrArg Fin.val h; omega
  have h2 : r≠2 := by intro h; have e : r.val=2 := congrArg Fin.val h; omega
  have h3 : r≠3 := by intro h; have e : r.val=3 := congrArg Fin.val h; omega
  have h4 : r≠4 := by intro h; have e : r.val=4 := congrArg Fin.val h; omega
  have h5 : r≠5 := by intro h; have e : r.val=5 := congrArg Fin.val h; omega
  have h6 : r≠6 := by intro h; have e : r.val=6 := congrArg Fin.val h; omega
  simp [scan,pre,CleanRAMPlacement.code,CleanRAMPlacement.init,
    CleanRAMPlacement.body,compareCells,advanceCells,block,preserves,preservesInstr,
    h0,h1,h2,h3,h4,h5,h6]

theorem flag_preserves (r : Reg) (hr : 10≤r.val) : preserves r (block flagCode) := by
  have h : r≠9 := by intro e; have he : r.val=9 := congrArg Fin.val e; omega
  simp [flagCode,block,preserves,preservesInstr,h]

theorem accept_preserves : preserves 9 accept := by
  simp [accept,matSetup,CleanRAMNearMaterialize.code,CleanRAMNearMaterialize.tailSetup,
    CleanRAMCopy.code,CleanRAMCopy.body,bodyInstrs,block,preserves,preservesInstr]

theorem pre_values {w : ℕ} (s : State w) (uBase vBase dst L h d : ℕ)
    (hu : uBase+L<2^w) (hd : d≤L) (hr : Inputs s uBase vBase dst L h d) :
    let t := execBlock pre s
    regVal t 0=uBase+d ∧ regVal t 1=vBase ∧ regVal t 2=L-d ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.bin .add 0 10 15).exec s
  have ha : regVal a 0=uBase+d := by
    change (CleanRAMArithmetic.add (s.get 10) (s.get 15)).val=_
    rw [add_exact _ _ (by change regVal s 10+regVal s 15<2^w; rw [hr.first,hr.disp]; omega)]
    change regVal s 10+regVal s 15=_
    rw [hr.first,hr.disp]
  let b := (Instr.mov 1 12).exec a
  have hb : regVal b 1=vBase := by
    change regVal a 12=_
    simpa [a,Instr.exec,at_put_other] using hr.second
  let t := (Instr.bin .sub 2 13 15).exec b
  have hb13 : regVal b 13=L := by
    simpa [b,a,Instr.exec,at_put_other] using hr.len
  have hb15 : regVal b 15=d := by
    simpa [b,a,Instr.exec,at_put_other] using hr.disp
  have ht : regVal t 2=L-d := by
    change (CleanRAMArithmetic.sub (b.get 13) (b.get 15)).val=_
    rw [sub_exact]
    change regVal b 13-regVal b 15=_
    rw [hb13,hb15]
  change regVal t 0=_ ∧ regVal t 1=_ ∧ regVal t 2=_ ∧ t.mem=s.mem ∧ t.bits=s.bits
  exact ⟨by simpa [t,b,Instr.exec,at_put_other] using ha,
    by simpa [t,Instr.exec,at_put_other] using hb,ht,rfl,rfl⟩

theorem scan_runs {w L : ℕ} (s : State w) (uBase vBase dst h d : ℕ)
    (u v : DNARead L) (hd : d≤L) (hw : 4≤2^w)
    (hu : uBase+L<2^w) (hv : vBase+L<2^w)
    (huR : ReadAt s uBase u) (hvR : ReadAt s vBase v)
    (hr : Inputs s uBase vBase dst L h d) :
    ∃ t k,Runs scan s t k ∧
      (regVal t 3=1 ↔ agreeScan L d u v=true) ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      Inputs t uBase vBase dst L h d ∧ k≤18*(L-d)+15 := by
  let a := execBlock pre s
  obtain ⟨ha0,ha1,ha2,ham,hab⟩ := pre_values s uBase vBase dst L h d hu hd hr
  have hu' : ReadAt a uBase u := by intro i; rw [ham]; exact huR i
  have hv' : ReadAt a vBase v := by intro i; rw [ham]; exact hvR i
  obtain ⟨t,k,ht,hm,hb,hrv,hk⟩ := actual_overlap_runs a uBase vBase d u v hd hw hu hv hu' hv' ha0 ha1 ha2
  have hrun : Runs scan s t (8+k) := Runs.seq (block_runs pre s) ht
  have hframe (r : Reg) (hh : 10≤r.val) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (scan_preserves r hh))
  exact ⟨t,8+k,hrun,hrv,hm.trans ham,hb.trans hab,
    ⟨(hframe 10 (by decide)).trans hr.first,
     (hframe 11 (by decide)).trans hr.output,
     (hframe 12 (by decide)).trans hr.second,
     (hframe 13 (by decide)).trans hr.len,
     (hframe 14 (by decide)).trans hr.height,
     (hframe 15 (by decide)).trans hr.disp⟩,by omega⟩

theorem flag_values {w : ℕ} (s : State w) (hw : 1<2^w) :
    let t := execBlock flagCode s
    regVal t 9=(if regVal s 3=1 then 1 else 0) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.imm 9 1).exec s
  have ha : regVal a 9=1 := by simp [a,Instr.exec,encode_exact _ _ hw]
  have ha3 : regVal a 3=regVal s 3 := by simp [a,Instr.exec,at_put_other]
  have he : a.get 3=a.get 9 ↔ regVal s 3=1 := by
    constructor
    · intro h
      have h' := congrArg Fin.val h
      change regVal a 3=regVal a 9 at h'
      rw [ha3,ha] at h'
      exact h'
    · intro h
      apply Fin.ext
      change regVal a 3=regVal a 9
      rw [ha3,ha,h]
  let t := (Instr.bin .eq 9 3 9).exec a
  refine ⟨?_,rfl,rfl⟩
  change (Bin.eval .eq (a.get 3) (a.get 9)).val=_
  unfold Bin.eval
  simp only [he]
  apply encode_exact
  split <;> omega

theorem mat_setup {w : ℕ} (s : State w) (uBase vBase dst L h d : ℕ)
    (hw : 1<2^w) (hr : Inputs s uBase vBase dst L h d) :
    let t := execBlock matSetup s
    Ready t uBase dst L ∧ regVal t 5=vBase ∧ regVal t 6=L ∧ regVal t 7=h ∧ regVal t 8=d ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl,rfl⟩ <;>
    simp [matSetup,execBlock,Instr.exec,regVal,State.get,State.put,Function.update,
      show (encode w 1).val=1 from encode_exact _ _ hw] <;>
    first | exact hr.first | exact hr.second | exact hr.output | exact hr.len | exact hr.height | exact hr.disp

/-- One enumerated candidate: return None without writing memory, or
exactly materialize the word selected by placeScan?. The branch result
is kept in register 9 independently of the final DNA symbol. -/
theorem placement_runs {w L h : ℕ} (s : State w) (uBase vBase dst d : ℕ)
    (u v : DNARead L) (hd : d≤L) (hh : L≤h) (hcover : h≤d+L)
    (hw : 4≤2^w)
    (huR : ReadAt s uBase u) (hvR : ReadAt s vBase v)
    (hu : uBase+L<2^w) (hv : vBase+L<2^w) (hout : dst+h<2^w)
    (husep : uBase+L ≤ dst ∨ dst+h ≤ uBase)
    (hvsep : vBase+L ≤ dst ∨ dst+h ≤ vBase)
    (hr : Inputs s uBase vBase dst L h d) :
    ∃ t k,Runs code s t k ∧
      (match placeScan? L h d u v with
      | none => regVal t 9=0 ∧ t.mem=s.mem
      | some f => regVal t 9=1 ∧ ReadAt t dst f) ∧
      (∀ p : Word w,Outside p dst h → t.mem p=s.mem p) ∧ t.bits=s.bits ∧
      k≤18*(L-d)+12*h+52 := by
  obtain ⟨a,ka,ha,has,ham,hab,har,hka⟩ := scan_runs s uBase vBase dst h d u v hd hw hu hv huR hvR hr
  let b := execBlock flagCode a
  have hbr := block_runs flagCode a
  obtain ⟨hbf,hbm,hbb⟩ := flag_values a (by omega)
  have hframe (r : Reg) (hh : 10≤r.val) : regVal b r=regVal a r :=
    congrArg Fin.val (run_frame hbr (flag_preserves r hh))
  have hbin : Inputs b uBase vBase dst L h d :=
    ⟨(hframe 10 (by decide)).trans har.first,
     (hframe 11 (by decide)).trans har.output,
     (hframe 12 (by decide)).trans har.second,
     (hframe 13 (by decide)).trans har.len,
     (hframe 14 (by decide)).trans har.height,
     (hframe 15 (by decide)).trans har.disp⟩
  by_cases hs : agreeScan L d u v=true
  · have hb1 : regVal b 9=1 := by rw [hbf,ite_eq_left (has.mpr hs)]
    let c := execBlock matSetup b
    obtain ⟨hcr,hc5,hc6,hc7,hc8,hcm,hcb⟩ := mat_setup b uBase vBase dst L h d (by omega) hbin
    have hcu : ReadAt c uBase u := by intro i; rw [hcm,hbm,ham]; exact huR i
    have hcv : ReadAt c vBase v := by intro i; rw [hcm,hbm,ham]; exact hvR i
    obtain ⟨t,f,ht,hp,hf,hm,hbit⟩ := CleanRAMNearMaterialize.materialize_runs c uBase vBase dst d u v hd hh hcover hs
      hcu hcv hu hv hout husep hvsep hcr hc5 hc6 hc7 hc8
    have hacc : Runs accept b t (12*h+29) := by
      have hrun := Runs.seq (block_runs matSetup b) ht
      simpa [accept,matSetup,show ∀ j : ℕ,1+17+(12*j+11)=12*j+29 by omega] using hrun
    have h9 : regVal t 9=1 :=
      (congrArg Fin.val (run_frame hacc accept_preserves)).trans hb1
    have hgo : (b.get 9).val≠0 := by change regVal b 9≠0; rw [hb1]; decide
    have hrun : Runs code s t (ka+12*h+37) := by
      have ht' := Runs.seq ha (Runs.seq hbr (Runs.yes (b:=.skip) hgo hacc))
      simpa [code,flagCode,show ∀ a j : ℕ,1+a+(1+5+(1+(12*j+29)))=a+12*j+37 by omega] using ht'
    refine ⟨t,ka+12*h+37,hrun,?_,?_,hbit.trans (hcb.trans (hbb.trans hab)),by omega⟩
    · rw [hp]
      exact ⟨h9,hf⟩
    · intro p hp
      rw [hm p hp,hcm,hbm,ham]
  · have hb0 : regVal b 9=0 := by rw [hbf,ite_eq_right (fun h=>hs (has.mp h))]
    have hrun : Runs code s b (ka+9) := by
      have ht := Runs.seq ha (Runs.seq hbr (Runs.no (a:=accept) hb0 (Runs.skip b)))
      simpa [code,flagCode,show ∀ a : ℕ,1+a+(1+5+2)=a+9 by omega] using ht
    refine ⟨b,ka+9,hrun,?_,?_,hbb.trans hab,by omega⟩
    · simpa [placeScan?,hd,hcover,hs,hb0] using hbm.trans ham
    · intro p _
      rw [hbm,ham]

theorem grid_valid {L rmax h d : ℕ} (hp : (h,d)∈nearPairList L rmax) :
    d≤L ∧ L≤h ∧ h≤d+L ∧ h≤L+rmax := by
  unfold nearPairList at hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  have hi' := List.mem_range.mp hi
  obtain ⟨hh,hd⟩ := Prod.mk.inj he
  omega

/-- Sum the cost of the complete placement subprogram (including
rejected placements) over the real enumeration budget. -/
theorem all_placement_budget (L n t : ℕ) (hL : 2≤L) :
    (36*L+52)*nearAttempts L n t≤1984*n*L := by
  have h := attempt_scaled_le L n t
  have hc : 36*L+52≤62*L := by omega
  calc
    _ ≤ (62*L)*nearAttempts L n t := Nat.mul_le_mul_right _ hc
    _ = 62*(L*nearAttempts L n t) := by ring
    _ ≤ 62*(32*n*L) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

#print axioms placement_runs
#print axioms grid_valid
#print axioms all_placement_budget
end AssemblyP1.CleanRAMNearPlacement
