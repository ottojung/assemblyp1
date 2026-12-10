import AssemblyP1.CleanRAMFilter
import AssemblyP1.CleanRAMSparseLoop
import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanRAMNearGrid

/-! Actual flat representative-pair filter. Each pair is loaded from
memory, checked using the existing arithmetic program, and either
advances the pointer or terminates the loop with a false result. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMWithinScan
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMSparseAccum (get_of_regVal)
open CleanRAMSparseAccum (FlatMem)
open CleanIntegerFilter CleanLocalFilter
open CleanRAMNearGrid (acode)

-- 16 pair pointer, 17 remaining, 18 training block size, 19 height,
-- 20 minimum, 21 constant one, 22 result. Registers 0..15 are scratch.
def loadPair : List Instr :=
  [.mov 0 18,.mov 1 19,.load 2 16,.bin .add 5 16 21,.load 3 5,.mov 4 20]
def advancePair : List Arith :=
  [.bin .add 16 16 21,.bin .add 16 16 21,.bin .sub 17 17 21]
def normalize : Code := .prim (.bin .eq 22 15 21)
def body : Code := .seq (block loadPair) (.seq CleanRAMFilter.withinCode
  (.seq normalize (.branch 22 (acode advancePair) (.prim (.imm 17 0)))))
def code : Code := .loop 17 body

structure Ready {w : ℕ} (s : State w) (ptr left m h k : ℕ) : Prop where
  pointer : regVal s 16=ptr
  remaining : regVal s 17=left
  train : regVal s 18=m
  height : regVal s 19=h
  minimum : regVal s 20=k
  one : regVal s 21=1
  ok : regVal s 22=1

theorem load_values {w : ℕ} (s : State w) (ptr left m h k : ℕ) (p : ℕ×ℕ)
    (hr : Ready s ptr left m h k) (hf : ptr+1<2^w)
    (ha : p.1<2^w) (hc : p.2<2^w)
    (hm0 : s.mem (encode w ptr)=encode w p.1)
    (hm1 : s.mem (encode w (ptr+1))=encode w p.2) :
    let u := execBlock loadPair s
    regVal u 0=m ∧ regVal u 1=h ∧ regVal u 2=p.1 ∧
      regVal u 3=p.2 ∧ regVal u 4=k ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  let a := execBlock [.mov 0 18,.mov 1 19] s
  let b := (Instr.load 2 16).exec a
  let c := (Instr.bin .add 5 16 21).exec b
  let u := execBlock [.load 3 5,.mov 4 20] c
  have ha16 : regVal a 16=ptr := by simpa [a,execBlock,Instr.exec,at_put_other] using hr.pointer
  have ha21 : regVal a 21=1 := by simpa [a,execBlock,Instr.exec,at_put_other] using hr.one
  have hb2 : regVal b 2=p.1 := by
    change (a.mem (a.get 16)).val=_
    rw [get_of_regVal a 16 _ ha16 (by omega),show a.mem=s.mem from rfl,hm0,encode_exact _ _ ha]
  have hb16 : regVal b 16=ptr := by simpa [b,Instr.exec,at_put_other] using ha16
  have hb21 : regVal b 21=1 := by simpa [b,Instr.exec,at_put_other] using ha21
  have hc5 : regVal c 5=ptr+1 := by
    change (CleanRAMArithmetic.add (b.get 16) (b.get 21)).val=_
    rw [add_exact _ _ (by change regVal b 16+regVal b 21<2^w; rw [hb16,hb21]; exact hf)]
    change regVal b 16+regVal b 21=_
    rw [hb16,hb21]
  have hu3 : regVal u 3=p.2 := by
    change regVal ((Instr.load 3 5).exec c) 3=_
    change (c.mem (c.get 5)).val=_
    rw [get_of_regVal c 5 _ hc5 hf,show c.mem=s.mem from rfl,hm1,encode_exact _ _ hc]
  have hu0 : regVal u 0=m := by
    simp only [u,c,b,a,execBlock,List.foldl,Instr.exec,regVal]
    repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]
    exact hr.train
  have hu1 : regVal u 1=h := by
    simp only [u,c,b,a,execBlock,List.foldl,Instr.exec,regVal]
    repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]
    exact hr.height
  have hu2 : regVal u 2=p.1 := by simpa [u,c,execBlock,Instr.exec,at_put_other] using hb2
  have hu4 : regVal u 4=k := by
    simp only [u,c,b,a,execBlock,List.foldl,Instr.exec,regVal]
    repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]
    exact hr.minimum
  exact ⟨hu0,hu1,hu2,hu3,hu4,rfl,rfl⟩

theorem load_frame (r : Reg) (hr : 16≤r.val) : preserves r (block loadPair) := by
  have hne (j : Reg) (hj : j.val<16) : r≠j := by intro e; rw [e] at hr; omega
  simp [loadPair,block,preserves,preservesInstr]
  all_goals repeat first | apply And.intro | exact hne _ (by decide) | trivial

theorem within_frame (r : Reg) (hr : 16≤r.val) :
    preserves r CleanRAMFilter.withinCode := by
  have hne (j : Reg) (hj : j.val<16) : r≠j := by intro e; rw [e] at hr; omega
  simp [CleanRAMFilter.withinCode,CleanRAMFilter.tolerance,Arith.instr,block,preserves,preservesInstr]
  all_goals repeat first | apply And.intro | exact hne _ (by decide) | trivial

theorem norm_flag {w : ℕ} (s : State w) (hw : 1<2^w)
    (h21 : regVal s 21=1) :
    let u := (Instr.bin .eq 22 15 21).exec s
    regVal u 22=(if regVal s 15=1 then 1 else 0) := by
  change (Bin.eq.eval (s.get 15) (s.get 21)).val=_
  rw [natEval_exact .eq _ _ (by simp [natEval]; split <;> omega)]
  change (if regVal s 15=regVal s 21 then 1 else 0)=_
  rw [h21]

theorem advance_runs {w : ℕ} (s : State w) (ptr left m h k : ℕ)
    (hr : Ready s ptr (left+1) m h k) (hf : ptr+2<2^w) :
    ∃ u,Runs (acode advancePair) s u 7 ∧ Ready u (ptr+2) left m h k ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  obtain ⟨hp,hl,hm,hh,hk,ho,h22⟩ := hr
  have hleft : left+1<2^w := hl ▸ (s.get 17).isLt
  have hs : Safe w advancePair (regVal s) := by
    simp [advancePair,Safe,Arith.result,Arith.update,Arith.dst,natEval,hp,hl,ho]
    omega
  obtain ⟨u,hu,hv,hum,hub⟩ := block_refines advancePair s hs
  refine ⟨u,hu,⟨?_,?_,?_,?_,?_,?_,?_⟩,hum,hub⟩ <;>
    rw [hv] <;> simp [advancePair,calculate,Arith.result,Arith.update,Arith.dst,natEval,hp,hl,hm,hh,hk,ho,h22]

theorem body_runs {n L h k : ℕ} (s : State (width n L)) (ptr left : ℕ)
    (p : ℕ×ℕ) (hL : 2≤L) (hh : h≤n+L) (hk : k≤n/3)
    (hp : p.1≤h ∧ p.2≤n/3)
    (hr : Ready s ptr (left+1) (n/3) h k) (hf : ptr+2<2^width n L)
    (hm0 : s.mem (encode _ ptr)=encode _ p.1)
    (hm1 : s.mem (encode _ (ptr+1))=encode _ p.2) :
    ∃ u j,Runs body s u j ∧ u.mem=s.mem ∧ u.bits=s.bits ∧ j≤52 ∧
      (if within (n/3) h p.1 p.2 k then
        Ready u (ptr+2) left (n/3) h k
      else regVal u 17=0 ∧ regVal u 22=0) := by
  have hw := filter_bound_fit n L hL
  have ha : p.1<2^width n L := by nlinarith
  have hc : p.2<2^width n L := by
    have := Nat.div_le_self n 3
    nlinarith
  let a := execBlock loadPair s
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ham,hab⟩ := load_values s ptr (left+1) (n/3) h k p
    hr (by omega) ha hc hm0 hm1
  have haCode : Runs (block loadPair) s a 13 := block_runs loadPair s
  obtain ⟨b,hb,hcheck,hbm,hbb⟩ := CleanRAMFilter.within_actual a hL hh hp.1 hp.2 hk
    ha0 ha1 ha2 ha3 ha4
  have hv (r : Reg) (hr : 16≤r.val) : regVal b r=regVal s r :=
    (congrArg Fin.val (run_frame hb (within_frame r hr))).trans
      (congrArg Fin.val (run_frame haCode (load_frame r hr)))
  let c := (Instr.bin .eq 22 15 21).exec b
  have hc22 : regVal c 22=(if within (n/3) h p.1 p.2 k then 1 else 0) := by
    rw [norm_flag b (by omega) ((hv 21 (by decide)).trans hr.one)]
    simp only [hcheck]
  have hcFrame (r : Reg) (h22 : r≠22) (hr : 16≤r.val) : regVal c r=regVal s r :=
    (congrArg Fin.val (instr_frame r (.bin .eq 22 15 21) b h22)).trans (hv r hr)
  have hcCode : Runs normalize b c 1 := Runs.prim _ _
  have hcm : c.mem=s.mem := hbm.trans ham
  have hcb : c.bits=s.bits := hbb.trans hab
  by_cases hpass : within (n/3) h p.1 p.2 k
  · have hcok : regVal c 22=1 := by rw [hc22,ite_eq_left hpass]
    have hcr : Ready c ptr (left+1) (n/3) h k :=
      ⟨(hcFrame 16 (by decide) (by decide)).trans hr.pointer,
        (hcFrame 17 (by decide) (by decide)).trans hr.remaining,
        (hcFrame 18 (by decide) (by decide)).trans hr.train,
        (hcFrame 19 (by decide) (by decide)).trans hr.height,
        (hcFrame 20 (by decide) (by decide)).trans hr.minimum,
        (hcFrame 21 (by decide) (by decide)).trans hr.one,hcok⟩
    obtain ⟨u,hu,hur,hum,hub⟩ := advance_runs c ptr left (n/3) h k hcr hf
    have hgo : (c.get 22).val≠0 := by change regVal c 22≠0; rw [hcok]; decide
    refine ⟨u,52,Runs.seq haCode (Runs.seq hb (Runs.seq hcCode (Runs.yes hgo hu))),
      hum.trans hcm,hub.trans hcb,le_rfl,by simpa [hpass] using hur⟩
  · have hcz : (c.get 22).val=0 := by change regVal c 22=0; rw [hc22,ite_eq_right hpass]
    let u := (Instr.imm 17 0).exec c
    have hu17 : regVal u 17=0 := by
      change (encode (width n L) 0).val=0
      exact encode_exact _ _ (Nat.two_pow_pos _)
    have hu22 : regVal u 22=0 := by
      change regVal (c.put 17 (encode _ 0)) 22=0
      rw [at_put_other _ _ _ _ (by decide)]
      exact hcz
    refine ⟨u,46,Runs.seq haCode (Runs.seq hb (Runs.seq hcCode (Runs.no hcz (Runs.prim (.imm 17 0) c)))),
      hcm,hcb,by decide,by simp [hpass,hu17,hu22]⟩

theorem scan_runs {n L h k : ℕ} (s : State (width n L)) (ptr : ℕ)
    (ps : List (ℕ×ℕ)) (hL : 2≤L) (hh : h≤n+L) (hk : k≤n/3)
    (hp : ∀ p∈ps,p.1≤h ∧ p.2≤n/3)
    (hr : Ready s ptr ps.length (n/3) h k)
    (hf : ptr+2*ps.length<2^width n L) (hm : FlatMem s ptr ps) :
    ∃ u j,Runs code s u j ∧ u.mem=s.mem ∧ u.bits=s.bits ∧
      regVal u 22=(if ps.all (fun p=>decide (within (n/3) h p.1 p.2 k)) then 1 else 0) ∧
      j≤53*ps.length+1 := by
  induction ps generalizing s ptr with
  | nil => exact ⟨s,1,Runs.done hr.remaining,rfl,rfl,hr.ok,by simp⟩
  | cons p ps ih =>
    have hhead := CleanRAMSparseLoop.flat_head s ptr p ps hm
    have hf' : ptr+2<2^width n L := by simp at hf; omega
    obtain ⟨b,j,hb,hbm,hbb,hj,hres⟩ := body_runs s ptr ps.length p hL hh hk
      (hp p List.mem_cons_self) hr hf' hhead.1 hhead.2
    have hgo : (s.get 17).val≠0 := by change regVal s 17≠0; rw [hr.remaining]; simp
    by_cases hpass : within (n/3) h p.1 p.2 k
    · rw [ite_eq_left hpass] at hres
      have htail : FlatMem b (ptr+2) ps := by
        intro i hi
        rw [hbm]
        exact CleanRAMSparseLoop.flat_tail s ptr p ps hm i hi
      obtain ⟨u,ju,hu,hum,hub,hval,hju⟩ := ih b (ptr+2)
        (fun p hp'=>hp p (List.mem_cons_of_mem _ hp')) hres
        (by simp at hf; omega) htail
      refine ⟨u,1+j+ju,Runs.more hgo hb hu,hum.trans hbm,hub.trans hbb,?_,by simp; omega⟩
      have hdec : decide (within (n/3) h p.1 p.2 k)=true := decide_eq_true hpass
      change regVal u 22=(if (decide (within (n/3) h p.1 p.2 k) &&
        ps.all (fun p=>decide (within (n/3) h p.1 p.2 k))) then 1 else 0)
      rw [hdec,Bool.true_and]
      exact hval
    · rw [ite_eq_right hpass] at hres
      refine ⟨b,1+j+1,Runs.more hgo hb (Runs.done hres.1),hbm,hbb,?_,by simp; omega⟩
      have hdec : decide (within (n/3) h p.1 p.2 k)=false := decide_eq_false hpass
      change regVal b 22=(if (decide (within (n/3) h p.1 p.2 k) &&
        ps.all (fun p=>decide (within (n/3) h p.1 p.2 k))) then 1 else 0)
      rw [hdec,Bool.false_and]
      exact hres.2

#print axioms scan_runs
end AssemblyP1.CleanRAMWithinScan
