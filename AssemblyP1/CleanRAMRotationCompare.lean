import AssemblyP1.CleanRAMBooth

/-! Compare two circular words at given rotations, by actual modular
addresses and loads. The two input regions are read-only. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRotationCompare
open ResearchQuestions CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame CleanMinRotation
variable {w L : ℕ}

structure Ready (s : State w) (src a b pos left : ℕ) (ok : Bool) (L : ℕ) : Prop where
  ptr : regVal s 31=src
  size : regVal s 26=L
  anchor : regVal s 23=a
  start : regVal s 17=b
  cursor : regVal s 0=pos
  count : regVal s 2=left
  flag : regVal s 27=ok.toNat

def addresses : List Arith :=
  [.bin .add 8 23 0,.bin .mod 8 8 26,.bin .add 9 17 0,.bin .mod 9 9 26,.bin .add 9 31 9]
def reads : List Instr := [.load 10 8,.load 11 9]
def update : List Arith := [.bin .eq 12 10 11,.bin .mul 27 27 12,.imm 5 1,.bin .add 0 0 5,.bin .sub 2 2 5]
def body : Code := .seq (block (addresses.map Arith.instr)) (.seq (block reads) (block (update.map Arith.instr)))
def code : Code := .loop 2 body

theorem body_runs (s : State w) (src a b pos left : ℕ) (ok : Bool) (u v : DNARead L)
    (hL : 0<L) (ha : a<L) (hb : b<L) (hpos : pos+left+1≤L)
    (hw : 4*L+4<2^w) (hf : src+L<2^w)
    (hu : ReadAt s 0 u) (hv : ReadAt s src v)
    (hr : Ready s src a b pos (left+1) ok L) :
    ∃ t,Runs body s t 29 ∧
      Ready t src a b (pos+1) left (ok && decide (get u hL a pos=get v hL b pos)) L ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hm1 := Nat.mod_lt (a+pos) hL
  have hm2 := Nat.mod_lt (b+pos) hL
  have hs : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.anchor,hr.cursor,hr.start,hr.size,hr.ptr,
      show a+pos<2^w by omega,show b+pos<2^w by omega,
      show (a+pos)%L<2^w by omega,show (b+pos)%L<2^w by omega,show src+(b+pos)%L<2^w by omega]
  obtain ⟨x,hx,hxv,hxm,hxb⟩ := block_refines addresses s hs
  have hx8 : regVal x 8=(a+pos)%L := by rw [hxv]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.anchor,hr.cursor,hr.size]
  have hx9 : regVal x 9=src+(b+pos)%L := by rw [hxv]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.start,hr.cursor,hr.size,hr.ptr]
  let i : Fin L := ⟨(a+pos)%L,hm1⟩
  let j : Fin L := ⟨(b+pos)%L,hm2⟩
  let y := execBlock reads x
  have hy10 : regVal y 10=(u i).val := by
    change regVal ((Instr.load 11 9).exec ((Instr.load 10 8).exec x)) 10=_
    rw [show regVal ((Instr.load 11 9).exec ((Instr.load 10 8).exec x)) 10=regVal ((Instr.load 10 8).exec x) 10 from by rfl]
    change (x.mem (x.get 8)).val=_
    rw [get_of_regVal x 8 _ hx8 (by omega),hxm]
    simpa only [Nat.zero_add] using congrArg Fin.val (hu i) |>.trans (encode_exact _ _ (by have := (u i).isLt; omega))
  have hy11 : regVal y 11=(v j).val := by
    change (((Instr.load 10 8).exec x).mem (((Instr.load 10 8).exec x).get 9)).val=_
    change (x.mem (x.get 9)).val=_
    rw [get_of_regVal x 9 _ hx9 (by omega),hxm,hv j,encode_exact _ _ (by have := (v j).isLt; omega)]
  have hyr (r : Reg) (h : r∈[0,2,17,23,26,27,31]) : regVal y r=regVal s r := by
    have hp : preserves r (.seq (block (addresses.map Arith.instr)) (block reads)) := by
      simp at h
      rcases h with h|h|h|h|h|h|h <;> subst r <;> simp [addresses,reads,block,preserves,preservesInstr,Arith.instr]
    exact congrArg Fin.val (run_frame (Runs.seq hx (block_runs reads x)) hp)
  have hy0 := (hyr 0 (by simp)).trans hr.cursor
  have hy2 := (hyr 2 (by simp)).trans hr.count
  have hy27 := (hyr 27 (by simp)).trans hr.flag
  have heq : ((u i).val=(v j).val) = (u i=v j) := propext ⟨Fin.ext,congrArg Fin.val⟩
  have hs' : Safe w update (regVal y) := by
    simp [update,Safe,Arith.result,Arith.update,Arith.dst,natEval,hy10,hy11,hy0,hy2,hy27,
      show 1<2^w by omega,show pos+1<2^w by omega,show left<2^w by omega]
    have hok : ok.toNat≤1 := by cases ok <;> decide
    split_ifs <;> omega
  obtain ⟨t,ht,htv,htm,htb⟩ := block_refines update y hs'
  refine ⟨t,?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,htm.trans hxm,htb.trans hxb⟩
  · exact Runs.seq hx (Runs.seq (block_runs reads x) ht)
  · rw [htv]; simp [update,calculate,Arith.update,Arith.dst]; exact (hyr 31 (by simp)).trans hr.ptr
  · rw [htv]; simp [update,calculate,Arith.update,Arith.dst]; exact (hyr 26 (by simp)).trans hr.size
  · rw [htv]; simp [update,calculate,Arith.update,Arith.dst]; exact (hyr 23 (by simp)).trans hr.anchor
  · rw [htv]; simp [update,calculate,Arith.update,Arith.dst]; exact (hyr 17 (by simp)).trans hr.start
  · rw [htv]; simp [update,calculate,Arith.result,Arith.update,Arith.dst,natEval,hy0]
  · rw [htv]; simp [update,calculate,Arith.result,Arith.update,Arith.dst,natEval,hy2]
  · rw [htv]; simp [update,calculate,Arith.result,Arith.update,Arith.dst,natEval,hy27,hy10,hy11,heq]
    change (if u i=v j then ok.toNat else 0)=(ok && decide (u i=v j)).toNat
    cases ok <;> by_cases he : u i=v j <;> simp [he]

theorem loop_runs (s : State w) (src a b pos left : ℕ) (ok : Bool) (u v : DNARead L)
    (hL : 0<L) (ha : a<L) (hb : b<L) (hpos : pos+left≤L)
    (hw : 4*L+4<2^w) (hf : src+L<2^w)
    (hu : ReadAt s 0 u) (hv : ReadAt s src v)
    (hr : Ready s src a b pos left ok L) :
    ∃ t k,Runs code s t k ∧ k≤30*left+1 ∧
      regVal t 27=(if ok=true ∧ ∀ j<left,get u hL a (pos+j)=get v hL b (pos+j) then 1 else 0) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction left generalizing s pos ok with
  | zero =>
    refine ⟨s,1,Runs.done hr.count,by omega,?_,rfl,rfl⟩
    cases ok <;> simp [hr.flag]
  | succ left ih =>
    let ok' := ok && decide (get u hL a pos=get v hL b pos)
    obtain ⟨x,hx,hxr,hxm,hxb⟩ := body_runs s src a b pos left ok u v hL ha hb (by omega) hw hf hu hv hr
    obtain ⟨t,k,ht,hk,hflag,htm,htb⟩ := ih x (pos+1) ok' (by omega)
      (by intro i; rw [hxm]; exact hu i) (by intro i; rw [hxm]; exact hv i) hxr
    have hg : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.count]; omega
    refine ⟨t,1+29+k,Runs.more hg hx ht,by omega,?_,htm.trans hxm,htb.trans hxb⟩
    rw [hflag]
    have he : (ok'=true ∧ ∀ j<left,get u hL a (pos+1+j)=get v hL b (pos+1+j)) ↔
      ok=true ∧ ∀ j<left+1,get u hL a (pos+j)=get v hL b (pos+j) := by
      simp only [ok',Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ho,h0⟩,hs⟩
        refine ⟨ho,?_⟩
        intro j hj
        cases j with
        | zero => simpa using h0
        | succ j => simpa only [Nat.add_assoc,Nat.add_comm 1 j,Nat.succ_eq_add_one] using hs j (by omega)
      · rintro ⟨ho,hs⟩
        exact ⟨⟨ho,by simpa using hs 0 (by omega)⟩,fun j hj=>by
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hs (j+1) (by omega)⟩
    by_cases hh : ok'=true ∧ ∀ j<left,get u hL a (pos+1+j)=get v hL b (pos+1+j)
    · rw [ite_eq_left hh,ite_eq_left (he.mp hh)]
    · rw [ite_eq_right hh,ite_eq_right (fun h=>hh (he.mpr h))]

#print axioms loop_runs
end AssemblyP1.CleanRAMRotationCompare
