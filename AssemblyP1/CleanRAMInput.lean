import AssemblyP1.CleanRAMPlacement
import AssemblyP1.CleanRAMMachineStep
import AssemblyP1.CleanExplicitOutput

/-! The initial RAM input contains exactly nL DNA words in row-major
order. An arbitrary read offset is computed with explicit arithmetic,
not an oracle returning a read. The sequential confidence tape is
separate; its unconsumed suffix need not be placed in RAM. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMInput
open ResearchQuestions CleanExplicitOutput
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement

def InputRegion {w n L : ℕ} (s : State w) (base : ℕ) (r : Input n L) : Prop :=
  ∀ (i : Fin n) (j : Fin L),s.mem (encode w (base+i.val*L+j.val))=
    encode w ((r.get i).get j).val

theorem region_read {w n L : ℕ} (s : State w) (base : ℕ) (r : Input n L)
    (hr : InputRegion s base r) (i : Fin n) :
    ReadAt s (base+i.val*L) (readAt r i) := by
  intro j
  exact hr i j

theorem row_bound {n L : ℕ} (i : Fin n) (base : ℕ) :
    base+i.val*L+L≤base+n*L := by
  have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  omega

/-- The mathematical encoding describes initial memory, not a runtime
preprocessing call. It is the standard explicit read input of the RAM. -/
def inputMemory {w n L : ℕ} (r : Input n L) : Word w → Word w := fun a =>
  if h : a.val<n*L then
    let i : Fin n := ⟨a.val/L,(Nat.div_lt_iff_lt_mul (by
      by_contra hl
      have he : L=0 := by omega
      simp [he] at h)).2 (by simpa [Nat.mul_comm] using h)⟩
    let j : Fin L := ⟨a.val%L,Nat.mod_lt _ (by
      by_contra hl
      have he : L=0 := by omega
      simp [he] at h)⟩
    encode w ((r.get i).get j).val
  else encode w 0

theorem inputMemory_spec {w n L : ℕ} (r : Input n L) (hw : n*L<2^w)
    (i : Fin n) (j : Fin L) :
    inputMemory r (encode w (i.val*L+j.val))=encode w ((r.get i).get j).val := by
  have hL : 0<L := Nat.zero_lt_of_lt j.isLt
  have hi : i.val*L+L≤n*L := by simpa using row_bound i 0
  have hj : i.val*L+j.val<n*L := by omega
  have he : (encode w (i.val*L+j.val)).val=i.val*L+j.val :=
    encode_exact _ _ (hj.trans hw)
  unfold inputMemory
  rw [dite_eq_left (by omega)]
  simp only [he]
  have hdiv : (i.val*L+j.val)/L=i.val := by
    rw [Nat.mul_comm i.val L,Nat.mul_add_div hL]
    simp [Nat.div_eq_of_lt j.isLt]
  have hmod : (i.val*L+j.val)%L=j.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have hi' : (⟨(i.val*L+j.val)/L,by rw [hdiv]; exact i.isLt⟩ : Fin n)=i :=
    Fin.ext hdiv
  have hj' : (⟨(i.val*L+j.val)%L,by rw [hmod]; exact j.isLt⟩ : Fin L)=j :=
    Fin.ext hmod
  rw [hi',hj']

def initial {w n L : ℕ} (r : Input n L) (bs : List Bool)
    (registers : Reg → Word w) : State w :=
  ⟨registers,inputMemory r,bs⟩

theorem initial_region {w n L : ℕ} (r : Input n L) (bs : List Bool)
    (registers : Reg → Word w) (hw : n*L<2^w) :
    InputRegion (initial r bs registers) 0 r := by
  intro i j
  simpa [initial] using inputMemory_spec r hw i j

-- Input registers 0/1 = read indices, 2 = L, 7 = displacement,
-- 8 = input base. On exit 0/1 are word addresses and 2 is L-d.
def prepare : List Instr :=
  [.bin .mul 0 0 2,.bin .add 0 0 8,.bin .add 0 0 7,
   .bin .mul 1 1 2,.bin .add 1 1 8,.bin .sub 2 2 7]

theorem prepare_values {w n L : ℕ} (s : State w) (base d : ℕ)
    (i j : Fin n) (hd : d≤L) (hw : base+n*L<2^w)
    (h0 : regVal s 0=i.val) (h1 : regVal s 1=j.val) (h2 : regVal s 2=L)
    (h7 : regVal s 7=d) (h8 : regVal s 8=base) :
    let t := execBlock prepare s
    regVal t 0=base+i.val*L+d ∧ regVal t 1=base+j.val*L ∧
      regVal t 2=L-d ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi := row_bound (L:=L) i base
  have hj := row_bound (L:=L) j base
  let a := (Instr.bin .mul 0 0 2).exec s
  have ha : regVal a 0=i.val*L := by
    change (CleanRAMArithmetic.mul (s.get 0) (s.get 2)).val=_
    rw [mul_exact _ _ (by change regVal s 0*regVal s 2<2^w; rw [h0,h2]; omega)]
    change regVal s 0*regVal s 2=_
    rw [h0,h2]
  have ha8 : regVal a 8=base := by simpa [a,Instr.exec,at_put_other] using h8
  let b := (Instr.bin .add 0 0 8).exec a
  have hb : regVal b 0=base+i.val*L := by
    change (CleanRAMArithmetic.add (a.get 0) (a.get 8)).val=_
    rw [add_exact _ _ (by change regVal a 0+regVal a 8<2^w; rw [ha,ha8]; omega)]
    change regVal a 0+regVal a 8=_
    rw [ha,ha8,Nat.add_comm]
  have hb7 : regVal b 7=d := by simpa [b,a,Instr.exec,at_put_other] using h7
  let c := (Instr.bin .add 0 0 7).exec b
  have hc : regVal c 0=base+i.val*L+d := by
    change (CleanRAMArithmetic.add (b.get 0) (b.get 7)).val=_
    rw [add_exact _ _ (by change regVal b 0+regVal b 7<2^w; rw [hb,hb7]; omega)]
    change regVal b 0+regVal b 7=_
    rw [hb,hb7]
  have hc1 : regVal c 1=j.val := by simpa [c,b,a,Instr.exec,at_put_other] using h1
  have hc2 : regVal c 2=L := by simpa [c,b,a,Instr.exec,at_put_other] using h2
  let e := (Instr.bin .mul 1 1 2).exec c
  have he : regVal e 1=j.val*L := by
    change (CleanRAMArithmetic.mul (c.get 1) (c.get 2)).val=_
    rw [mul_exact _ _ (by change regVal c 1*regVal c 2<2^w; rw [hc1,hc2]; omega)]
    change regVal c 1*regVal c 2=_
    rw [hc1,hc2]
  have he8 : regVal e 8=base := by simpa [e,c,b,a,Instr.exec,at_put_other] using h8
  let f := (Instr.bin .add 1 1 8).exec e
  have hf : regVal f 1=base+j.val*L := by
    change (CleanRAMArithmetic.add (e.get 1) (e.get 8)).val=_
    rw [add_exact _ _ (by change regVal e 1+regVal e 8<2^w; rw [he,he8]; omega)]
    change regVal e 1+regVal e 8=_
    rw [he,he8,Nat.add_comm]
  have hf2 : regVal f 2=L := by simpa [f,e,Instr.exec,at_put_other] using hc2
  have hf7 : regVal f 7=d := by simpa [f,e,c,b,a,Instr.exec,at_put_other] using h7
  let t := (Instr.bin .sub 2 2 7).exec f
  have ht : regVal t 2=L-d := by
    change (CleanRAMArithmetic.sub (f.get 2) (f.get 7)).val=_
    rw [sub_exact]
    change regVal f 2-regVal f 7=_
    rw [hf2,hf7]
  change regVal t 0=_ ∧ regVal t 1=_ ∧ regVal t 2=_ ∧ t.mem=s.mem ∧ t.bits=s.bits
  exact ⟨by simpa [t,f,e,Instr.exec,at_put_other] using hc,
    by simpa [t,Instr.exec,at_put_other] using hf,ht,rfl,rfl⟩

def overlapCode : Code := .seq (block prepare) CleanRAMPlacement.code

theorem input_overlap_runs {w n L : ℕ} (s : State w) (base d : ℕ)
    (r : Input n L) (i j : Fin n) (hd : d≤L)
    (hw : 4≤2^w) (ha : base+n*L<2^w) (hr : InputRegion s base r)
    (h0 : regVal s 0=i.val) (h1 : regVal s 1=j.val) (h2 : regVal s 2=L)
    (h7 : regVal s 7=d) (h8 : regVal s 8=base) :
    ∃ t k, Runs overlapCode s t k ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (regVal t 3=1 ↔ CleanPlacementScan.agreeScan L d (readAt r i) (readAt r j)=true) ∧
      k≤18*(L-d)+21 := by
  let u := execBlock prepare s
  obtain ⟨hU0,hU1,hU2,hm,hbits⟩ := prepare_values s base d i j hd ha h0 h1 h2 h7 h8
  have hregion : InputRegion u base r := by
    intro i j
    rw [hm]
    exact hr i j
  have hi := (row_bound (L:=L) i base).trans_lt ha
  have hj := (row_bound (L:=L) j base).trans_lt ha
  obtain ⟨t,k,h,hmem,hbit,hv,hk⟩ := actual_overlap_runs u (base+i.val*L) (base+j.val*L) d
    (readAt r i) (readAt r j) hd hw hi hj (region_read u base r hregion i)
    (region_read u base r hregion j) hU0 hU1 hU2
  exact ⟨t,14+k,Runs.seq (block_runs prepare s) h,hmem.trans hm,hbit.trans hbits,hv,by omega⟩

#print axioms initial_region
#print axioms input_overlap_runs
end AssemblyP1.CleanRAMInput
