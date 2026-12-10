import AssemblyP1.CleanRAMChainRead

/-! Write a fresh representative and follow the actual successor.
This does not read or evaluate any proof-level source array. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainWrite
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphSuccessor (succWord)
open CleanRAMChainMemory
open CleanObservedGraph
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def setup : List Arith :=
  [.imm 8 2,.bin .mul 5 6 8,.bin .add 5 18 5,
   .imm 8 1,.bin .add 5 5 8,.bin .sub 26 26 8]
def code : Code := .seq (.prim (.store 5 22))
  (.seq (block (setup.map Arith.instr)) (.prim (.load 23 5)))

theorem write_runs (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K))
    (succ r : Table a) (i seed : Idx a)
    (h18 : regVal s 18=base) (h5 : regVal s 5=dst+i.val) (h6 : regVal s 6=i.val)
    (h22 : regVal s 22=seed.val+1) (h26 : regVal s 26=fuel+1)
    (hr : RepAt s dst a r) (hs : SuccAt s base a succ) (hsize : r.size=a.size)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    ∃ t,Runs code s t 17 ∧ regVal t 26=fuel ∧ regVal t 23=succWord (succ.getD i.val none) ∧
      RepAt t dst a (r.setIfInBounds i.val (some seed)) ∧
      (∀ p,Outside p (dst+i.val) 1 → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hi := i.isLt
  have hseed := seed.isLt
  let u := (Instr.store 5 22).exec s
  have hum : u.mem=Function.update s.mem (encode w (dst+i.val)) (encode w (seed.val+1)) := by
    change Function.update s.mem (s.get 5) (s.get 22)=_
    rw [get_of_regVal s 5 (dst+i.val) h5 (by omega),get_of_regVal s 22 (seed.val+1) h22 (by omega)]
  have huf (p : Word w) (hp : Outside p (dst+i.val) 1) : u.mem p=s.mem p := by
    rw [hum,Function.update_of_ne]
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at hh
    unfold Outside at hp
    omega
  have hur : RepAt u dst a (r.setIfInBounds i.val (some seed)) := by
    apply rep_set s u dst a r i seed hsize hr (by rw [hum,Function.update_self])
    intro j hj
    have hj' := j.isLt
    have hne : j.val≠i.val := fun h=>hj (Fin.ext h)
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  have hus : SuccAt u base a succ := by
    intro j
    rw [huf _ (by left; rw [encode_exact _ _ (by have := j.isLt; omega)]; have := j.isLt; omega)]
    exact hs j
  have hu18 : regVal u 18=base := h18
  have hu6 : regVal u 6=i.val := h6
  have hu26 : regVal u 26=fuel+1 := h26
  have hFuel : fuel< 2^w := by
    have hh := (s.get 26).isLt
    change regVal s 26<2^w at hh
    rw [h26] at hh
    omega
  have hsafe : Safe w setup (regVal u) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hu18,hu6,hu26,
      show 2<2^w by omega,show i.val*2<2^w by omega,show base+i.val*2<2^w by omega,
      show 1<2^w by omega,show base+i.val*2+1<2^w by omega,hFuel]
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := block_refines setup u hsafe
  have hv5 : regVal v 5=base+2*i.val+1 := by
    rw [hvr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu18,hu6,Nat.mul_comm]
  have hv26 : regVal v 26=fuel := by
    rw [hvr]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu26]
  let t := (Instr.load 23 5).exec v
  have ht23 : regVal t 23=succWord (succ.getD i.val none) := by
    change (v.mem (v.get 5)).val=_
    have hfit := succ_fit a (succ.getD i.val none)
    rw [get_of_regVal v 5 (base+2*i.val+1) hv5 (by omega),hvm,hus i,encode_exact _ _ (by omega)]
  refine ⟨t,Runs.seq (Runs.prim _ _) (Runs.seq hv (Runs.prim _ _)),hv26,ht23,?_,?_,hvb⟩
  · intro j
    change v.mem _=_
    rw [hvm]
    exact hur j
  · intro p hp
    change v.mem p=s.mem p
    rw [hvm,huf p hp]

theorem write_preserves (r : Reg) (h : r≠5 ∧ r≠8 ∧ r≠23 ∧ r≠26) :
    preserves r code := by
  simp [code,setup,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2.1,h.2.2.2]

#print axioms write_runs
end AssemblyP1.CleanRAMChainWrite
