import AssemblyP1.CleanRAMGraphSuccessor

/-! Store a two-word seed/successor record and advance the actual
arc cursor. The successor is encoded as zero or edge ID plus one. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSeedSuccStore
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphSuccessor
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w E : ℕ}

structure Ready (s : State w) (src dst left : ℕ) : Prop where
  source : regVal s 27=src
  dest : regVal s 19=dst
  count : regVal s 26=left

def RowAt (s : State w) (dst : ℕ) (b : Bool) (e : Option (Fin E)) : Prop :=
  s.mem (encode w dst)=encode w (boolWord b) ∧
  s.mem (encode w (dst+1))=encode w (succWord e)

def advance : List Arith :=
  [.imm 6 0,.bin .add 8 19 6,.imm 6 1,.bin .add 5 19 6,
   .imm 6 2,.bin .add 19 19 6,.imm 6 7,.bin .add 27 27 6,
   .imm 6 1,.bin .sub 26 26 6]
def stores : List Instr := [.store 8 3,.store 5 2]
def code : Code := .seq (block (advance.map Arith.instr)) (block stores)

theorem store_runs (s : State w) (src dst left : ℕ) (b : Bool) (e : Option (Fin E))
    (hr : Ready s src dst (left+1))
    (h3 : regVal s 3=boolWord b) (h2 : regVal s 2=succWord e)
    (hs : src+7<2^w) (hd : dst+2<2^w) :
    ∃ t,Runs code s t 27 ∧ Ready t (src+7) (dst+2) left ∧
      RowAt t dst b e ∧ (∀ p,Outside p dst 2 → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.count] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.dest,hr.count,
      hs,hd,hl,show dst<2^w by omega,show dst+1<2^w by omega,
      show 0<2^w by omega,show 1<2^w by omega,show 2<2^w by omega,show 7<2^w by omega]
  obtain ⟨u,hu,hreg,hum,hub⟩ := block_refines advance s hsafe
  have hvals : Ready u (src+7) (dst+2) left ∧ regVal u 8=dst ∧ regVal u 5=dst+1 ∧
      regVal u 3=boolWord b ∧ regVal u 2=succWord e := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [hreg] <;>
      simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.dest,hr.count,h3,h2]
  obtain ⟨hur,hu8,hu5,hu3,hu2⟩ := hvals
  let t := execBlock stores u
  have hm : t.mem=Function.update (Function.update s.mem (encode w dst) (encode w (boolWord b)))
      (encode w (dst+1)) (encode w (succWord e)) := by
    change Function.update (Function.update u.mem (u.get 8) (u.get 3)) (u.get 5) (u.get 2)=_
    rw [hum,get_of_regVal u 8 dst hu8 (by omega),get_of_regVal u 5 (dst+1) hu5 (by omega),
      get_of_regVal u 3 _ hu3 (hu3 ▸ (u.get 3).isLt),get_of_regVal u 2 _ hu2 (hu2 ▸ (u.get 2).isLt)]
  have hne : encode w dst≠encode w (dst+1) := by
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hh
    omega
  refine ⟨t,Runs.seq hu (block_runs _ _),⟨hur.source,hur.dest,hur.count⟩,⟨?_,?_⟩,?_,hub⟩
  · rw [hm,Function.update_of_ne hne,Function.update_self]
  · rw [hm,Function.update_self]
  · intro p hp
    rw [hm,Function.update_of_ne,Function.update_of_ne]
    · intro he
      have hh := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at hp; omega
    · intro he
      have hh := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at hp; omega

theorem store_preserves (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠8 ∧ r≠19 ∧ r≠26 ∧ r≠27) :
    preserves r code := by
  simp [code,advance,stores,block,preserves,preservesInstr,Arith.instr,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2]

#print axioms store_runs
end AssemblyP1.CleanRAMGraphSeedSuccStore
