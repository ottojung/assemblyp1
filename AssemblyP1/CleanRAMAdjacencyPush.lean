import AssemblyP1.CleanRAMAdjacencyRows
import AssemblyP1.CleanRAMNumeric

/-! Append one actual edge ID to a degree-bounded vertex row.
The stored length determines the slot; no source list length is supplied. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyPush
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMAdjacencyRows CleanSuffixBatch CleanRAMPlacement
open CleanRAMCopy (Outside)
variable {w E : ℕ}

def addrSetup : List Arith := [.imm 6 5,.bin .mul 6 5 6,.bin .add 6 20 6]
def slotSetup : List Arith := [.imm 8 1,.bin .add 7 7 8,.bin .add 9 6 7]
def stores : List Instr := [.store 9 22,.store 6 7]
def code : Code := .seq (block (addrSetup.map Arith.instr))
  (.seq (.prim (.load 7 6)) (.seq (block (slotSetup.map Arith.instr)) (block stores)))

theorem address_runs (s : State w) (base v : ℕ)
    (hb : regVal s 20=base) (hv : regVal s 5=v) (hf : base+5*v+5<2^w) :
    ∃ t,Runs (block (addrSetup.map Arith.instr)) s t 7 ∧ regVal t 6=base+5*v ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w addrSetup (regVal s) := by
    simp [addrSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hv,
      show 5<2^w by omega,show v*5<2^w by omega,show base+v*5<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines addrSetup s hs
  refine ⟨t,ht,?_,hm,hbits⟩
  rw [hreg]
  simp [addrSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hv,Nat.mul_comm]

theorem slot_runs (s : State w) (a n : ℕ)
    (ha : regVal s 6=a) (hn : regVal s 7=n) (hsmall : n< 4) (hf : a+5<2^w) :
    ∃ t,Runs (block (slotSetup.map Arith.instr)) s t 7 ∧
      regVal t 6=a ∧ regVal t 7=n+1 ∧ regVal t 9=a+1+n ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w slotSetup (regVal s) := by
    simp [slotSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,ha,hn,
      show 1<2^w by omega,show n+1<2^w by omega,show a+(n+1)<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines slotSetup s hs
  refine ⟨t,ht,?_,?_,?_,hm,hbits⟩ <;> rw [hreg] <;>
    simp [slotSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha,hn,Nat.add_comm,Nat.add_left_comm]

theorem push_runs (s : State w) (base v : ℕ) (xs : List (Fin E)) (e : Fin E)
    (hb : regVal s 20=base) (hv : regVal s 5=v) (he : regVal s 22=e.val+1)
    (hr : RowAt s (base+5*v) xs) (hsmall : xs.length < 4)
    (hf : base+5*v+5<2^w) :
    ∃ t,Runs code s t 23 ∧ RowAt t (base+5*v) (e::xs) ∧
      (∀ a,Outside a (base+5*v) 5 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let a := base+5*v
  obtain ⟨u,hu,hu6,hum,hub⟩ := address_runs s base v hb hv hf
  let q := (Instr.load 7 6).exec u
  have hq : Runs (.prim (.load 7 6)) u q 1 := Runs.prim _ _
  have hq6 : regVal q 6=a := hu6
  have hq7 : regVal q 7=xs.length := by
    change (u.mem (u.get 6)).val=_
    rw [get_of_regVal u 6 _ hu6 (by omega),hum,hr.1,encode_exact _ _ (by omega)]
  obtain ⟨z,hz,hz6,hz7,hz9,hzm,hzb⟩ := slot_runs q a xs.length hq6 hq7 hsmall (by omega)
  have hz22 : regVal z 22=e.val+1 := by
    have hp1 : preserves 22 (block (addrSetup.map Arith.instr)) := by simp [addrSetup,block,preserves,preservesInstr,Arith.instr]
    have hp2 : preserves 22 (block (slotSetup.map Arith.instr)) := by simp [slotSetup,block,preserves,preservesInstr,Arith.instr]
    exact (congrArg Fin.val (run_frame hz hp2)).trans
      ((congrArg Fin.val (run_frame hu hp1)).trans he)
  let y := (Instr.store 9 22).exec z
  let t := (Instr.store 6 7).exec y
  have ht : Runs (block stores) z t 5 := block_runs _ _
  have hmem : t.mem=Function.update
      (Function.update s.mem (encode w (a+1+xs.length)) (encode w (e.val+1)))
      (encode w a) (encode w (xs.length+1)) := by
    change Function.update (Function.update z.mem (z.get 9) (z.get 22)) (z.get 6) (z.get 7)=_
    rw [get_of_regVal z 9 _ hz9 (by omega),get_of_regVal z 22 _ hz22 (hz22 ▸ (z.get 22).isLt),
      get_of_regVal z 6 _ hz6 (by omega),get_of_regVal z 7 _ hz7 (by omega),hzm]
    exact congrArg (fun m=>Function.update (Function.update m (encode w (a+1+xs.length)) (encode w (e.val+1))) (encode w a) (encode w (xs.length+1))) hum
  have hframe (p : Word w) (hp : Outside p a 5) : t.mem p=s.mem p := by
    rw [hmem,Function.update_of_ne,Function.update_of_ne]
    · intro heq
      have hh := congrArg Fin.val heq
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at hp; omega
    · intro heq
      have hh := congrArg Fin.val heq
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at hp; omega
  have hrow : RowAt t a (e::xs) := by
    apply row_push s t a xs e hr
    · rw [hmem,Function.update_self]
    · rw [hmem,Function.update_of_ne,Function.update_self]
      intro hh
      have h := congrArg Fin.val hh
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at h
      omega
    · intro j hj
      rw [hmem,Function.update_of_ne,Function.update_of_ne]
      · intro hh
        have h := congrArg Fin.val hh
        rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at h
        omega
      · intro hh
        have h := congrArg Fin.val hh
        rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at h
        omega
  exact ⟨t,Runs.seq hu (Runs.seq hq (Runs.seq hz ht)),hrow,hframe,hzb.trans hub⟩

theorem push_preserves (r : Reg) (hr : r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠9) :
    preserves r code := by
  simp [code,addrSetup,slotSetup,stores,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]

#print axioms push_runs
end AssemblyP1.CleanRAMAdjacencyPush
