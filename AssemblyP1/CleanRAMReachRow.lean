import AssemblyP1.CleanRAMReachNeighborLoop

/-! Expand one adjacency row using the stored degree and slots.
The outgoing row uses head endpoints; the incoming row uses tails. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachRow
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachNeighborRead CleanRAMReachNeighborLoop CleanRAMReachStack
open CleanRAMAdjacencyRows CleanRAMAdjacencyDegree CleanDenseAdjacency
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def baseReg (incoming : Bool) : Reg := if incoming then 20 else 24
def off (incoming : Bool) : ℕ := if incoming then 5 else 6

def addrSetup (incoming : Bool) : List Arith :=
  [.imm 6 5,.bin .mul 25 23 6,.bin .add 25 (baseReg incoming) 25]
def setup (incoming : Bool) : Code :=
  .seq (block ((addrSetup incoming).map Arith.instr))
    (block [.load 26 25,.imm 6 1,.bin .add 25 25 6])
def code (incoming : Bool) : Code :=
  .seq (setup incoming) (CleanRAMReachNeighborLoop.code (off incoming))

theorem setup_runs (s : State w) (arc stack base : ℕ) (v : Fin K) (xs : List (Fin E))
    (todo : List (Fin K)) (incoming : Bool)
    (h16 : regVal s 16=arc) (h18 : regVal s 18=stack) (h19 : regVal s 19=todo.length)
    (h23 : regVal s 23=v.val) (hb : regVal s (baseReg incoming)=base)
    (hr : RowAt s (base+5*v.val) xs) (hsmall : xs.length ≤ 4) (hf : base+5*v.val+5<2^w) :
    ∃ t,Runs (setup incoming) s t 15 ∧
      CleanRAMReachNeighborLoop.Ready t arc stack (base+5*v.val+1) xs.length todo.length ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w (addrSetup incoming) (regVal s) := by
    cases incoming <;> simp only [baseReg, Bool.false_eq_true, ite_false, ite_true] at hb <;> simp [addrSetup,baseReg,Safe,Arith.result,Arith.update,Arith.dst,natEval,h23,hb,
      show 5<2^w by omega,show v.val*5<2^w by omega,show base+v.val*5<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines (addrSetup incoming) s hsafe
  have hu25 : regVal u 25=base+5*v.val := by
    rw [hur]
    cases incoming <;> simp only [baseReg, Bool.false_eq_true, ite_false, ite_true] at hb <;> simp [addrSetup,baseReg,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h23,hb,Nat.mul_comm]
  let q := (Instr.load 26 25).exec u
  have hq26 : regVal q 26=xs.length := by
    change (u.mem (u.get 25)).val=_
    rw [get_of_regVal u 25 (base+5*v.val) hu25 (by omega),hum,hr.1,encode_exact _ _ (by omega)]
  let z := (Instr.imm 6 1).exec q
  let t := (Instr.bin .add 25 25 6).exec z
  have ht25 : regVal t 25=base+5*v.val+1 := by
    change (CleanRAMArithmetic.add (z.get 25) (z.get 6)).val=_
    have hz25 : regVal z 25=base+5*v.val := hu25
    have hz6 : regVal z 6=1 := encode_exact _ _ (by omega)
    rw [add_exact _ _ (by change regVal z 25+regVal z 6<2^w; rw [hz25,hz6]; omega)]
    change regVal z 25+regVal z 6=_
    rw [hz25,hz6]
  have hrun : Runs (setup incoming) s t 15 := Runs.seq hu (block_runs _ _)
  have hreg (r : Reg) (hne : r≠6 ∧ r≠25 ∧ r≠26) : regVal t r=regVal s r := by
    apply congrArg Fin.val
    apply run_frame hrun
    cases incoming <;>
      simp [setup,addrSetup,baseReg,block,preserves,preservesInstr,Arith.instr,hne.1,hne.2.1,hne.2.2]
  exact ⟨t,hrun,⟨(hreg 16 (by decide)).trans h16,(hreg 18 (by decide)).trans h18,
    ht25,hq26,(hreg 19 (by decide)).trans h19⟩,hum,hub⟩

theorem row_runs (s : State w) (arc stack base : ℕ) (v : Fin K)
    (xs : List (Fin E)) (todo : List (Fin K)) (f : Fin E → Fin K) (incoming : Bool)
    (h16 : regVal s 16=arc) (h18 : regVal s 18=stack) (h19 : regVal s 19=todo.length)
    (h23 : regVal s 23=v.val) (hb : regVal s (baseReg incoming)=base)
    (hs : StackAt s stack todo) (hr : RowAt s (base+5*v.val) xs)
    (he : EndpointsAt s arc (off incoming) f) (hsmall : xs.length ≤ 4)
    (ha : arc+7*E+1≤ stack) (hrow : base+5*v.val+5≤ stack) (hK : K< 2^w)
    (hf : stack+todo.length+xs.length+1<2^w) :
    ∃ t k,Runs (code incoming) s t k ∧ k≤38*xs.length+17 ∧
      regVal t 19=(xs.map f++todo).length ∧ StackAt t stack (xs.map f++todo) ∧
      (∀ p,Outside p (stack+todo.length) xs.length → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,hub⟩ :=
    setup_runs s arc stack base v xs todo incoming h16 h18 h19 h23 hb hr hsmall (by omega)
  have hus : StackAt u stack todo := by
    intro i hi
    rw [hum]
    exact hs i hi
  have huslots : SlotsAt u (base+5*v.val+1) xs.reverse := by
    apply slots_frame s u _ _ (slots_of_row s _ _ hr)
    intros
    rw [hum]
  have hue : EndpointsAt u arc (off incoming) f := by
    intro e
    rw [hum]
    exact he e
  obtain ⟨t,k,ht,hk,htr,hts,htf,htb⟩ :=
    CleanRAMReachNeighborLoop.loop_runs u arc stack (base+5*v.val+1) (off incoming)
      xs.reverse todo f (by simpa using hur) hus huslots hue
      (by cases incoming <;> decide) ha (by simp; omega) hK (by simpa using hf)
  refine ⟨t,1+15+k,Runs.seq hu ht,?_,?_,?_,?_,htb.trans hub⟩
  · simp only [List.length_reverse] at hk
    omega
  · rw [htr.countReg]; simp; omega
  · simpa only [List.map_reverse,List.reverse_reverse] using hts
  · intro p hp
    rw [htf p (by simpa using hp),hum]

theorem row_preserves (incoming : Bool) (r : Reg)
    (h : r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠19 ∧ r≠25 ∧ r≠26) :
    preserves r (code incoming) := by
  refine ⟨?_,code_preserves _ r h⟩
  cases incoming <;> simp [setup,addrSetup,baseReg,block,preserves,preservesInstr,
    Arith.instr,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

#print axioms row_runs
end AssemblyP1.CleanRAMReachRow
