import AssemblyP1.CleanRAMGraphPreprocess
import AssemblyP1.CleanDenseReachability

/-! The actual DFS work stack. Its top is the last occupied word;
the proof-only list is top-first. Popped words need not be cleared. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachStack
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def StackAt (s : State w) (base : ℕ) (xs : List (Fin K)) : Prop :=
  ∀ j (hj : j< xs.reverse.length),s.mem (encode w (base+j))=encode w xs.reverse[j].val

def pushSetup : List Arith :=
  [.imm 6 1,.bin .add 5 18 19,.bin .add 19 19 6]
def pushCode : Code := .seq (block (pushSetup.map Arith.instr)) (.prim (.store 5 2))
def popSetup : List Arith :=
  [.imm 6 1,.bin .sub 19 19 6,.bin .add 5 18 19]
def popCode : Code := .seq (block (popSetup.map Arith.instr)) (.prim (.load 23 5))

theorem frame_stack (s t : State w) (base : ℕ) (xs : List (Fin K))
    (h : StackAt s base xs)
    (hf : ∀ j< xs.length,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    StackAt t base xs := by
  intro j hj
  rw [hf j (by simpa using hj)]
  exact h j hj

theorem stack_cons (s t : State w) (base : ℕ) (xs : List (Fin K)) (v : Fin K)
    (h : StackAt s base xs)
    (hv : t.mem (encode w (base+xs.length))=encode w v.val)
    (hf : ∀ j< xs.length,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    StackAt t base (v::xs) := by
  intro j hj
  have hj' : j< xs.length+1 := by simpa using hj
  by_cases hlt : j< xs.length
  · have hlt' : j< xs.reverse.length := by simpa using hlt
    rw [hf j hlt,h j hlt']
    congr 1
    have hh : (v::xs).reverse[j]=xs.reverse[j] := by
      simp only [List.reverse_cons,List.getElem_append_left hlt']
    exact congrArg Fin.val hh.symm
  · have he : j=xs.length := by omega
    subst j
    rw [hv]
    congr 1
    simp only [List.reverse_cons,List.getElem_append_right (by simp : xs.reverse.length≤xs.length),
      List.length_reverse,Nat.sub_self,List.getElem_cons_zero]

theorem stack_tail (s : State w) (base : ℕ) (xs : List (Fin K)) (v : Fin K)
    (h : StackAt s base (v::xs)) :
    StackAt s base xs ∧ s.mem (encode w (base+xs.length))=encode w v.val := by
  constructor
  · intro j hj
    have hj' : j< (v::xs).reverse.length := by simp at hj ⊢; omega
    have hh := h j hj'
    have he : (v::xs).reverse[j]=xs.reverse[j] := by
      simp only [List.reverse_cons,List.getElem_append_left hj]
    rwa [he] at hh
  · have hh := h xs.length (by simp)
    simpa only [List.reverse_cons,List.getElem_append_right (by simp : xs.reverse.length≤xs.length),
      List.length_reverse,Nat.sub_self,List.getElem_cons_zero] using hh

theorem push_runs (s : State w) (base : ℕ) (xs : List (Fin K)) (v : Fin K)
    (hb : regVal s 18=base) (hn : regVal s 19=xs.length) (hv : regVal s 2=v.val)
    (hs : StackAt s base xs) (hf : base+xs.length+1<2^w) :
    ∃ t,Runs pushCode s t 9 ∧ regVal t 19=xs.length+1 ∧ StackAt t base (v::xs) ∧
      (∀ a,Outside a (base+xs.length) 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have hsafe : Safe w pushSetup (regVal s) := by
    simp [pushSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,
      show 1<2^w by omega,show base+xs.length<2^w by omega,show xs.length+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines pushSetup s hsafe
  have hu5 : regVal u 5=base+xs.length := by rw [hur]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn]
  have hu19 : regVal u 19=xs.length+1 := by rw [hur]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn]
  have hu2 : regVal u 2=v.val := by rw [hur]; simp [pushSetup,calculate,Arith.update,Arith.dst,hv]
  let t := (Instr.store 5 2).exec u
  have hm : t.mem=Function.update s.mem (encode w (base+xs.length)) (encode w v.val) := by
    change Function.update u.mem (u.get 5) (u.get 2)=_
    rw [hum,get_of_regVal u 5 _ hu5 (by omega),get_of_regVal u 2 _ hu2 (hu2 ▸ (u.get 2).isLt)]
  have hframe (p : Word w) (hp : Outside p (base+xs.length) 1) : t.mem p=s.mem p := by
    rw [hm,Function.update_of_ne]
    intro he
    have he' := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at he'
    unfold Outside at hp; omega
  refine ⟨t,Runs.seq hu (Runs.prim _ _),hu19,?_,hframe,hub⟩
  apply stack_cons s t base xs v hs (by rw [hm,Function.update_self])
  intro j hj
  apply hframe
  left
  rw [encode_exact _ _ (by omega)]
  omega

theorem pop_runs (s : State w) (base : ℕ) (xs : List (Fin K)) (v : Fin K)
    (hb : regVal s 18=base) (hn : regVal s 19=xs.length+1)
    (hs : StackAt s base (v::xs)) (hf : base+xs.length+1<2^w) (hK : K< 2^w) :
    ∃ t,Runs popCode s t 9 ∧ regVal t 19=xs.length ∧ regVal t 23=v.val ∧
      StackAt t base xs ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w popSetup (regVal s) := by
    simp [popSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,
      show 1<2^w by omega,show base+xs.length<2^w by omega,show xs.length<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines popSetup s hsafe
  have hu5 : regVal u 5=base+xs.length := by rw [hur]; simp [popSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn]
  have hu19 : regVal u 19=xs.length := by rw [hur]; simp [popSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn]
  obtain ⟨htail,htop⟩ := stack_tail s base xs v hs
  let t := (Instr.load 23 5).exec u
  have ht23 : regVal t 23=v.val := by
    change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,htop,encode_exact _ _ (by have := v.isLt; omega)]
  refine ⟨t,Runs.seq hu (Runs.prim _ _),hu19,ht23,?_,hum,hub⟩
  intro j hj
  change u.mem _=_
  rw [hum]
  exact htail j hj

theorem push_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠19) :
    preserves r pushCode := by
  simp [pushCode,pushSetup,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]

theorem pop_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠19 ∧ r≠23) :
    preserves r popCode := by
  simp [popCode,popSetup,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2.1,h.2.2.2]

#print axioms push_runs
#print axioms pop_runs
end AssemblyP1.CleanRAMReachStack
