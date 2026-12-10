import AssemblyP1.CleanRAMReachMarks

/-! Read an edge ID from an adjacency slot, then the opposite
endpoint from the seven-word arc record. Both indirections are real. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachNeighborRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement (get_of_regVal)
variable {w K E : ℕ}

def EndpointsAt (s : State w) (arc off : ℕ) (f : Fin E → Fin K) : Prop :=
  ∀ e,s.mem (encode w (arc+7*e.val+off))=encode w (f e).val

def SlotsAt (s : State w) (p : ℕ) : List (Fin E) → Prop
  | [] => True
  | e::es => s.mem (encode w p)=encode w (e.val+1) ∧ SlotsAt s (p+1) es

def addrSetup (off : ℕ) : List Arith :=
  [.imm 6 1,.bin .sub 5 5 6,.imm 6 7,.bin .mul 5 5 6,
   .bin .add 5 16 5,.imm 6 off,.bin .add 5 5 6]

def code (off : ℕ) : Code := .seq (.prim (.load 5 25))
  (.seq (block ((addrSetup off).map Arith.instr)) (.prim (.load 2 5)))

theorem read_runs (s : State w) (arc p off : ℕ) (f : Fin E → Fin K) (e : Fin E)
    (h16 : regVal s 16=arc) (h25 : regVal s 25=p)
    (he : s.mem (encode w p)=encode w (e.val+1))
    (hends : EndpointsAt s arc off f)
    (hoff : off<7) (hfit : arc+7*E+1<2^w) (hK : K< 2^w) :
    ∃ t,Runs (code off) s t 19 ∧ regVal t 2=(f e).val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have heLt := e.isLt
  have hp : p<2^w := h25 ▸ (s.get 25).isLt
  let u := (Instr.load 5 25).exec s
  have hu5 : regVal u 5=e.val+1 := by
    change (s.mem (s.get 25)).val=_
    rw [get_of_regVal s 25 p h25 hp,he,encode_exact _ _ (by omega)]
  have hu16 : regVal u 16=arc := h16
  have hs : Safe w (addrSetup off) (regVal u) := by
    simp [addrSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu16,
      show 1<2^w by omega,show e.val<2^w by omega,show 7<2^w by omega,
      show e.val*7<2^w by omega,show arc+e.val*7<2^w by omega,show off<2^w by omega,
      show arc+e.val*7+off<2^w by omega]
  obtain ⟨v,hv,hreg,hvm,hvb⟩ := block_refines (addrSetup off) u hs
  have hv5 : regVal v 5=arc+7*e.val+off := by
    rw [hreg]; simp [addrSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu16,Nat.mul_comm]
  let t := (Instr.load 2 5).exec v
  have ht2 : regVal t 2=(f e).val := by
    change (v.mem (v.get 5)).val=_
    rw [get_of_regVal v 5 (arc+7*e.val+off) hv5 (by omega),hvm]
    change (s.mem (encode w (arc+7*e.val+off))).val=_
    rw [hends e,encode_exact _ _ (by have := (f e).isLt; omega)]
  exact ⟨t,Runs.seq (Runs.prim _ _) (Runs.seq hv (Runs.prim _ _)),ht2,hvm,hvb⟩

theorem preserves_read (off : ℕ) (r : Reg) (hr : r≠2 ∧ r≠5 ∧ r≠6) :
    preserves r (code off) := by
  simp [code,addrSetup,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2.1,hr.2.2]

theorem slots_frame (s t : State w) (p : ℕ) (xs : List (Fin E))
    (hs : SlotsAt s p xs)
    (hf : ∀ j< xs.length,t.mem (encode w (p+j))=s.mem (encode w (p+j))) :
    SlotsAt t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,ih (p+1) hs.2 ?_⟩
    · have hh := hf 0 (by simp)
      simpa using hh.trans hs.1
    · intro j hj
      have hh := hf (1+j) (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc] using hh

theorem slots_of_row (s : State w) (p : ℕ) (xs : List (Fin E))
    (h : CleanRAMAdjacencyRows.RowAt s p xs) : SlotsAt s (p+1) xs.reverse := by
  have aux (q : ℕ) (ys : List (Fin E))
      (hs : ∀ j (hj : j< ys.length),s.mem (encode w (q+j))=encode w (ys[j].val+1)) :
      SlotsAt s q ys := by
    induction ys generalizing q with
    | nil => trivial
    | cons e es ih =>
      refine ⟨?_,?_⟩
      · have hh := hs 0 (by simp)
        change s.mem (encode w (q+0))=encode w (e.val+1) at hh
        simpa using hh
      · apply ih
        intro j hj
        have hh := hs (j+1) (by simpa using hj)
        change s.mem (encode w (q+(j+1)))=encode w (es[j].val+1) at hh
        simpa only [Nat.add_assoc,Nat.add_comm j 1] using hh
  exact aux _ _ h.2

#print axioms read_runs
end AssemblyP1.CleanRAMReachNeighborRead
