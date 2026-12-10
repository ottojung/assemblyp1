import AssemblyP1.CleanRAMEulerStack
import AssemblyP1.CleanRAMArcLoop
import AssemblyP1.CleanRAMOutput

/-! The first symbol of each indexed arc is read through its original
input pointer. The representation contains no copy of the read. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerSymbol
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerStack CleanRAMPlacement ResearchQuestions
open CleanRAMArcLoop CleanRAMArcStore CleanObservedGraph
variable {w K E L : ℕ}

def SymbolsAt (s : State w) (arc hi : ℕ) (sym : Fin E → DNA) : Prop :=
  ∀ e,∃ p,p<hi ∧ s.mem (encode w (arc+7*e.val))=encode w (p+1) ∧
    s.mem (encode w p)=encode w (sym e).val

theorem arc_at_index (s : State w) (lo hi arc : ℕ) (es : List (Arc L K))
    (h : ArcListAt s lo hi arc es) (i : Fin es.length) :
    ArcAt s lo hi (arc+7*i.val) (es.get i) := by
  induction es generalizing arc with
  | nil => exact Fin.elim0 i
  | cons e es ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa using h.1
    · have hh := ih (arc+7) h.2 j
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem symbols_of_arcs (s : State w) (lo hi arc : ℕ) (es : List (Arc L K))
    (h : ArcListAt s lo hi arc es) (hL : 0<L) :
    SymbolsAt s arc hi (fun i=>(es.get i).word ⟨0,hL⟩) := by
  intro i
  have ha := arc_at_index s lo hi arc es h i
  obtain ⟨p,_,hp,hptr,_,_,_,hread⟩ := ha.1.1
  exact ⟨p,by omega,hptr,by simpa using hread ⟨0,hL⟩⟩

def address : List Arith :=
  [.imm 6 7,.bin .mul 5 2 6,.bin .add 5 20 5]
def pointer : List Arith :=
  [.imm 6 1,.bin .sub 5 5 6]
def code : Code := .seq (block (address.map Arith.instr))
  (.seq (.prim (.load 5 5)) (.seq (block (pointer.map Arith.instr)) (.prim (.load 2 5))))

theorem symbol_runs (s : State w) (arc hi : ℕ) (sym : Fin E → DNA) (e : Fin E)
    (hr : SymbolsAt s arc hi sym) (h20 : regVal s 20=arc) (h2 : regVal s 2=e.val)
    (hf : arc+7*E<2^w) (hhi : hi<2^w) (hw : 7<2^w) :
    ∃ t,Runs code s t 17 ∧ regVal t 2=(sym e).val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have he := e.isLt
  obtain ⟨p,hp,hptr,hread⟩ := hr e
  have hsafe : Safe w address (regVal s) := by
    simp [address,Safe,Arith.result,Arith.update,Arith.dst,natEval,h20,h2,hw,
      show e.val*7<2^w by omega,show arc+e.val*7<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines address s hsafe
  have hu5 : regVal u 5=arc+7*e.val := by
    rw [hur]
    simp [address,calculate,Arith.result,Arith.update,Arith.dst,natEval,h20,h2,Nat.mul_comm]
  let v := (Instr.load 5 5).exec u
  have hv5 : regVal v 5=p+1 :=
    load_cell u 5 5 _ _ hu5 (by omega) (hum.symm ▸ hptr)
  have hsafe' : Safe w pointer (regVal v) := by
    simp [pointer,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv5,
      show 1<2^w by omega,show p<2^w by omega]
  obtain ⟨z,hz,hzr,hzm,hzb⟩ := block_refines pointer v hsafe'
  have hz5 : regVal z 5=p := by
    rw [hzr]; simp [pointer,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv5]
  have hm : z.mem=s.mem := hzm.trans hum
  let t := (Instr.load 2 5).exec z
  have ht2 : regVal t 2=(sym e).val :=
    load_cell z 2 5 p _ hz5 (by have := (sym e).isLt; omega) (hm.symm ▸ hread)
  exact ⟨t,Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hz (Runs.prim _ _))),ht2,hm,hzb.trans hub⟩

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem symbol_preserves (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6) : preserves r code := by
  simp [code,address,pointer,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]

#print axioms symbols_of_arcs
#print axioms symbol_runs
end AssemblyP1.CleanRAMEulerSymbol
