import AssemblyP1.CleanRAMEulerLoop
import AssemblyP1.CleanDenseSpelling

/-! Initialize the physical stacks from the weighted edge table. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerState CleanRAMEulerStack CleanStackEuler
open CleanRAMReachStack (StackAt)
open CleanRAMEulerRead (RemAt)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def layout (row edge vs K E h : ℕ) (hr : row+5*K≤edge)
    (he : edge+3*E≤vs) : Layout K E h :=
  ⟨row,edge,vs,vs+h+1,vs+h+1+h,hr,he,by omega,by omega⟩

def setup : List Arith :=
  [.imm 6 1,.bin .add 13 11 27,.bin .add 13 13 6,
    .bin .add 15 13 27,.imm 12 0,.imm 14 0,.imm 17 0]
def code : Code :=
  .seq (block (setup.map Arith.instr))
    (.seq (.prim (.load 2 16)) (pushCode 11 12))

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem init_runs (g : EGraph K E) (s : State w) (row edge vs : ℕ)
    (hr : row+5*K≤edge) (he : edge+3*E≤vs) (hE : 0<E)
    (hrow : regVal s 18=row) (hedge : regVal s 16=edge)
    (hvs : regVal s 11=vs) (hh : regVal s 27=total g)
    (hf : Fits (layout row edge vs K E (total g) hr he) w)
    (hK : K<2^w) (hdeg : ∀ v,(g.adj v).length≤4)
    (hfixed : FixedAt s (layout row edge vs K E (total g) hr he) g)
    (hrem : RemAt s edge g.mult)
    (htail : s.mem (encode w edge)=encode w (g.tail ⟨0,hE⟩).val) :
    ∃ t,Runs code s t 27 ∧
      StateAt t (layout row edge vs K E (total g) hr he) g (init g (g.tail ⟨0,hE⟩)) ∧
      FixedAt t (layout row edge vs K E (total g) hr he) g ∧
      Frame (layout row edge vs K E (total g) hr he) s t ∧ t.bits=s.bits := by
  let l := layout row edge vs K E (total g) hr he
  have hword : vs+total g+1+total g+total g+1<2^w := hf
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hvs,hh,
      show 1<2^w by omega,show 0<2^w by omega,
      show vs+total g<2^w by omega,show vs+total g+1<2^w by omega,
      show vs+total g+1+total g<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines setup s hsafe
  have hu18 : regVal u 18=row := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,hrow]
  have hu16 : regVal u 16=edge := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,hedge]
  have hu11 : regVal u 11=vs := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,hvs]
  have hu13 : regVal u 13=l.es := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hvs,hh,l,layout]
  have hu15 : regVal u 15=l.out := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hvs,hh,l,layout]
  have hu12 : regVal u 12=0 := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst]
  have hu14 : regVal u 14=0 := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst]
  have hu17 : regVal u 17=0 := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst]
  let v := (Instr.load 2 16).exec u
  have hv2 : regVal v 2=(g.tail ⟨0,hE⟩).val :=
    load_cell u 2 16 edge _ hu16 ((g.tail ⟨0,hE⟩).isLt.trans hK) (hum.symm ▸ htail)
  have hvf (r : Reg) (hne : r≠2) : regVal v r=regVal u r := by
    simp [v,Instr.exec,regVal,get_put_other,hne]
  obtain ⟨t,ht,ht12,htvs,htf,htb⟩ :=
    push_runs v 11 12 vs [] (g.tail ⟨0,hE⟩)
      ((hvf 11 (by decide)).trans hu11) ((hvf 12 (by decide)).trans hu12)
      hv2 (by decide) (by intro j hj; simp at hj) (by simp; omega)
  have hframe : ∀ x : Word w,Outside x vs 1 → t.mem x=s.mem x := by
    intro x hx
    exact (htf x (by simpa using hx)).trans (congrFun hum x)
  have hreg (r : Reg) (hne : r≠5 ∧ r≠6 ∧ r≠12 ∧ r≠2) : regVal t r=regVal u r :=
    (congrArg Fin.val (run_frame ht (push_preserves 11 12 r ⟨hne.1,hne.2.1,hne.2.2.1⟩))).trans
      (hvf r hne.2.2.2)
  have hb : Bases t l :=
    ⟨(hreg 18 (by decide)).trans hu18,(hreg 16 (by decide)).trans hu16,
      (hreg 11 (by decide)).trans hu11,(hreg 13 (by decide)).trans hu13,(hreg 15 (by decide)).trans hu15⟩
  have hrt : Runs code s t 27 :=
    Runs.seq hu (Runs.seq (Runs.prim _ _) ht)
  refine ⟨t,hrt,⟨hb,ht12,?_,?_,?_,htvs,?_,?_⟩,?_,?_,htb.trans hub⟩
  · exact (hreg 14 (by decide)).trans hu14
  · exact (hreg 17 (by decide)).trans hu17
  · intro e
    change t.mem (encode w (edge+3*e.val+2))=encode w (getRem g (init g (g.tail ⟨0,hE⟩)) e)
    rw [init_get]
    rw [hframe _ ?_]
    · exact hrem e
    · left
      rw [encode_exact _ _ (by have := e.isLt; omega)]
      have := e.isLt
      omega
  · intro j hj; simp [init] at hj
  · intro j hj; simp [init] at hj
  · apply fixed_frame hfixed hdeg hf
    · intro x hx
      apply hframe
      left
      change x.val<edge at hx
      omega
    · intro e
      apply hframe
      left
      rw [encode_exact _ _ (by change edge+3*e.val+1<2^w; have := e.isLt; omega)]
      change edge+3*e.val+1<vs
      have := e.isLt
      omega
  · intro x hx
    apply hframe
    unfold Outside
    change x.val<edge ∨ vs+total g+1+total g+total g≤x.val at hx
    omega

theorem init_preserves31 : preserves 31 code := by decide

#print axioms init_runs
end AssemblyP1.CleanRAMEulerInit
