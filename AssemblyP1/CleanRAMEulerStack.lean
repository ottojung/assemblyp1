import AssemblyP1.CleanRAMEulerFind

/-! Register-parameterized stack operations for the three Euler stacks.
Their concrete instantiations use fixed registers and single-word
accesses. Lists are proof views of bottom-first physical storage. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerStack
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachStack (StackAt stack_cons stack_tail)
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w K : ℕ}

theorem load_cell (s : State w) (dst addr : Reg) (p v : ℕ)
    (hp : regVal s addr=p) (hv : v<2^w)
    (hm : s.mem (encode w p)=encode w v) :
    regVal ((Instr.load dst addr).exec s) dst=v := by
  simp only [Instr.exec,regVal,get_put_same]
  rw [get_of_regVal s addr p hp (hp ▸ (s.get addr).isLt),hm,encode_exact _ _ hv]

theorem store_cell (s : State w) (addr src : Reg) (p v : ℕ)
    (hp : regVal s addr=p) (hv : regVal s src=v) :
    let t := (Instr.store addr src).exec s
    t.mem (encode w p)=encode w v ∧
    (∀ x : Word w,x≠encode w p → t.mem x=s.mem x) ∧
    t.bits=s.bits ∧ (∀ r,regVal t r=regVal s r) := by
  have hpa := get_of_regVal s addr p hp (hp ▸ (s.get addr).isLt)
  have hva := get_of_regVal s src v hv (hv ▸ (s.get src).isLt)
  dsimp only
  change Function.update s.mem (s.get addr) (s.get src) (encode w p)=_ ∧
    (∀ x : Word w,x≠encode w p → Function.update s.mem (s.get addr) (s.get src) x=s.mem x) ∧ _
  rw [hpa,hva]
  refine ⟨Function.update_self _ _ _,?_,rfl,fun _=>rfl⟩
  intro x hx
  exact Function.update_of_ne hx _ _

theorem outside_cell {p : ℕ} {x : Word w} (hp : p<2^w) (hx : Outside x p 1) :
    x≠encode w p := by
  intro he
  have h := congrArg Fin.val he
  rw [encode_exact _ _ hp] at h
  unfold Outside at hx
  omega

def pushSetup (base count : Reg) : List Arith :=
  [.imm 6 1,.bin .add 5 base count,.bin .add count count 6]
def pushCode (base count : Reg) : Code :=
  .seq (block ((pushSetup base count).map Arith.instr)) (.prim (.store 5 2))

theorem push_runs (s : State w) (base count : Reg) (p : ℕ) (xs : List (Fin K)) (v : Fin K)
    (hb : regVal s base=p) (hn : regVal s count=xs.length) (hv : regVal s 2=v.val)
    (hr : base≠6 ∧ count≠5 ∧ count≠6 ∧ count≠2)
    (hm : StackAt s p xs) (hf : p+xs.length+1<2^w) :
    ∃ t,Runs (pushCode base count) s t 9 ∧ regVal t count=xs.length+1 ∧
      StackAt t p (v::xs) ∧
      (∀ a,Outside a (p+xs.length) 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨hb6,hc5,hc6,hc2⟩ := hr
  have hs : Safe w (pushSetup base count) (regVal s) := by
    simp [pushSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,hb6,hc5,hc6,
      show 1<2^w by omega,show p+xs.length<2^w by omega,show xs.length+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines (pushSetup base count) s hs
  have hu5 : regVal u 5=p+xs.length := by
    rw [hur]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,hb6,hc5,hc6,Ne.symm hc5]
  have huc : regVal u count=xs.length+1 := by
    rw [hur]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,hb6,hc5,hc6]
  have hu2 : regVal u 2=v.val := by
    rw [hur]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv,Ne.symm hc2]
  let t := (Instr.store 5 2).exec u
  obtain ⟨htv,htf,htb,htr⟩ := store_cell u 5 2 _ _ hu5 hu2
  have hframe (x : Word w) (hx : Outside x (p+xs.length) 1) : t.mem x=s.mem x :=
    (htf x (outside_cell (by omega) hx)).trans (congrFun hum x)
  refine ⟨t,Runs.seq hu (Runs.prim _ _),(htr count).trans huc,?_,hframe,htb.trans hub⟩
  apply stack_cons s t p xs v hm htv
  intro j hj
  apply hframe
  left
  rw [encode_exact _ _ (by omega)]
  omega

def peekSetup (base count : Reg) : List Arith :=
  [.imm 6 1,.bin .sub 5 count 6,.bin .add 5 base 5]
def peekCode (base count dst : Reg) : Code :=
  .seq (block ((peekSetup base count).map Arith.instr)) (.prim (.load dst 5))

theorem peek_runs (s : State w) (base count dst : Reg) (p : ℕ) (xs : List (Fin K)) (v : Fin K)
    (hb : regVal s base=p) (hn : regVal s count=xs.length+1)
    (hr : base≠5 ∧ base≠6 ∧ count≠6)
    (hm : StackAt s p (v::xs)) (hf : p+xs.length+1<2^w) (hK : K<2^w) :
    ∃ t,Runs (peekCode base count dst) s t 9 ∧ regVal t dst=v.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hb5,hb6,hc6⟩ := hr
  have hs : Safe w (peekSetup base count) (regVal s) := by
    simp [peekSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,hb5,hb6,hc6,
      show 1<2^w by omega,show xs.length<2^w by omega,show p+xs.length<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines (peekSetup base count) s hs
  have hu5 : regVal u 5=p+xs.length := by
    rw [hur]; simp [peekSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hn,hb5,hb6,hc6]
  have htop := (stack_tail s p xs v hm).2
  let t := (Instr.load dst 5).exec u
  have htv : regVal t dst=v.val := load_cell u dst 5 _ _ hu5
    (v.isLt.trans hK) (by rw [hum]; exact htop)
  exact ⟨t,Runs.seq hu (Runs.prim _ _),htv,hum,hub⟩

theorem push_preserves (base count r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠count) :
    preserves r (pushCode base count) := by
  simp [pushCode,pushSetup,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2.1,hr.2.2]

theorem peek_preserves (base count dst r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠dst) :
    preserves r (peekCode base count dst) := by
  simp [peekCode,peekSetup,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2.1,hr.2.2]

#print axioms push_runs
#print axioms peek_runs
end AssemblyP1.CleanRAMEulerStack
