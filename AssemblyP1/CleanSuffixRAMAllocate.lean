import AssemblyP1.CleanSuffixRAMRows

/-! Allocate one fresh state or copy an existing state into a clone.
Both programs implement the source array operations exactly and write
only the target eight-word row. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMAllocate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRAMWalk CleanSuffixRAMRedirect CleanSuffixRAMRows
open CleanRAMCopy (Outside)
variable {N : ℕ} [NeZero N] {w : ℕ}

def pushSetup : List Arith :=
  [.imm 5 8,.bin .mul 5 15 5,.bin .add 5 5 13,
   .imm 4 1,.bin .add 1 5 4,.imm 2 7]
def pushCode : Code := .seq (block (pushSetup.map Arith.instr))
  (.seq CleanRAMOutput.fillCode (.prim (.store 5 17)))

theorem push_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p : Fin N) (m : ℕ) (hfit : base+8*N<2^w) (hm1 : m+1<2^w)
    (hm : MemFrame base a s.mem) (h13 : regVal s 13=base)
    (h15 : regVal s 15=p.val) (h17 : regVal s 17=m+1) :
    ∃ t,Runs pushCode s t 79 ∧ MemFrame base (pushA a p m) t.mem ∧
      RowFrame base p s t ∧ t.bits=s.bits := by
  have hp := p.isLt
  let row := base+8*p.val
  have h8 : 8<2^w := by omega
  have h7 : 7<2^w := by omega
  have h1 : 1<2^w := by omega
  have hmul : p.val*8<2^w := by omega
  have hr : p.val*8+base<2^w := by omega
  have hr1 : p.val*8+base+1<2^w := by omega
  have hrow : row+8<2^w := by dsimp [row]; omega
  have hs : Safe w pushSetup (regVal s) := by
    simp [pushSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,h8,h7,h1,hmul,hr,hr1]
  obtain ⟨u,hu,hv,hum,hub⟩ := block_refines pushSetup s hs
  have hu5 : regVal u 5=row := by
    rw [hv]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,row]
    omega
  have hu1 : regVal u 1=row+1 := by
    rw [hv]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,row]
    omega
  have hu2 : regVal u 2=7 := by rw [hv]; simp [pushSetup,calculate,Arith.result,Arith.update,Arith.dst]
  have hu17 : regVal u 17=m+1 := by
    rw [hv]; simp [pushSetup,calculate,Arith.update,Arith.dst,h17]
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨z,hz,hzero,hzf,hzb⟩ :=
    CleanRAMOutput.fill_loop_runs v (row+1) 7
      (CleanRAMOutput.fill_init u (row+1) 7 h1 hu1 hu2) (by omega)
  have hzrun : Runs CleanRAMOutput.fillCode u z 63 :=
    Runs.seq (block_runs CleanRAMOutput.fillInit u) hz
  have hreg (r : Reg) (hh : r≠1 ∧ r≠2 ∧ r≠3 ∧ r≠4) :
      regVal z r=regVal u r := by
    apply congrArg Fin.val (run_frame hzrun _)
    simp [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr,
      hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  obtain ⟨t,ht,htv,htf,htb,_⟩ :=
    store_runs z row 17 (encode w (m+1)) (by omega)
      ((hreg 5 (by decide)).trans hu5)
      (CleanRAMPlacement.get_of_regVal z 17 _ ((hreg 17 (by decide)).trans hu17) hm1)
  have hframe : RowFrame base p s t := by
    intro x hx
    change Outside x row 8 at hx
    rw [htf _ (by
      intro he
      have he' := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at he'
      unfold Outside at hx
      omega),hzf _ (by unfold Outside at *; omega)]
    exact congrFun hum x
  have hfields : RowAt base t.mem p ⟨m+1,0,fun _=>none⟩ := by
    intro off hoff
    change t.mem (encode w (row+off))=_
    cases off with
    | zero => simpa [fieldOf] using htv
    | succ off =>
      rw [store_other z t row _ (by omega) (by omega) (by omega) htf]
      have hz' := hzero off (by omega)
      have he : row+(off+1)=row+1+off := by omega
      rw [he,hz']
      have hfield : fieldOf (⟨m+1,0,fun _=>none⟩ : CleanSuffixAutomaton.State N) (off+1)=0 := by
        match off with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | 4 => rfl
        | _+5 => rfl
      rw [hfield]
  exact ⟨t,Runs.seq hu (Runs.seq hzrun ht),
    row_update s t a p _ hfit.le hm hfields hframe,hframe,htb.trans (hzb.trans hub)⟩

def cloneSetup : List Arith :=
  [.imm 4 8,.bin .mul 0 16 4,.bin .add 0 0 13,
   .bin .mul 1 15 4,.bin .add 1 1 13,.imm 6 0,.bin .add 5 1 6,
   .imm 2 8,.imm 4 1]
def cloneCode : Code := .seq (block (cloneSetup.map Arith.instr))
  (.seq CleanRAMCopy.code (.prim (.store 5 17)))

omit [NeZero N] in
theorem clone_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p q : Fin N) (len : ℕ) (hne : p≠q) (hfit : base+8*N<2^w)
    (hlen : len<2^w) (hm : MemFrame base a s.mem)
    (h13 : regVal s 13=base) (h15 : regVal s 15=p.val)
    (h16 : regVal s 16=q.val) (h17 : regVal s 17=len) :
    ∃ t,Runs cloneCode s t 119 ∧ MemFrame base (cloneA a p q len) t.mem ∧
      RowFrame base p s t ∧ t.bits=s.bits := by
  have hp := p.isLt
  have hq := q.isLt
  let dst := base+8*p.val
  let src := base+8*q.val
  have hdst : dst+8<2^w := by dsimp [dst]; omega
  have hsrc : src+8<2^w := by dsimp [src]; omega
  have h8 : 8<2^w := by omega
  have h1 : 1<2^w := by omega
  have h0 : 0<2^w := by omega
  have hmulP : p.val*8<2^w := by omega
  have hmulQ : q.val*8<2^w := by omega
  have hrP : p.val*8+base<2^w := by omega
  have hrQ : q.val*8+base<2^w := by omega
  have hs : Safe w cloneSetup (regVal s) := by
    simp [cloneSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,h16,h8,h1,h0,hmulP,hmulQ,hrP,hrQ]
  obtain ⟨u,hu,hv,hum,hub⟩ := block_refines cloneSetup s hs
  have hu0 : regVal u 0=src := by
    rw [hv]; simp [cloneSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h16,src]
    omega
  have hu1 : regVal u 1=dst := by
    rw [hv]; simp [cloneSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,dst]
    omega
  have hu5 : regVal u 5=dst := by
    rw [hv]; simp [cloneSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,dst]
    omega
  have hu2 : regVal u 2=8 := by rw [hv]; simp [cloneSetup,calculate,Arith.result,Arith.update,Arith.dst]
  have hu4 : regVal u 4=1 := by rw [hv]; simp [cloneSetup,calculate,Arith.result,Arith.update,Arith.dst]
  have hu17 : regVal u 17=len := by rw [hv]; simp [cloneSetup,calculate,Arith.update,Arith.dst,h17]
  have hpq : p.val≠q.val := fun he=>hne (Fin.ext he)
  have hsep : src+8 ≤ dst ∨ dst+8 ≤ src := by dsimp [src,dst]; omega
  obtain ⟨z,hz,_,hcopy,hzf,hzb⟩ :=
    CleanRAMCopy.loop_runs u src dst 8 ⟨hu0,hu1,hu2,hu4⟩ hsrc hdst hsep
  have hreg (r : Reg) (hh : r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠3) :
      regVal z r=regVal u r := by
    apply congrArg Fin.val (run_frame hz _)
    simp [CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr,
      hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  obtain ⟨t,ht,htv,htf,htb,_⟩ :=
    store_runs z dst 17 (encode w len) (by omega)
      ((hreg 5 (by decide)).trans hu5)
      (CleanRAMPlacement.get_of_regVal z 17 _ ((hreg 17 (by decide)).trans hu17) hlen)
  have hframe : RowFrame base p s t := by
    intro x hx
    change Outside x dst 8 at hx
    rw [htf _ (by
      intro he
      have he' := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at he'
      unfold Outside at hx
      omega),hzf _ hx,hum]
  have hfields : RowAt base t.mem p {a.get q with len:=len} := by
    intro off hoff
    change t.mem (encode w (dst+off))=_
    cases off with
    | zero => simpa [fieldOf] using htv
    | succ off =>
      rw [store_other z t dst _ (by omega) (by omega) (by omega) htf,
        hcopy (off+1) hoff,hum]
      change s.mem (encode w (base+8*q.val+(off+1)))=_
      rw [readRowAt hm q (off+1) hoff]
      match off with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | _+5 => rfl
  exact ⟨t,Runs.seq hu (Runs.seq hz ht),
    row_update s t a p _ hfit.le hm hfields hframe,hframe,htb.trans (hzb.trans hub)⟩

#print axioms push_runs
#print axioms clone_runs
end AssemblyP1.CleanSuffixRAMAllocate

