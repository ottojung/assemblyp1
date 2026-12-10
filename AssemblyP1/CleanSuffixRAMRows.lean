import AssemblyP1.CleanSuffixRAMRedirect
import AssemblyP1.CleanRAMOutput
import AssemblyP1.CleanRAMRegisterFrame

/-! Bounded row writes for the existing eight-cell suffix-store representation.
All other rows and all unrelated memory are preserved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMRows
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayWalk
open CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanRAMCopy (Outside)
variable {N : ℕ} [NeZero N] {w : ℕ}

def RowAt (base : ℕ) (m : Word w → Word w) (p : Fin N)
    (r : CleanSuffixAutomaton.State N) : Prop :=
  ∀ off < 8,m (encode w (base+8*p.val+off))=encode w (fieldOf r off)

def RowFrame (base : ℕ) (p : Fin N) (s t : CleanRAMMachine.State w) : Prop :=
  ∀ x : Word w,Outside x (base+8*p.val) 8 → t.mem x=s.mem x

omit [NeZero N] in
theorem row_other {base : ℕ} {p q : Fin N} (hne : q≠p) (off : ℕ)
    (hoff : off<8) (hfit : base+8*N≤2^w) :
    Outside (encode w (base+8*q.val+off)) (base+8*p.val) 8 := by
  have hq := q.isLt
  have hp := p.isLt
  have hneq : q.val≠p.val := fun h=>hne (Fin.ext h)
  unfold Outside
  rw [encode_exact _ _ (by omega)]
  omega

omit [NeZero N] in
theorem outside_row {base : ℕ} (p : Fin N) (x : Word w)
    (hx : ¬ Region N base x) : Outside x (base+8*p.val) 8 := by
  have hp := p.isLt
  unfold Region rowStride at hx
  unfold Outside
  omega

omit [NeZero N] in
theorem row_update {base : ℕ} (s t : CleanRAMMachine.State w) (a : Arr N) (p : Fin N)
    (r : CleanSuffixAutomaton.State N) (hfit : base+8*N≤2^w)
    (hm : MemFrame base a s.mem) (hr : RowAt base t.mem p r)
    (hf : RowFrame base p s t) :
    MemFrame base (a.set p r) t.mem := by
  intro q off ho
  change off<8 at ho
  by_cases he : q=p
  · subst q
    rw [Arr.get_set_eq]
    exact hr off ho
  · rw [Arr.get_set_ne _ _ _ _ he]
    change t.mem (encode w (base+8*q.val+off))=_
    rw [hf _ (row_other he off ho hfit)]
    exact hm q off ho

omit [NeZero N] in
theorem readRowAt {base : ℕ} {m : Word w → Word w} {a : Arr N}
    (hm : MemFrame base a m) (p : Fin N) : RowAt base m p (a.get p) :=
  hm p

/-- Single actual store with an already calculated address. -/
theorem store_runs (s : CleanRAMMachine.State w) (addr : ℕ) (r : Reg) (v : Word w)
    (ha : addr<2^w) (h5 : regVal s 5=addr) (hr : s.get r=v) :
    ∃ t,Runs (.prim (.store 5 r)) s t 1 ∧
      t.mem (encode w addr)=v ∧
      (∀ x : Word w,x≠encode w addr → t.mem x=s.mem x) ∧
      t.bits=s.bits ∧ (∀ q : Reg,t.get q=s.get q) := by
  let t := (Instr.store 5 r).exec s
  have he := CleanSuffixRAMWalkLoop.get_of_regVal s 5 _ h5 ha
  refine ⟨t,Runs.prim _ _,?_,?_,rfl,fun _=>rfl⟩
  · change (Function.update s.mem (s.get 5) (s.get r)) (encode w addr)=_
    rw [he,hr,Function.update_self]
  · intro x hx
    change (Function.update s.mem (s.get 5) (s.get r)) x=_
    rw [he,Function.update_of_ne hx]

theorem store_other (s t : CleanRAMMachine.State w) (addr x : ℕ)
    (ha : addr<2^w) (hx : x<2^w) (hne : x≠addr)
    (hf : ∀ z : Word w,z≠encode w addr → t.mem z=s.mem z) :
    t.mem (encode w x)=s.mem (encode w x) := by
  apply hf
  intro he
  have hv := congrArg Fin.val he
  rw [encode_exact _ _ hx,encode_exact _ _ ha] at hv
  exact hne hv

-- All three operations preserve registers 13..31.
-- 13 = store base, 15 = target row, 16 = source row / new link,
-- 17 = new length. Scratch registers 0..6.
def linkSetup : List Arith :=
  [.imm 5 8,.bin .mul 5 15 5,.bin .add 5 5 13,.imm 6 1,.bin .add 5 5 6]
def linkCode : Code := .seq (block (linkSetup.map Arith.instr)) (.prim (.store 5 16))

omit [NeZero N] in
theorem link_runs (s : CleanRAMMachine.State w) (base : ℕ) (a : Arr N)
    (p q : Fin N) (hfit : base+8*N<2^w)
    (hm : MemFrame base a s.mem) (h13 : regVal s 13=base)
    (h15 : regVal s 15=p.val) (h16 : regVal s 16=q.val) :
    ∃ t,Runs linkCode s t 13 ∧ MemFrame base (setLinkA a p q) t.mem ∧
      RowFrame base p s t ∧ t.bits=s.bits := by
  have hp := p.isLt
  have hq := q.isLt
  have h8 : 8<2^w := by omega
  have h1 : 1<2^w := by omega
  have hmul : p.val*8<2^w := by omega
  have hrow : p.val*8+base<2^w := by omega
  have haddr : p.val*8+base+1<2^w := by omega
  have hs : Safe w linkSetup (regVal s) := by
    simp [linkSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h13,h15,h8,h1,hmul,hrow,haddr]
  obtain ⟨u,hu,hv,hum,hub⟩ := block_refines linkSetup s hs
  have hu5 : regVal u 5=base+8*p.val+1 := by
    rw [hv]
    simp [linkSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h15]
    omega
  have hu16 : regVal u 16=q.val := by
    rw [hv]
    simp [linkSetup,calculate,Arith.update,Arith.dst,h16]
  obtain ⟨t,ht,htv,htf,htb,_⟩ :=
    store_runs u (base+8*p.val+1) 16 (encode w q.val) (by omega) hu5
      (CleanSuffixRAMWalkLoop.get_of_regVal u 16 _ hu16 (by omega))
  have hf : RowFrame base p s t := by
    intro x hx
    rw [htf _ (by
      intro he
      have he' := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at he'
      unfold Outside at hx
      omega),hum]
  have hr : RowAt base t.mem p {a.get p with link := q} := by
    intro off hoff
    by_cases he : off=1
    · subst off
      exact htv
    · rw [store_other u t _ _ (by omega) (by omega) (by omega) htf,hum]
      rw [readRowAt hm p off hoff]
      match off with
      | 0 => rfl
      | 1 => exact False.elim (he rfl)
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | _+6 => rfl
  exact ⟨t,Runs.seq hu ht,row_update s t a p _ hfit.le hm hr hf,hf,htb.trans hub⟩

#print axioms row_update
#print axioms link_runs
end AssemblyP1.CleanSuffixRAMRows

