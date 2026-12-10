import AssemblyP1.CleanRAMCopy
import AssemblyP1.CleanRAMLocalCertificate

/-! Explicit DNA output, including the fallback on insufficient input.
No whole-genome operation is a RAM instruction. Copy a selected flat
region or write one zero symbol at a time for the fallback. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMOutput
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMCopy CleanRAMInput CleanRAMLocalCertificate
open ResearchQuestions CleanExplicitOutput

def OutputAt {w : ℕ} (s : State w) (base : ℕ) (a : Array DNA) : Prop :=
  ∀ i : Fin a.size,s.mem (encode w (base+i.val))=encode w a[i].val

theorem array_output {w : ℕ} (s : State w) (base : ℕ) (D : DNAGenome)
    (h : ReadAt s base D.sym) : OutputAt s base (Array.ofFn D.sym) := by
  intro i
  let j : Fin D.len := ⟨i.val,by have hi:=i.isLt; simpa using hi⟩
  simpa [j] using h j

theorem copy_output {w : ℕ} (s : State w) (src dst : ℕ) (D : DNAGenome)
    (hr : Ready s src dst D.len) (hm : ReadAt s src D.sym)
    (hs : src+D.len<2^w) (hd : dst+D.len<2^w)
    (hsep : src+D.len ≤ dst ∨ dst+D.len ≤ src) :
    ∃ t,Runs CleanRAMCopy.code s t (12*D.len+1) ∧
      OutputAt t dst (Array.ofFn D.sym) ∧
      (∀ a : Word w,Outside a dst D.len → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨t,ht,_,hc,hf,hb⟩ := loop_runs s src dst D.len hr hs hd hsep
  refine ⟨t,ht,array_output t dst D ?_,hf,hb⟩
  intro i
  exact (hc i.val i.isLt).trans (hm i)

-- 1 output pointer, 2 remaining count, 3 zero, 4 one.
def fillInit : List Instr := [.imm 3 0,.imm 4 1]
def fillInstrs : List Instr :=
  [.store 1 3,.bin .add 1 1 4,.bin .sub 2 2 4]
def fillBody : Code := block fillInstrs
def fillLoop : Code := .loop 2 fillBody
def fillCode : Code := .seq (block fillInit) fillLoop

structure FillReady {w : ℕ} (s : State w) (dst left : ℕ) : Prop where
  pointer : regVal s 1=dst
  count : regVal s 2=left
  zero : regVal s 3=0
  one : regVal s 4=1

theorem fill_init {w : ℕ} (s : State w) (dst left : ℕ)
    (hw : 1<2^w) (h1 : regVal s 1=dst) (h2 : regVal s 2=left) :
    FillReady (execBlock fillInit s) dst left := by
  constructor
  · simpa [fillInit,execBlock,Instr.exec,at_put_other] using h1
  · simpa [fillInit,execBlock,Instr.exec,at_put_other] using h2
  · simp [fillInit,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by positivity : 0<2^w)]
  · simp [fillInit,execBlock,Instr.exec,encode_exact _ _ hw]

theorem fill_body_runs {w : ℕ} (s : State w) (dst left : ℕ)
    (hr : FillReady s dst (left+1)) (hd : dst+1<2^w) :
    ∃ t,Runs fillBody s t 7 ∧ FillReady t (dst+1) left ∧
      t.mem (encode w dst)=encode w 0 ∧
      (∀ a : Word w,a≠encode w dst → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let p := (Instr.store 1 3).exec s
  let q := (Instr.bin .add 1 1 4).exec p
  let t := (Instr.bin .sub 2 2 4).exec q
  have hp1 : regVal p 1=dst := hr.pointer
  have hp2 : regVal p 2=left+1 := hr.count
  have hp3 : regVal p 3=0 := hr.zero
  have hp4 : regVal p 4=1 := hr.one
  have hq1 : regVal q 1=dst+1 := by
    change (CleanRAMArithmetic.add (p.get 1) (p.get 4)).val=_
    rw [add_exact _ _ (by change regVal p 1+regVal p 4<2^w; rw [hp1,hp4]; exact hd)]
    change regVal p 1+regVal p 4=_
    rw [hp1,hp4]
  have hq2 : regVal q 2=left+1 := by simpa [q,Instr.exec,at_put_other] using hp2
  have hq4 : regVal q 4=1 := by simpa [q,Instr.exec,at_put_other] using hp4
  have ht2 : regVal t 2=left := by
    change (CleanRAMArithmetic.sub (q.get 2) (q.get 4)).val=_
    rw [sub_exact]
    change regVal q 2-regVal q 4=_
    rw [hq2,hq4]
    omega
  have hready : FillReady t (dst+1) left :=
    ⟨by simpa [t,Instr.exec,at_put_other] using hq1,ht2,
     by simpa [t,q,Instr.exec,at_put_other] using hp3,
     by simpa [t,Instr.exec,at_put_other] using hq4⟩
  have ha := get_of_regVal s 1 dst hr.pointer (by omega)
  have hz := get_of_regVal s 3 0 hr.zero (by positivity)
  have hmem : t.mem=Function.update s.mem (encode w dst) (encode w 0) := by
    change Function.update s.mem (s.get 1) (s.get 3)=_
    rw [ha,hz]
  refine ⟨t,block_runs fillInstrs s,hready,?_,?_,rfl⟩
  · rw [hmem,Function.update_self]
  · intro a he
    rw [hmem,Function.update_of_ne he]

theorem fill_loop_runs {w : ℕ} (s : State w) (dst count : ℕ)
    (hr : FillReady s dst count) (hd : dst+count<2^w) :
    ∃ t,Runs fillLoop s t (8*count+1) ∧
      (∀ i<count,t.mem (encode w (dst+i))=encode w 0) ∧
      (∀ a : Word w,Outside a dst count → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction count generalizing s dst with
  | zero =>
    exact ⟨s,Runs.done hr.count,fun i hi=>by omega,fun _ _=>rfl,rfl⟩
  | succ count ih =>
    have hgo : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hur,hhead,hframe,hub⟩ := fill_body_runs s dst count hr (by omega)
    obtain ⟨t,ht,htc,htf,htb⟩ := ih u (dst+1) hur (by omega)
    have he : (encode w dst).val=dst := encode_exact _ _ (by omega)
    refine ⟨t,?_,?_,?_,htb.trans hub⟩
    · have hrun := Runs.more hgo hu ht
      simpa [fillLoop,show ∀ c : ℕ,1+7+(8*c+1)=8*(c+1)+1 by omega] using hrun
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [htf _ (by left; omega),hhead]
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htc j (by omega)
    · intro a ha
      have ho : Outside a (dst+1) count := by unfold Outside at *; omega
      rw [htf _ ho,hframe]
      intro he'
      have hv := congrArg Fin.val he'
      rw [he] at hv
      unfold Outside at ha
      omega

theorem fallback_runs {w : ℕ} (s : State w) (dst L : ℕ)
    (hL : 1≤L) (hw : 1<2^w) (hd : dst+L<2^w)
    (h1 : regVal s 1=dst) (h2 : regVal s 2=L) :
    ∃ t,Runs fillCode s t (8*L+7) ∧
      OutputAt t dst (Array.ofFn (CleanStatisticalTheorem.fallback L).sym) ∧
      (∀ a : Word w,Outside a dst L → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := execBlock fillInit s
  obtain ⟨t,ht,htc,htf,htb⟩ := fill_loop_runs u dst L (fill_init s dst L hw h1 h2) hd
  refine ⟨t,?_,?_,htf,htb⟩
  · have hrun := Runs.seq (block_runs fillInit s) ht
    simpa [fillCode,fillInit,show ∀ c : ℕ,1+5+(8*c+1)=8*c+7 by omega] using hrun
  · apply array_output
    intro i
    have hi : i.val<L := by
      have hh := i.isLt
      simpa [CleanStatisticalTheorem.fallback,hL] using hh
    exact htc i.val hi

/-- At the shortcut's successful branch, copying the first read really
produces the explicit genome returned by the estimator. -/
theorem shortcut_output {w n L : ℕ} (s : State w) (base dst : ℕ)
    (r : Input n L) (hn : 0<n) (hL : 0<L)
    (hr : Ready s base dst L) (hi : InputRegion s base r)
    (hs : base+n*L<2^w) (hd : dst+L<2^w)
    (hsep : base+n*L ≤ dst ∨ dst+L ≤ base) :
    ∃ t,Runs CleanRAMCopy.code s t (12*L+1) ∧
      OutputAt t dst (Array.ofFn (CleanFullLength.readGenome hL (readAt r ⟨0,hn⟩)).sym) ∧
      (∀ a : Word w,Outside a dst L → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let i : Fin n := ⟨0,hn⟩
  let D := CleanFullLength.readGenome hL (readAt r i)
  have hread : ReadAt s base (readAt r i) := by simpa [i] using region_read s base r hi i
  have hrow : base+L≤base+n*L := by simpa [i] using row_bound (L:=L) i base
  have hlen : D.len=L := rfl
  exact copy_output s base dst D hr hread (by rw [hlen]; omega) hd (by rw [hlen]; omega)

#print axioms copy_output
#print axioms fallback_runs
#print axioms shortcut_output
end AssemblyP1.CleanRAMOutput
