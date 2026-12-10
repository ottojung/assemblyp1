import AssemblyP1.CleanRAMCopy
import AssemblyP1.CleanRAMRegisterFrame

/-! Materialize one successful near placement using two contiguous copies.
The read regions remain read-only, and the candidate is a flat sequence
of h DNA words. The overlap predicate is checked separately. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearMaterialize
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMCopy CleanRAMRegisterFrame ResearchQuestions CleanPlacementScan

-- Copy first read, then copy the uncovered tail of the second read.
-- Saved registers 5=vBase, 6=L, 7=h, 8=d.
def tailSetup : List Instr :=
  [.bin .sub 0 6 8,.bin .add 0 0 5,.bin .sub 2 7 6]
def code : Code := .seq CleanRAMCopy.code (.seq (block tailSetup) CleanRAMCopy.code)

theorem copy_preserves (r : Reg) (hr : 5≤r.val) :
    preserves r CleanRAMCopy.code := by
  have h0 : r≠0 := by intro he; have hh : r.val=0 := congrArg Fin.val he; omega
  have h1 : r≠1 := by intro he; have hh : r.val=1 := congrArg Fin.val he; omega
  have h2 : r≠2 := by intro he; have hh : r.val=2 := congrArg Fin.val he; omega
  have h3 : r≠3 := by intro he; have hh : r.val=3 := congrArg Fin.val he; omega
  simp [CleanRAMCopy.code,CleanRAMCopy.body,bodyInstrs,block,preserves,preservesInstr,h0,h1,h2,h3]

theorem saved {w : ℕ} {s t : State w} {k : ℕ}
    (hr : Runs CleanRAMCopy.code s t k) (r : Reg) (h : 5≤r.val) :
    regVal t r=regVal s r :=
  congrArg Fin.val (run_frame hr (copy_preserves r h))

theorem setup_ready {w : ℕ} (s : State w) (vBase dst L h d : ℕ)
    (hv : vBase+L<2^w)
    (hd : d≤L)
    (hr : Ready s 0 dst 0 ∨ ∃ src,Ready s src dst 0)
    (h5 : regVal s 5=vBase) (h6 : regVal s 6=L)
    (h7 : regVal s 7=h) (h8 : regVal s 8=d) :
    Ready (execBlock tailSetup s) (vBase+(L-d)) dst (h-L) := by
  have hrd : regVal s 1=dst := by rcases hr with hr|⟨_,hr⟩ <;> exact hr.dest
  have hro : regVal s 4=1 := by rcases hr with hr|⟨_,hr⟩ <;> exact hr.one
  let a := (Instr.bin .sub 0 6 8).exec s
  have ha : regVal a 0=L-d := by
    change (CleanRAMArithmetic.sub (s.get 6) (s.get 8)).val=_
    rw [sub_exact]
    change regVal s 6-regVal s 8=_
    rw [h6,h8]
  have ha5 : regVal a 5=vBase := by simpa [a,Instr.exec,at_put_other] using h5
  let b := (Instr.bin .add 0 0 5).exec a
  have hb : regVal b 0=vBase+(L-d) := by
    change (CleanRAMArithmetic.add (a.get 0) (a.get 5)).val=_
    rw [add_exact _ _ (by change regVal a 0+regVal a 5<2^w; rw [ha,ha5]; omega)]
    change regVal a 0+regVal a 5=_
    rw [ha,ha5,Nat.add_comm]
  have hb6 : regVal b 6=L := by simpa [b,a,Instr.exec,at_put_other] using h6
  have hb7 : regVal b 7=h := by simpa [b,a,Instr.exec,at_put_other] using h7
  let t := (Instr.bin .sub 2 7 6).exec b
  have ht : regVal t 2=h-L := by
    change (CleanRAMArithmetic.sub (b.get 7) (b.get 6)).val=_
    rw [sub_exact]
    change regVal b 7-regVal b 6=_
    rw [hb7,hb6]
  change Ready t _ _ _
  exact ⟨by simpa [t,Instr.exec,at_put_other] using hb,
    by simpa [t,b,a,Instr.exec,at_put_other] using hrd,ht,
    by simpa [t,b,a,Instr.exec,at_put_other] using hro⟩

theorem materialize_runs {w L h : ℕ} (s : State w) (uBase vBase dst d : ℕ)
    (u v : DNARead L) (hd : d≤L) (hh : L≤h) (hcover : h≤d+L)
    (hs : agreeScan L d u v=true)
    (hu : ReadAt s uBase u) (hv : ReadAt s vBase v)
    (hufit : uBase+L<2^w) (hvfit : vBase+L<2^w) (hout : dst+h<2^w)
    (husep : uBase+L≤dst ∨ dst+h≤uBase)
    (hvsep : vBase+L≤dst ∨ dst+h≤vBase)
    (hr : Ready s uBase dst L)
    (h5 : regVal s 5=vBase) (h6 : regVal s 6=L)
    (h7 : regVal s 7=h) (h8 : regVal s 8=d) :
    ∃ t f,Runs code s t (12*h+11) ∧ placeScan? L h d u v=some f ∧
      ReadAt t dst f ∧ (∀ a : Word w,Outside a dst h → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨a,ha,har,hac,haf,hab⟩ := loop_runs s uBase dst L hr hufit
    (by omega) (by omega)
  let b := execBlock tailSetup a
  have hready : Ready b (vBase+(L-d)) (dst+L) (h-L) :=
    setup_ready a vBase (dst+L) L h d hvfit hd (Or.inr ⟨_,har⟩)
      ((saved ha 5 (by decide)).trans h5) ((saved ha 6 (by decide)).trans h6)
      ((saved ha 7 (by decide)).trans h7) ((saved ha 8 (by decide)).trans h8)
  have hbmem : b.mem=a.mem := rfl
  have hbbits : b.bits=a.bits := rfl
  obtain ⟨t,ht,_,htc,htf,htb⟩ := loop_runs b (vBase+(L-d)) (dst+L) (h-L)
    hready (by omega) (by omega) (by omega)
  have hrun := Runs.seq ha (Runs.seq (block_runs tailSetup a) ht)
  let f : DNARead h := fun i => if hi : i.val<L then u ⟨i.val,hi⟩
      else v ⟨i.val-d,by have := i.isLt; omega⟩
  refine ⟨t,f,?_,?_,?_,?_,htb.trans (hbbits.trans hab)⟩
  · have he : 1+(12*L+1)+(1+7+(12*(h-L)+1))=12*h+11 := by omega
    simpa [code,tailSetup,he] using hrun
  · simp [placeScan?,hd,hcover,hs,f]
  · intro i
    have hi := i.isLt
    by_cases hil : i.val<L
    · have hx : Outside (encode w (dst+i.val)) (dst+L) (h-L) := by
        left
        rw [encode_exact _ _ (by omega)]
        omega
      rw [htf _ hx,hbmem,hac i.val hil,hu ⟨i.val,hil⟩]
      simp [f,hil]
    · have hi' : i.val-L<h-L := by omega
      have hmem := htc (i.val-L) hi'
      have he : dst+L+(i.val-L)=dst+i.val := by omega
      have hvaddr : vBase+(L-d)+(i.val-L)=vBase+(i.val-d) := by omega
      rw [he,hvaddr,hbmem] at hmem
      have hvout : Outside (encode w (vBase+(i.val-d))) dst L := by
        unfold Outside
        rw [encode_exact _ _ (by omega)]
        omega
      rw [hmem,haf _ hvout,hv ⟨i.val-d,by omega⟩]
      simp [f,hil]
  · intro p hp
    have htail : Outside p (dst+L) (h-L) := by unfold Outside at *; omega
    have hfirst : Outside p dst L := by unfold Outside at *; omega
    rw [htf _ htail,hbmem,haf _ hfirst]

#print axioms materialize_runs
end AssemblyP1.CleanRAMNearMaterialize
