import AssemblyP1.CleanRAMLexRead

/-! Fixed lexicographic comparison, stopping at the first mismatch
or after all symbols. It preserves input memory and retains ties. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLexLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLexRead
open CleanRAMReachMarks (boolWord)
variable {w : ℕ}

structure Ready (s : State w) (p q left : ℕ) : Prop where
  pReg : regVal s 0=p
  qReg : regVal s 1=q
  countReg : regVal s 2=left
  flagReg : regVal s 12=0

def advance : List Arith :=
  [.imm 3 1,.bin .add 0 0 3,.bin .add 1 1 3,.bin .sub 2 2 3]
def body : Code := .seq CleanRAMLexRead.code
  (.branch 7 (block (advance.map Arith.instr)) (.prim (.imm 2 0)))
def code : Code := .loop 2 CleanRAMLexLoop.body

theorem lex_same (x : Letter) (xs ys : List Letter) :
    x::xs< x::ys ↔ xs< ys := by
  change List.Lex (· < ·) (x::xs) (x::ys) ↔ List.Lex (· < ·) xs ys
  exact List.lex_cons_iff

theorem lex_diff (x y : Letter) (xs ys : List Letter) (hne : x≠y) :
    x::xs< y::ys ↔ x< y := by
  constructor
  · intro h
    change List.Lex (· < ·) (x::xs) (y::ys) at h
    cases h with
    | rel hxy => exact hxy
    | cons _ => exact (hne rfl).elim
  · exact List.Lex.rel

theorem advance_runs (s : State w) (p q left : ℕ)
    (hr : Ready s p q (left+1)) (hp : p+1<2^w) (hq : q+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      Ready t (p+1) (q+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 2).isLt
    change regVal s 2<2^w at h
    rw [hr.countReg] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.pReg,hr.qReg,hr.countReg,hp,hq,hl,show 1<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.pReg,hr.qReg,hr.countReg,hr.flagReg]

theorem loop_runs (s : State w) (p q : ℕ) (xs ys : List Letter)
    (hr : Ready s p q xs.length) (hx : WordsAt s p xs) (hy : WordsAt s q ys)
    (hlen : xs.length=ys.length) (hP : p+xs.length<2^w) (hQ : q+ys.length<2^w)
    (hw : 4≤2^w) :
    ∃ t k,Runs code s t k ∧ k≤23*xs.length+1 ∧
      regVal t 2=0 ∧ regVal t 12=boolWord (decide (xs< ys)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  induction xs generalizing s p q ys with
  | nil =>
    have hy' : ys=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst ys
    exact ⟨s,1,Runs.done hr.countReg,by simp,hr.countReg,by simpa [boolWord] using hr.flagReg,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using hlen
      simp only [List.length_cons] at hP hQ
      obtain ⟨u,hu,hu7,hu12,hum,hub⟩ :=
        CleanRAMLexRead.read_runs s p q x y hr.pReg hr.qReg hx.1 hy.1 hw
      have hreg (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠12) : regVal u r=regVal s r :=
        congrArg Fin.val (run_frame hu (CleanRAMLexRead.read_preserves r h))
      have hg : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.countReg]; simp
      by_cases he : x=y
      · subst y
        have hur : Ready u p q (xs.length+1) :=
          ⟨(hreg 0 (by decide)).trans hr.pReg,(hreg 1 (by decide)).trans hr.qReg,
            (hreg 2 (by decide)).trans hr.countReg,by rw [hu12]; simp [boolWord]⟩
        obtain ⟨v,hv,hvr,hvm,hvb⟩ := advance_runs u p q xs.length hur (by omega) (by omega)
        obtain ⟨t,k,ht,hk,ht2,ht12,htm,htb⟩ :=
          ih v (p+1) (q+1) ys hvr (words_mem s v _ _ hx.2 (hvm.trans hum))
            (words_mem s v _ _ hy.2 (hvm.trans hum)) hl (by omega) (by omega)
        have hyes : (u.get 7).val≠0 := by change regVal u 7≠0; rw [hu7]; simp [boolWord]
        refine ⟨t,1+22+k,Runs.more hg (Runs.seq hu (Runs.yes hyes hv)) ht,
          by simp only [List.length_cons]; omega,ht2,?_,htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩
        rw [ht12]
        simp only [lex_same]
      · let t := (Instr.imm 2 0).exec u
        have ht2 : regVal t 2=0 := by change (encode w 0).val=0; exact encode_exact _ _ (by omega)
        have ht12 : regVal t 12=boolWord (decide (x< y)) := hu12
        have hz : (u.get 7).val=0 := by change regVal u 7=0; rw [hu7]; simp [boolWord,he]
        refine ⟨t,16,Runs.more hg (Runs.seq hu (Runs.no hz (Runs.prim _ _))) (Runs.done ht2),
          by simp only [List.length_cons]; omega,ht2,?_,hum,hub⟩
        rw [ht12]
        simp only [lex_diff x y xs ys he]

theorem code_preserves (r : Reg) (h : r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠3 ∧ r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠12) :
    preserves r code := by
  change preserves r CleanRAMLexRead.code ∧
    preserves r (block (advance.map Arith.instr)) ∧ preservesInstr r (.imm 2 0)
  refine ⟨CleanRAMLexRead.read_preserves r h.2.2.2.2,?_,h.2.2.1⟩
  simp [advance,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2.1,h.2.2.2.1]

#print axioms loop_runs
end AssemblyP1.CleanRAMLexLoop
