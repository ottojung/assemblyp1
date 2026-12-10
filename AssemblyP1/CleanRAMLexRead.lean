import AssemblyP1.CleanRAMChainAssign

/-! Lexicographic comparison of actual one-word DNA symbols.
Registers 0,1 are read cursors; 2 is remaining length; 7 reports
equality and 12 strict less-than. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLexRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal ReadAt)
open ResearchQuestions CleanCircularMatcher
variable {w L : ℕ}

abbrev Letter := Fin 4

def WordsAt (s : State w) (p : ℕ) : List Letter → Prop
  | [] => True
  | x::xs => s.mem (encode w p)=encode w x.val ∧ WordsAt s (p+1) xs

def reads : List Instr := [.load 5 0,.load 6 1]
def compareLetters : List Arith := [.bin .eq 7 5 6,.bin .lt 12 5 6]
def code : Code := .seq (block reads) (block (compareLetters.map Arith.instr))

theorem read_runs (s : State w) (p q : ℕ) (x y : Letter)
    (h0 : regVal s 0=p) (h1 : regVal s 1=q)
    (hp : s.mem (encode w p)=encode w x.val) (hq : s.mem (encode w q)=encode w y.val)
    (hfit : 4≤2^w) :
    ∃ t,Runs code s t 11 ∧ regVal t 7=boolWord (decide (x=y)) ∧
      regVal t 12=boolWord (decide (x< y)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hpfit : p<2^w := h0 ▸ (s.get 0).isLt
  have hqfit : q<2^w := h1 ▸ (s.get 1).isLt
  let u := execBlock reads s
  have hu : Runs (block reads) s u 5 := block_runs _ _
  have hu5 : regVal u 5=x.val := by
    change (s.mem (s.get 0)).val=_
    rw [get_of_regVal s 0 p h0 hpfit,hp,encode_exact _ _ (x.isLt.trans_le hfit)]
  have hu6 : regVal u 6=y.val := by
    change (s.mem (s.get 1)).val=_
    rw [get_of_regVal s 1 q h1 hqfit,hq,encode_exact _ _ (y.isLt.trans_le hfit)]
  have hs : Safe w compareLetters (regVal u) := by
    by_cases he : x.val=y.val <;> by_cases hl : x.val< y.val <;>
      simp [compareLetters,Safe,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu6,he,hl,
        show 0<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines compareLetters u hs
  refine ⟨t,Runs.seq hu ht,?_,?_,hm,hb⟩
  · rw [hreg]
    by_cases he : x=y
    · subst y
      simp [compareLetters,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu6,boolWord]
    · have he' : x.val≠y.val := fun h=>he (Fin.ext h)
      simp [compareLetters,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu6,boolWord,he,he']
  · rw [hreg]
    change calculate compareLetters (regVal u) 12=boolWord (decide (x.val< y.val))
    by_cases hl : x.val< y.val <;>
      simp [compareLetters,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu5,hu6,boolWord,hl]

theorem read_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠12) : preserves r code := by
  simp [code,reads,compareLetters,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem words_mem (s t : State w) (p : ℕ) (xs : List Letter) (h : WordsAt s p xs) (hm : t.mem=s.mem) :
    WordsAt t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨hm.symm ▸ h.1,ih (p+1) h.2⟩

theorem words_of_get (s : State w) (p : ℕ) (xs : List Letter)
    (h : ∀ j (hj : j< xs.length),s.mem (encode w (p+j))=encode w xs[j].val) : WordsAt s p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    have hh := h 0 (by simp)
    change s.mem (encode w (p+0))=encode w x.val at hh
    refine ⟨by simpa using hh,?_⟩
    apply ih
    intro j hj
    have hh' := h (j+1) (by simpa using hj)
    change s.mem (encode w (p+(j+1)))=encode w xs[j].val at hh'
    simpa only [Nat.add_assoc,Nat.add_comm j 1] using hh'

theorem words_read (s : State w) (p : ℕ) (x : DNARead L) (h : ReadAt s p x) :
    WordsAt s p (readWord x) := by
  apply words_of_get
  intro j hj
  have hj' : j< L := by simpa [readWord] using hj
  simp only [readWord,List.getElem_ofFn]
  exact h ⟨j,hj'⟩

#print axioms read_runs
end AssemblyP1.CleanRAMLexRead
