import AssemblyP1.CleanRAMEulerSymbol
import AssemblyP1.CleanRAMEulerBacktrack

/-! Spell the top-first Euler tour in forward order into consecutive words. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerSpell
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerStack CleanRAMEulerSymbol CleanRAMReachStack CleanRAMCopy ResearchQuestions
variable {w E : ℕ}

def WordListAt (s : State w) (dst : ℕ) : List DNA → Prop
  | [] => True
  | a::as => s.mem (encode w dst)=encode w a.val ∧ WordListAt s (dst+1) as

theorem list_index (s : State w) (dst : ℕ) (xs : List DNA)
    (h : WordListAt s dst xs) (i : Fin xs.length) :
    s.mem (encode w (dst+i.val))=encode w (xs.get i).val := by
  induction xs generalizing dst with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa using h.1
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (dst+1) h.2 j

theorem output_of_list (s : State w) (dst : ℕ) (xs : List DNA)
    (h : WordListAt s dst xs) : CleanRAMOutput.OutputAt s dst xs.toArray := by
  intro i
  let j : Fin xs.length := ⟨i.val,by simpa using i.isLt⟩
  simpa [j] using list_index s dst xs h j

def advance : List Arith :=
  [.imm 6 1,.bin .add 21 21 6,.bin .sub 17 17 6]
def body : Code := .seq (CleanRAMEulerStack.peekCode 15 17 2)
  (.seq CleanRAMEulerSymbol.code
    (.seq (.prim (.store 21 2)) (block (advance.map Arith.instr))))
def code : Code := .loop 17 body

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

set_option maxHeartbeats 1600000 in
theorem spell_runs (s : State w) (arc hi src dst : ℕ)
    (sym : Fin E → DNA) (xs : List (Fin E))
    (h15 : regVal s 15=src) (h17 : regVal s 17=xs.length)
    (h20 : regVal s 20=arc) (h21 : regVal s 21=dst)
    (hstack : StackAt s src xs) (hsym : SymbolsAt s arc hi sym)
    (hf : src+xs.length<2^w) (hd : dst+xs.length<2^w)
    (ha : arc+7*E≤dst) (hhi : hi≤dst) (hs : src+xs.length≤dst)
    (hE : E<2^w) (hw : 7<2^w) :
    ∃ t k,Runs code s t k ∧ k≤40*xs.length+1 ∧
      WordListAt t dst (xs.map sym) ∧ regVal t 17=0 ∧
      regVal t 21=dst+xs.length ∧
      (∀ x : Word w,Outside x dst xs.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s dst with
  | nil =>
    exact ⟨s,1,Runs.done h17,by simp,trivial,h17,by simpa using h21,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    have hlen : (e::es).length=es.length+1 := rfl
    rw [hlen] at h17 hf hd hs
    obtain ⟨u,hu,hu2,hum,hub⟩ :=
      CleanRAMEulerStack.peek_runs s 15 17 2 src es e h15 h17 (by decide) hstack hf hE
    have hu20 : regVal u 20=arc :=
      (congrArg Fin.val (run_frame hu (by decide : preserves 20 (CleanRAMEulerStack.peekCode 15 17 2)))).trans h20
    have husym : SymbolsAt u arc hi sym := by rw [SymbolsAt,hum]; exact hsym
    obtain ⟨v,hv,hv2,hvm,hvb⟩ :=
      symbol_runs u arc hi sym e husym hu20 hu2 (by omega) (by omega) hw
    have hread : Runs (.seq (CleanRAMEulerStack.peekCode 15 17 2) CleanRAMEulerSymbol.code) s v 27 :=
      Runs.seq hu hv
    have hreg (r : Reg) (hr : r∈[15,17,20,21]) : regVal v r=regVal s r := by
      apply congrArg Fin.val
      apply run_frame hread
      simp at hr
      rcases hr with rfl|rfl|rfl|rfl <;> decide
    have hv21 := (hreg 21 (by decide)).trans h21
    let z := (Instr.store 21 2).exec v
    obtain ⟨hzcell,hzf,hzb,hzr⟩ := store_cell v 21 2 dst (sym e).val hv21 hv2
    have hz21 : regVal z 21=dst := (hzr 21).trans hv21
    have hz17 : regVal z 17=es.length+1 := (hzr 17).trans ((hreg 17 (by decide)).trans h17)
    have hsafe : Safe w advance (regVal z) := by
      simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hz21,hz17,
        show 1<2^w by omega,show dst+1<2^w by omega,show es.length<2^w by omega]
    obtain ⟨a,hra,har,ham,hab⟩ := block_refines advance z hsafe
    have ha21 : regVal a 21=dst+1 := by
      rw [har]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hz21]
    have ha17 : regVal a 17=es.length := by
      rw [har]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hz17]
    have ha15 : regVal a 15=src := by
      rw [har]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst]
      exact (hzr 15).trans ((hreg 15 (by decide)).trans h15)
    have ha20 : regVal a 20=arc := by
      rw [har]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst]
      exact (hzr 20).trans ((hreg 20 (by decide)).trans h20)
    have haf (x : Word w) (hx : Outside x dst 1) : a.mem x=s.mem x := by
      rw [ham,hzf x (outside_cell (by omega) hx),hvm,hum]
    have hacell : a.mem (encode w dst)=encode w (sym e).val := by rw [ham]; exact hzcell
    have hastack : StackAt a src es := by
      apply frame_stack s a src es (stack_tail s src es e hstack).1
      intro j hj
      apply haf
      left
      rw [encode_exact _ _ (by omega)]
      omega
    have hasym : SymbolsAt a arc hi sym := by
      intro i
      have hi' := i.isLt
      obtain ⟨p,hp,hptr,hword⟩ := hsym i
      refine ⟨p,hp,?_,?_⟩
      · rw [haf _ ?_]
        · exact hptr
        · left; rw [encode_exact _ _ (by omega)]; omega
      · rw [haf _ ?_]
        · exact hword
        · left; rw [encode_exact _ _ (by omega)]; omega
    obtain ⟨t,k,ht,hk,htout,ht17,ht21,htf,htb⟩ :=
      ih a (dst+1) ha15 ha17 ha20 ha21 hastack hasym (by omega) (by omega) (by omega) (by omega) (by omega)
    have hbody : Runs body s a 37 :=
      Runs.seq hu (Runs.seq hv (Runs.seq (Runs.prim _ _) hra))
    have hnz : (s.get 17).val≠0 := by change regVal s 17≠0; omega
    refine ⟨t,1+37+k,Runs.more hnz hbody ht,by omega,?_,ht17,by omega,?_,
      htb.trans (hab.trans (hzb.trans (hvb.trans hub)))⟩
    · refine ⟨?_,htout⟩
      rw [htf _ ?_,hacell]
      left
      rw [encode_exact _ _ (by omega)]
      omega
    · intro x hx
      rw [htf x (by unfold Outside at *; omega),haf x (by unfold Outside at *; omega)]

theorem spell_preserves31 : preserves 31 code := by decide

#print axioms spell_runs
#print axioms output_of_list
end AssemblyP1.CleanRAMEulerSpell
