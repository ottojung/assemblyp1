import AssemblyP1.CleanRAMCircularStream

/-! A near candidate is at least L bases long. Its circular text
is materialized by copying the genome once and then copying its
first L-1 bases. All loads, stores and setup instructions are charged. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMCircularText
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMRegisterFrame CleanRAMCopy CleanCircularMatcher
open ResearchQuestions SourceFaithfulIs

-- Source base in 5, read length in 8, one in 4. After the first
-- copy the destination pointer is already at the end of the genome.
def again : List Instr := [.mov 0 5,.bin .sub 2 8 4]
def code : Code := .seq CleanRAMCopy.code (.seq (block again) CleanRAMCopy.code)

theorem copy_preserves (r : Reg) (hr : r=5 ∨ r=8) :
    preserves r CleanRAMCopy.code := by
  rcases hr with rfl|rfl <;>
    simp [CleanRAMCopy.code,CleanRAMCopy.body,bodyInstrs,block,preserves,preservesInstr]

theorem text_symbol (D : DNAGenome) (L j : ℕ) (hj : j<(circularText D L).length) :
    (circularText D L)[j]! = D.cycl j := by
  rw [getElem!_pos (circularText D L) j hj]
  simp [circularText]

theorem circular_text_runs {w : ℕ} (s : State w) (D : DNAGenome)
    (L src dst : ℕ) (hL : 1≤L) (hG : L≤D.len)
    (hr : Ready s src dst D.len) (h5 : regVal s 5=src) (h8 : regVal s 8=L)
    (hs : src+D.len<2^w) (hd : dst+D.len+L-1<2^w)
    (hsep : src+D.len ≤ dst ∨ dst+D.len+L-1 ≤ src)
    (hD : ReadAt s src D.sym) :
    ∃ t,Runs code s t (12*(D.len+L-1)+9) ∧
      (∀ j, j<(circularText D L).length →
        t.mem (encode w (dst+j))=encode w ((circularText D L)[j]!.val)) ∧
      (∀ a : Word w,Outside a dst (D.len+L-1) → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  obtain ⟨u,hu,hur,huc,huf,hub⟩ := loop_runs s src dst D.len hr hs (by omega) (by omega)
  have hu5 : regVal u 5=src :=
    (congrArg Fin.val (run_frame hu (copy_preserves 5 (by simp)))).trans h5
  have hu8 : regVal u 8=L :=
    (congrArg Fin.val (run_frame hu (copy_preserves 8 (by simp)))).trans h8
  let v := execBlock again u
  have hv0 : regVal v 0=src := by simpa [v,again,execBlock,Instr.exec,at_put_other] using (show (u.get 5).val=src from hu5)
  have hv1 : regVal v 1=dst+D.len := by
    simpa [v,again,execBlock,Instr.exec,at_put_other] using hur.dest
  have hv4 : regVal v 4=1 := by
    simpa [v,again,execBlock,Instr.exec,at_put_other] using hur.one
  have hv2 : regVal v 2=L-1 := by
    change (CleanRAMArithmetic.sub ((u.put 0 (u.get 5)).get 8) ((u.put 0 (u.get 5)).get 4)).val=_
    rw [sub_exact]
    change regVal (u.put 0 (u.get 5)) 8-regVal (u.put 0 (u.get 5)) 4=_
    rw [at_put_other _ _ _ _ (by decide),at_put_other _ _ _ _ (by decide),hu8,hur.one]
  have hvMem : v.mem=u.mem := rfl
  have hvBits : v.bits=u.bits := rfl
  obtain ⟨t,ht,_,htc,htf,htb⟩ := loop_runs v src (dst+D.len) (L-1)
    ⟨hv0,hv1,hv2,hv4⟩ (by omega) (by omega) (by omega)
  have hrun := Runs.seq hu (Runs.seq (block_runs again u) ht)
  refine ⟨t,?_,?_,?_,htb.trans (hvBits.trans hub)⟩
  · simpa [code,again,show 1+(12*D.len+1)+(1+5+(12*(L-1)+1))=12*(D.len+L-1)+9 by omega]
      using hrun
  · intro j hj
    have hj' : j<D.len+L-1 := by simpa using hj
    rw [text_symbol D L j hj]
    by_cases hfirst : j<D.len
    · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hvMem,huc j hfirst]
      have he : D.cycl j=D.sym ⟨j,hfirst⟩ := by simp [Genome.cycl,Nat.mod_eq_of_lt hfirst]
      rw [he]
      exact hD ⟨j,hfirst⟩
    · let k := j-D.len
      have hk : k<L-1 := by dsimp [k]; omega
      have hkl : k<D.len := by omega
      have hjk : j=D.len+k := by dsimp [k]; omega
      rw [show dst+j=dst+D.len+k by omega,htc k hk,hvMem,
        huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      have he : D.cycl j=D.sym ⟨k,hkl⟩ := by
        simp [Genome.cycl,hjk,Nat.mod_eq_of_lt hkl]
      rw [he]
      exact hD ⟨k,hkl⟩
  · intro a ha
    exact (htf a (by unfold Outside at *; omega)).trans
      ((congrFun hvMem a).trans (huf a (by unfold Outside at *; omega)))

#print axioms circular_text_runs
end AssemblyP1.CleanRAMCircularText

