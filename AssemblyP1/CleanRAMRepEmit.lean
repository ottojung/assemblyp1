import AssemblyP1.CleanRAMRepFlags

/-! Compact the representative IDs in occurrence order. The write
cursor advances only on a true junction flag. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepEmit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMCopy (Outside)
open CleanSuffixRAMBucketMem (addr_ne)
variable {w : ℕ}

def emit (flag : Bool) (e : ℕ) : List ℕ := if flag then [e] else []

def writes : List Instr := [.store 29 7,.imm 6 1,.bin .add 29 29 6]
def code : Code := .branch 9 (block writes) .skip

theorem emit_runs (s : State w) (dst e : ℕ) (flag : Bool)
    (h29 : regVal s 29=dst) (h7 : regVal s 7=e)
    (hg : regVal s 9≠0 ↔ flag=true)
    (hd : dst+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤8 ∧
      regVal t 29=dst+(emit flag e).length ∧
      (∀ i,∀ hi : i<(emit flag e).length,t.mem (encode w (dst+i))=encode w (emit flag e)[i]) ∧
      (∀ x,Outside x dst (emit flag e).length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  cases flag with
  | false =>
    have hzero : regVal s 9=0 := by by_contra h; have := hg.mp h; contradiction
    refine ⟨s,2,Runs.no hzero (Runs.skip s),by decide,by simpa [emit] using h29,?_,fun _ _=>rfl,rfl⟩
    intro i hi
    simp [emit] at hi
  | true =>
    have hgo : (s.get 9).val≠0 := hg.mpr rfl
    have h1 : 1<2^w := by omega
    have he : e<2^w := h7 ▸ (s.get 7).isLt
    let u := (Instr.store 29 7).exec s
    let v := (Instr.imm 6 1).exec u
    let t := (Instr.bin .add 29 29 6).exec v
    have hu : u.mem=Function.update s.mem (encode w dst) (encode w e) := by
      change Function.update s.mem (s.get 29) (s.get 7)=_
      rw [get_of_regVal s 29 _ h29 (by omega),get_of_regVal s 7 _ h7 he]
    have hv29 : regVal v 29=dst := by
      change regVal (u.put 6 (encode w 1)) 29=_
      rw [at_put_other _ _ _ _ (by decide)]
      exact h29
    have hv6 : regVal v 6=1 := by
      change regVal (u.put 6 (encode w 1)) 6=_
      rw [at_put_same,encode_exact _ _ h1]
    have ht29 : regVal t 29=dst+1 := by
      change regVal (v.put 29 (CleanRAMArithmetic.add (v.get 29) (v.get 6))) 29=_
      rw [at_put_same,add_exact _ _ (by change regVal v 29+regVal v 6<2^w; rw [hv29,hv6]; omega)]
      change regVal v 29+regVal v 6=_
      rw [hv29,hv6]
    have hm : t.mem=u.mem := rfl
    refine ⟨t,8,Runs.yes hgo (block_runs writes s),le_rfl,by simpa [emit] using ht29,?_,?_,rfl⟩
    · intro i hi
      have hi' : i=0 := by simp [emit] at hi; omega
      subst i
      simp only [emit,ite_true,List.getElem_cons_zero,Nat.add_zero]
      rw [hm,hu,Function.update_self]
    · intro x hx
      rw [hm,hu,Function.update_of_ne]
      intro h
      have hh := congrArg Fin.val h
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at hx
      simp [emit] at hx
      omega

theorem preserves_reg (r : Reg) (h6 : r≠6) (h29 : r≠29) : preserves r code := by
  simp [code,writes,block,preserves,preservesInstr,h6,h29]

#print axioms emit_runs
end AssemblyP1.CleanRAMRepEmit
