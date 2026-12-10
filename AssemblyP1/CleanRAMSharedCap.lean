import AssemblyP1.CleanRAMLargeCap
import AssemblyP1.CleanRAMNearGuard

/-! Compute the actual shared logarithm cap from the guard's option and
the near-branch size bound, preserving both the header and graph registers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSharedCap
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanSharedLogScan CleanLinearRuntime CleanGuardWordBounds CleanScoreWidth
variable {w : ℕ}

def arith : List Arith :=
  [.imm 5 1,.bin .eq 5 3 5,.bin .mul 6 4 5,
   .imm 5 2,.bin .div 7 31 5,.bin .mul 8 31 1,.bin .div 8 0 8,
   .bin .lt 9 8 7,.bin .mul 10 9 8,.imm 5 1,.bin .sub 9 5 9,
   .bin .mul 9 9 7,.bin .add 10 10 9,.bin .add 11 31 10,
   .bin .lt 9 11 6,.bin .mul 13 9 6,.bin .sub 9 5 9,
   .bin .mul 9 9 11,.bin .add 13 13 9]
def code : Code := CleanRAMNearGrid.acode arith

theorem shared_runs (s : State w) (n L t : ℕ) (large : Option ℕ)
    (hn : regVal s 0=n) (ht : regVal s 1=t) (hL : regVal s 31=L)
    (hop : (if regVal s 3=1 then some (regVal s 4) else none)=large)
    (hf : 2<2^w) (hp : L*t<2^w) (hnear : L+L/2<2^w) :
    ∃ u,Runs code s u 39 ∧ regVal u 13=sharedCap L n t large ∧
      regVal u 10=nearRmax L n t ∧
      (∀ r ∈ [(0:Reg),1,3,4,14,16,17,18,19,20,21,24,27,28,29,30,31],
        regVal u r=regVal s r) ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  have hnf : n<2^w := hn ▸ (s.get 0).isLt
  have hlf : L<2^w := hL ▸ (s.get 31).isLt
  have h4f := (s.get 4).isLt
  change regVal s 4<2^w at h4f
  have hdiv := Nat.div_le_self n (L*t)
  have hhalf := Nat.div_le_self L 2
  have hw0 : w≠0 := by intro he; subst w; norm_num at hf
  have hs : Safe w arith (regVal s) := by
    simp [arith,Safe,Arith.result,Arith.update,Arith.dst,natEval,hn,ht,hL,hp,hf]
    split_ifs <;> norm_num [hw0] <;> omega
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines arith s hs
  refine ⟨u,hu,?_,?_,?_,hm,hb⟩
  · rw [←hop,hv]
    clear hop
    simp [arith,calculate,Arith.result,Arith.update,Arith.dst,natEval,hn,ht,hL,
      sharedCap,nearRmax,min_def,max_def]
    split_ifs <;> norm_num at * <;> omega
  · rw [hv]
    simp [arith,calculate,Arith.result,Arith.update,Arith.dst,natEval,hn,ht,hL,nearRmax,min_def]
    split_ifs <;> norm_num at * <;> omega
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hv] <;> simp [arith,calculate,Arith.result,Arith.update,Arith.dst,natEval]

#print axioms shared_runs
end AssemblyP1.CleanRAMSharedCap
