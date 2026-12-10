import AssemblyP1.CleanSuffixRAMBuildLoop

/-! Operational linear bound for the full text loop from the encoded
initial automaton. Initialization of that memory is a separate step. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBuildBound
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixAutomaton CleanSuffixArrayBuild CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMBuildStep CleanSuffixRAMBuildLoop

theorem build_runs {w : ℕ} (s : CleanRAMMachine.State w) (base inp out : ℕ) (xs : List (Fin 4))
    [NeZero (2*xs.length+1)]
    (hr : Ready s base inp out xs.length (start : Build (2*xs.length+1)))
    (hfit : base+8*(2*xs.length+1)<2^w)
    (hmfit : xs.length+1<2^w)
    (hifit : inp+xs.length<2^w) (hofit : out+xs.length<2^w)
    (hise : inp+xs.length≤ base ∨ base+8*(2*xs.length+1)≤ inp)
    (hose : out+xs.length≤ base ∨ base+8*(2*xs.length+1)≤ out)
    (hsep : inp+xs.length≤ out ∨ out+xs.length≤ inp)
    (hm : MemFrame base (start : Build (2*xs.length+1)).store s.mem)
    (hin : WordsAt Fin.val s inp xs) :
    ∃ t k,Runs CleanSuffixRAMBuildLoop.code s t k ∧ k≤611*xs.length+31 ∧
      Ready t base (inp+xs.length) (out+xs.length) 0 (build xs) ∧
      MemFrame base (build xs).store t.mem ∧
      WordsAt Fin.val t out (ids (start : Build (2*xs.length+1)) xs) ∧
      (build xs).ends.toList=(0 : Fin (2*xs.length+1))::ids (start : Build (2*xs.length+1)) xs ∧
      (∀ x,¬ Region (2*xs.length+1) base x → (x.val<out ∨ out+xs.length≤x.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hlens : ∀ v : Fin (2*xs.length+1),((start : Build (2*xs.length+1)).store.get v).len ≤ max 1 (start : Build (2*xs.length+1)).len := by
    intro v
    change ((CleanSuffixExtend.Arr.ofFun (initial (2*xs.length+1))).get v).len ≤ max 1 0
    rw [CleanSuffixExtend.Arr.get_ofFun]
    by_cases hv : v=0 <;> simp [initial,hv]
  obtain ⟨t,k,ht,hk,_,htr,htm,hti,htf,htb⟩ :=
    loop_runs s base inp out start xs hr start_valid hlens (by simp [start]) hfit (by simpa [start] using hmfit)
      hifit hofit hise hose hsep hm hin
  have hw := CleanSuffixRedirectMembership.writes_le xs
  change k≤30*(build xs).writes+521*xs.length+1 at hk
  have he := ends_eq (start : Build (2*xs.length+1)) xs start_valid (by simp [start])
  refine ⟨t,k,ht,by omega,htr,htm,hti,?_,htf,htb⟩
  simpa [build,start] using he

#print axioms build_runs
end AssemblyP1.CleanSuffixRAMBuildBound
