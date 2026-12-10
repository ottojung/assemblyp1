import AssemblyP1.CleanSuffixRAMInitRun

/-! Complete fixed word-RAM suffix construction, from raw text and
arbitrary scratch memory. The prefix ID array includes the root. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMBuild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanSuffixArrayBuild CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMBuildStep CleanSuffixRAMBuildLoop CleanSuffixRAMInit
variable {w : ℕ}

def code : Code := .seq CleanSuffixRAMInit.code CleanSuffixRAMBuildLoop.code

theorem build_runs (s : State w) (base inp out : ℕ) (xs : List (Fin 4))
    [NeZero (2*xs.length+1)]
    (hr : Input s base inp out xs.length)
    (hf : base+8*(2*xs.length+1)<2^w)
    (hi : inp+xs.length<2^w) (ho : out+xs.length+1<2^w)
    (hise : inp+xs.length≤ base ∨ base+8*(2*xs.length+1)≤ inp)
    (hose : out+xs.length+1≤ base ∨ base+8*(2*xs.length+1)≤ out)
    (hsep : inp+xs.length≤ out ∨ out+xs.length+1≤ inp)
    (hin : WordsAt Fin.val s inp xs) :
    ∃ t k,Runs code s t k ∧ k≤755*xs.length+157 ∧
      Ready t base (inp+xs.length) (out+1+xs.length) 0 (build xs) ∧
      MemFrame base (build xs).store t.mem ∧
      WordsAt Fin.val t out (build xs).ends.toList ∧
      (∀ x,¬Region (2*xs.length+1) base x →
        (x.val<out ∨ out+xs.length+1≤x.val) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hout : ¬Region (2*xs.length+1) base (encode w out) := by
    unfold Region rowStride
    rw [encode_exact _ _ (by omega)]
    omega
  obtain ⟨u,j,hu,hj,hur,hum,huz,huf,hub⟩ :=
    CleanSuffixRAMInitRun.init_runs s base inp out xs.length hr hf (by omega) hout
  have hui : WordsAt Fin.val u inp xs := by
    intro i a ha
    have hlt := (List.getElem?_eq_some_iff.mp ha).1
    rw [huf]
    · exact hin i a ha
    · unfold Region rowStride
      rw [encode_exact _ _ (by omega)]
      omega
    · intro he
      have hh := congrArg Fin.val he
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hh
      omega
  obtain ⟨t,k,ht,hk,htr,htm,htids,hends,htf,htb⟩ :=
    CleanSuffixRAMBuildBound.build_runs u base inp (out+1) xs hur hf (by omega)
      hi (by omega) hise (by omega) (by omega) hum hui
  refine ⟨t,1+j+k,Runs.seq hu ht,by omega,htr,htm,?_,?_,htb.trans hub⟩
  · rw [hends]
    intro i a ha
    cases i with
    | zero =>
      have he : (0 : Fin (2*xs.length+1))=a := by simpa using ha
      subst a
      simp only [Nat.add_zero]
      rw [htf _ hout (by left; rw [encode_exact _ _ (by omega)]; omega),huz]
      rfl
    | succ i =>
      have he : out+(i+1)=out+1+i := by omega
      rw [he]
      exact htids i a ha
  · intro x hx hxo
    rw [htf _ hx (by omega),huf _ hx]
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at hh
    omega

#print axioms build_runs
end AssemblyP1.CleanSuffixRAMBuild
