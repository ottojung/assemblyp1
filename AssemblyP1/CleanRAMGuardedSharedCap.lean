import AssemblyP1.CleanRAMSharedCap

/-! The guard and shared logarithm cap are calculated by the actual machine,
including when no large candidate can be considered. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
namespace AssemblyP1.CleanRAMGuardedSharedCap
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks CleanSharedLogScan CleanLinearRuntime CleanGuardWordBounds CleanScoreWidth
variable {L K : ℕ}

def code : Code := .seq CleanRAMLargeCap.code CleanRAMSharedCap.code

theorem guarded_cap_runs (n t : ℕ) (s : State (width n L)) (lo hi arc p : ℕ)
    (a : Array (Arc L K)) (observed : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (h0 : regVal s 0=n) (h1 : regVal s 1=t) (h31 : regVal s 31=L)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=a.size)
    (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (ht : 0<t) (htb : t≤n+5) (hE : a.size≤n)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^width n L) (hpFit : p+2*capacity a+1<2^width n L)
    (hsecond : ∀ e∈a.toList,e.entry.second ≤ n/3)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)≤n/3) :
    let large := capForLarge n t a.toList flag accepted
    ∃ u k,Runs code s u k ∧ k≤54*a.size+12*Nat.log 2 (n+L+2)+165 ∧
      (if regVal u 3=1 then some (regVal u 4) else none)=large ∧
      regVal u 13=sharedCap L n t large ∧ regVal u 10=nearRmax L n t ∧
      regVal u 17=n/3 ∧
      (∀ r∈[(0 : Reg),1,14,16,18,19,20,21,24,27,28,29,30,31],regVal u r=regVal s r) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  dsimp only
  obtain ⟨v,j,hv,hj,hopt,_,hv17,hvr,hvm,hvb⟩ :=
    CleanRAMLargeCap.cap_runs n t s lo hi arc p a observed flag accepted h0 h1 h31 h16 h14 h28 h29
      hL ht htb hE ha hm haFit hpFit hsecond hobs
  obtain ⟨_,_,_,hp,_,hf,_,_⟩ := guards_fit n L t 0 0 0 hL htb (by omega) (by omega) (by omega)
  have hp' := widen (by decide : 8≤16) hp
  have hf' := widen (by decide : 8≤16) hf
  obtain ⟨u,hu,hu13,hu10,hur,hum,hub⟩ := CleanRAMSharedCap.shared_runs v n L t _
    ((hvr 0 (by decide)).trans h0) ((hvr 1 (by decide)).trans h1)
    ((hvr 31 (by decide)).trans h31) hopt (by omega) hp' (by omega)
  refine ⟨u,1+j+39,Runs.seq hv hu,by omega,?_,hu13,hu10,
    (hur 17 (by decide)).trans hv17,?_,hum.trans hvm,hub.trans hvb⟩
  · rw [hur 3 (by decide),hur 4 (by decide)]
    exact hopt
  · intro r hr
    apply (hur r ?_).trans (hvr r hr)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms guarded_cap_runs
end AssemblyP1.CleanRAMGuardedSharedCap
