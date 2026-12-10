import AssemblyP1.CleanRAMLargeTable

/-! Compose the exact guard, shared-cap calculation and materialized table.
The returned inputs are ready for the guarded large scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGuardedTable
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks CleanSharedLogScan CleanGuardSuccess CleanCappedScore
open CleanRAMCopy (Outside)
variable {L K : ℕ}

def code : Code := .seq CleanRAMGuardedSharedCap.code
  (.seq CleanRAMLargeTableSetup.handoffCode CleanRAMLargeTable.code)

set_option maxHeartbeats 1600000 in
theorem prepare_runs (n confidence : ℕ) (s : State (width n L)) (lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (h0 : regVal s 0=n) (h1 : regVal s 1=confidence) (h31 : regVal s 31=L)
    (h24 : regVal s 24=d) (h21 : regVal s 21=K)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=a.size)
    (h27 : regVal s 27=capacity a) (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (hn : L≤n) (ht : 0<confidence) (htb : confidence≤n+5) (hE : a.size≤n)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a obs flag)
    (haFit : arc+7*a.size<2^width n L) (hpFit : p+2*capacity a+1<2^width n L)
    (hsecond : ∀ e∈a.toList,e.entry.second≤n/3)
    (hobs : ∀ j : Fin a.size,obs (arcAt a j)≤n/3)
    (hf : d+16+max 2 (sharedCap L n confidence (capForLarge n confidence a.toList flag accepted))+1<2^width n L) :
    let large := capForLarge n confidence a.toList flag accepted
    let cap := sharedCap L n confidence large
    ∃ u k hmax,Runs code s u k ∧
      k≤54*a.size+12*Nat.log 2 (n+L+2)+382+(6*513*(workK+6))*n*L ∧
      (if regVal u 5=0 then none else some (regVal u 4))=large ∧
      CleanRAMLargeScanInit.Inputs u d n L K arc p (capacity a) a.size hmax ∧
      (∀ j ≤ max 2 cap,u.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) ∧
      (∀ x : Word (width n L),Outside x d (16+max 2 cap+1) → u.mem x=s.mem x) ∧
      u.bits=s.bits := by
  dsimp only
  obtain ⟨v,j,hv,hj,hopt,hv13,_,hv17,hvr,hvm,hvb⟩ :=
    CleanRAMGuardedSharedCap.guarded_cap_runs n confidence s lo hi arc p a obs flag accepted
      h0 h1 h31 h16 h14 h28 h29 hL ht htb hE ha hm haFit hpFit hsecond hobs
  obtain ⟨b,hb,hbi,hb5,hb13,hbm,hbb⟩ :=
    CleanRAMLargeTableSetup.handoff_runs v d n L K arc p (capacity a) a.size (regVal v 4)
      ((hvr 24 (by decide)).trans h24) ((hvr 0 (by decide)).trans h0)
      ((hvr 31 (by decide)).trans h31) ((hvr 21 (by decide)).trans h21)
      ((hvr 16 (by decide)).trans h16) ((hvr 14 (by decide)).trans h14)
      ((hvr 27 (by decide)).trans h27) ((hvr 28 (by decide)).trans h28)
      hv17 rfl (by omega)
  obtain ⟨u,k,hu,hk,hui,hu5,hul,huf,hub⟩ :=
    CleanRAMLargeTable.table_runs b d arc p (capacity a) a.size (regVal b 5) (regVal v 4)
      confidence a.toList flag accepted hL hn hbi rfl (hb13.trans hv13) hf
  refine ⟨u,1+j+(1+15+k),regVal v 4,Runs.seq hv (Runs.seq hb hu),by omega,?_,hui,hul,?_,
    hub.trans (hbb.trans hvb)⟩
  · rw [hu5,hb5,hui.capReg]
    split_ifs at hopt ⊢ <;> simp_all
  · intro x hx
    rw [huf x hx,hbm,hvm]

#print axioms prepare_runs
end AssemblyP1.CleanRAMGuardedTable
