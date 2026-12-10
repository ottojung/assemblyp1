import AssemblyP1.CleanRAMNearCandidateEval
import AssemblyP1.CleanRAMNearInvariant
import AssemblyP1.CleanRAMNearPlacementMember

/-! Instantiate the guarded near enumeration with the fixed candidate evaluator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearFramed
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMPlacement CleanRAMNearCandidateInit CleanRAMNearCandidatePrep
open CleanRAMNearCandidateData CleanRAMNearIndexLayout CleanRAMNearCandidateEval CleanRAMNearCallFrame
open CleanRAMNearInvariant CleanRAMNearPlacementMember
open CleanRAMNearWinner CleanRAMNearRegion CleanRAMStreamRows
open CleanRAMNearDriver CleanRAMNearPairs CleanRAMNearAttempt CleanRAMNearSource
open CleanRAMNearGrid
open CleanRAMCopy (Outside)
open CleanFixedTrie CleanReadDictionary CleanDictionaryMatcher CleanCappedScore
open CleanNearLengthScan CleanNearIndex CleanConcreteComposition
open CleanNearEnumerator CleanPlacementScan CleanNearGuarded CleanLinearRuntime
open ResearchQuestions

def Frozen {w : ℕ} (orig s : State w) (base : ℕ) : Prop :=
  (∀ x : Word w,x.val<header base → s.mem x=orig.mem x) ∧ s.bits=orig.bits

def InvAt {n L cap : ℕ} (orig : State (width n L)) (base row term logs aid : ℕ)
    (M : Matcher) (s : State (width n L)) (a : Option (DNAGenome×ℤ)) : Prop :=
  Invariant (cap:=cap) base row term logs aid M s a ∧ Frozen orig s base

set_option maxHeartbeats 2000000 in
theorem eval_all {n L t cap : ℕ}
    (orig : State (width n L)) (base row term logs aid : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hcap : cap≤n+L)
    (hmax : L+nearRmax L n t≤cap)
    (hb : 32≤base) (hf : workEnd base L<2^width n L)
    (haFit : aid+1<2^width n L)
    (hg : nearQ t*2≤n/3) :
    let M := fromDictionary (build (sampleRecords x y z))
    row+5*M.rows.size≤ header base →
    term+4*M.terminal.size≤ header base →
    logs+max 2 cap+1≤ header base →
    EvalAll (L:=L) (InvAt (n:=n) (L:=L) (cap:=cap) orig base row term logs aid M)
      (nearRmax L n t) base
      (sigmaStep (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
        (tableLookup n L cap)))) CleanRAMNearCandidateEval.code (8000*L)
      (pairList L (n/3) (nearQ t) x hg) (header base) := by
  dsimp only
  intro hrow hterm hlogs
  let M := fromDictionary (build (sampleRecords x y z))
  let score := candidateScore (indexer minStart) M aid n L (tableLookup n L cap)
  intro pbase p ps hp hlimit s a h d r q f hh hc hd hd' hplace hr hI _ hread
  let D : DNAGenome := ⟨h,by omega,f⟩
  have hnear : D∈nearList L n t x :=
    member x hg p hp hh hc hd hd' f hplace
  have hD : D.len≤cap := by change h≤cap; omega
  have hhalf := nearRmax_le_half L n t
  have hheight : D.len≤2*L := by change h≤2*L; omega
  have hP := hI.2.1.1
  obtain ⟨u,k,hu,hk,hw,hreg,hm,hbits⟩ :=
    eval_runs s base row term logs aid D a x y z hL hn hcap hD hnear hb hf
      hI.1.output hr.len hr.height hP.count hP.shared haFit hread hP.winner hP.bounded
      hP.rows hP.terms hrow hterm hlogs hP.logTable
  have hrval (j : Reg) (hj : j∈controllers) : regVal u j=regVal s j :=
    congrArg Fin.val (hreg j hj)
  have hhead : header base=base-32 := rfl
  have hwin : winnerBase base L=base+2*L := rfl
  obtain ⟨_,_,_,hend⟩ := range_values base L
  have hmem (j : ℕ) (hj : j< header base ∨ (base-12≤j ∧ j< base)) :
      u.mem (encode _ j)=s.mem (encode _ j) := by
    have hjf : j<2^width n L := by omega
    apply hm <;> unfold Outside <;> rw [encode_exact _ _ hjf] <;> omega
  have hnew : Invariant (cap:=cap) base row term logs aid M u (CleanStreamSelection.step score a D) := by
    obtain ⟨hs,hrs,ht,hlog⟩ := static_frame base row term logs aid M s u a hb hrow hterm hlogs hP hmem
    refine ⟨(hrval 20 (by decide)).trans hP.count,hs,hrs,ht,hlog,hw,?_⟩
    exact step_bound score a D L hheight hP.bounded
  have hfrozen : Frozen orig u base := by
    refine ⟨?_,hbits.trans hI.2.1.2.2⟩
    intro q hq
    exact (hm q (Or.inl hq) (Or.inl (by omega))).trans (hI.2.1.2.1 q hq)
  have hps : PairMem u pbase (p::ps) :=
    pairMem_frame s u pbase _ hI.2.2.1 (fun i hi=>hmem _ (Or.inl (by omega)))
  have hcontext : Context u pbase (pbase+L) base p.1 p.2 := by
    refine ⟨(hrval 10 (by decide)).trans hI.1.first,
      (hrval 11 (by decide)).trans hI.1.output,(hrval 12 (by decide)).trans hI.1.second,?_ ,?_⟩
    · exact hps.1
    · exact hps.2.1
  refine ⟨u,k,hu,⟨(hrval 13 (by decide)).trans hr.len,(hrval 14 (by decide)).trans hr.height,
    (hrval 15 (by decide)).trans hr.disp,(hrval 16 (by decide)).trans hr.rows,
    (hrval 17 (by decide)).trans hr.cols,(hrval 19 (by decide)).trans hr.one⟩,?_,hk⟩
  have hstep : sigmaStep (CleanStreamSelection.step score) a ⟨h,f⟩ =
      CleanStreamSelection.step score a D := by simp [sigmaStep,asGenome,D,show 0<h by omega]
  rw [hstep]
  exact ⟨hcontext,⟨hnew,hfrozen⟩,hps,(hrval 18 (by decide)).trans hI.2.2.2.1,
    (hrval 23 (by decide)).trans hI.2.2.2.2.1,
    (hrval 13 (by decide)).trans hI.2.2.2.2.2.1,
    (hrval 19 (by decide)).trans hI.2.2.2.2.2.2⟩

/-- The concrete guarded near scan, with no evaluator supplied by the caller. -/
theorem near_runs {n L t cap : ℕ}
    (s : State (width n L)) (base row term logs aid input : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (a : Option (DNAGenome×ℤ))
    (hL : 2≤L) (hn : L≤n) (ht : t≤n+5) (hcap : cap≤n+L)
    (hmax : L+nearRmax L n t≤cap) (hb : 32≤base)
    (hf : workEnd base L<2^width n L) (haFit : aid+1<2^width n L)
    (hinput : input+(n/3)*L≤ header base)
    (h13 : regVal s 13=L) (h21 : regVal s 21=t)
    (h22 : regVal s 22=input) (h11 : regVal s 11=base)
    (hmem : ∀ i : Fin (n/3),ReadAt s (input+i.val*L) (x i)) :
    let M := fromDictionary (build (sampleRecords x y z))
    row+5*M.rows.size≤ header base →
    term+4*M.terminal.size≤ header base →
    logs+max 2 cap+1≤ header base →
    Invariant (cap:=cap) base row term logs aid M s a →
    ∃ u k,Runs (CleanRAMNearDriver.code CleanRAMNearCandidateEval.code) s u k ∧
      InvAt (cap:=cap) s base row term logs aid M u
        ((nearList L n t x).foldl
          (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
            (tableLookup n L cap))) a) ∧
      k≤258674*n*L+45 := by
  dsimp only
  intro hrow hterm hlogs hI
  let M := fromDictionary (build (sampleRecords x y z))
  let P := InvAt (n:=n) (L:=L) (cap:=cap) s base row term logs aid M
  let step := CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L (tableLookup n L cap))
  obtain ⟨_,_,_,hend⟩ := range_values base L
  have hhead : header base=base-32 := rfl
  have hguard : GuardStable P := by
    intro a b v hm hbits hr hi
    exact ⟨guard_stable base row term logs aid M hb hrow hterm hlogs a b v hm hbits hr hi.1,
      fun x hx=>(congrFun hm x).trans (hi.2.1 x hx),hbits.trans hi.2.2⟩
  have hpair : PairStable P := by
    intro a b v hm hbits hr hi
    exact ⟨pair_stable base row term logs aid M hb hrow hterm hlogs a b v hm hbits hr hi.1,
      fun x hx=>(congrFun hm x).trans (hi.2.1 x hx),hbits.trans hi.2.2⟩
  have hplace : PlacementStable P base L := by
    intro a b v hm hbits hr hi
    refine ⟨placement_stable base row term logs aid M hb hrow hterm hlogs hf a b v hm hbits hr hi.1,?_,hbits.trans hi.2.2⟩
    intro x hx
    exact (hm x (Or.inl (by omega))).trans (hi.2.1 x hx)
  obtain ⟨u,k,hu,huI,hk⟩ := guarded_near_runs P base step CleanRAMNearCandidateEval.code (8000*L) 8000
    hguard hpair hplace (header base) hL ht (by omega) s a input x
    (fun hg=>eval_all s base row term logs aid x y z hL hn hcap hmax hb hf haFit hg hrow hterm hlogs)
    hinput h13 hI.count h21 h22 h11 (by omega) (by omega) (Or.inl (by omega)) hmem ⟨hI,fun _ _=>rfl,rfl⟩
  exact ⟨u,k,hu,huI,by exact hk⟩

#print axioms eval_all
#print axioms near_runs
end AssemblyP1.CleanRAMNearFramed
