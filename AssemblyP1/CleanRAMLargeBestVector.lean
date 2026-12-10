import AssemblyP1.CleanRAMLargeWinningVector

/-! Accepted large scan followed by at most one count-vector
materialization, only when the scan has a valid winner. This is the
interface to the eventual Euler traversal. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeBestVector
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLargePersistent CleanRAMLargeVectorInit CleanRAMSelection
open CleanRAMArcLoop CleanRAMDenseLookup CleanGraphPayload CleanObservedGraph
open CleanLargeCountVector CleanBalanceScanRAM CleanCappedScore
open CleanLargeLengthSelection CleanStreamSelection CleanLargeEvaluation
open CleanRAMCopy (Outside)
variable {n L K : ℕ}

def code : Code := .seq CleanRAMLargeBest.code
  (.branch 26 CleanRAMLargeWinningVector.code .skip)

theorem selected_valid (cap hmax h : ℕ) (z : ℤ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (he : bestLength L K n hmax a.toList obs flag (tableLookup n L cap)=some (h,z)) :
    h≤hmax ∧ L≤h ∧ validate L h K (vector (n/3) h a.toList obs)=true := by
  have hv := bestLength_valid L K n hmax a.toList obs flag (tableLookup n L cap)
  rw [he] at hv
  change h∈List.range (hmax+1) ∧
    lengthScore L K n a.toList obs flag (tableLookup n L cap) h=some z ∧ _ at hv
  have hs := hv.2.1
  unfold lengthScore at hs
  cases heval : evaluateLength L K n h a.toList obs flag (tableLookup n L cap) with
  | none => simp [heval] at hs
  | some pair =>
    obtain ⟨xs,q⟩ := pair
    obtain ⟨heq,hvalid,hL,_,_⟩ := eval_valid _ _ _ _ _ _ heval
    exact ⟨by have := List.mem_range.mp hv.1; omega,hL,heq ▸ hvalid⟩

set_option maxHeartbeats 1600000 in
theorem best_vector_runs (s : State (width n L)) (cap lo hi d arc p hmax : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hL : 2≤L) (hm : 0<n/3) (hc : cap≤n+L)
    (hmaxn : hmax≤n) (hmaxc : hmax≤cap)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs)
    (hi' : CleanRAMLargeScanInit.Inputs s d n L K arc p (capacity a) a.size hmax)
    (ha : ArcListAt s lo hi arc a.toList) (hdense : DenseAt s p a obs flag)
    (hlogs : ∀ j ≤ max 2 cap,s.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) :
    ∃ t k,Runs code s t k ∧
      k≤(20*K+315*a.size+543)*(hmax+1)+189*a.size+336 ∧
      incumbent t=bestLength L K n hmax a.toList obs flag (tableLookup n L cap) ∧
      (∀ h z,incumbent t=some (h,z) →
        L≤h ∧ validate L h K (vector (n/3) h a.toList obs)=true ∧
        FlatEdges t (edgeBase p (capacity a)) (recordOf (vector (n/3) h a.toList obs))) ∧
      Persistent t cap lo hi d arc p a obs flag ∧ regVal t 31=d ∧
      (∀ x : Word (width n L),Outside x d 15 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,j,hu,hj,hval,hup,hu31,huf,hub⟩ :=
    CleanRAMLargeBest.best_runs s cap lo hi d arc p hmax a obs flag hL hm hc
      hmaxn hmaxc hl hb hi' ha hdense hlogs
  cases he : incumbent u with
  | none =>
    have hz : regVal u 26=0 := by
      unfold incumbent candidateAt at he
      split_ifs at he with h
      exact h
    refine ⟨u,1+j+2,Runs.seq hu (Runs.no hz (Runs.skip u)),by omega,hval,?_,hup,hu31,huf,hub⟩
    intro h z hz
    rw [he] at hz
    contradiction
  | some pair =>
    obtain ⟨h,z⟩ := pair
    have hnz : regVal u 26≠0 := by
      intro hz
      simp [incumbent,candidateAt,hz] at he
    have hbest : bestLength L K n hmax a.toList obs flag (tableLookup n L cap)=some (h,z) :=
      hval.symm.trans he
    obtain ⟨hh,hLg,hvalid⟩ := selected_valid cap hmax h z a obs flag hbest
    obtain ⟨t,k,ht,hk,hte,hti,ht31,htp,htf,htb⟩ :=
      CleanRAMLargeWinningVector.winning_runs u cap lo hi d arc p h z a obs flag
        hL hm (hh.trans hmaxn) hl hb hup hu31 he
    refine ⟨t,1+j+(1+k),Runs.seq hu (Runs.yes hnz ht),by omega,hti.trans hbest.symm,?_,
      htp,ht31,?_,htb.trans hub⟩
    · intro h' z' he'
      rw [hti] at he'
      have heq := Prod.mk.inj (Option.some.inj he')
      obtain ⟨rfl,rfl⟩ := heq
      exact ⟨hLg,hvalid,hte⟩
    · intro x hx hy
      exact (htf x (by unfold Outside at *; omega) hy).trans (huf x hx hy)

#print axioms best_vector_runs
end AssemblyP1.CleanRAMLargeBestVector
