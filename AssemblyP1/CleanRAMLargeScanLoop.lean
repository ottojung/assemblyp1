import AssemblyP1.CleanRAMLargeScanStep

/-! Exact operational fold over a contiguous range of candidate heights.
The persistent memory invariant holds even for rejected heights, and the
scan never materializes an Euler word in the length loop. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeScanLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLargeControl CleanRAMLargePersistent CleanRAMLargeScanStep
open CleanObservedGraph CleanGraphPayload CleanCappedScore
open CleanRAMCopy (Outside)
open CleanLargeLengthSelection CleanStreamSelection
variable {n L K : ℕ}

def code : Code := .loop 23 CleanRAMLargeScanStep.code

set_option maxHeartbeats 1600000 in
theorem loop_runs (s : State (width n L)) (cap lo hi d arc p h left : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (old : Inc)
    (hL : 2≤L) (hm : 0<n/3) (hc : cap≤n+L)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs)
    (hp : Persistent s cap lo hi d arc p a obs flag)
    (hd : DynamicAt s d h left old) (hold : old.Fits (width n L))
    (hlimit : h+left≤n+1) (hcaplimit : h+left≤cap+1) :
    let score := lengthScore L K n a.toList obs flag (tableLookup n L cap)
    ∃ t k new,Runs code s t k ∧ k≤(20*K+315*a.size+543)*left+1 ∧
      Persistent t cap lo hi d arc p a obs flag ∧ DynamicAt t d (h+left) 0 new ∧
      new.Fits (width n L) ∧
      new.value=(List.range' h left).foldl (step score) old.value ∧
      (∀ x : Word (width n L),Outside x (d+9) 6 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  induction left generalizing s h old with
  | zero =>
    exact ⟨s,1,old,Runs.done hd.leftReg,by simp,hp,by simpa using hd,hold,
      by simp,fun _ _ _=>rfl,rfl⟩
  | succ left ih =>
    obtain ⟨u,j,mid,hu,hj,hup,hud,hum,hval,huf,hub⟩ :=
      step_runs s cap lo hi d arc p h (left+1) a obs flag old hL hm hc hl hb hp hd hold
        (by omega) (by omega) (by omega)
    have hud' : DynamicAt u d (h+1) left mid := by simpa using hud
    obtain ⟨t,k,new,ht,hk,htp,htd,htfit,htval,htf,htb⟩ :=
      ih u (h+1) mid hup hud' hum (by omega) (by omega)
    have hgo : (s.get 23).val≠0 := by
      change regVal s 23≠0
      rw [hd.leftReg]
      omega
    refine ⟨t,1+j+k,new,Runs.more hgo hu ht,?_,htp,?_,htfit,?_,
      fun x hx hy=>(htf x hx hy).trans (huf x hx hy),htb.trans hub⟩
    · rw [Nat.mul_succ]
      omega
    · convert htd using 1; omega
    · rw [List.range'_succ,List.foldl_cons,←hval]
      exact htval

theorem best_fold (cap hmax : ℕ) (a : Array (Arc L K))
    (obs : Arc L K → ℕ) (flag : Arc L K → Bool) :
    (List.range' 0 (hmax+1)).foldl
      (step (lengthScore L K n a.toList obs flag (tableLookup n L cap))) Inc.empty.value =
      bestLength L K n hmax a.toList obs flag (tableLookup n L cap) := by
  rw [←List.range_eq_range']
  rfl

#print axioms loop_runs
#print axioms best_fold
end AssemblyP1.CleanRAMLargeScanLoop
