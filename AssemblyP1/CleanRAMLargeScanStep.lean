import AssemblyP1.CleanRAMLargePersistent
import AssemblyP1.CleanRAMLargeUpdate
import AssemblyP1.CleanLargeLengthSelection

/-! A complete concrete iteration of the large height scan. The incumbent
is updated only by the existing exact integer comparison. The candidate
scratch interval is reused even on a rejected candidate. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeScanStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLargePersistent
open CleanRAMLargeVectorInit CleanRAMLargeVectorLoop CleanRAMLargeCandidate
open CleanObservedGraph CleanGraphPayload CleanCappedScore
open CleanRAMCopy (Outside)
open CleanLargeLengthSelection CleanStreamSelection
variable {n L K : ℕ}

def code : Code := .seq loadCode (.seq CleanRAMLargeCandidate.code CleanRAMLargeUpdate.code)

theorem nplus_fit (n L : ℕ) (hL : 2≤L) : n+1<2^width n L := by
  have h := filter_bound_fit n L hL
  omega

set_option maxHeartbeats 1800000 in
theorem step_runs (s : State (width n L)) (cap lo hi d arc p h left : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (old : Inc)
    (hL : 2≤L) (hm : 0<n/3) (hc : cap≤n+L)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs)
    (hp : Persistent s cap lo hi d arc p a obs flag)
    (hd : DynamicAt s d h left old) (hold : old.Fits (width n L))
    (hleft : 0<left) (hlimit : h+left≤n+1) (hcaplimit : h+left≤cap+1) :
    ∃ t k new,Runs code s t k ∧ k≤20*K+315*a.size+542 ∧
      Persistent t cap lo hi d arc p a obs flag ∧ DynamicAt t d (h+1) (left-1) new ∧
      new.Fits (width n L) ∧
      new.value=step (lengthScore L K n a.toList obs flag (tableLookup n L cap)) old.value h ∧
      (∀ x : Word (width n L),Outside x (d+9) 6 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨hdesc,harc,hinput,hedge,hK,hpfit⟩ := layout_bounds hl
  have heq : edge p (capacity a)=edgeBase p (capacity a) := rfl
  have hdfit : d+16<2^width n L := by omega
  have hn := nplus_fit n L hL
  have hfit := hl.fit
  have hlog := hl.logBefore
  have hA := hl.arcBefore
  have hsize := hb.size
  have hgraph : ∀ v∈[arc,p,capacity a,a.size,n/3],v<2^width n L := by
    intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨u,hu,hur,hum,hub⟩ := load_controller_runs s d n L K (d+16) arc p
    (capacity a) a.size h left old hp.static hd hdfit hgraph (by omega) (by omega)
  have huP : Persistent u cap lo hi d arc p a obs flag := by
    apply persistent_frame s u cap lo hi d arc p a obs flag hl hp
    intro x _ _
    exact congrFun hum x
  obtain ⟨v,j,hv,hj,hvscore,_,hvf,hvb,hv30⟩ :=
    candidate_runs n cap u lo hi arc p h d (d+16) a obs flag hL (by omega) (by omega) hc hsize hK hm
      hur.arcReg hur.payloadReg hur.capacityReg hur.edgesReg hur.trainReg hur.heightReg hur.descReg
      huP.arcs huP.dense huP.static.descriptor harc hinput (by omega) (by omega) hfit
      hb.train hb.holdout hb.obs huP.logs
  have hvbefore (x : Word (width n L)) (hx : x.val<edge p (capacity a)) :
      v.mem x=s.mem x :=
    (hvf x (Or.inl hx)).trans (congrFun hum x)
  have hvc := values_before s v d 9 (edge p (capacity a)) [h,left] hd.cursor (by simp; omega) hedge hvbefore
  have hvi := values_before s v d 11 (edge p (capacity a)) old.words hd.inc
    (by cases old; simp [Inc.words]; omega) hedge hvbefore
  obtain ⟨t,k,new,ht,hk,htr,htfit,htinc,htf,htb⟩ :=
    CleanRAMLargeUpdate.update_runs v d h left old hv30 hdfit (by omega) (by omega) hold hvc hvi
  have hscore : CleanRAMFinalScore.readOut v=lengthScore L K n a.toList obs flag (tableLookup n L cap) h := by
    have h := congrArg (Option.map (Prod.snd : CleanLargeCountVector.Weighted L K × ℤ → ℤ)) hvscore
    simpa [lengthScore,Option.map_map,Function.comp_def] using h
  have hframe (x : Word (width n L)) (hx : Outside x (d+9) 6)
      (hy : Scratch x p (capacity a) a.size K) : t.mem x=s.mem x :=
    (htf x hx).trans ((hvf x hy).trans (congrFun hum x))
  refine ⟨t,1+61+(1+j+k),new,Runs.seq hu (Runs.seq hv ht),by omega,
    persistent_frame s t cap lo hi d arc p a obs flag hl hp hframe,
    htr,htfit,?_,hframe,htb.trans (hvb.trans hub)⟩
  rw [htinc,hscore]
  rfl

#print axioms step_runs
end AssemblyP1.CleanRAMLargeScanStep
