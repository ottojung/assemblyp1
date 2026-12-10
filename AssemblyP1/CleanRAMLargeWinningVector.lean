import AssemblyP1.CleanRAMLargeGuardedBest

/-! Materialize the winning count vector once, after selection. Save the
incumbent's four raw words before restoring graph registers, and recover
them after vector construction. No candidate-sized copy is involved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeWinningVector
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLargePersistent
open CleanRAMLargeVectorInit CleanRAMLargeVectorLoop
open CleanRAMSpill CleanRAMSelection CleanRAMCopy
open CleanRAMArcLoop CleanRAMDenseLookup CleanGraphPayload CleanObservedGraph
open CleanLargeCountVector CleanLargeScore CleanBalanceScanRAM CleanCappedScore
open CleanLargeLengthSelection CleanStreamSelection CleanLargeEvaluation
variable {n L K : ℕ}

def prepare : Code := .seq (saveCode 11 incRegs)
  (.seq (.prim (.mov 18 27)) (.seq (restoreCode 4 graphRegs) (.prim (.mov 24 31))))
def finishCode : Code := .seq (.prim (.mov 31 24)) (restoreCode 11 incRegs)
def code : Code := .seq prepare (.seq CleanRAMLargeVector.code finishCode)

set_option maxHeartbeats 1600000 in
theorem winning_runs (s : State (width n L)) (cap lo hi d arc p h : ℕ) (z : ℤ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hL : 2≤L) (hm : 0<n/3) (hh : h≤n)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs) (hp : Persistent s cap lo hi d arc p a obs flag)
    (h31 : regVal s 31=d) (hinc : incumbent s=some (h,z)) :
    ∃ t k,Runs code s t k ∧ k≤189*a.size+155 ∧
      FlatEdges t (edgeBase p (capacity a)) (recordOf (vector (n/3) h a.toList obs)) ∧
      incumbent t=some (h,z) ∧ regVal t 31=d ∧
      Persistent t cap lo hi d arc p a obs flag ∧
      (∀ x : Word (width n L),Outside x (d+11) 4 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let old := Inc.fromRegs s
  have hold : old.Fits (width n L) := inc_fits s
  have h27 : regVal s 27=h := by
    unfold incumbent candidateAt at hinc
    split_ifs at hinc
    exact (Prod.mk.inj (Option.some.inj hinc)).1
  obtain ⟨hdesc,harc,hinput,hedge,hK,hpfit⟩ := layout_bounds hl
  have heq : edge p (capacity a)=edgeBase p (capacity a) := rfl
  have hf := hl.fit
  have hn := CleanRAMLargeScanStep.nplus_fit n L hL
  have hread := hl.readBefore
  have hlog := hl.logBefore
  have hA := hl.arcBefore
  have hsize := hb.size
  have hgraph : ∀ v∈[arc,p,capacity a,a.size,n/3],v<2^width n L := by
    intro v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨u,hu,hui,huf,hub,hur⟩ :=
    store_runs s d 11 incRegs old.words h31 (by simp [incRegs]; omega) (by decide) rfl
  have huP : Persistent u cap lo hi d arc p a obs flag :=
    persistent_frame s u cap lo hi d arc p a obs flag hl hp (fun x hx _ =>
      huf x (by unfold Outside at *; simp [incRegs]; omega))
  let v := (Instr.mov 18 27).exec u
  have hv31 : regVal v 31=d := by
    simpa [v,Instr.exec,at_put_other] using (hur 31 (by decide)).trans h31
  have hv18 : regVal v 18=h := by
    change regVal u 27=h
    exact (hur 27 (by decide)).trans h27
  have hvg : ValuesAt v d 4 [arc,p,capacity a,a.size,n/3] := huP.static.graph
  obtain ⟨b,hbRun,hbr,hbm,hbb,hbf⟩ := load_runs v d 4 graphRegs
    [arc,p,capacity a,a.size,n/3] hv31 (by simp [graphRegs]; omega)
    (by decide) (by decide) rfl hgraph hvg
  have hb31 := (hbf 31 (by decide) (by decide)).trans hv31
  let q := (Instr.mov 24 31).exec b
  have hq24 : regVal q 24=d := by change regVal b 31=d; exact hb31
  have hqf (r : Reg) (hr : r≠24) : regVal q r=regVal b r :=
    congrArg Fin.val (instr_frame r (.mov 24 31) b hr)
  change [regVal b 16,regVal b 14,regVal b 27,regVal b 28,regVal b 17]=_ at hbr
  simp only [List.cons.injEq,and_true] at hbr
  have hqmem : q.mem=u.mem := hbm
  have hqP : Persistent q cap lo hi d arc p a obs flag :=
    persistent_frame u q cap lo hi d arc p a obs flag hl huP (fun x _ _=>congrFun hqmem x)
  obtain ⟨r,j,hr,hj,_,hre,_,_,hrf,hrb⟩ :=
    CleanRAMLargeVector.vector_runs n q lo hi arc p h a obs flag hL hh hsize hK.le hm
      ((hqf 16 (by decide)).trans hbr.1)
      ((hqf 14 (by decide)).trans hbr.2.1)
      ((hqf 27 (by decide)).trans hbr.2.2.1)
      ((hqf 28 (by decide)).trans hbr.2.2.2.1)
      ((hqf 17 (by decide)).trans hbr.2.2.2.2)
      ((hqf 18 (by decide)).trans ((hbf 18 (by decide) (by decide)).trans hv18))
      hqP.arcs hqP.dense harc hinput (by omega)
      (fun i=>(hb.train i).trans (by omega)) hb.holdout hb.obs
  let c := initial p (capacity a) a.size
  have he : c.edge+3*a.size=c.hold := rfl
  have hp' : c.hold+2*a.size=c.rep := rfl
  have hbase : c.rep+2*a.size+1=endAddr p (capacity a) a.size := rfl
  have hplen := rep_length_le flag (vector (n/3) h a.toList obs)
  have hlen : (vector (n/3) h a.toList obs).length=a.size := by simp [vector]
  have hrframe (x : Word (width n L)) (hx : Scratch x p (capacity a) a.size K) :
      r.mem x=q.mem x := by
    change Outside x c.edge (endAddr p (capacity a) a.size+K-c.edge) at hx
    unfold Outside at hx
    apply hrf x
    · change Outside x c.edge (3*a.size); unfold Outside; omega
    · change Outside x c.hold (2*a.size); unfold Outside; omega
    · change Outside x c.rep (2*(repPairs flag (vector (n/3) h a.toList obs)).length); unfold Outside; omega
  have hr24 := (congrArg Fin.val (run_frame hr (CleanRAMLargeVector.vector_preserves 24 (by decide)))).trans hq24
  let x := (Instr.mov 31 24).exec r
  have hx31 : regVal x 31=d := by simpa [x,Instr.exec] using hr24
  have hxi : ValuesAt x d 11 old.words := by
    apply values_frame u x d 11 old.words hui
    intro i hi
    have haddr : d+11+i<edge p (capacity a) := by cases old; simp [Inc.words] at hi; omega
    have henc : (encode (width n L) (d+11+i)).val<edge p (capacity a) := by
      rw [encode_exact _ _ (by omega)]
      exact haddr
    exact (hrframe _ (Or.inl henc)).trans (congrFun hqmem _)
  obtain ⟨t,ht,htr,htm,htb,htf⟩ := load_runs x d 11 incRegs old.words hx31
    (by simp [incRegs]; omega) (by decide) (by decide) (by cases old; rfl) hold hxi
  change [regVal t 24,regVal t 25,regVal t 26,regVal t 27]=old.words at htr
  simp only [Inc.words,List.cons.injEq,and_true] at htr
  have htinc : incumbent t=old.value := by
    simp [incumbent,candidateAt,signedAt,Inc.value,htr.1,htr.2.1,htr.2.2.1,htr.2.2.2]
  have hframe (y : Word (width n L)) (hy : Outside y (d+11) 4)
      (hy' : Scratch y p (capacity a) a.size K) : t.mem y=s.mem y := by
    rw [htm]
    exact (hrframe y hy').trans ((congrFun hqmem y).trans (huf y (by simpa [incRegs] using hy)))
  have hrun : Runs prepare s q (1+33+(1+1+(1+41+1))) :=
    Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hbRun (Runs.prim _ _)))
  refine ⟨t,1+79+(1+j+(1+1+33)),Runs.seq hrun (Runs.seq hr (Runs.seq (Runs.prim _ _) ht)),
    by omega,?_,htinc.trans hinc,(htf 31 (by decide) (by decide)).trans hx31,
    ?_,hframe,htb.trans (hrb.trans (hbb.trans hub))⟩
  · apply CleanRAMLargeEmit.edges_mem_frame r t _ _ hre
    intro i hi
    exact congrFun htm _
  · apply persistent_frame s t cap lo hi d arc p a obs flag hl hp
    intro y hy hy'
    exact hframe y (by unfold Outside at *; omega) hy'

#print axioms winning_runs
end AssemblyP1.CleanRAMLargeWinningVector
