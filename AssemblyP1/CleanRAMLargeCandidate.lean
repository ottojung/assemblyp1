import AssemblyP1.CleanRAMLargeEvalSetup

/-! Compose one actual candidate materialization, descriptor restoration,
validation, filtering and scoring. All writable buffers form one bounded
scratch interval. The graph, shared logarithms and outer descriptor lie
before that interval and are preserved, also on rejection. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeCandidate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMLargeVectorInit CleanRAMLargeVectorLoop
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf RegionsDisjoint)
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanLargeCountVector CleanLargeScore CleanCappedScore CleanIntegerArithmetic
variable {L K : ℕ}

def code : Code := .seq CleanRAMLargeVector.code
  (.seq CleanRAMLargeEvalSetup.descCode
    (.seq CleanRAMLargeEvalSetup.setupCode CleanRAMLargeEvaluate.code))

theorem vector_bounds (n h : ℕ) (a : Array (Arc L K))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hm : 0<n/3)
    (hsecond : ∀ j : Fin a.size,(arcAt a j).entry.second≤n/3)
    (hthird : ∀ j : Fin a.size,(arcAt a j).entry.third≤n)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)≤n/3) :
    let ys := vector (n/3) h a.toList observed
    (∀ q∈ys,q.2≤h) ∧
    (∀ q∈repPairs flag ys,q.2≤n/3) ∧
    (∀ q∈holdoutPairs ys,q.1≤n ∧ q.2≤h) := by
  dsimp only
  let ys := vector (n/3) h a.toList observed
  have ha (e : Arc L K) (he : e∈a.toList) :
      e.entry.second≤n/3 ∧ e.entry.third≤n ∧ observed e≤n/3 := by
    rw [←CleanRAMLargeMinimum.arc_indices a] at he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact ⟨hsecond i,hthird i,hobs i⟩
  have hv (q : Arc L K × ℕ) (hq : q∈ys) :
      q.1.entry.second≤n/3 ∧ q.1.entry.third≤n ∧ q.2≤h := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact ⟨(ha e he).1,(ha e he).2.1,CleanCounterWidth.roundDiv_le h _ _ hm (ha e he).2.2⟩
  refine ⟨fun q hq=>(hv q hq).2.2,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact (hv r (List.mem_filter.mp hr).1).1
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact (hv r hr).2

theorem descriptor_frame {w : ℕ} (s t : State w) (d n L K logs edge : ℕ)
    (hm : CleanRAMLargeEvalSetup.Descriptor s d n L K logs)
    (hd : d+4≤edge) (hf : edge<2^w)
    (hframe : ∀ x : Word w,x.val<edge → t.mem x=s.mem x) :
    CleanRAMLargeEvalSetup.Descriptor t d n L K logs := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hm.1
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hm.2.1
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hm.2.2.1
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hm.2.2.2

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem evaluate_preserves30 : preserves 30 CleanRAMLargeEvaluate.code := by decide

set_option maxHeartbeats 2000000 in
theorem candidate_runs (n cap : ℕ) (s : State (width n L)) (lo hi arc p h d logs : ℕ)
    (a : Array (Arc L K)) (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hL : 2≤L) (hh : h≤n) (hhcap : h≤cap) (hc : cap≤n+L) (hE : a.size≤n)
    (hK : K<2^width n L) (hmpos : 0<n/3)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h27 : regVal s 27=capacity a)
    (h28 : regVal s 28=a.size) (h17 : regVal s 17=n/3) (h18 : regVal s 18=h)
    (h24 : regVal s 24=d)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (hd : CleanRAMLargeEvalSetup.Descriptor s d n L K logs)
    (hArc : arc+7*a.size≤edgeBase p (capacity a)) (hInput : hi≤edgeBase p (capacity a))
    (hdesc : d+4<edgeBase p (capacity a))
    (hlog : logs+max 2 cap+1≤edgeBase p (capacity a))
    (hf : endAddr p (capacity a) a.size+K<2^width n L)
    (hsecond : ∀ j : Fin a.size,(arcAt a j).entry.second≤n/3)
    (hthird : ∀ j : Fin a.size,(arcAt a j).entry.third≤n)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j)≤n/3)
    (hlogs : ∀ j ≤ max 2 cap,s.mem (encode _ (logs+j))=encode _ (tableLookup n L cap j)) :
    let ys := vector (n/3) h a.toList observed
    let c := initial p (capacity a) a.size
    let base := endAddr p (capacity a) a.size
    ∃ t k,Runs code s t k ∧ k≤20*K+315*a.size+334 ∧
      (CleanRAMFinalScore.readOut t).map (fun score=>(ys,score))=
        CleanLargeEvaluation.evaluateLength L K n h a.toList observed flag (tableLookup n L cap) ∧
      FlatEdges t c.edge (recordOf ys) ∧
      (∀ x,Outside x c.edge (base+K-c.edge) → t.mem x=s.mem x) ∧ t.bits=s.bits ∧ regVal t 30=logs := by
  dsimp only
  let ys := vector (n/3) h a.toList observed
  let c := initial p (capacity a) a.size
  let base := endAddr p (capacity a) a.size
  have hlen : ys.length=a.size := by simp [ys,vector]
  have hplen := rep_length_le flag ys
  have hholdlen : (holdoutPairs ys).length=a.size := by simp [holdoutPairs,hlen]
  have he : c.edge+3*a.size=c.hold := rfl
  have hp : c.hold+2*a.size=c.rep := rfl
  have hb : c.rep+2*a.size+1=base := rfl
  have hbase : base+K<2^width n L := hf
  have hfit : c.edge<2^width n L := by omega
  have hdesc' : d+4<c.edge := hdesc
  have hlog' : logs+max 2 cap+1≤c.edge := hlog
  have hn := (CleanRAMLargeVector.word_bounds n L h a.size (n/3) hL hh hE (by omega)).2.2.2.2
  have hLfit : L<2^width n L := by
    have h := filter_bound_fit n L hL
    omega
  have hw := (CleanRAMLargeVector.word_bounds n L h a.size (n/3) hL hh hE (by omega)).1
  obtain ⟨hweight,htrain,hfreq⟩ := vector_bounds n h a observed flag hmpos hsecond hthird hobs
  obtain ⟨u,j,hu,hj,hur,hue,huh,hup,huf,hub⟩ :=
    CleanRAMLargeVector.vector_runs n s lo hi arc p h a observed flag hL hh hE hK.le hmpos
      h16 h14 h27 h28 h17 h18 ha hm hArc hInput (by omega)
      (fun i=>(hsecond i).trans (by omega)) hthird hobs
  have hbefore (x : Word (width n L)) (hx : x.val<c.edge) : u.mem x=s.mem x :=
    huf x (Or.inl hx) (Or.inl (by change x.val<c.hold; omega)) (Or.inl (by change x.val<c.rep; omega))
  have hud := descriptor_frame s u d n L K logs c.edge hd (by omega) hfit hbefore
  have hreg (r : Reg) (hr : r∈[(14 : Reg),16,17,18,24,27,28,29]) :
      regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (CleanRAMLargeVector.vector_preserves r hr))
  obtain ⟨v,hv,hv0,hv1,hv2,hv3,hvm,hvb,hvr⟩ :=
    CleanRAMLargeEvalSetup.descriptor_runs u d n L K logs ((hreg 24 (by decide)).trans h24)
      (by omega) hn hLfit hK (by omega) hud
  have hu21 : regVal u 21=(repPairs flag ys).length := by
    simpa [finish,c,initial] using hur.countReg
  have hu22 : regVal u 22=boolWord (allPositive ys) := by
    simpa [finish,c,initial] using hur.positiveReg
  have hu23 : regVal u 23=total ys := by
    simpa [finish,c,initial] using hur.totalReg
  obtain ⟨z,hz,hzr,hz18,hz22,hz23,hzm,hzb⟩ :=
    CleanRAMLargeEvalSetup.setup_runs v p (capacity a) a.size (repPairs flag ys).length n L K logs (n/3)
      hv0 hv1 hv2 hv3 ((hvr 14 (by decide)).trans ((hreg 14 (by decide)).trans h14))
      ((hvr 27 (by decide)).trans ((hreg 27 (by decide)).trans h27))
      ((hvr 28 (by decide)).trans ((hreg 28 (by decide)).trans h28))
      ((hvr 21 (by decide)).trans hu21)
      ((hvr 17 (by decide)).trans ((hreg 17 (by decide)).trans h17)) hw (by omega) (by omega)
  have hzu : z.mem=u.mem := hzm.trans hvm
  have hze : FlatEdges z c.edge (recordOf ys) :=
    CleanRAMLargeEmit.edges_mem_frame u z _ _ hue (fun _ _=>congrFun hzu _)
  have hzh : FlatMem z c.hold (holdoutPairs ys) := by intro i hi; rw [hzu]; exact huh i hi
  have hzp : FlatMem z c.rep (repPairs flag ys) := by intro i hi; rw [hzu]; exact hup i hi
  have hlogidx (q : ℕ) (hq : q∈h::2::(holdoutPairs ys).map Prod.snd) : q ≤ max 2 cap := by
    simp only [List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|rfl|⟨r,hr,rfl⟩
    · exact hhcap.trans (le_max_right _ _)
    · exact le_max_left _ _
    · exact (hfreq r hr).2.trans (hhcap.trans (le_max_right _ _))
  have hzlogs : LogMem (n:=n) (L:=L) (cap:=cap) z logs (h::2::(holdoutPairs ys).map Prod.snd) := by
    intro q hq
    have hi := hlogidx q hq
    rw [hzu,hbefore _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact hlogs q hi
  have hzready : CleanBalanceScanRAM.Ready z base c.edge ys.length := by rw [hlen]; exact hzr.balance
  obtain ⟨t,k,ht,hk,htout,htf,htb⟩ :=
    CleanRAMLargeEvaluate.evaluate_runs z base c.edge c.rep c.hold logs ys flag
      hL hh (by omega) hc hbase (by omega) (Or.inr (by omega))
      (by omega) (Or.inl (by omega)) (by omega) (Or.inl (by omega))
      (fun q hq=>by have := hlogidx q hq; omega)
      (fun q hq=>Or.inl (by have := hlogidx q hq; omega))
      (by omega) hweight htrain (fun q hq=>(hfreq q hq).1)
      hzready hzr.vertices hzr.samples
      (hz18.trans ((hvr 18 (by decide)).trans ((hreg 18 (by decide)).trans h18)))
      hzr.lengthReg (hzr.edges.trans hlen.symm)
      (hz22.trans ((hvr 22 (by decide)).trans hu22))
      (hz23.trans ((hvr 23 (by decide)).trans hu23))
      hzr.repBaseReg hzr.reps hzr.train hzr.holdBaseReg hzr.logBaseReg hzr.holdCount
      hze hzp hzh hzlogs
  refine ⟨t,1+j+(1+35+(1+61+k)),Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),
    by omega,?_,?_,?_,htb.trans (hzb.trans (hvb.trans hub)),(congrArg Fin.val (run_frame ht evaluate_preserves30)).trans hzr.logBaseReg⟩
  · rw [htout]
    exact CleanRAMLargeEvaluate.result_descriptor n h cap a.toList observed flag
  · apply CleanRAMLargeEmit.edges_mem_frame z t _ _ hze
    intro q hq
    apply htf
    have hrl : (recordOf ys).length=ys.length := by simp [recordOf]
    rw [hrl,hlen] at hq
    left
    rw [encode_exact _ _ (by omega)]
    omega
  · intro x hx
    change Outside x c.edge (base+K-c.edge) at hx
    unfold Outside at hx
    have hf' : Outside x base K := by unfold Outside; omega
    have he' : Outside x c.edge (3*a.size) := by unfold Outside; omega
    have hh' : Outside x c.hold (2*a.size) := by unfold Outside; omega
    have hp' : Outside x c.rep (2*(repPairs flag ys).length) := by unfold Outside; omega
    rw [htf x hf',hzu,huf x he' hh' hp']

#print axioms candidate_runs
#print axioms evaluate_preserves30
end AssemblyP1.CleanRAMLargeCandidate
