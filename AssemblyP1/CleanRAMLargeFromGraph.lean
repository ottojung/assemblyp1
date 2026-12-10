import AssemblyP1.CleanRAMOuterGraphCall
import AssemblyP1.CleanRAMSampleGraphBounds
import AssemblyP1.CleanRAMSavedInc

/-! The computed graph is handed directly to the large selector.
The outgoing adjacency rows and the earlier matcher remain available;
the large incumbent is spilled before the near scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeFromGraph
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMOuterHeader
open CleanRAMOuterLayout CleanRAMLargePersistent CleanRAMLargeVectorInit
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSelection
open CleanRAMArcLoop CleanRAMDenseLookup CleanRAMAdjacencyRows
open CleanGraphPayload CleanObservedGraph CleanVertexIndex CleanArrayPropagation
open CleanDenseAdjacency CleanFixedTrie CleanSharedLogScan CleanCappedScore CleanLinearRuntime
open CleanLargeCountVector CleanBalanceScanRAM CleanRAMCopy CleanGuardSuccess
variable {n L K : ℕ}

def code : Code := .seq CleanRAMOuterGraphCall.handoff
  (.seq CleanRAMPreparedLarge.code CleanRAMSavedInc.save)

set_option maxHeartbeats 2000000 in
theorem from_graph_runs (s : State (width n L)) (confidence arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (hh : Header s n L confidence)
    (h21 : regVal s 21=K) (h16 : regVal s 16=arc) (h14 : regVal s 14=p)
    (h28 : regVal s 28=a.size) (h27 : regVal s 27=capacity a)
    (h29 : regVal s 29=CleanRAMReachMarks.boolWord accepted)
    (hL : 2≤L) (hn : 64*L≤n) (ht : 0<confidence) (htb : confidence≤n+5)
    (ha : ArcListAt s 32 (32+n*L) arc a.toList) (hd : DenseAt s p a obs flag)
    (hb : GraphBounds n a obs) (hK : K≤2*a.size)
    (hr : RowsAt s (arc+7*a.size) (rows (tailAt a)))
    (hdeg : ∀ i (hi : i<(rows (tailAt a)).size),(rows (tailAt a))[i].length≤4)
    (hrow : arc+7*a.size+5*(rows (tailAt a)).size≤p)
    (hl : Layout n L K (sharedCap L n confidence (capForLarge n confidence a.toList flag accepted))
       32 (32+n*L) (descriptor n L) arc p (capacity a) a.size) :
    let d := descriptor n L
    let large := capForLarge n confidence a.toList flag accepted
    let cap := sharedCap L n confidence large
    ∃ (t : State (width n L)) (k : ℕ) (old : Inc),Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+1021)*n*L+74 ∧
      old.value=runPrepared L K n a.toList obs flag large (tableLookup n L cap) ∧
      ValuesAt t d 11 old.words ∧ old.Fits (width n L) ∧
      (∀ h z,old.value=some (h,z) →
        L≤h ∧ h≤n ∧ validate L h K (vector (n/3) h a.toList obs)=true ∧
        FlatEdges t (edgeBase p (capacity a)) (recordOf (vector (n/3) h a.toList obs)) ∧
        Persistent t cap 32 (32+n*L) d arc p a obs flag) ∧
      RowsAt t (arc+7*a.size) (rows (tailAt a)) ∧
      (∀ j ≤ max 2 cap,t.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) ∧
      (∀ x : Word (width n L),x.val<d → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let d := descriptor n L
  let large := capForLarge n confidence a.toList flag accepted
  let cap := sharedCap L n confidence large
  have hlog := hl.logBefore
  obtain ⟨hdesc,harc,hinput,hedge,hKfit,hpfit⟩ := layout_bounds hl
  obtain ⟨u,hu,hu0,hu1,hu24,hu31,hum,hub,huf⟩ :=
    CleanRAMOuterGraphCall.handoff_runs s confidence hh hL hn htb
  obtain ⟨v,j,hv,hj,hval,hvec,hv31,hvlog,hvf,hvb⟩ :=
    CleanRAMPreparedLarge.prepared_runs n confidence u 32 (32+n*L) d arc p a obs flag accepted
      hu0 hu1 hu31 hu24
      ((huf 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21)
      ((huf 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16)
      ((huf 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14)
      ((huf 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28)
      ((huf 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
      ((huf 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h29)
      hL (by omega) (by omega) ht htb
      (arcs_frame s u _ _ _ _ ha (fun _ _ _=>congrFun hum _) (fun _ _ _=>congrFun hum _)) (by intro i; simpa only [hum] using hd i) hb hK hl
  obtain ⟨t,ht,htsave,_,_,htf,htb⟩ := CleanRAMSavedInc.save_runs v d hv31 (by omega)
  let old := Inc.fromRegs v
  have hval' : old.value=runPrepared L K n a.toList obs flag large (tableLookup n L cap) := hval
  have hframe (x : Word (width n L)) (hlo : d+15≤x.val) (hhi : x.val<edge p (capacity a)) :
      t.mem x=v.mem x := htf x (Or.inr (by omega))
  refine ⟨t,1+39+(1+j+33),old,Runs.seq hu (Runs.seq hv ht),by omega,hval',htsave,
    inc_fits v,?_,?_,?_,?_,htb.trans (hvb.trans hub)⟩
  · intro h z he
    obtain ⟨hLh,hhn,hvalid,hflat,hper⟩ := hvec h z he
    refine ⟨hLh,hhn,hvalid,?_,?_⟩
    · apply CleanRAMLargeEmit.edges_mem_frame v t _ _ hflat
      intro i hi
      apply htf
      right
      have hf := hl.fit
      unfold endAddr repBase holdBase at hf
      have hsize : (recordOf (vector (n/3) h a.toList obs)).length=a.size := by simp [recordOf,vector]
      rw [hsize] at hi
      rw [encode_exact _ _ (by omega)]
      have heq : edgeBase p (capacity a)=edge p (capacity a) := rfl
      omega
    · apply persistent_frame v t cap 32 (32+n*L) d arc p a obs flag hl hper
      intro x hx _
      apply htf
      unfold Outside at *
      omega
  · intro i hi
    apply row_frame s t _ _ (hr i hi) (hdeg i hi)
    intro j hj
    have haddr : arc+7*a.size+5*i+j<edge p (capacity a) := by unfold edge edgeBase; omega
    have henc := encode_exact (width n L) (arc+7*a.size+5*i+j) (by omega)
    rw [hframe _ (by rw [henc]; omega) (by rw [henc]; exact haddr),
      hvf _ (by right; rw [henc]; omega) (by left; rw [henc]; exact haddr),hum]
  · intro j hj
    rw [htf _ (by right; rw [encode_exact _ _ (by omega)]; omega)]
    exact hvlog j hj
  · intro x hx
    rw [htf x (Or.inl (by omega)),hvf x (Or.inl hx) (Or.inl (by omega)),hum]

#print axioms from_graph_runs
end AssemblyP1.CleanRAMLargeFromGraph
