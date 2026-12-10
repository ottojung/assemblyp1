import AssemblyP1.CleanRAMMainNear
import AssemblyP1.CleanRAMReturn
import AssemblyP1.CleanRAMEulerCallOutput
import AssemblyP1.CleanRAMWeightedRows

/-! Realize only the winning large height. Recover the actual graph and
vector from the frozen region, execute Euler traversal and copy the
explicit reconstructed word to the external output. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeReturn
open ResearchQuestions CleanExplicitOutput CleanRAMMainPrepared
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMLargePersistent
open CleanRAMNearFramed CleanRAMNearCandidateInit CleanRAMOuterLayout
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency CleanArrayPropagation
open CleanRAMLargeVectorInit CleanRAMEulerHandoff CleanRAMReturn CleanRAMSelection
open CleanLargeCountVector CleanBalanceScanRAM CleanWeightedRealizer CleanStackEuler
open CleanGraphPayload CleanObservedGraph CleanVertexIndex CleanLargeScore
open CleanSharedLogScan CleanFixedTrie CleanWeightedWorkBounds CleanConcreteComposition
open CleanRAMWeightedRows CleanDenseSpelling
variable {n L : ℕ}

def selectedVector (r : Input n L) (h : ℕ) :=
  vector (n/3) h (arcList (es r)) (inf r).observed
def realizeAt (r : Input n L) (h : ℕ) : DNAGenome :=
  realize L (vertexDictionary (es r)).next h (selectedVector r h)

theorem length_realize {K : ℕ} (xs : Weighted L K) (h : ℕ)
    (hL : 0<L) (hv : validate L h K xs=true)
    (hc : PopulationReduction.WeakConn (graph xs).tail (graph xs).head Finset.univ) :
    (realize L K h xs).len=h := by
  obtain ⟨he,hpos,ht,hp,hbal⟩ := CleanRAMEulerWeighted.validation xs h hv
  have hcheck := run_valid K xs.length (graph xs) he hp hbal hc
  have hlen := (checkTour_length _ _ _ hcheck).trans ht
  unfold realize realizeDense
  rw [dite_eq_left he]
  dsimp only
  rw [ite_eq_left hcheck]
  unfold CleanStackSpelling.spell
  split_ifs <;> simp_all [CleanStackSpelling.spellNonempty]

def code : Code := .seq (.prim (.mov 27 28))
  (.seq CleanRAMEulerCallOutput.code
    (.seq (.prim (.bin .sub 0 21 27)) CleanRAMReturn.copyCode))

set_option maxHeartbeats 2200000 in
theorem large_return_runs (s t : State (width n L)) (r : Input n L)
    (confidence alloc out h : ℕ) (z : ℤ) (S : Finset ℕ) (old : Inc)
    (hp : Prepared s r confidence alloc out S old)
    (hfrozen : Frozen s t (nearBase n L))
    (hL : 2≤L) (hn : 64*L≤n) (hold : old.value=some (h,z))
    (h31 : regVal t 31=descriptor n L) (h28 : regVal t 28=h) :
    ∃ u k,Runs code t u k ∧ k≤446*n+350 ∧
      Returned u (realizeAt r h) ∧ u.bits=t.bits := by
  let a := arcs r
  let p := payload r out
  let C := capacity a
  let K := (vertexDictionary (es r)).next
  let xs := selectedVector r h
  let d := descriptor n L
  let dst := outputBase p C xs.length h
  let edge := weightBase p C
  let base := nearBase n L
  have hfit := limit_fit n L hL hn
  have hhfit : header base<2^width n L := by unfold limit at hfit; unfold base header; omega
  have hsize : a.size=(es r).length := arcArray_size _
  have hxs : xs.length=(es r).length := by simp [xs,selectedVector,vector,CleanObservedGraph.arcList_length]
  have hvec : vector (n/3) h a.toList (inf r).observed=xs := by
    simp only [xs,selectedVector,a,arcs,arcArray,List.toList_toArray]
  obtain ⟨hLh,hhn,hv,hw,hs⟩ := hp.vector h z hold
  change validate L h K _=true at hv
  rw [hvec] at hv hw
  have hacc : accepted r=true := by
    cases he : accepted r with
    | false =>
      have hh := hp.oldValue
      rw [hold] at hh
      simp [largeCap,he,capForLarge,runPrepared] at hh
    | true => rfl
  have hne := CleanRealizableGuard.source_nonempty (first r) (second r) (third r) (by omega)
  have hnDup := CleanLargeScore.source_nodup (first r) (second r) (third r)
  have hc : PopulationReduction.WeakConn (graph xs).tail (graph xs).head Finset.univ :=
    vector_connected (es r) (n/3) h (inf r).observed hnDup (by omega) hne hacc
  have hdeg : ∀ v,((graph xs).adj v).length≤4 :=
    vector_degree (es r) (n/3) h (inf r).observed hnDup (by omega)
  have hdst : dst+h≤header base := by simpa only [dst,hxs] using hp.outputBound h hhn
  have hdstf : dst+h<2^width n L := by omega
  have hedge : edge=edgeBase p C := rfl
  have h1 : 7<2^width n L := by unfold limit nearBase at hfit; omega
  have hbounds := layout_bounds hp.layout
  obtain ⟨hdsc,harc,hinput,hedgef,hKfit,hpfit⟩ := hbounds
  change d+16<edge at hdsc
  change out+7*a.size≤edge at harc
  change 32+n*L≤edge at hinput
  change edge<2^width n L at hedgef
  change K<2^width n L at hKfit
  have hrow : CleanRAMEulerHandoff.rowBase out xs.length+5*K≤edge := by
    unfold CleanRAMEulerHandoff.rowBase edge weightBase p payload
    rw [hxs]
    omega
  have hvalfit : ∀ v∈[out,p,C,xs.length,n/3],v<2^width n L := by
    intro v hv'
    simp at hv'
    have he : xs.length≤n := by
      have hh := (CleanActualScanBounds.arc_length_le (first r) (second r) (third r))
      rw [CleanObservedGraph.arcList_length] at hh
      change (es r).length≤n/3 at hh
      omega
    have hn' : n<2^width n L := (CleanRAMLocalCertificate.input_width n L hL).2.2.1
    have hC : C<2^width n L := by unfold edge weightBase at hedgef; omega
    have hP : p<2^width n L := by unfold edge weightBase at hedgef; omega
    rcases hv' with e|e|e|e|e <;> rw [e] <;> omega
  have hm (i : ℕ) (hi : i<header base) : t.mem (encode _ i)=s.mem (encode _ i) :=
    hfrozen.1 _ (by rw [encode_exact _ _ (by omega)]; exact hi)
  have hsep : edge≤header base := by unfold dst outputBase vertexBase at hdst; omega
  have hpersistent : Persistent t (cap r confidence) 32 (32+n*L) d out p a (inf r).observed (inf r).isRep := by
    have hlog := hp.layout.logBefore
    refine ⟨?_,?_,?_,?_⟩
    · apply static_frame hs.static (by omega)
      intro q hq
      exact hfrozen.1 q (by change q.val<header base; omega)
    · apply arcs_frame s t _ _ _ _ hs.arcs
      · intro i hlo hhi
        have hlen : a.toList.length=a.size := Array.length_toList
        rw [hlen] at hhi
        exact hm i (by omega)
      · intro i hlo hhi
        exact hm i (by omega)
    · intro i
      have hi := id_lt_capacity a i
      refine ⟨?_,?_⟩
      · rw [hm _ (by unfold edge weightBase at hsep; omega)]
        exact (hs.dense i).1
      · rw [hm _ (by unfold edge weightBase at hsep; omega)]
        exact (hs.dense i).2
    · intro j hj
      rw [hm _ (by omega)]
      exact hs.logs j hj
  have holdSaved : ValuesAt t d 11 old.words := by
    apply values_before s t d 11 (header base) _ hp.oldSaved
    · cases old; simp [Inc.words]; omega
    · exact hhfit
    · exact hfrozen.1
  have hflat : FlatEdges t edge (recordOf xs) := by
    apply CleanRAMLargeEmit.edges_mem_frame s t edge _ (by simpa only [hedge] using hw)
    intro i hi
    have hl : (recordOf xs).length=xs.length := by simp [recordOf]
    rw [hl] at hi
    apply hm
    unfold dst outputBase vertexBase at hdst
    omega
  have hrows : RowsAt t (CleanRAMEulerHandoff.rowBase out xs.length) (rows (graph xs).tail) := by
    have hrows' : RowsAt s (CleanRAMEulerHandoff.rowBase out xs.length) (rows (graph xs).tail) := by
      apply vector_rows s _ (es r) (n/3) h (inf r).observed
      change RowsAt s (out+7*xs.length) (rows (tailAt (arcs r)))
      rw [hxs]
      exact hp.rows
    intro i hi
    have hi' : i<K+1 := by simpa only [rows_size] using hi
    have hdeg' : ((rows (graph xs).tail)[i]).length≤4 := by
      have hb := CleanRAMAdjacencySource.source_bounded (graph xs).tail hdeg i (by simpa only [Array.size_replicate] using hi')
      change ((rows (graph xs).tail)[i]!).length≤4 at hb
      rwa [getElem!_pos _ i hi] at hb
    apply row_frame s t _ _ (hrows' i hi) hdeg'
    intro j hj
    apply hm
    unfold CleanRAMEulerHandoff.rowBase edge weightBase p payload at *
    omega
  have hmap : xs.map Prod.fst=a.toList := by
    simp [xs,selectedVector,vector,a,arcs,arcArray,List.map_map,Function.comp_def]
  let v := (Instr.mov 27 28).exec t
  have hv27 : regVal v 27=h := h28
  have hv31 : regVal v 31=d := h31
  have hrowsv : RowsAt v (CleanRAMEulerHandoff.rowBase out xs.length) (rows (graph xs).tail) := by
    intro i hi
    have hb := CleanRAMAdjacencySource.source_bounded (graph xs).tail hdeg i (by simpa only [Array.size_replicate,rows_size] using hi)
    change ((rows (graph xs).tail)[i]!).length≤4 at hb
    rw [getElem!_pos _ i hi] at hb
    exact row_frame t v _ _ (hrows i hi) hb (fun _ _=>rfl)
  obtain ⟨w,j,hwRun,hj,hwinc,hw31,hw21,hout,_,hwb⟩ :=
    CleanRAMEulerCallOutput.call_runs v xs d n (d+16) 32 (32+n*L) out p C h old
      (by rw [hxs,←hsize]; exact static_frame hpersistent.static (by omega) (fun _ _=>rfl)) hv31 hv27 holdSaved hp.oldFits
      (by omega) hv hrow hKfit (by exact hvalfit xs.length (by simp)) h1 hdeg hc (by omega)
      (by rw [hmap]; exact arcs_frame t v _ _ _ _ hpersistent.arcs (fun _ _ _=>rfl) (fun _ _ _=>rfl)) (CleanRAMLargeEmit.edges_mem_frame t v _ _ hflat (fun _ _=>rfl)) hrowsv hinput hdstf hvalfit
  have hw27 := len_of_inc w h z (hwinc.trans hold)
  let q := (Instr.bin .sub 0 21 27).exec w
  have hq0 : regVal q 0=dst := by
    change (CleanRAMArithmetic.sub (w.get 21) (w.get 27)).val=_
    rw [sub_exact]
    change regVal w 21-regVal w 27=_
    rw [hw21,hw27]
    change dst+h-h=dst
    omega
  have hq27 : regVal q 27=h := hw27
  have hlen : (realizeAt r h).len=h := length_realize xs h (by omega) hv hc
  have hread : CleanRAMPlacement.ReadAt q dst (realizeAt r h).sym :=
    read_of_output w dst (realizeAt r h) hout
  obtain ⟨u,hu,hret,hub⟩ :=
    CleanRAMReturn.copy_runs q dst (realizeAt r h) hq0 (hq27.trans hlen.symm) hread
      (by rw [hlen]; exact hdstf) (by rw [hlen]; unfold dst outputBase vertexBase; omega) (by omega)
  refine ⟨u,1+1+(1+j+(1+1+(12*(realizeAt r h).len+9))),Runs.seq (Runs.prim _ _) (Runs.seq hwRun (Runs.seq (Runs.prim _ _) hu)),?_,hret,hub.trans hwb⟩
  rw [hlen]
  omega

#print axioms large_return_runs
end AssemblyP1.CleanRAMLargeReturn
