import AssemblyP1.CleanRAMLargeFromGraph

/-! From the actual sample dictionary and first sample block to the
saved large incumbent, with no externally supplied graph or payload. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphToLargeLayout
open CleanTrieHistogram ResearchQuestions CleanFixedTrie CleanReadDictionary CleanObservedIndex CleanObservedGraph CleanVertexIndex
open CleanGraphPayload CleanGraphAssignment CleanRAMSampleGraphBounds CleanLargeScore CleanArrayPropagation
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMOuterHeader CleanRAMOuterLayout
open CleanRAMDictionaryBlock CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMDenseLookup
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency CleanRAMPlacement
open CleanRAMLargePersistent CleanRAMLargeVectorInit CleanSharedLogScan CleanGuardSuccess CleanCappedScore
open CleanLargeCountVector CleanBalanceScanRAM CleanLinearRuntime

def code : Code := .seq CleanRAMOuterGraphCall.prepare
  (.seq CleanRAMGraphPayloadRows.code CleanRAMLargeFromGraph.code)

set_option maxHeartbeats 2500000 in
theorem graph_large_runs {n L : ℕ} (s : State (width n L)) (confidence root alloc : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (S : Finset ℕ) (hL : 2≤L) (hn : 64*L≤n) (ht : 0<confidence) (htb : confidence≤n+5)
    (hh : Header s n L confidence)
    (hs : ValuesAt s 0 4 [root,alloc,(build (sampleRecords x y z)).next])
    (hd : DictAt s root 0 alloc (build (sampleRecords x y z)) S)
    (hroot : root≤alloc) (ha : alloc≤descriptor n L)
    (hu : ∀ i,ReadAt s (32+i.val*L) (x i)) :
    let es := source x y z
    let a := arcArray es
    let K := (vertexDictionary es).next
    let inf := info x y z
    let accepted := CleanStrongSupport.strongArcs (arcList es)
    let large := capForLarge n confidence a.toList inf.isRep accepted
    let cap := sharedCap L n confidence large
    ∃ (t : State (width n L)) (out k : ℕ) (old : Inc), Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+6000)*n*L+1473 ∧
      old.value=runPrepared L K n a.toList inf.observed inf.isRep large (tableLookup n L cap) ∧
      ValuesAt t (descriptor n L) 11 old.words ∧ old.Fits (width n L) ∧
      (∀ h z,old.value=some (h,z) →
        L≤h ∧ h≤n ∧ validate L h K (vector (n/3) h a.toList inf.observed)=true ∧
        FlatEdges t (edgeBase (out+7*es.length+10*(K+1)+K+3*es.length) (capacity a))
          (recordOf (vector (n/3) h a.toList inf.observed)) ∧
        Persistent t cap 32 (32+n*L) (descriptor n L) out
          (out+7*es.length+10*(K+1)+K+3*es.length) a inf.observed inf.isRep) ∧
      graphBase n L≤out ∧ out≤graphBase n L+9*(build (sampleRecords x y z)).next+8+16*(L-1)*(build (sampleRecords x y z)).next ∧
      Layout n L K cap 32 (32+n*L) (descriptor n L) out
        (out+7*es.length+10*(K+1)+K+3*es.length) (capacity a) a.size ∧
      (∀ h≤n,CleanRAMEulerHandoff.outputBase
        (out+7*es.length+10*(K+1)+K+3*es.length) (capacity a) es.length h+h≤
        CleanRAMNearCandidateInit.header (nearBase n L)) ∧
      RowsAt t (out+7*es.length) (rows (tailAt a)) ∧
      (∀ j ≤ max 2 cap,t.mem (encode _ (descriptor n L+16+j))=encode _ (tableLookup n L cap j)) ∧
      (∀ p : Word (width n L),p.val<descriptor n L → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let d := build (sampleRecords x y z)
  let es := source x y z
  let a := arcArray es
  let K := (vertexDictionary es).next
  let inf := info x y z
  let accepted := CleanStrongSupport.strongArcs (arcList es)
  let large := capForLarge n confidence a.toList inf.isRep accepted
  let cap := sharedCap L n confidence large
  have hdn := build_next_le (sampleRecords x y z)
  have hlen : (sampleRecords x y z).length=n := by simp [sampleRecords,CleanReadDictionary.records]; omega
  rw [hlen] at hdn
  change d.next≤n at hdn
  have hE : es.length≤d.next := edges_length d x
  have hV : K≤2*es.length := vertex_count_bound es
  have hsize : a.size=es.length := arcArray_size es
  have hcap : capacity a≤d.next := by
    apply capacity_le
    intro e he
    have hm : e∈arcList es := by simpa only [a,arcArray,List.toList_toArray] using he
    exact (build_valid (sampleRecords x y z)).1 _ _ (source_arc_lookup x y z e hm)
  have hf := limit_fit n L hL hn
  have hgb := graph_before n L d.next hL hn hdn
  have hbase : descriptor n L≤graphBase n L := by unfold graphBase; omega
  have hinput : 32+n*L≤descriptor n L := by unfold descriptor; omega
  have hfit : graphBound n L d.next<2^width n L := by
    unfold limit at hf
    unfold CleanRAMNearCandidateInit.header at hgb
    omega
  have hnL : n≤n*L := by nlinarith
  obtain ⟨u,hur,hr,hr28,hum,hub⟩ :=
    CleanRAMOuterGraphCall.prepare_runs s confidence root alloc d.next hh hs hL hn htb hroot ha hdn
  have hud : DictAt u root 0 alloc d S := by
    exact ⟨by rw [hum]; exact hd.tree,hd.nonnull,by rw [hum]; exact hd.sep,
      by rw [hum]; exact hd.nodes,hd.packed,hd.below,hd.above⟩
  obtain ⟨v,out,j,hne,hvr,hj,h29,hA,_,hCells,hRows,h14,h27,h16,_,h21,h28,_,_,hvf,hvb,hout,hout'⟩ :=
    CleanRAMGraphPayloadRows.payload_runs u root 32 (graphBase n L) 32 (32+n*L) alloc
      x y z S d rfl hr hr28 hL (by omega) (by omega) (by
        have hm := Nat.mul_le_mul_left L (show n/3≤n by omega)
        rw [Nat.mul_comm L n] at hm
        omega) (by omega) (by omega) hfit (by unfold graphBound graphBase descriptor at hfit; omega)
      hud (fun i=>by intro q; rw [hum]; exact hu i q)
  have hvh : Header v n L confidence := by
    constructor
    · apply values_frame s v 0 1 _ hh.dims
      intro i hi; simp at hi
      rw [hvf _ (by rw [encode_exact _ _ (by unfold graphBound graphBase descriptor at hfit; omega)]; omega),hum]
    · apply values_frame s v 0 10 _ hh.layout
      intro i hi; simp at hi
      rw [hvf _ (by rw [encode_exact _ _ (by unfold graphBound graphBase descriptor at hfit; omega)]; omega),hum]
  have hc : cap≤n+L := by
    exact CleanCounterWidth.sharedCap_le L n confidence a.toList {inf with accepted := accepted} (by omega)
  obtain ⟨hl,hrow,_,houtput,_⟩ := layout n L K cap d.next es.length (capacity a) out hL hn hdn hE hV hcap hc hout hout'
  let p := out+7*es.length+10*(K+1)+K+3*es.length
  have hl' : Layout n L K cap 32 (32+n*L) (descriptor n L) out p (capacity a) a.size := by simpa only [hsize] using hl
  have hdeg (v : Fin K) : (row (rows (tailAt a)) v).length≤4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es (edge_words_nodup d (build_valid _) x) (by omega))
  have hb : GraphBounds n a inf.observed := bounds n x y z
  obtain ⟨t,k,old,htr,hk,hold,hsave,hfits,hvec,hrows,hlog,htf,htb'⟩ :=
    CleanRAMLargeFromGraph.from_graph_runs v confidence out p a inf.observed inf.isRep accepted hvh
      h21 h16 h14 (h28.trans hsize.symm) h27 h29 hL hn ht htb
      (by change ArcListAt v 32 (32+n*L) out (arcList es) at hA; simpa only [a,arcArray,List.toList_toArray] using hA)
      (dense_of_cells v p a (source_id_inj x y z) hCells) hb (by omega)
      (by change RowsAt v (out+7*es.length) (rows (tailAt a)) at hRows; simpa only [hsize] using hRows)
      (fun i hi=>by
        have hh := CleanRAMAdjacencySource.source_bounded (tailAt a) hdeg i (by simpa only [rows_size,Array.size_replicate] using hi)
        change ((rows (tailAt a))[i]!).length≤4 at hh
        rwa [getElem!_pos _ i hi] at hh)
      (by rw [rows_size]; rw [hsize]; exact hrow) hl'
  refine ⟨t,out,1+87+(1+j+k),old,Runs.seq hur (Runs.seq hvr htr),?_,hold,hsave,hfits,hvec,hout,hout',hl',houtput,?_,hlog,?_,htb'.trans (hvb.trans hub)⟩
  · have hj' : j≤(13*L+93)*(n/3)+135*d.next+(268*(L-1)+23*L+4237)*es.length+1310 := hj
    have h1 : (13*L+93)*(n/3)≤(13*L+93)*n := Nat.mul_le_mul_left _ (by omega)
    have h2 : (268*(L-1)+23*L+4237)*es.length≤(268*L+23*L+4237)*n :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · simpa only [hsize] using hrows
  · intro q hq
    rw [htf q hq,hvf q (by omega),hum]

#print axioms graph_large_runs
end AssemblyP1.CleanRAMGraphToLargeLayout
