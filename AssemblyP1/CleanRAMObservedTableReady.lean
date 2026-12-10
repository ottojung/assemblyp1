import AssemblyP1.CleanRAMGraphTableReady

/-! Specialize the shared graph tables to the actual observed graph.
The four-slot degree bounds are consequences of distinct DNA labels. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMObservedTableReady
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphJunction (JunctionAt)
open CleanRAMGraphSeedSucc (TablesAt)
open CleanRAMReachNeighborRead CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment CleanVertexIndex
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
open CleanFixedTrie ResearchQuestions
variable {w L : ℕ}

theorem observed_runs (s : State w) (arc lo hi : ℕ) (es : List (DNARead L×Entry))
    (hn : (es.map Prod.fst).Nodup) (hL : 0< L)
    (h16 : regVal s 16=arc) (h24 : regVal s 24=arc+7*es.length)
    (h20 : regVal s 20=arc+7*es.length+5*((vertexDictionary es).next+1))
    (h21 : regVal s 21=(vertexDictionary es).next) (h28 : regVal s 28=es.length)
    (ha : CleanRAMArcLoop.ArcListAt s lo hi arc (arcList es))
    (ho : RowsAt s (arc+7*es.length) (rows (tailAt (arcArray es))))
    (hi' : RowsAt s (arc+7*es.length+5*((vertexDictionary es).next+1)) (rows (headAt (arcArray es))))
    (hf : arc+7*es.length+10*((vertexDictionary es).next+1)+(vertexDictionary es).next+2*es.length+1<2^w) :
    let a := arcArray es
    let K := (vertexDictionary es).next
    let base := arc+7*es.length+10*(K+1)
    ∃ t k,Runs CleanRAMGraphTableReady.code s t k ∧ k≤159*es.length+43 ∧
      JunctionAt t base a ∧ TablesAt t (base+K) a ∧
      regVal t 30=boolWord (hasSeed a (sharedTables a).seed) ∧
      regVal t 17=base ∧ regVal t 19=base+K+2*es.length ∧
      (∀ r∈[(16 : Reg),20,21,24,28,29,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p base (K+2*es.length) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let a := arcArray es
  let K := (vertexDictionary es).next
  let out := arc+7*es.length
  let inc := out+5*(K+1)
  have hsize : a.size=es.length := arcArray_size es
  have ha' : CleanRAMArcLoop.ArcListAt s lo hi arc a.toList := by simpa [a,arcArray] using ha
  have hends (incoming : Bool) :
      EndpointsAt s arc (CleanRAMAdjacencySource.offset incoming)
        (fun i : Fin a.size=>CleanRAMAdjacencySource.endpoint incoming a[i]) := by
    intro i
    have hh := CleanRAMAdjacencySource.endpoint_get s lo hi arc a.toList ha' incoming i.val (by simp)
    rw [Array.getElem_toList] at hh
    exact hh
  have hod (v : Fin K) : (row (rows (tailAt a)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es hn hL)
  have hid (v : Fin K) : (row (rows (headAt a)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨0,hL⟩)
      (CleanObservedConnectivity.head_letter_inj es hn hL)
  obtain ⟨t,k,ht,hk,htj,htt,ht30,ht17,ht19,htr,htf,htb⟩ :=
    CleanRAMGraphTableReady.ready_runs s arc out inc a h16 h24 h20 h21 (h28.trans hsize.symm)
      (hends false) (hends true) ho hi' hod hid (by rw [hsize]) le_rfl (by rw [hsize]; dsimp [inc,out,K]; omega)
  have hK : K≤ 2*es.length := vertex_count_bound es
  have hb : inc+5*(K+1)=arc+7*es.length+10*(K+1) := by dsimp [inc,out]; omega
  rw [hb] at htj htt ht17 ht19 htf
  rw [hsize] at hk ht19 htf
  exact ⟨t,k,ht,by omega,htj,htt,ht30,ht17,ht19,htr,htf,htb⟩

#print axioms observed_runs
end AssemblyP1.CleanRAMObservedTableReady
