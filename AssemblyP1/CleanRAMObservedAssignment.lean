import AssemblyP1.CleanRAMAssignmentLookup

/-! Compose shared table construction and both assignment branches
for the actual observed graph. The connectivity result is retained. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMObservedAssignment
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphAssignment
open CleanRAMGraphSeedSucc (TablesAt)
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanVertexIndex
open CleanRAMCopy (Outside)
open CleanFixedTrie ResearchQuestions
variable {w L : ℕ}

def code : Code := .seq CleanRAMGraphTableReady.code CleanRAMGraphAssignment.code

set_option maxHeartbeats 1000000 in
theorem observed_runs (s : State w) (arc lo hi : ℕ) (es : List (DNARead L×Entry))
    (hn : (es.map Prod.fst).Nodup) (hL : 0< L) (hne : es≠[])
    (h16 : regVal s 16=arc) (h24 : regVal s 24=arc+7*es.length)
    (h20 : regVal s 20=arc+7*es.length+5*((vertexDictionary es).next+1))
    (h21 : regVal s 21=(vertexDictionary es).next) (h28 : regVal s 28=es.length)
    (h31 : regVal s 31=L)
    (ha : ArcListAt s lo hi arc (arcList es))
    (ho : RowsAt s (arc+7*es.length) (rows (tailAt (arcArray es))))
    (hi' : RowsAt s (arc+7*es.length+5*((vertexDictionary es).next+1)) (rows (headAt (arcArray es))))
    (hread : hi≤ arc)
    (hf : arc+7*es.length+10*((vertexDictionary es).next+1)+(vertexDictionary es).next+3*es.length+1<2^w) :
    let a := arcArray es
    let K := (vertexDictionary es).next
    let base := arc+7*es.length+10*(K+1)
    let tab := base+K
    let dst := tab+2*es.length
    let hap : 0< a.size := by rw [arcArray_size]; exact List.length_pos_iff.mpr hne
    ∃ t k,Runs code s t k ∧ k≤(23*L+236)*es.length+72 ∧ ViewAt t tab dst a hap ∧
      ArcListAt t lo hi arc (arcList es) ∧
      (∀ r∈[(16 : Reg),20,21,24,28,29,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p base (K+3*es.length) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let a := arcArray es
  let K := (vertexDictionary es).next
  let base := arc+7*es.length+10*(K+1)
  let tab := base+K
  let dst := tab+2*es.length
  have hsize : a.size=es.length := arcArray_size es
  have hap : 0< a.size := by rw [hsize]; exact List.length_pos_iff.mpr hne
  obtain ⟨u,j,hu,hj,huj,hut,hu30,hu17,hu19,hureg,huf,hub⟩ :=
    CleanRAMObservedTableReady.observed_runs s arc lo hi es hn hL h16 h24 h20 h21 h28 ha ho hi' (by omega)
  have hbasefit : base<2^w := by dsimp [base,K]; omega
  have hua : ArcListAt u lo hi arc (arcList es) :=
    CleanRAMAdjacencyInit.arcs_before s u lo hi arc base (K+2*es.length) (arcList es) ha
      (by rw [arcList_length]; dsimp [base]; omega) (by dsimp [base]; omega) hbasefit huf
  have hua' : ArcListAt u lo hi arc a.toList := by simpa [a,arcArray] using hua
  have h17 : regVal u 17+regVal u 21=tab := by
    rw [hu17,hureg 21 (by decide),h21]
  have hf' : dst+a.size+1<2^w := by rw [hsize]; dsimp [dst,tab,base,K]; omega
  have hsep : tab+2*a.size≤dst := by rw [hsize]
  have hhw : 4≤2^w := by dsimp [base,K] at hbasefit; omega
  obtain ⟨t,k,ht,hk,htv,htr,htf,htb⟩ :=
    CleanRAMGraphAssignment.assignment_runs u arc lo hi tab dst a hap
      ((hureg 16 (by decide)).trans h16) h17 hu19
      ((hureg 28 (by decide)).trans (h28.trans hsize.symm)) hu30
      ((hureg 31 (by decide)).trans h31) hua' hut hsep hf' (by dsimp [base,K] at hbasefit; omega)
      (by rw [hsize]; dsimp [base,K] at hbasefit; omega) hhw
  have hframe (p : Word w) (hp : Outside p base (K+3*es.length)) : t.mem p=s.mem p := by
    rw [htf _ (by unfold Outside at *; rw [hsize]; dsimp [dst,tab]; omega),
      huf _ (by unfold Outside at *; omega)]
  have hta : ArcListAt t lo hi arc (arcList es) :=
    CleanRAMAdjacencyInit.arcs_before s t lo hi arc base (K+3*es.length) (arcList es) ha
      (by rw [arcList_length]; dsimp [base]; omega) (by dsimp [base]; omega) hbasefit hframe
  refine ⟨t,1+j+k,Runs.seq hu ht,?_,htv,hta,?_,hframe,htb.trans hub⟩
  · rw [hsize] at hk
    have he : (23*L+77)*es.length+159*es.length=(23*L+236)*es.length := by ring
    omega
  · intro r hr
    exact (htr r (by simp at hr ⊢; tauto)).trans (hureg r hr)

#print axioms observed_runs
end AssemblyP1.CleanRAMObservedAssignment
