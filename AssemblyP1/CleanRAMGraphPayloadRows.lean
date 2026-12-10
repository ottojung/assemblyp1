import AssemblyP1.CleanRAMGraphAssignedRows
import AssemblyP1.CleanRAMPayloadBuild
import AssemblyP1.CleanCounterWidth

/-! Actual dictionary to graph and dense payload, including all
address and counter bounds from the sample graph. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphPayloadRows
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMDictionaryBlock (DictAt)
open CleanRAMGraphAssignment (ViewAt)
open CleanRAMAdjacencyRows CleanDenseAdjacency CleanArrayPropagation
open CleanRAMArcLoop CleanObservedIndex CleanObservedGraph CleanVertexIndex
open CleanFixedTrie CleanReadDictionary CleanGraphPayload CleanGraphAssignment CleanIndexedOverwrite
open CleanRAMPlacement ResearchQuestions
open CleanRAMReachMarks (boolWord)
open CleanRAMPayloadScatter (CellsAt)
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def code : Code := .seq CleanRAMGraphAssignedRows.code CleanRAMPayloadBuild.code

set_option maxHeartbeats 1800000 in
theorem payload_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
    (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L)
    (S : Finset ℕ) (d : Dictionary) (heq : d=build (sampleRecords x y z))
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L A)
    (hK : regVal s 28=d.next) (hL : 2≤L) (hA : 0<A)
    (hlo : lo≤ptr) (hhi : ptr+L*A≤hi) (hinput : hi≤base) (halloc : alloc≤base)
    (hf : base+9*d.next+8+16*(L-1)*d.next+7*d.next+10*(2*d.next+1)+18*d.next+2<2^w)
    (hB : B<2^w)
    (hd : DictAt s root 0 alloc d S) (hu : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    let es := edges d x
    let a := arcArray es
    let K := (vertexDictionary es).next
    let asn := assignment L K a
    ∃ t out k, ∃ hne : 0<a.size, Runs code s t k ∧
      k≤(13*L+93)*A+135*d.next+(268*(L-1)+23*L+4237)*es.length+1310 ∧
      regVal t 29=boolWord (CleanStrongSupport.strongArcs (arcList es)) ∧
      ArcListAt t lo hi out (arcList es) ∧
      ViewAt t (out+7*es.length+10*(K+1)+K)
        (out+7*es.length+10*(K+1)+K+2*es.length) a hne ∧
      CellsAt t (out+7*es.length+10*(K+1)+K+3*es.length)
        (collect (capacity a) (payloadRecords a asn.rep asn.flag)) ∧
      RowsAt t (out+7*es.length) (rows (tailAt a)) ∧
      regVal t 14=out+7*es.length+10*(K+1)+K+3*es.length ∧
      regVal t 27=capacity a ∧
      regVal t 16=out ∧ regVal t 20=out+7*es.length+5*(K+1) ∧ regVal t 21=K ∧
      regVal t 28=es.length ∧ regVal t 24=out+7*es.length ∧ regVal t 31=L ∧
      (∀ p : Word w,p.val<base → t.mem p=s.mem p) ∧ t.bits=s.bits ∧
      base≤out ∧ out≤base+9*d.next+8+16*(L-1)*d.next := by
  subst d
  dsimp only
  let d := build (sampleRecords x y z)
  let es := edges d x
  let a := arcArray es
  let K := (vertexDictionary es).next
  have hsize : a.size=es.length := arcArray_size es
  have hE : es.length≤d.next := edges_length d x
  have hV : K≤2*es.length := vertex_count_bound es
  have hid : ∀ e∈a.toList,e.entry.id<d.next := by
    intro e he
    have hm : e∈arcList es := by simpa only [a,arcArray,List.toList_toArray] using he
    have hl := source_arc_lookup x y z e hm
    exact (build_valid (sampleRecords x y z)).1 _ _ hl
  have hcap : capacity a≤d.next := capacity_le a _ hid
  have hobs : ∀ j : Fin a.size,(arcAt a j).entry.second<2^w := by
    intro j
    have hm : arcAt a j∈arcList es := by
      simpa only [a,arcArray,List.toList_toArray,arcAt] using CleanArrayPropagation.arc_mem_toList a j
    rw [source_arc_second x y z _ hm]
    exact (CleanCounterWidth.multiplicity_le _ _).trans_lt hB
  obtain ⟨u,out,j,hne,huRun,hj,hu29,huA,huV,huRows,hu16,hu20,hu21,hu28,hu24,hu31,huf,hub,hout,hout'⟩ :=
    CleanRAMGraphAssignedRows.assigned_runs s root ptr base lo hi alloc x y z S d rfl
      hr hK hL hA hlo hhi hinput halloc hf hd hu
  let tab := out+7*es.length+10*(K+1)+K
  let dst := tab+2*es.length
  have hfit : dst+a.size+2*capacity a+1<2^w := by
    rw [hsize]
    dsimp [dst,tab]
    change base+9*d.next+8+16*(L-1)*d.next+7*d.next+10*(2*d.next+1)+18*d.next+2<2^w at hf
    change out≤base+9*d.next+8+16*(L-1)*d.next at hout'
    omega
  have hid' : ∀ e∈a.toList,e.entry.id+1<2^w := by
    intro e he
    have h := hid e he
    change base+9*d.next+8+16*(L-1)*d.next+7*d.next+10*(2*d.next+1)+18*d.next+2<2^w at hf
    omega
  have huA' : ArcListAt u lo hi out a.toList := by simpa only [a,arcArray,List.toList_toArray] using huA
  obtain ⟨t,k,ht,hk,htCells,htA,htV,ht14,ht27,htr,htf,htb⟩ :=
    CleanRAMPayloadBuild.build_runs u lo hi out tab dst a hne hu16
      (hu28.trans hsize.symm) huA' huV (by rw [hsize]) (by dsimp [dst,tab]; omega)
      (by dsimp [dst,tab]; omega) hfit hid' hobs
  rw [hsize] at ht14 hk
  have hp : dst+a.size=out+7*es.length+10*(K+1)+K+3*es.length := by rw [hsize]; dsimp [dst,tab]; omega
  rw [hp] at htCells
  have hdeg (v : Fin K) : (row (rows (tailAt a)) v).length≤4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es (edge_words_nodup d (build_valid _) x) (by omega))
  have htRows := CleanRAMGraphConnected.rows_before u t (out+7*es.length)
    (dst+a.size) (2*capacity a) (tailAt a) huRows hdeg
    (by dsimp [dst,tab]; omega) (by omega) htf
  refine ⟨t,out,1+j+k,hne,Runs.seq huRun ht,?_,(htr 29 (by decide)).trans hu29,
    by simpa only [a,arcArray,List.toList_toArray] using htA,htV,htCells,htRows,?_,ht27,
    (htr 16 (by decide)).trans hu16,(htr 20 (by decide)).trans hu20,
    (htr 21 (by decide)).trans hu21,(htr 28 (by decide)).trans hu28,
    (htr 24 (by decide)).trans hu24,(htr 31 (by decide)).trans hu31,
    ?_,htb.trans hub,hout,hout'⟩
  · have he : (268*(L-1)+23*L+4136)*es.length+101*es.length =
        (268*(L-1)+23*L+4237)*es.length := by ring
    change j≤(13*L+93)*A+119*d.next+(268*(L-1)+23*L+4136)*es.length+1272 at hj
    change 1+j+k≤(13*L+93)*A+135*d.next+(268*(L-1)+23*L+4237)*es.length+1310
    omega
  · change regVal t 14=out+7*es.length+10*(K+1)+K+3*es.length
    dsimp [dst,tab] at ht14
    omega
  · intro p h
    exact (htf p (Or.inl (by dsimp [dst,tab]; omega))).trans (huf p h)

#print axioms payload_runs
end AssemblyP1.CleanRAMGraphPayloadRows
