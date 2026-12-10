import AssemblyP1.CleanRAMGraphLengthFrame
import AssemblyP1.CleanRAMGraphStrong
import AssemblyP1.CleanRAMObservedAssignment

/-! From the actual read dictionary to observed graph, connectivity,
shared tables and the exact assignment view. The length is explicitly
saved in register 15 and restored after connectivity. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphAssignedRows
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMDictionaryBlock (DictAt)
open CleanRAMGraphAssignment (ViewAt)
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedIndex CleanObservedGraph CleanVertexIndex CleanFixedTrie CleanReadDictionary CleanArrayPropagation
open CleanRAMPlacement ResearchQuestions
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def code : Code := .seq (.prim (.mov 15 26))
  (.seq CleanRAMGraphStrong.code (.seq (.prim (.mov 31 15)) CleanRAMObservedAssignment.code))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem graph_preserves15 : preserves 15 CleanRAMGraphStrong.code := by
  let _ := CleanRAMGraphLengthFrame.codeDec 15 CleanRAMGraphStrong.code
  decide

set_option maxHeartbeats 1500000 in
theorem assigned_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
    (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L)
    (S : Finset ℕ) (d : Dictionary) (heq : d=build (sampleRecords x y z))
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L A)
    (hK : regVal s 28=d.next) (hL : 2≤L) (hA : 0< A)
    (hlo : lo≤ ptr) (hhi : ptr+L*A≤ hi) (hinput : hi≤ base) (halloc : alloc≤ base)
    (hf : base+9*d.next+8+16*(L-1)*d.next+7*d.next+10*(2*d.next+1)+18*d.next+2<2^w)
    (hd : DictAt s root 0 alloc d S) (hu : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    let es := edges d x
    let a := arcArray es
    let K := (vertexDictionary es).next
    ∃ t out k, ∃ hne : 0< a.size,Runs code s t k ∧
      k≤(13*L+93)*A+119*d.next+(268*(L-1)+23*L+4136)*es.length+1272 ∧
      regVal t 29=boolWord (CleanStrongSupport.strongArcs (arcList es)) ∧
      ArcListAt t lo hi out (arcList es) ∧
      ViewAt t (out+7*es.length+10*(K+1)+K)
        (out+7*es.length+10*(K+1)+K+2*es.length) a hne ∧
      RowsAt t (out+7*es.length) (rows (tailAt a)) ∧
      regVal t 16=out ∧ regVal t 20=out+7*es.length+5*(K+1) ∧ regVal t 21=K ∧
      regVal t 28=es.length ∧ regVal t 24=out+7*es.length ∧ regVal t 31=L ∧
      (∀ p : Word w,p.val< base → t.mem p=s.mem p) ∧ t.bits=s.bits ∧
      base≤ out ∧ out≤base+9*d.next+8+16*(L-1)*d.next := by
  dsimp only
  let es := edges d x
  let a := arcArray es
  let K := (vertexDictionary es).next
  have hE : es.length≤ d.next := edges_length d x
  have hvertex : K≤ 2*es.length := vertex_count_bound es
  have hvalid : d.Valid := heq.symm ▸ build_valid _
  have hn := edge_words_nodup d hvalid x
  have hne : es≠[] := by
    obtain ⟨e,he⟩ := first_present x y z ⟨0,hA⟩
    have he' : lookup d.root (CleanCircularMatcher.readWord (x ⟨0,hA⟩))=some e := by rwa [heq]
    have hh := (edges_mem d hvalid x _ e).mpr ⟨⟨⟨0,hA⟩,rfl⟩,he'⟩
    intro hnil
    change _∈es at hh
    rw [hnil] at hh
    simp at hh
  let u := (Instr.mov 15 26).exec s
  have hu15 : regVal u 15=L := hr.lenReg
  have hur : CleanRAMGraphGatherStep.Ready u root ptr base L A :=
    ⟨hr.rootReg,hr.inputReg,hr.baseReg,hr.lenReg,hr.countReg⟩
  have hud : DictAt u root 0 alloc d S := ⟨hd.tree,hd.nonnull,hd.sep,hd.nodes,hd.packed,hd.below,hd.above⟩
  have huread : ∀ i,ReadAt u (ptr+i.val*L) (x i) := fun i j=>hu i j
  obtain ⟨v,out,j,hv,hj,hv29,hva,hvo,hvi,hv16,hv20,hv21,hv28,hv24,hvf,hvb,hout,hout'⟩ :=
    CleanRAMGraphStrong.connected_runs u root ptr base lo hi alloc x y z S d heq hur hK hL hA
      hlo hhi hinput halloc hf hud huread
  have hv15 : regVal v 15=L :=
    (congrArg Fin.val (run_frame hv graph_preserves15)).trans hu15
  let q := (Instr.mov 31 15).exec v
  have hq31 : regVal q 31=L := hv15
  have hqa : ArcListAt q lo hi out (arcList es) :=
    CleanRAMFallback.arcs_mem' v q lo hi out (arcList es) hva rfl
  have hqo : RowsAt q (out+7*es.length) (rows (tailAt a)) := fun i hi=>hvo i hi
  have hqi : RowsAt q (out+7*es.length+5*(K+1)) (rows (headAt a)) := fun i hi=>hvi i hi
  have hfit : out+7*es.length+10*(K+1)+K+3*es.length+1<2^w := by omega
  obtain ⟨t,k,ht,hk,htv,hta,htr,htf,htb⟩ :=
    CleanRAMObservedAssignment.observed_runs q out lo hi es hn (by omega) hne
      hv16 hv24 hv20 hv21 hv28 hq31 hqa hqo hqi (by omega) hfit
  have hap : 0< a.size := by rw [arcArray_size]; exact List.length_pos_iff.mpr hne
  have hdeg (v : Fin K) : (row (rows (tailAt a)) v).length≤4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es hn (by omega))
  have hrows := CleanRAMGraphConnected.rows_before q t (out+7*es.length)
    (out+7*es.length+10*(K+1)) (K+3*es.length) (tailAt a)
    hqo hdeg (by omega) (by omega) htf
  refine ⟨t,out,1+1+(1+j+(1+1+k)),hap,Runs.seq (Runs.prim _ _) (Runs.seq hv (Runs.seq (Runs.prim _ _) ht)),
    ?_,(htr 29 (by decide)).trans hv29,hta,htv,hrows,
    (htr 16 (by decide)).trans hv16,(htr 20 (by decide)).trans hv20,(htr 21 (by decide)).trans hv21,
    (htr 28 (by decide)).trans hv28,(htr 24 (by decide)).trans hv24,(htr 31 (by decide)).trans hq31,
    ?_,htb.trans hvb,hout,hout'⟩
  · change j≤(13*L+93)*A+119*d.next+(268*(L-1)+3900)*es.length+1195 at hj
    change 1+1+(1+j+(1+1+k))≤(13*L+93)*A+119*d.next+(268*(L-1)+23*L+4136)*es.length+1272
    have he : (268*(L-1)+3900)*es.length+(23*L+236)*es.length=
      (268*(L-1)+23*L+4136)*es.length := by ring
    omega
  · intro p hp
    exact (htf p (Or.inl (by omega))).trans (hvf p hp)

#print axioms assigned_runs
end AssemblyP1.CleanRAMGraphAssignedRows
