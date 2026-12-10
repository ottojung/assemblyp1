import AssemblyP1.CleanRAMReachCheck
import AssemblyP1.CleanRAMDirectedReachLoop
import AssemblyP1.CleanObservedConnectivity
import AssemblyP1.CleanStrongSupport

/-! Strong connectivity from actual arc and adjacency memory, with
two separately initialized directed traversals. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMStrongConnectivity
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMDirectedReachExpand CleanStrongConnectivity
open CleanRAMReachLayout CleanRAMReachInit CleanRAMReachMarks
open CleanDenseConnectivity
open CleanDenseReachability (budget visit init)
open CleanRAMCopy (Outside)
variable {w K E L : ℕ}

def visitCode (incoming : Bool) : Code := .seq CleanRAMReachInit.code
  (.seq (CleanRAMDirectedReachLoop.code incoming) CleanRAMReachCheck.code)

theorem visit_runs (incoming : Bool) (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (hr : Start s l.arc l.out l.inc K E) (hm : l.marks=l.inc+5*(K+1))
    (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hE : 0< E) (hf : l.stack+(1+4*K)+1<2^w) :
    ∃ t k,Runs (visitCode incoming) s t k ∧ k≤792*K+42*E+425 ∧
      regVal t 29=boolWord (allIncident tail head (visit (ns incoming tail head) 4 (tail ⟨0,hE⟩))) ∧ Regs t l ∧
      (∀ p,Outside p l.marks (K+(1+4*K)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hstack := l.stackEq
  let st := init (tail ⟨0,hE⟩)
  have hb : budget 4 st≤1+4*K := by
    unfold budget st init
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  obtain ⟨u,hu,hur,huf,hub⟩ := init_runs s l tail head hr hm hg hE (by omega)
  have hug := fixed_frame s u l tail head hg hd (by omega) (fun p hp=>huf p (Or.inl hp))
  obtain ⟨v,j,hv,hj,hvr,hve,hvf,hvb⟩ :=
    CleanRAMDirectedReachLoop.loop_runs incoming u l tail head st (1+4*K) (1+4*K) hur hug hd hb hb hf
  have hvg := fixed_frame u v l tail head hug hd (by omega) (fun p hp=>hvf p (Or.inl hp))
  obtain ⟨t,k,ht,hk,ht29,htr,htm,htb⟩ :=
    CleanRAMReachCheck.check_runs v l tail head _ hvr.regs hvg hvr.marked (by omega)
  refine ⟨t,1+(8*K+47)+(1+j+k),Runs.seq hu (Runs.seq hv ht),by omega,?_,htr,?_,
    htb.trans (hvb.trans hub)⟩
  · exact ht29
  · intro p hp
    rw [htm,hvf _ hp,huf _ (by unfold Outside at *; omega)]


theorem visit_preserves30 (incoming : Bool) : preserves 30 (visitCode incoming) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,CleanSuffixRAMInit.fill_preserves 30 (by decide) (by decide) (by decide) (by decide),?_,CleanRAMReachStack.push_preserves 30 (by decide)⟩
    · simp [CleanRAMReachInit.setup,block,preserves,preservesInstr,CleanRAMNumeric.Arith.instr]
    · simp [CleanRAMReachInit.startRead,block,preserves,preservesInstr]
  · change preserves 30 (CleanRAMDirectedReachBody.body incoming)
    exact ⟨CleanRAMReachStack.pop_preserves 30 (by decide),CleanRAMReachMarks.read_preserves 30 (by decide),
      trivial,CleanRAMReachMarks.write_preserves 30 (by decide),expand_preserves incoming 30 (by decide)⟩
  · refine ⟨?_,?_,?_,?_⟩
    · simp [CleanRAMReachCheck.setup,block,preserves,preservesInstr]
    · exact CleanRAMReachCheckEnd.check_preserves 5 30 (by decide)
    · exact CleanRAMReachCheckEnd.check_preserves 6 30 (by decide)
    · simp [CleanRAMReachCheckLoop.advance,block,preserves,preservesInstr,CleanRAMNumeric.Arith.instr]

def code : Code := .seq (visitCode false)
  (.seq (.prim (.mov 30 29)) (.seq (visitCode true) (.prim (.bin .mul 29 29 30))))

theorem bool_product (a b : Bool) : boolWord b * boolWord a = boolWord (a && b) := by
  cases a <;> cases b <;> decide

theorem bool_product_bound (a b : Bool) (w : ℕ) (hw : 1<2^w) : boolWord b * boolWord a<2^w := by
  cases a <;> cases b <;> simp [boolWord,hw,show 0<2^w by omega]

set_option maxHeartbeats 500000 in
theorem strong_runs (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (hr : Start s l.arc l.out l.inc K E) (hm : l.marks=l.inc+5*(K+1))
    (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hE : 0<E) (hf : l.stack+(1+4*K)+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤1584*K+84*E+855 ∧
      regVal t 29=boolWord (strongCheck tail head) ∧ Regs t l ∧
      (∀ p,Outside p l.marks (K+(1+4*K)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  let a := allIncident tail head (visit (ns false tail head) 4 (tail ⟨0,hE⟩))
  let b := allIncident tail head (visit (ns true tail head) 4 (tail ⟨0,hE⟩))
  obtain ⟨u,j,hu,hj,hu29,hur,huf,hub⟩ := visit_runs false s l tail head hr hm hg hd hE hf
  let v := (Instr.mov 30 29).exec u
  have hv30 : regVal v 30=boolWord a := hu29
  have hvr : Start v l.arc l.out l.inc K E :=
    ⟨hur.arcReg,hur.outReg,hur.incReg,hur.vertexReg,hur.edgeReg⟩
  have hstack := l.stackEq
  have hvg : FixedAt v l tail head :=
    fixed_frame s v l tail head hg hd (by omega) (fun p hp=>huf p (Or.inl hp))
  obtain ⟨q,i,hq,hi,hq29,hqr,hqf,hqb⟩ := visit_runs true v l tail head hvr hm hvg hd hE hf
  have hq30 : regVal q 30=boolWord a :=
    (congrArg Fin.val (run_frame hq (visit_preserves30 true))).trans hv30
  let t := (Instr.bin .mul 29 29 30).exec q
  have hq29' : regVal q 29=boolWord b := hq29
  have hp : boolWord b * boolWord a<2^w := bool_product_bound a b w (by omega)
  have ht29 : regVal t 29=boolWord (strongCheck tail head) := by
    change (CleanRAMArithmetic.mul (q.get 29) (q.get 30)).val=_
    rw [mul_exact _ _ (by change regVal q 29*regVal q 30<2^w; rw [hq29',hq30]; exact hp)]
    change regVal q 29*regVal q 30=_
    rw [hq29',hq30]
    have h : strongCheck tail head=(a && b) := by unfold strongCheck; rw [dite_eq_left hE]; rfl
    rw [h]
    exact bool_product a b
  refine ⟨t,1+j+(1+1+(1+i+1)),Runs.seq hu (Runs.seq (Runs.prim _ _) (Runs.seq hq (Runs.prim _ _))),by omega,ht29,?_,?_,hqb.trans hub⟩
  · exact ⟨hqr.arcReg,hqr.markReg,hqr.stackReg,hqr.incReg,hqr.vertexReg,hqr.outReg,hqr.edgeReg⟩
  · intro p hp'
    exact (hqf p hp').trans (huf p hp')

theorem observed_runs (s : State w) (arc out inc lo hi : ℕ)
    (es : List (ResearchQuestions.DNARead L×CleanFixedTrie.Entry))
    (ha : CleanRAMArcLoop.ArcListAt s lo hi arc (CleanObservedGraph.arcList es))
    (ho : CleanRAMAdjacencyRows.RowsAt s out (CleanDenseAdjacency.rows (fun i : Fin (CleanObservedGraph.arcArray es).size=>(CleanObservedGraph.arcArray es)[i].tail)))
    (hi' : CleanRAMAdjacencyRows.RowsAt s inc (CleanDenseAdjacency.rows (fun i : Fin (CleanObservedGraph.arcArray es).size=>(CleanObservedGraph.arcArray es)[i].head)))
    (hr : Start s arc out inc (CleanVertexIndex.vertexDictionary es).next es.length)
    (hne : es≠[]) (hn : (es.map Prod.fst).Nodup) (hL : 0<L)
    (hArc : arc+7*es.length≤ out) (hOut : out+5*((CleanVertexIndex.vertexDictionary es).next+1)≤ inc)
    (hf : inc+5*((CleanVertexIndex.vertexDictionary es).next+1)+5*(CleanVertexIndex.vertexDictionary es).next+2<2^w) :
    let K := (CleanVertexIndex.vertexDictionary es).next
    let marks := inc+5*(K+1)
    ∃ t k,Runs code s t k ∧ k≤3252*es.length+855 ∧
      regVal t 29=boolWord (CleanStrongSupport.strongArcs (CleanObservedGraph.arcList es)) ∧
      regVal t 16=arc ∧ regVal t 20=inc ∧ regVal t 24=out ∧ regVal t 21=K ∧ regVal t 28=es.length ∧
      (∀ p,Outside p marks (5*K+1) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let a := CleanObservedGraph.arcArray es
  let K := (CleanVertexIndex.vertexDictionary es).next
  have hsize : a.size=es.length := CleanObservedGraph.arcArray_size es
  let l := layout arc out inc K a.size (by rw [hsize]; exact hArc) hOut
  let tail := fun i : Fin a.size=>a[i].tail
  let head := fun i : Fin a.size=>a[i].head
  have hfixed : FixedAt s l tail head := by
    have hh := fixed_of_arcs s l a rfl lo hi (by simpa [l,layout,a,CleanObservedGraph.arcArray] using ha)
      (by simpa [l,layout,a] using ho) (by simpa [l,layout,a] using hi')
    exact hh
  have hdeg : DegreeBound tail head := by
    constructor
    · intro v
      exact CleanDenseAdjacency.row_length_le_four tail v (fun i=>a[i].word ⟨L-1,by omega⟩)
        (CleanObservedConnectivity.tail_letter_inj es hn hL)
    · intro v
      exact CleanDenseAdjacency.row_length_le_four head v (fun i=>a[i].word ⟨0,hL⟩)
        (CleanObservedConnectivity.head_letter_inj es hn hL)
  have hstart : Start s l.arc l.out l.inc K a.size := by
    exact ⟨hr.arcReg,hr.outReg,hr.incReg,hr.vertexReg,hr.edgeReg.trans hsize.symm⟩
  have hcap : l.stack+(1+4*K)+1<2^w := by dsimp [l,layout]; omega
  obtain ⟨t,k,ht,hk,ht29,htr,htf,htb⟩ :=
    strong_runs s l tail head hstart rfl hfixed hdeg (by rw [hsize]; exact List.length_pos_iff.mpr hne) hcap
  have hK : K≤ 2*es.length := CleanVertexIndex.vertex_count_bound es
  rw [hsize] at hk
  refine ⟨t,k,ht,by omega,ht29,htr.arcReg,htr.incReg,htr.outReg,htr.vertexReg,
    htr.edgeReg.trans hsize,?_,htb⟩
  intro p hp
  apply htf
  unfold Outside at *
  dsimp [l,layout] at *
  omega

#print axioms observed_runs
#print axioms visit_runs
#print axioms strong_runs
end AssemblyP1.CleanRAMStrongConnectivity
