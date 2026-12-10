import AssemblyP1.CleanRAMReachCheck
import AssemblyP1.CleanObservedConnectivity

/-! Complete connectivity decision from actual arc and adjacency
memory. The result is exactly the source connected Boolean. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMConnectivity
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMReachLayout CleanRAMReachInit CleanRAMReachMarks
open CleanDenseConnectivity
open CleanDenseReachability (budget visit init)
open CleanRAMCopy (Outside)
variable {w K E L : ℕ}

def code : Code := .seq CleanRAMReachInit.code
  (.seq CleanRAMReachLoop.code CleanRAMReachCheck.code)

theorem connected_runs (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (hr : Start s l.arc l.out l.inc K E) (hm : l.marks=l.inc+5*(K+1))
    (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hE : 0< E) (hf : l.stack+(1+8*K)+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤2936*K+42*E+425 ∧
      regVal t 29=boolWord (connected tail head) ∧ Regs t l ∧
      (∀ p,Outside p l.marks (K+(1+8*K)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hstack := l.stackEq
  let st := init (tail ⟨0,hE⟩)
  have hb : budget 8 st≤1+8*K := by
    unfold budget st init
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  obtain ⟨u,hu,hur,huf,hub⟩ := init_runs s l tail head hr hm hg hE (by omega)
  have hug := fixed_frame s u l tail head hg hd (by omega) (fun p hp=>huf p (Or.inl hp))
  obtain ⟨v,j,hv,hj,hvr,hve,hvf,hvb⟩ :=
    CleanRAMReachLoop.loop_runs u l tail head st (1+8*K) (1+8*K) hur hug hd hb hb hf
  have hvg := fixed_frame u v l tail head hug hd (by omega) (fun p hp=>hvf p (Or.inl hp))
  obtain ⟨t,k,ht,hk,ht29,htr,htm,htb⟩ :=
    CleanRAMReachCheck.check_runs v l tail head _ hvr.regs hvg hvr.marked (by omega)
  have hconn : connected tail head =
      (List.finRange E).all (fun e=>CleanDenseReachability.seen (visit (neighbors tail head) 8 (tail ⟨0,hE⟩)) (tail e) &&
        CleanDenseReachability.seen (visit (neighbors tail head) 8 (tail ⟨0,hE⟩)) (head e)) := by
    unfold connected
    rw [dite_eq_left hE]
    rfl
  refine ⟨t,1+(8*K+47)+(1+j+k),Runs.seq hu (Runs.seq hv ht),by omega,?_,htr,?_,
    htb.trans (hvb.trans hub)⟩
  · rw [hconn]
    exact ht29
  · intro p hp
    rw [htm,hvf _ hp,huf _ (by unfold Outside at *; omega)]

theorem observed_runs (s : State w) (arc out inc lo hi : ℕ)
    (es : List (ResearchQuestions.DNARead L×CleanFixedTrie.Entry))
    (ha : CleanRAMArcLoop.ArcListAt s lo hi arc (CleanObservedGraph.arcList es))
    (ho : CleanRAMAdjacencyRows.RowsAt s out (CleanDenseAdjacency.rows (fun i : Fin (CleanObservedGraph.arcArray es).size=>(CleanObservedGraph.arcArray es)[i].tail)))
    (hi' : CleanRAMAdjacencyRows.RowsAt s inc (CleanDenseAdjacency.rows (fun i : Fin (CleanObservedGraph.arcArray es).size=>(CleanObservedGraph.arcArray es)[i].head)))
    (hr : Start s arc out inc (CleanVertexIndex.vertexDictionary es).next es.length)
    (hne : es≠[]) (hn : (es.map Prod.fst).Nodup) (hL : 0<L)
    (hArc : arc+7*es.length≤ out) (hOut : out+5*((CleanVertexIndex.vertexDictionary es).next+1)≤ inc)
    (hf : inc+5*((CleanVertexIndex.vertexDictionary es).next+1)+9*(CleanVertexIndex.vertexDictionary es).next+2<2^w) :
    let K := (CleanVertexIndex.vertexDictionary es).next
    let marks := inc+5*(K+1)
    ∃ t k,Runs code s t k ∧ k≤5914*es.length+425 ∧
      regVal t 29=boolWord (CleanObservedConnectivity.connectedArcs (CleanObservedGraph.arcList es)) ∧
      regVal t 16=arc ∧ regVal t 20=inc ∧ regVal t 24=out ∧ regVal t 21=K ∧ regVal t 28=es.length ∧
      (∀ p,Outside p marks (9*K+1) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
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
  have hcap : l.stack+(1+8*K)+1<2^w := by dsimp [l,layout]; omega
  obtain ⟨t,k,ht,hk,ht29,htr,htf,htb⟩ :=
    connected_runs s l tail head hstart rfl hfixed hdeg (by rw [hsize]; exact List.length_pos_iff.mpr hne) hcap
  have hK : K≤ 2*es.length := CleanVertexIndex.vertex_count_bound es
  rw [hsize] at hk
  refine ⟨t,k,ht,by omega,ht29,htr.arcReg,htr.incReg,htr.outReg,htr.vertexReg,
    htr.edgeReg.trans hsize,?_,htb⟩
  intro p hp
  apply htf
  unfold Outside at *
  dsimp [l,layout] at *
  omega

#print axioms connected_runs
#print axioms observed_runs
end AssemblyP1.CleanRAMConnectivity
