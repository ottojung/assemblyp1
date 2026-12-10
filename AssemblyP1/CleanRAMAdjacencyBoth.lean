import AssemblyP1.CleanRAMAdjacencySetup
import AssemblyP1.CleanObservedConnectivity

/-! Both source adjacency arrays built once, from the actual arc array.
The first and second directions share the computed edge/vertex counts. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyBoth
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMAdjacencyRows CleanRAMAdjacencyLoop CleanRAMAdjacencySource CleanRAMAdjacencySetup
open CleanRAMArcLoop CleanObservedGraph CleanDenseAdjacency
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .seq (block (firstSetup.map Arith.instr))
  (.seq (CleanRAMAdjacencyInit.code false)
    (.seq (block (secondSetup.map Arith.instr)) (CleanRAMAdjacencyInit.code true)))

set_option maxHeartbeats 1000000 in
theorem both_runs (s : State w) (src lo hi : ℕ) (a : Array (Arc L K))
    (h16 : regVal s 16=src) (h24 : regVal s 24=src+7*a.size) (h18 : regVal s 18=K)
    (ha : ArcListAt s lo hi src a.toList)
    (hout : ∀ v : Fin K,(row (rows (fun i : Fin a.size=>a[i].tail)) v).length ≤ 4)
    (hinc : ∀ v : Fin K,(row (rows (fun i : Fin a.size=>a[i].head)) v).length ≤ 4)
    (hread : hi≤ src+7*a.size) (hf : src+7*a.size+10*(K+1)<2^w) :
    let base := src+7*a.size
    ∃ t k,Runs code s t k ∧ k≤88*a.size+80*(K+1)+87 ∧
      RowsAt t base (rows (fun i : Fin a.size=>a[i].tail)) ∧
      RowsAt t (base+5*(K+1)) (rows (fun i : Fin a.size=>a[i].head)) ∧
      ArcListAt t lo hi src a.toList ∧
      regVal t 16=src ∧ regVal t 20=base+5*(K+1) ∧ regVal t 21=K ∧
      regVal t 28=a.size ∧ regVal t 24=base ∧
      (∀ p,Outside p base (10*(K+1)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let base := src+7*a.size
  let E := a.size
  obtain ⟨u,hu,hu16,hu24,hu20,hu21,hu28,hu27,hum,hub⟩ :=
    first_runs s src E K h16 h24 h18 hf
  have hua : ArcListAt u lo hi src a.toList :=
    CleanRAMAdjacencyInit.arcs_before s u lo hi src base 0 a.toList ha
      (by simp [base]) hread (by omega) (fun p _=>congrFun hum p)
  obtain ⟨v,j,hv,hj,hvr,hvo,hva,hvf,hvb⟩ :=
    CleanRAMAdjacencyInit.direction_runs u src base lo hi a false
      hu24 hu20 hu21 hu27 hua (by simpa [endpoint] using hout) (by omega) hread (by omega) (by omega)
  have hv16 : regVal v 16=src :=
    (congrArg Fin.val (run_frame hv (direction_preserves false 16 (by simp)))).trans hu16
  have hv21 : regVal v 21=K :=
    (congrArg Fin.val (run_frame hv (direction_preserves false 21 (by simp)))).trans hu21
  have hv28 : regVal v 28=E :=
    (congrArg Fin.val (run_frame hv (direction_preserves false 28 (by simp)))).trans hu28
  obtain ⟨q,hq,hq16,hq24,hq20,hq21,hq28,hq27,hqm,hqb⟩ :=
    second_runs v src E K base hv16 hvr.baseReg hv21 hv28 hf (by omega)
  have hqa : ArcListAt q lo hi src a.toList :=
    CleanRAMAdjacencyInit.arcs_before v q lo hi src base 0 a.toList hva
      (by simp [base]) hread (by omega) (fun p _=>congrFun hqm p)
  obtain ⟨t,k,ht,hk,htr,hti,hta,htf,htb⟩ :=
    CleanRAMAdjacencyInit.direction_runs q src (base+5*(K+1)) lo hi a true
      hq24 hq20 hq21 hq27 hqa (by simpa [endpoint] using hinc) (by omega) (by omega) (by omega) (by omega)
  have ht16 : regVal t 16=src :=
    (congrArg Fin.val (run_frame ht (direction_preserves true 16 (by simp)))).trans hq16
  have ht21 : regVal t 21=K :=
    (congrArg Fin.val (run_frame ht (direction_preserves true 21 (by simp)))).trans hq21
  have ht28 : regVal t 28=E :=
    (congrArg Fin.val (run_frame ht (direction_preserves true 28 (by simp)))).trans hq28
  let out := rows (fun i : Fin a.size=>a[i].tail)
  have houtsize : out.size=K+1 := rows_size _
  have hto : RowsAt t base out := by
    intro i hi'
    have hlen : out[i].length ≤ 4 := by
      have h := source_bounded (fun i : Fin a.size=>a[i].tail) hout
      have h' := h i (by rw [Array.size_replicate,←houtsize]; exact hi')
      change out[i]!.length ≤ 4 at h'
      rwa [getElem!_pos out i hi'] at h'
    apply row_frame v t _ _ (hvo i hi') hlen
    intro z hz
    rw [htf _ (by left; rw [encode_exact _ _ (by omega)]; omega),hqm]
  refine ⟨t,1+17+(1+j+(1+17+k)),Runs.seq hu (Runs.seq hv (Runs.seq hq ht)),by omega,
    hto,hti,hta,ht16,htr.baseReg,ht21,ht28,htr.source,?_,htb.trans (hqb.trans (hvb.trans hub))⟩
  intro p hp
  rw [htf _ (by unfold Outside at *; omega),hqm,hvf _ (by unfold Outside at *; omega),hum]

theorem observed_runs (s : State w) (src lo hi : ℕ) (es : List (ResearchQuestions.DNARead L×CleanFixedTrie.Entry))
    (h16 : regVal s 16=src) (h24 : regVal s 24=src+7*es.length)
    (h18 : regVal s 18=(CleanVertexIndex.vertexDictionary es).next)
    (ha : ArcListAt s lo hi src (arcList es))
    (hn : (es.map Prod.fst).Nodup) (hL : 0<L)
    (hread : hi≤ src+7*es.length) (hf : src+7*es.length+10*((CleanVertexIndex.vertexDictionary es).next+1)<2^w) :
    let a := arcArray es
    let base := src+7*es.length
    ∃ t k,Runs code s t k ∧ k≤248*es.length+167 ∧
      RowsAt t base (rows (fun i : Fin a.size=>a[i].tail)) ∧
      RowsAt t (base+5*((CleanVertexIndex.vertexDictionary es).next+1)) (rows (fun i : Fin a.size=>a[i].head)) ∧
      ArcListAt t lo hi src (arcList es) ∧
      regVal t 16=src ∧ regVal t 20=base+5*((CleanVertexIndex.vertexDictionary es).next+1) ∧
      regVal t 21=(CleanVertexIndex.vertexDictionary es).next ∧ regVal t 28=es.length ∧ regVal t 24=base ∧
      (∀ p,Outside p base (10*((CleanVertexIndex.vertexDictionary es).next+1)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let a := arcArray es
  have hout (v : Fin (CleanVertexIndex.vertexDictionary es).next) :
      (row (rows (fun i : Fin a.size=>a[i].tail)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i => a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es hn hL)
  have hinc (v : Fin (CleanVertexIndex.vertexDictionary es).next) :
      (row (rows (fun i : Fin a.size=>a[i].head)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i => a[i].word ⟨0,hL⟩)
      (CleanObservedConnectivity.head_letter_inj es hn hL)
  obtain ⟨t,k,ht,hk,ho,hi',hta,ht16,ht20,ht21,ht28,ht24,htf,htb⟩ :=
    both_runs s src lo hi a h16 (by simpa [a] using h24) h18 (by simpa [a,arcArray] using ha)
      hout hinc (by simpa [a] using hread) (by simpa [a] using hf)
  have hK := CleanVertexIndex.vertex_count_bound es
  have hsize : a.size=es.length := arcArray_size es
  have hbase : src+7*a.size=src+7*es.length := by rw [hsize]
  rw [hbase] at ho hi' ht20 ht24 htf
  rw [hsize] at hk ht28
  exact ⟨t,k,ht,by omega,ho,hi',by simpa [a,arcArray] using hta,
    ht16,ht20,ht21,ht28,ht24,htf,htb⟩

#print axioms both_runs
#print axioms observed_runs
end AssemblyP1.CleanRAMAdjacencyBoth
