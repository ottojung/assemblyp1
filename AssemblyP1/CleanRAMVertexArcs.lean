import AssemblyP1.CleanRAMArcLoop
import AssemblyP1.CleanRAMVertexArcSetup

/-! Exact indexed graph from the compact observed-support list.
The vertex root, cursor rewind and arc-array allocation are computed
by the machine from the previous compact output registers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexArcs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMVertexArcSetup CleanRAMArcLoop CleanRAMGraphCompactLoop
open CleanRAMDictionaryBlock (DictAt CountsBound)
open CleanVertexIndex CleanObservedGraph CleanFixedTrie
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def code : Code := .seq (block (vertexSetup.map Arith.instr))
  (.seq CleanRAMVertexBuild.code
    (.seq (block (arcSetup.map Arith.instr)) CleanRAMArcLoop.code))

theorem arc_preserves18 : preserves 18 CleanRAMArcLoop.code := by
  have hep (b : Bool) (dst : Reg) (h : (18 : Reg)≠dst) :
      preserves 18 (CleanRAMArcEndpoint.code b dst) :=
    ⟨CleanRAMVertexInsert.setup_preserves b 18 (by decide),
      CleanRAMGraphGatherStep.lookup_preserves 18 (by decide),by simp [preserves,preservesInstr],by simpa [preserves,preservesInstr] using h⟩
  change preserves 18 (CleanRAMArcEndpoint.code false 28) ∧
    preserves 18 (CleanRAMArcEndpoint.code true 29) ∧
    preserves 18 CleanRAMArcStore.code ∧
    preserves 18 (block (CleanRAMArcBody.advance.map Arith.instr))
  exact ⟨hep false 28 (by decide),hep true 29 (by decide),
    CleanRAMArcStore.store_preserves 18 (by decide) (by decide) (by decide),
    by simp [CleanRAMArcBody.advance,block,preserves,preservesInstr,Arith.instr]⟩

set_option maxHeartbeats 1200000 in
theorem graph_runs (s : State w) (src readLo readHi : ℕ) (es : List (E L))
    (h24 : regVal s 24=src+5*es.length) (h28 : regVal s 28=es.length) (h29 : regVal s 29=L)
    (hc : EdgeListAt s readLo readHi src es) (hne : es≠[])
    (hL : 2≤L) (hread : readHi≤ src+5*es.length)
    (hf : src+5*es.length+8+16*(L-1)*es.length+7*es.length+8<2^w) :
    let root := src+5*es.length
    let d := vertexDictionary es
    ∃ t S alloc k,Runs code s t k ∧ k≤(268*(L-1)+400)*es.length+129 ∧
      CleanRAMArcBody.Ready t root alloc root (alloc+7*es.length) L 0 ∧
      DictAt t root root alloc d S ∧ CountsBound d (2*es.length) ∧
      root+8≤alloc ∧ alloc≤root+8+16*(L-1)*es.length ∧
      ArcListAt t readLo readHi alloc (arcList es) ∧
      (∀ a,Outside a root (alloc+7*es.length-root) → t.mem a=s.mem a) ∧ t.bits=s.bits ∧ regVal t 18=d.next := by
  dsimp only
  let root := src+5*es.length
  have hE : 0<es.length := List.length_pos_iff.mpr hne
  obtain ⟨u,hu,hur,hu28,hum,hub⟩ :=
    vertex_setup_runs s src es.length L h24 h28 h29 (by omega) (h29 ▸ (s.get 29).isLt)
  have huc : EdgeListAt u readLo readHi src es :=
    CleanRAMVertexBuildLoop.edges_before s u readLo readHi src root 0 es hc (by omega) hread (by omega)
      (fun a _=>congrFun hum a)
  obtain ⟨v,S,alloc,j,hv,hj,hvr,hvd,hvc,hal,hal',hve,hvf,hvb⟩ :=
    CleanRAMVertexBuild.build_runs u root src readLo readHi es hur hne huc hL (by omega)
      hread (by omega) (by omega) (by omega)
  have hv28 : regVal v 28=es.length := (congrArg Fin.val (run_frame hv vertex_preserves28)).trans hu28
  obtain ⟨q,hq,hq23,hq16,hq25,hq24,hq26,hq27,hqm,hqb⟩ :=
    arc_setup_runs v root src es.length L alloc (vertexDictionary es).next hvr hv28 (by omega) (by omega)
  have hqd : DictAt q root root alloc (vertexDictionary es) S :=
    ⟨hqm.symm ▸ hvd.tree,hvd.nonnull,hqm.symm ▸ hvd.sep,hqm.symm ▸ hvd.nodes,hvd.packed,hvd.below,hvd.above⟩
  have hqe : EdgeListAt q readLo readHi src es :=
    CleanRAMVertexBuildLoop.edges_before v q readLo readHi src root 0 es hve (by omega) hread (by omega)
      (fun a _=>congrFun hqm a)
  obtain ⟨t,k,ht,hk,htr,htd,hta,htf,htb⟩ :=
    CleanRAMArcLoop.loop_runs q root alloc root src alloc readLo readHi es (vertexDictionary es) S
      ⟨hq23,hq16,hq25,hq24,hq26,hq27⟩ hqd (build_valid _) hqe
      (fun p hp=>arc?_exists es p hp) hL (by omega) (by omega) le_rfl (by omega)
  have h18 : regVal t 18=(vertexDictionary es).next :=
    (congrArg Fin.val (run_frame ht arc_preserves18)).trans
      ((congrArg Fin.val (run_frame hq (by simp [arcSetup,block,preserves,preservesInstr,Arith.instr]))).trans hvr.nextReg)
  refine ⟨t,S,alloc,1+15+(1+j+(1+13+k)),Runs.seq hu (Runs.seq hv (Runs.seq hq ht)),
    ?_,htr,htd,hvc,hal,hal',hta,?_,htb.trans (hqb.trans (hvb.trans hub)),h18⟩
  · have he : (242*(L-1)+200)*es.length+(26*(L-1)+200)*es.length=
        (268*(L-1)+400)*es.length := by ring
    omega
  · intro a ha
    rw [htf _ (by unfold Outside at *; omega),hqm,hvf _ (by unfold Outside at *; omega),hum]

#print axioms graph_runs
end AssemblyP1.CleanRAMVertexArcs
