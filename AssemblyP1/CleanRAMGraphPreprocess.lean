import AssemblyP1.CleanRAMGraphWithAdjacency
import AssemblyP1.CleanRAMAdjacencyDegree

/-! Join support collection and dense graph allocation. The length is
saved in a real controller register across compaction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphPreprocess
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphCompactLoop CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanRAMDictionaryBlock (DictAt)
open CleanObservedIndex CleanObservedGraph CleanVertexIndex CleanFixedTrie CleanReadDictionary
open CleanRAMCopy (Outside)
open CleanRAMPlacement ResearchQuestions
variable {w L : ℕ}

theorem support_preserves29 : preserves 29 CleanRAMGraphSupport.code := by
  have hinit : preserves 29 CleanRAMGraphGatherInit.initCode := by
    refine ⟨?_,CleanSuffixRAMInit.fill_preserves 29 (by decide) (by decide) (by decide) (by decide)⟩
    simp [CleanRAMGraphGatherInit.setup,block,preserves,preservesInstr,Arith.instr]
  have hlookup := CleanRAMGraphGatherStep.lookup_preserves 29 (by decide)
  have hscatter := CleanRAMGraphScatter.scatter_preserves 29 (by decide) (by decide) (by decide)
  have hgather : preserves 29 CleanRAMGraphGatherInit.code := by
    refine ⟨hinit,?_⟩
    simp [CleanRAMGraphGatherLoop.code,CleanRAMGraphGatherStep.body,CleanRAMGraphGatherStep.setup,
      CleanRAMGraphGatherStep.advance,block,preserves,preservesInstr,Arith.instr,hlookup,hscatter]
  have hcopy := CleanRAMGraphCompactEmit.copy_preserves 29 (by decide)
  have hsetup := CleanRAMGraphCompactEmit.setup_preserves 29 (by decide)
  refine ⟨hgather,?_⟩
  simp [CleanRAMGraphSupport.setup,CleanRAMGraphCompact.code,CleanRAMGraphCompact.setup,
    CleanRAMGraphCompactLoop.code,CleanRAMGraphCompactStep.body,CleanRAMGraphCompactStep.choose,
    CleanRAMGraphCompactStep.advance,CleanRAMGraphCompactEmit.code,CleanRAMGraphCompactEmit.advance,
    block,preserves,preservesInstr,Arith.instr,hcopy,hsetup]

def code : Code := .seq (.prim (.mov 29 26))
  (.seq CleanRAMGraphSupport.code CleanRAMGraphWithAdjacency.code)

theorem preprocess_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
    (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L)
    (S : Finset ℕ) (d : Dictionary) (heq : d=build (sampleRecords x y z))
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L A)
    (hK : regVal s 28=d.next) (hL : 2≤L) (hA : 0<A)
    (hlo : lo≤ ptr) (hhi : ptr+L*A≤ hi) (hinput : hi≤ base) (halloc : alloc≤ base)
    (hf : base+9*d.next+8+16*(L-1)*d.next+7*d.next+10*(2*d.next+1)<2^w)
    (hd : DictAt s root 0 alloc d S) (hu : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    let es := edges d x
    let a := arcArray es
    let K := (vertexDictionary es).next
    ∃ t out k,Runs code s t k ∧
      k≤(13*L+93)*A+119*d.next+(268*(L-1)+648)*es.length+339 ∧
      ArcListAt t lo hi out (arcList es) ∧
      RowsAt t (out+7*es.length) (rows (fun i : Fin a.size=>a[i].tail)) ∧
      RowsAt t (out+7*es.length+5*(K+1)) (rows (fun i : Fin a.size=>a[i].head)) ∧
      regVal t 16=out ∧ regVal t 20=out+7*es.length+5*(K+1) ∧ regVal t 21=K ∧
      regVal t 28=es.length ∧ regVal t 24=out+7*es.length ∧
      (∀ p : Word w,p.val< base → t.mem p=s.mem p) ∧ t.bits=s.bits ∧ base≤ out ∧ out≤base+9*d.next+8+16*(L-1)*d.next := by
  dsimp only
  let u := (Instr.mov 29 26).exec s
  have hur : CleanRAMGraphGatherStep.Ready u root ptr base L A := ⟨hr.rootReg, hr.inputReg, hr.baseReg, hr.lenReg, hr.countReg⟩
  have hud : DictAt u root 0 alloc d S := ⟨hd.tree,hd.nonnull,hd.sep,hd.nodes,hd.packed,hd.below,hd.above⟩
  have huread : ∀ i, ReadAt u (ptr+i.val*L) (x i) := fun i j => hu i j
  have hu29 : regVal u 29=L := hr.lenReg
  obtain ⟨v,j,hv,hj,hv24,hv28,hvd,hve,hvf,hvb⟩ :=
    CleanRAMGraphSupport.support_runs u root ptr base lo hi alloc x y z S d heq hur hK
      (by omega) hlo hhi hinput halloc (by omega) (by omega) hud huread
  have hv29 : regVal v 29=L := (congrArg Fin.val (run_frame hv support_preserves29)).trans hu29
  let es := edges d x
  have hE : es.length≤ d.next := edges_length d x
  have hvalid : d.Valid := heq.symm ▸ build_valid _
  have hn := edge_words_nodup d hvalid x
  have hne : es≠[] := by
    obtain ⟨e,he⟩ := first_present x y z ⟨0,hA⟩
    have he' : lookup d.root (CleanCircularMatcher.readWord (x ⟨0,hA⟩))=some e := by rwa [heq]
    have hm := (edges_mem d hvalid x _ e).mpr ⟨⟨⟨0,hA⟩,rfl⟩,he'⟩
    intro hnil
    change _∈es at hm
    rw [hnil] at hm
    simp at hm
  have hmul : 16*(L-1)*es.length≤16*(L-1)*d.next := Nat.mul_le_mul_left _ hE
  obtain ⟨t,out,k,ht,hk,hal,hal',hta,hto,hti,ht16,ht20,ht21,ht28,ht24,htf,htb⟩ :=
    CleanRAMGraphWithAdjacency.graph_runs v (base+4*d.next) lo hi es hv24 hv28 hv29
      hve hne hn hL (by omega) (by omega)
  have hk' : k ≤ (268*(L-1)+648)*(edges d x).length+297 := hk
  exact ⟨t,out,1+1+(1+j+k),Runs.seq (Runs.prim _ _) (Runs.seq hv ht),by omega,
    hta,hto,hti,ht16,ht20,ht21,ht28,ht24,
    fun p hp=> (htf p (Or.inl (by omega))).trans (hvf p (Or.inl hp)),htb.trans hvb,by omega,by omega⟩

#print axioms preprocess_runs
end AssemblyP1.CleanRAMGraphPreprocess
