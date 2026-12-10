import AssemblyP1.CleanRAMAdjacencyBoth

/-! Complete indexed graph and its two source adjacency arrays, with
allocation and counts calculated by the actual controller. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphWithAdjacency
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphCompactLoop CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanVertexIndex CleanFixedTrie
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def code : Code := .seq CleanRAMVertexArcs.code CleanRAMAdjacencyBoth.code

theorem graph_runs (s : State w) (src lo hi : ℕ) (es : List (E L))
    (h24 : regVal s 24=src+5*es.length) (h28 : regVal s 28=es.length) (h29 : regVal s 29=L)
    (hc : EdgeListAt s lo hi src es) (hne : es≠[]) (hn : (es.map Prod.fst).Nodup)
    (hL : 2≤L) (hread : hi≤ src+5*es.length)
    (hf : src+5*es.length+8+16*(L-1)*es.length+7*es.length+10*(2*es.length+1)<2^w) :
    let a := arcArray es
    let K := (vertexDictionary es).next
    let root := src+5*es.length
    ∃ t alloc k,Runs code s t k ∧ k≤(268*(L-1)+648)*es.length+297 ∧
      root+8≤alloc ∧ alloc≤root+8+16*(L-1)*es.length ∧
      ArcListAt t lo hi alloc (arcList es) ∧
      RowsAt t (alloc+7*es.length) (rows (fun i : Fin a.size=>a[i].tail)) ∧
      RowsAt t (alloc+7*es.length+5*(K+1)) (rows (fun i : Fin a.size=>a[i].head)) ∧
      regVal t 16=alloc ∧ regVal t 20=alloc+7*es.length+5*(K+1) ∧
      regVal t 21=K ∧ regVal t 28=es.length ∧ regVal t 24=alloc+7*es.length ∧
      (∀ p,Outside p root (alloc+7*es.length+10*(K+1)-root) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let root := src+5*es.length
  let K := (vertexDictionary es).next
  have hK : K≤2*es.length := vertex_count_bound es
  obtain ⟨u,S,alloc,j,hu,hj,hur,hud,huc,hal,hal',hua,huf,hub,hu18⟩ :=
    CleanRAMVertexArcs.graph_runs s src lo hi es h24 h28 h29 hc hne hL hread (by omega)
  obtain ⟨t,k,ht,hk,hto,hti,hta,ht16,ht20,ht21,ht28,ht24,htf,htb⟩ :=
    CleanRAMAdjacencyBoth.observed_runs u alloc lo hi es hur.allocReg hur.dest hu18 hua hn (by omega)
      (by omega) (by omega)
  refine ⟨t,alloc,1+j+k,Runs.seq hu ht,?_,hal,hal',hta,hto,hti,ht16,ht20,ht21,ht28,ht24,?_,htb.trans hub⟩
  · have he : (268*(L-1)+400)*es.length+248*es.length=(268*(L-1)+648)*es.length := by ring
    omega
  · intro p hp
    rw [htf _ (by unfold Outside at *; omega),huf _ (by unfold Outside at *; omega)]

#print axioms graph_runs
end AssemblyP1.CleanRAMGraphWithAdjacency
