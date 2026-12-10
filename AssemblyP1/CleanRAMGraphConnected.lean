import AssemblyP1.CleanRAMConnectivity

/-! Complete graph preparation and connectivity guard. All graph data
are preserved by the reachability scratch writes. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphConnected
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphCompactLoop CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanRAMDictionaryBlock (DictAt)
open CleanRAMReachMarks (boolWord)
open CleanObservedIndex CleanObservedGraph CleanVertexIndex CleanFixedTrie CleanReadDictionary
open CleanRAMPlacement ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def code : Code := .seq CleanRAMGraphPreprocess.code CleanRAMConnectivity.code

theorem rows_before {E K : ℕ} (s t : State w) (base lo len : ℕ) (f : Fin E → Fin K)
    (h : RowsAt s base (rows f)) (hd : ∀ v : Fin K,(row (rows f) v).length ≤ 4)
    (hsep : base+5*(K+1)≤ lo) (hfit : lo<2^w)
    (hf : ∀ p,Outside p lo len → t.mem p=s.mem p) :
    RowsAt t base (rows f) := by
  intro i hi
  have hi' : i< K+1 := by simpa only [rows_size] using hi
  have hlen : ((rows f)[i]).length ≤ 4 := by
    have hh := CleanRAMAdjacencySource.source_bounded f hd i (by simp; omega)
    change ((rows f)[i]!).length ≤ 4 at hh
    rwa [getElem!_pos (rows f) i hi] at hh
  apply row_frame s t _ _ (h i hi) hlen
  intro j hj
  apply hf
  left
  rw [encode_exact _ _ (by omega)]
  omega

set_option maxHeartbeats 1000000 in
theorem connected_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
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
    ∃ t out k,Runs code s t k ∧
      k≤(13*L+93)*A+119*d.next+(268*(L-1)+6562)*es.length+765 ∧
      regVal t 29=boolWord (CleanObservedConnectivity.connectedArcs (arcList es)) ∧
      ArcListAt t lo hi out (arcList es) ∧
      RowsAt t (out+7*es.length) (rows (fun i : Fin a.size=>a[i].tail)) ∧
      RowsAt t (out+7*es.length+5*(K+1)) (rows (fun i : Fin a.size=>a[i].head)) ∧
      regVal t 16=out ∧ regVal t 20=out+7*es.length+5*(K+1) ∧ regVal t 21=K ∧
      regVal t 28=es.length ∧ regVal t 24=out+7*es.length ∧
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
  obtain ⟨u,out,j,hrun,hj,hua,huo,hui,hu16,hu20,hu21,hu28,hu24,huf,hub,hout,hout'⟩ :=
    CleanRAMGraphPreprocess.preprocess_runs s root ptr base lo hi alloc x y z S d heq hr hK hL hA
      hlo hhi hinput halloc (by omega) hd hu
  let ob := out+7*es.length
  let ib := ob+5*(K+1)
  let marks := ib+5*(K+1)
  have hcap : marks+9*K+2<2^w := by dsimp [marks,ib,ob,K,es] at *; omega
  obtain ⟨t,k,ht,hk,ht29,ht16,ht20,ht24,ht21,ht28,htf,htb⟩ :=
    CleanRAMConnectivity.observed_runs u out ob ib lo hi es hua huo hui
      ⟨hu16,hu24,hu20,hu21,hu28⟩ hne hn (by omega) le_rfl le_rfl hcap
  have houtdeg (v : Fin K) : (row (rows (fun i : Fin a.size=>a[i].tail)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨L-1,by omega⟩)
      (CleanObservedConnectivity.tail_letter_inj es hn (by omega))
  have hincdeg (v : Fin K) : (row (rows (fun i : Fin a.size=>a[i].head)) v).length ≤ 4 :=
    row_length_le_four _ v (fun i=>a[i].word ⟨0,by omega⟩)
      (CleanObservedConnectivity.head_letter_inj es hn (by omega))
  have hta := CleanRAMAdjacencyInit.arcs_before u t lo hi out marks (9*K+1) (arcList es)
    hua (by rw [arcList_length]; dsimp [marks,ib,ob]; omega)
    (by dsimp [marks,ib,ob]; omega) (by omega) htf
  have hto := rows_before u t ob marks (9*K+1) (fun i : Fin a.size=>a[i].tail)
    huo houtdeg (by dsimp [marks,ib]; omega) (by omega) htf
  have hti := rows_before u t ib marks (9*K+1) (fun i : Fin a.size=>a[i].head)
    hui hincdeg le_rfl (by omega) htf
  refine ⟨t,out,1+j+k,Runs.seq hrun ht,?_,ht29,hta,hto,hti,ht16,ht20,ht21,ht28,ht24,
    ?_,htb.trans hub,hout,hout'⟩
  · change j≤(13*L+93)*A+119*d.next+(268*(L-1)+648)*es.length+339 at hj
    change 1+j+k ≤ (13*L+93)*A+119*d.next+(268*(L-1)+6562)*es.length+765
    have hsum : (268*(L-1)+648)*es.length+5914*es.length=(268*(L-1)+6562)*es.length := by ring
    omega
  · intro p hp
    exact (htf p (Or.inl (by dsimp [marks,ib,ob]; omega))).trans (huf p hp)

#print axioms connected_runs
end AssemblyP1.CleanRAMGraphConnected
