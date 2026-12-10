import AssemblyP1.CleanRAMEulerWeighted

/-! The reconstruction interface consumes the exact validated weighted
records and original arc pointers, rather than a separately chosen tour. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerWinner
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMEulerWeighted CleanRAMEulerState CleanRAMEulerInit
open CleanRAMEulerSymbol CleanWeightedRealizer CleanLargeCountVector
open CleanBalanceScanRAM CleanStackEuler CleanDenseAdjacency
open CleanRAMAdjacencyRows CleanRAMArcLoop CleanRAMArcStore
open CleanRAMOutput ResearchQuestions PopulationReduction
variable {w L K : ℕ}

theorem original_symbols (s : State w) (lo hi arc : ℕ) (xs : Weighted L K)
    (ha : ArcListAt s lo hi arc (xs.map Prod.fst)) (hL : 0<L) :
    SymbolsAt s arc hi (fun i=>word xs i ⟨0,hL⟩) := by
  intro i
  let j : Fin (xs.map Prod.fst).length := ⟨i.val,by simp⟩
  have hh := arc_at_index s lo hi arc (xs.map Prod.fst) ha j
  have he : (xs.map Prod.fst).get j=(xs.get i).1 := by simp [j,List.get_eq_getElem]
  rw [he] at hh
  obtain ⟨p,_,hp,hptr,_,_,_,hread⟩ := hh.1.1
  refine ⟨p,by omega,hptr,?_⟩
  change s.mem (encode w p)=encode w ((weightedAt xs i).1.word ⟨0,hL⟩).val
  rw [weightedAt_get]
  simpa using hread ⟨0,hL⟩

theorem fixed_of_rows (s : State w) (xs : Weighted L K) (l : Layout K xs.length (CleanStackEuler.total (graph xs)))
    (hr : RowsAt s l.row (rows (graph xs).tail))
    (hm : FlatEdges s l.edge (recordOf xs)) : FixedAt s l (graph xs) := by
  refine ⟨?_,(graph_records s l.edge xs hm).2.1⟩
  intro v
  have hv : v.val<(rows (graph xs).tail).size := by rw [rows_size]; omega
  have h := hr v.val hv
  change RowAt s (l.row+5*v.val) (row (rows (graph xs).tail) v)
  unfold CleanDenseAdjacency.row
  rw [getElem!_pos (rows (graph xs).tail) _ hv]
  exact h

theorem winner_runs (s : State w) (xs : Weighted L K) (h lo hi row edge vs arc dst : ℕ)
    (hv : validate L h K xs=true)
    (hr : row+5*K≤edge) (he : edge+3*xs.length≤vs)
    (hrow : regVal s 18=row) (hedge : regVal s 16=edge)
    (hvs : regVal s 11=vs) (hh : regVal s 27=h)
    (h20 : regVal s 20=arc) (h21 : regVal s 21=dst)
    (hK : K<2^w) (hEf : xs.length<2^w) (hw : 7<2^w)
    (hdeg : ∀ v,((graph xs).adj v).length≤4)
    (hconn : WeakConn (graph xs).tail (graph xs).head Finset.univ)
    (hL : 0<L) (ha : ArcListAt s lo hi arc (xs.map Prod.fst))
    (hm : FlatEdges s edge (recordOf xs))
    (hrows : RowsAt s row (rows (graph xs).tail))
    (haedge : arc+7*xs.length≤edge) (hhi : hi≤edge)
    (hd : vs+3*h+1≤dst) (hdw : dst+h<2^w) :
    ∃ t k,Runs CleanRAMEulerRealize.code s t k ∧ k≤434*h+228 ∧
      OutputAt t dst (Array.ofFn (CleanDenseSpelling.realizeDense (graph xs) (word xs)).sym) ∧
      regVal t 21=dst+h ∧
      (∀ x : Word w,x.val<edge → t.mem x=s.mem x) ∧
      (∀ x : Word w,dst+h≤x.val → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨hE,hpos,htot,hpositive,hbal⟩ := validation xs h hv
  let l := layout row edge vs K xs.length (CleanStackEuler.total (graph xs)) hr he
  have hfit : Fits l w := by
    change vs+CleanStackEuler.total (graph xs)+1+CleanStackEuler.total (graph xs)+
      CleanStackEuler.total (graph xs)+1<2^w
    omega
  have hdst : l.out+CleanStackEuler.total (graph xs)≤dst := by
    change vs+CleanStackEuler.total (graph xs)+1+CleanStackEuler.total (graph xs)+
      CleanStackEuler.total (graph xs)≤dst
    omega
  have hfixed : FixedAt s l (graph xs) := fixed_of_rows s xs l hrows hm
  obtain ⟨htail,_,hrem⟩ := graph_records s edge xs hm
  have htail0 : s.mem (encode w edge)=encode w ((graph xs).tail ⟨0,hE⟩).val := by
    simpa using htail ⟨0,hE⟩
  obtain ⟨t,k,ht,hk,hout,hptr,hlow,hhigh,hbits⟩ :=
    CleanRAMEulerRealize.realize_runs (graph xs) s row edge vs arc hi dst (word xs) hr he hE
      hrow hedge hvs (hh.trans htot.symm) h20 h21 hfit hK hEf hw hdeg hfixed hrem htail0
      hpositive (htot.symm ▸ hpos) hbal hconn hL (original_symbols s lo hi arc xs ha hL)
      haedge hhi hdst (by omega)
  exact ⟨t,k,ht,by omega,hout,by omega,hlow,fun x hx=>hhigh x (by omega),hbits⟩

#print axioms winner_runs
end AssemblyP1.CleanRAMEulerWinner
