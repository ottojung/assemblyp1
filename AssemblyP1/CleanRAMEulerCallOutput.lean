import AssemblyP1.CleanRAMEulerHandoff

/-! Run the descriptor handoff and the concrete weighted winner reconstruction.
The saved incumbent can be recovered without copying the genome. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerCallOutput
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerHandoff CleanRAMEulerWinner CleanWeightedRealizer
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSelection CleanRAMSpill
open CleanRAMArcLoop CleanRAMAdjacencyRows CleanDenseAdjacency CleanBalanceScanRAM
open CleanLargeCountVector CleanStackEuler CleanRAMOutput PopulationReduction
variable {w L K : ℕ}

def code : Code := .seq CleanRAMEulerHandoff.code
  (.seq CleanRAMEulerRealize.code (restoreCode 11 incRegs))

theorem call_runs (s : State w) (xs : Weighted L K)
    (d n logs lo hi arc p C h : ℕ) (old : Inc)
    (hs : StaticAt s d n L K logs arc p C xs.length)
    (h31 : regVal s 31=d) (h27 : regVal s 27=h)
    (hinc : ValuesAt s d 11 old.words) (hold : old.Fits w)
    (hdesc : d+15≤weightBase p C)
    (hv : validate L h K xs=true)
    (hrow : rowBase arc xs.length+5*K≤weightBase p C)
    (hK : K<2^w) (hEf : xs.length<2^w) (hw : 7<2^w)
    (hdeg : ∀ v,((graph xs).adj v).length≤4)
    (hconn : WeakConn (graph xs).tail (graph xs).head Finset.univ)
    (hL : 0<L) (ha : ArcListAt s lo hi arc (xs.map Prod.fst))
    (hm : FlatEdges s (weightBase p C) (recordOf xs))
    (hrows : RowsAt s (rowBase arc xs.length) (rows (graph xs).tail))
    (hhi : hi≤weightBase p C)
    (hout : outputBase p C xs.length h+h<2^w)
    (hvals : ∀ v∈[arc,p,C,xs.length,n/3],v<2^w) :
    ∃ t k,Runs code s t k ∧ k≤434*h+336 ∧
      incumbent t=old.value ∧ regVal t 31=d ∧ regVal t 21=outputBase p C xs.length h+h ∧
      OutputAt t (outputBase p C xs.length h)
        (Array.ofFn (CleanDenseSpelling.realizeDense (graph xs) (word xs)).sym) ∧
      (∀ x : Word w,x.val<weightBase p C → t.mem x=s.mem x) ∧
      t.bits=s.bits := by
  let edge := weightBase p C
  let row := rowBase arc xs.length
  let vs := vertexBase p C xs.length
  let dst := outputBase p C xs.length h
  have hf : dst+h<2^w := hout
  have hfit : edge<2^w := by
    change p+2*C+1<2^w
    unfold outputBase vertexBase weightBase at hout
    omega
  have hrow' : row+5*K≤edge := hrow
  obtain ⟨u,hu,hu18,hu16,hu11,hu20,hu21,hu27,hu31,hum,hub⟩ :=
    handoff_runs s d n L K logs arc p C xs.length h hs h31 h27
      (by omega) hvals (by change row<2^w; omega) hout hw
  have hua : ArcListAt u lo hi arc (xs.map Prod.fst) := by
    apply CleanRAMFallback.arcs_mem' s u lo hi arc _ ha hum
  have hum' : FlatEdges u edge (recordOf xs) := by
    apply CleanRAMLargeEmit.edges_mem_frame s u edge _ hm
    intro i hi'
    exact congrFun hum _
  have hur : RowsAt u row (rows (graph xs).tail) := by
    intro i hi'
    obtain ⟨hcount,hslots⟩ := hrows i hi'
    refine ⟨?_,?_⟩
    · rw [hum]; exact hcount
    · intro j hj; rw [hum]; exact hslots j hj
  obtain ⟨v,j,hvRun,hj,hvo,hvp,hvf,_,hvb⟩ :=
    winner_runs u xs h lo hi row edge vs arc dst hv hrow' (by rfl)
      hu18 hu16 hu11 hu27 hu20 hu21 hK hEf hw hdeg hconn hL hua hum' hur
      (by change arc+7*xs.length+5*K≤edge at hrow'; omega)
      hhi (by rfl) hf
  have hv31 : regVal v 31=d :=
    (congrArg Fin.val (run_frame hvRun CleanRAMEulerRealize.realize_preserves31)).trans hu31
  have hvi : ValuesAt v d 11 old.words := by
    apply values_before s v d 11 edge _ hinc
    · cases old; simp [Inc.words]; exact hdesc
    · exact hfit
    · intro x hx
      exact (hvf x hx).trans (congrFun hum x)
  obtain ⟨t,ht,htr,htm,htb,htf⟩ :=
    load_runs v d 11 incRegs old.words hv31 (by simp [incRegs]; omega)
      (by decide) (by decide) (by cases old; rfl) hold hvi
  change [regVal t 24,regVal t 25,regVal t 26,regVal t 27]=old.words at htr
  simp only [Inc.words,List.cons.injEq,and_true] at htr
  have htinc : incumbent t=old.value := by
    simp [incumbent,candidateAt,signedAt,Inc.value,htr.1,htr.2.1,htr.2.2.1,htr.2.2.2]
  refine ⟨t,1+73+(1+j+33),Runs.seq hu (Runs.seq hvRun ht),by omega,htinc,
    (htf 31 (by decide) (by decide)).trans hv31,(htf 21 (by decide) (by decide)).trans hvp,?_,?_,htb.trans (hvb.trans hub)⟩
  · intro i; rw [htm]; exact hvo i
  · intro x hx; rw [htm,hvf x hx,hum]

#print axioms call_runs
end AssemblyP1.CleanRAMEulerCallOutput
