import AssemblyP1.CleanRAMEulerInit

/-! Complete concrete Euler reconstruction, including the certified tour. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerRun
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerState CleanRAMEulerInit CleanStackEuler CleanDenseSpelling
open CleanRAMReachStack (StackAt)
open CleanRAMEulerRead (RemAt)
open ResearchQuestions SourceFaithfulIs PopulationReduction
variable {w K E : ℕ}

def code : Code := .seq CleanRAMEulerInit.code CleanRAMEulerLoop.code

theorem tour_runs (g : EGraph K E) (s : State w) (row edge vs : ℕ)
    (hr : row+5*K≤edge) (he : edge+3*E≤vs) (hE : 0<E)
    (hrow : regVal s 18=row) (hedge : regVal s 16=edge)
    (hvs : regVal s 11=vs) (hh : regVal s 27=total g)
    (hf : Fits (layout row edge vs K E (total g) hr he) w)
    (hK : K<2^w) (hEf : E<2^w) (hdeg : ∀ v,(g.adj v).length≤4)
    (hfixed : FixedAt s (layout row edge vs K E (total g) hr he) g)
    (hrem : RemAt s edge g.mult)
    (htail : s.mem (encode w edge)=encode w (g.tail ⟨0,hE⟩).val)
    (hpos : ∀ e,0<g.mult e)
    (hbal : CircBalanced g.tail g.head g.mult)
    (hconn : WeakConn g.tail g.head Finset.univ) :
    ∃ t k,Runs code s t k ∧ k≤394*total g+226 ∧
      regVal t 15=(layout row edge vs K E (total g) hr he).out ∧
      regVal t 17=total g ∧
      StackAt t (layout row edge vs K E (total g) hr he).out (denseTour g hE) ∧
      (denseTour g hE).length=total g ∧
      checkTour g (denseTour g hE) (g.tail ⟨0,hE⟩)=true ∧
      Frame (layout row edge vs K E (total g) hr he) s t ∧ t.bits=s.bits := by
  let l := layout row edge vs K E (total g) hr he
  let q := init g (g.tail ⟨0,hE⟩)
  obtain ⟨u,hu,hus,huf,hframe,hub⟩ :=
    init_runs g s row edge vs hr he hE hrow hedge hvs hh hf hK hdeg hfixed hrem htail
  have hc : Conserved g q := init_conserved g _
  have hrel : StackRel g q := init_stackRel g _
  obtain ⟨t,k,ht,hk,hts,_,htframe,htb⟩ :=
    CleanRAMEulerLoop.loop_runs g l (2*total g+1) u q hus huf hc hrel
      (meas_le_total g q hc hrel) hdeg hf hK hEf
  have hcheck : checkTour g (denseTour g hE) (g.tail ⟨0,hE⟩)=true :=
    run_checkTour g hbal Finset.univ (fun e=>⟨fun _=>hpos e,fun _=>Finset.mem_univ e⟩)
      hconn ⟨0,hE⟩ (hpos _)
  have hlen := checkTour_length g _ _ hcheck
  refine ⟨t,1+27+k,Runs.seq hu ht,by omega,hts.bases.outReg,?_,hts.out,hlen,hcheck,
    frame_trans hframe htframe,htb.trans hub⟩
  exact hts.oCount.trans hlen

theorem preserves31 : CleanRAMRegisterFrame.preserves 31 code :=
  ⟨init_preserves31,CleanRAMEulerLoop.loop_preserves31⟩

#print axioms tour_runs
end AssemblyP1.CleanRAMEulerRun
