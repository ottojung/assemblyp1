import AssemblyP1.CleanRAMEulerRun
import AssemblyP1.CleanRAMEulerSpell

/-! Concrete weighted Euler reconstruction and spelling, for a positive
balanced connected graph. The source checker is proved true, so the
operational program need not repeat its pass. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerRealize
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerState CleanRAMEulerInit CleanRAMEulerSymbol CleanStackEuler
open CleanDenseSpelling CleanStackSpelling ResearchQuestions PopulationReduction
open CleanRAMCopy (Outside)
open CleanRAMOutput (OutputAt)
variable {w K E L : ℕ}

def code : Code := .seq CleanRAMEulerRun.code CleanRAMEulerSpell.code

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem realize_output (g : EGraph K E) (word : Fin E → DNARead L)
    (hE : 0<E) (hL : 0<L) (ht : 0<total g)
    (hck : checkTour g (denseTour g hE) (g.tail ⟨0,hE⟩)=true) :
    Array.ofFn (realizeDense g word).sym =
      ((denseTour g hE).map (fun e=>word e ⟨0,hL⟩)).toArray := by
  unfold realizeDense
  rw [dite_eq_left hE]
  dsimp only
  rw [ite_eq_left hck]
  have hlen := checkTour_length g _ _ hck
  have hp : 0<((denseTour g hE).map word).length := by simpa [hlen] using ht
  unfold spell
  rw [dite_eq_left hL,dite_eq_left hp]
  unfold spellNonempty firstSymbols
  simp only [List.map_map]
  apply Array.ext
  · simp
  · intro i hi hj
    simp [Function.comp_def]

set_option maxHeartbeats 1600000 in
theorem realize_runs (g : EGraph K E) (s : State w) (row edge vs arc hi dst : ℕ)
    (word : Fin E → DNARead L)
    (hr : row+5*K≤edge) (he : edge+3*E≤vs) (hE : 0<E)
    (hrow : regVal s 18=row) (hedge : regVal s 16=edge)
    (hvs : regVal s 11=vs) (hh : regVal s 27=total g)
    (h20 : regVal s 20=arc) (h21 : regVal s 21=dst)
    (hf : Fits (layout row edge vs K E (total g) hr he) w)
    (hK : K<2^w) (hEf : E<2^w) (hw : 7<2^w)
    (hdeg : ∀ v,(g.adj v).length≤4)
    (hfixed : FixedAt s (layout row edge vs K E (total g) hr he) g)
    (hrem : CleanRAMEulerRead.RemAt s edge g.mult)
    (htail : s.mem (encode w edge)=encode w (g.tail ⟨0,hE⟩).val)
    (hpos : ∀ e,0<g.mult e) (ht : 0<total g)
    (hbal : CircBalanced g.tail g.head g.mult)
    (hconn : WeakConn g.tail g.head Finset.univ)
    (hL : 0<L) (hsym : SymbolsAt s arc hi (fun e=>word e ⟨0,hL⟩))
    (ha : arc+7*E≤edge) (hhi : hi≤edge)
    (hd : (layout row edge vs K E (total g) hr he).out+total g≤dst)
    (hdw : dst+total g<2^w) :
    ∃ t k,Runs code s t k ∧ k≤434*total g+228 ∧
      OutputAt t dst (Array.ofFn (realizeDense g word).sym) ∧
      regVal t 21=dst+total g ∧
      (∀ x : Word w,x.val<edge → t.mem x=s.mem x) ∧
      (∀ x : Word w,dst+total g≤x.val → t.mem x=s.mem x) ∧
      t.bits=s.bits := by
  let l := layout row edge vs K E (total g) hr he
  change l.out+total g≤dst at hd
  obtain ⟨u,j,hu,hj,hu15,hu17,hustack,hlen,hck,hframe,hub⟩ :=
    CleanRAMEulerRun.tour_runs g s row edge vs hr he hE hrow hedge hvs hh hf hK hEf hdeg
      hfixed hrem htail hpos hbal hconn
  have hword : l.out+total g+1<2^w := hf
  have hlow : edge≤l.out := by
    change edge≤vs+total g+1+total g
    omega
  have hu20 : regVal u 20=arc :=
    (congrArg Fin.val (run_frame hu (by decide : preserves 20 CleanRAMEulerRun.code))).trans h20
  have hu21 : regVal u 21=dst :=
    (congrArg Fin.val (run_frame hu (by decide : preserves 21 CleanRAMEulerRun.code))).trans h21
  have husym : SymbolsAt u arc hi (fun e=>word e ⟨0,hL⟩) := by
    intro e
    have hei := e.isLt
    obtain ⟨p,hp,hptr,hread⟩ := hsym e
    refine ⟨p,hp,?_,?_⟩
    · rw [hframe _ (Or.inl ?_)]
      · exact hptr
      · change (encode w (arc+7*e.val)).val<edge
        rw [encode_exact _ _ (by omega)]
        omega
    · rw [hframe _ (Or.inl ?_)]
      · exact hread
      · change (encode w p).val<edge
        rw [encode_exact _ _ (by omega)]
        omega
  obtain ⟨t,k,htRun,hk,htout,_,ht21,htf,htb⟩ :=
    CleanRAMEulerSpell.spell_runs u arc hi l.out dst (fun e=>word e ⟨0,hL⟩) (denseTour g hE)
      hu15 (hu17.trans hlen.symm) hu20 hu21 hustack husym
      (by rw [hlen]; omega) (by rw [hlen]; exact hdw)
      (by omega) (by omega) (by rw [hlen]; exact hd) hEf hw
  refine ⟨t,1+j+k,Runs.seq hu htRun,?_,?_,by simpa [hlen] using ht21,?_,?_,htb.trans hub⟩
  · rw [hlen] at hk
    omega
  · rw [realize_output g word hE hL ht hck]
    exact CleanRAMEulerSpell.output_of_list t dst _ htout
  · intro x hx
    rw [htf x (Or.inl (by omega)),hframe x (Or.inl hx)]
  · intro x hx
    rw [htf x (Or.inr (by rw [hlen]; exact hx))]
    apply hframe
    right
    change l.out+total g≤x.val
    omega

theorem realize_preserves31 : preserves 31 code :=
  ⟨CleanRAMEulerRun.preserves31,CleanRAMEulerSpell.spell_preserves31⟩

#print axioms realize_runs
end AssemblyP1.CleanRAMEulerRealize
