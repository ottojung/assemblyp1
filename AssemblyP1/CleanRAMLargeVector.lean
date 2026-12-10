import AssemblyP1.CleanRAMLargeVectorLoop
import AssemblyP1.CleanRAMLargeVectorInit
import AssemblyP1.CleanRAMLargeMinimum

/-! A single materialization at a candidate height. The arithmetic bound
is uniform over all candidate heights up to n, including rejected ones. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeVector
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMLargeCursor CleanRAMLargeVectorInit CleanRAMLargeVectorLoop
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf)
open CleanRAMSparseAccum (FlatMem)
open CleanLargeCountVector CleanLargeScore CleanIntegerArithmetic
variable {L K : ℕ}

def code : Code := .seq CleanRAMLargeVectorInit.code CleanRAMLargeVectorLoop.code

theorem weighted_finRange (a : Array (Arc L K)) (m h : ℕ) (observed : Arc L K → ℕ) :
    weighted a m h observed (List.finRange a.size)=vector m h a.toList observed := by
  unfold weighted vector
  rw [←CleanRAMLargeMinimum.arc_indices a,List.map_map]
  rfl

theorem word_bounds (n L h E m : ℕ) (hL : 2≤L) (hh : h≤n) (hE : E≤n) (hm : m≤n) :
    3<2^width n L ∧ h*E<2^width n L ∧ 2*h*m+m<2^width n L ∧
      2*m<2^width n L ∧ n<2^width n L := by
  have hf := filter_bound_fit n L hL
  rw [Nat.mul_assoc] at hf
  have hhE := Nat.mul_le_mul hh hE
  have hhm := Nat.mul_le_mul hh hm
  have hnN := Nat.mul_le_mul (show n≤n+L by omega) (show n≤n+L by omega)
  have hhm' : 2*h*m≤2*(n*n) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hhm
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 1600000 in
theorem vector_runs (n : ℕ) (s : State (width n L)) (lo hi arc p h : ℕ)
    (a : Array (Arc L K)) (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hL : 2≤L) (hh : h≤n) (hE : a.size≤n) (hK : K≤2^width n L) (hmpos : 0<n/3)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h27 : regVal s 27=capacity a)
    (h28 : regVal s 28=a.size) (h17 : regVal s 17=n/3) (h18 : regVal s 18=h)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (hArc : arc+7*a.size≤edgeBase p (capacity a)) (hInput : hi≤edgeBase p (capacity a))
    (hf : endAddr p (capacity a) a.size<2^width n L)
    (hsecond : ∀ j : Fin a.size,(arcAt a j).entry.second≤n)
    (hthird : ∀ j : Fin a.size,(arcAt a j).entry.third≤n)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j) ≤ n/3) :
    let ys := vector (n/3) h a.toList observed
    let c := initial p (capacity a) a.size
    ∃ t k,Runs code s t k ∧ k≤189*a.size+37 ∧
      Ready t arc p (n/3) h (finish c flag ys) ∧
      FlatEdges t c.edge (recordOf ys) ∧ FlatMem t c.hold (holdoutPairs ys) ∧
      FlatMem t c.rep (repPairs flag ys) ∧
      (∀ x,Outside x c.edge (3*a.size) → Outside x c.hold (2*a.size) →
        Outside x c.rep (2*(repPairs flag ys).length) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let c := initial p (capacity a) a.size
  obtain ⟨hw,hprod,hround,hden,hn⟩ := word_bounds n L h a.size (n/3) hL hh hE (by omega)
  obtain ⟨u,hu,hur,hum,hub⟩ := init_runs s arc p (capacity a) a.size (n/3) h h16 h14 h27 h28 h17 h18 hw hf
  have hua := CleanRAMPayloadCapacity.arcs_mem s u lo hi arc a.toList ha hum
  have hum' : DenseAt u p a observed flag := by intro j; rw [hum]; exact hm j
  have he : c.edge+3*a.size=c.hold := rfl
  have hp : c.hold+2*a.size=c.rep := rfl
  have hfit : c.rep+2*a.size+1<2^width n L := hf
  have hsep : p+2*capacity a+1≤c.edge := le_rfl
  obtain ⟨t,k,ht,hk,htr,hte,hth,htrp,htf,htb⟩ :=
    loop_runs u lo hi arc p (n/3) h c a (List.finRange a.size) observed flag hur
      (by simp [c,initial]) (CleanRAMAdjacencySource.seq_finRange _) hua hum'
      hArc hInput hsep (by simpa using he.le) (by simpa using hp.le) (by simpa using hfit)
      (by simp [c,initial]; omega) (by simp [c,initial]; omega)
      (by simpa [c,initial] using hprod) hK hmpos
      (fun j=>(hsecond j).trans_lt hn) (fun j=>(hthird j).trans_lt hn) hobs hround hden
  rw [weighted_finRange] at htr hte hth htrp htf
  simp only [List.length_finRange] at hk htf
  refine ⟨t,1+35+k,Runs.seq hu ht,by omega,htr,hte,hth,htrp,?_,htb.trans hub⟩
  intro x he' hh' hp'
  rw [htf x he' hh' hp',hum]

theorem vector_preserves (r : Reg) (hr : r∈[(14 : Reg),16,17,18,24,27,28,29]) :
    preserves r code :=
  ⟨init_preserves r hr,CleanRAMLargeVectorBody.fixed_preserves r hr⟩

#print axioms vector_runs
end AssemblyP1.CleanRAMLargeVector
