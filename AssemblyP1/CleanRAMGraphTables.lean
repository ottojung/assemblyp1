import AssemblyP1.CleanRAMGraphSeedSucc

/-! Complete shared junction, seed and successor materialization,
using the allocated connectivity scratch region. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphTables
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphJunction CleanRAMGraphSeedSucc
open CleanRAMReachNeighborRead CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .seq CleanRAMGraphJunction.code CleanRAMGraphSeedSucc.code

theorem junction_preserves (r : Reg) (hr : r∈[(16 : Reg),20,21,24,28,29,30,31]) :
    preserves r CleanRAMGraphJunction.code := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [CleanRAMGraphJunction.code,CleanRAMGraphJunction.setup,CleanRAMGraphJunctionLoop.code,
      CleanRAMGraphJunctionStep.body,CleanRAMGraphJunctionStep.reads,CleanRAMGraphJunctionStep.compareDegrees,
      CleanRAMGraphJunctionStep.advance,block,preserves,preservesInstr,Arith.instr]

theorem table_preserves (r : Reg) (hr : r∈[(16 : Reg),17,20,21,24,28,29,30,31]) :
    preserves r CleanRAMGraphSeedSucc.code := by
  have hflag (off : ℕ) : preserves r (CleanRAMGraphSuccessor.flagCode off) := by
    apply CleanRAMGraphSuccessor.flag_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hsucc : preserves r CleanRAMGraphSuccessor.succCode := by
    apply CleanRAMGraphSuccessor.succ_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstore : preserves r CleanRAMGraphSeedSuccStore.code := by
    apply CleanRAMGraphSeedSuccStore.store_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨?_,?_⟩
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [CleanRAMGraphSeedSucc.setup,block,preserves,preservesInstr]
  · change preserves r (CleanRAMGraphSuccessor.flagCode 5) ∧
      preservesInstr r (.mov 3 22) ∧ preserves r (CleanRAMGraphSuccessor.flagCode 6) ∧
      preserves r CleanRAMGraphSuccessor.succCode ∧ preserves r CleanRAMGraphSeedSuccStore.code
    refine ⟨hflag 5,?_,hflag 6,hsucc,hstore⟩
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [preservesInstr]

set_option maxHeartbeats 1000000 in
theorem tables_runs (s : State w) (arc out inc : ℕ) (a : Array (Arc L K))
    (h16 : regVal s 16=arc) (h24 : regVal s 24=out)
    (h20 : regVal s 20=inc) (h21 : regVal s 21=K) (h28 : regVal s 28=a.size)
    (h5 : EndpointsAt s arc 5 (tailAt a)) (h6 : EndpointsAt s arc 6 (headAt a))
    (ho : RowsAt s out (rows (tailAt a))) (hi : RowsAt s inc (rows (headAt a)))
    (hod : ∀ v : Fin K,(row (rows (tailAt a)) v).length ≤ 4)
    (hid : ∀ v : Fin K,(row (rows (headAt a)) v).length ≤ 4)
    (ha : arc+7*a.size≤ out) (hs : out+5*(K+1)≤ inc)
    (hf : inc+5*(K+1)+K+2*a.size+1<2^w) :
    let base := inc+5*(K+1)
    ∃ t k,Runs code s t k ∧ k≤34*K+73*a.size+31 ∧
      JunctionAt t base a ∧ TablesAt t (base+K) a ∧
      regVal t 17=base ∧ regVal t 19=base+K+2*a.size ∧
      (∀ r∈[(16 : Reg),20,21,24,28,29,30,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p base (K+2*a.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let base := inc+5*(K+1)
  obtain ⟨u,j,hu,hj,huj,hu17,hu19,huf,hub⟩ :=
    junction_runs s out inc a h24 h20 h21 ho hi hod hid hs (by omega)
  have hureg (r : Reg) (hh : r∈[(16 : Reg),20,21,24,28,29,30,31]) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (junction_preserves r hh))
  have hends (off : ℕ) (f : Fin a.size → Fin K) (he : EndpointsAt s arc off f) (hoff : off<7) :
      EndpointsAt u arc off f := by
    intro e
    rw [huf _ (by left; rw [encode_exact _ _ (by have := e.isLt; omega)]; have := e.isLt; omega)]
    exact he e
  have huo := CleanRAMGraphConnected.rows_before s u out base K (tailAt a) ho hod (by omega) (by omega) huf
  obtain ⟨t,k,ht,hk,hts,ht19,ht17,ht24,htf,htb⟩ :=
    table_runs u arc out base a ((hureg 16 (by decide)).trans h16) ((hureg 24 (by decide)).trans h24)
      hu17 hu19 ((hureg 28 (by decide)).trans h28) (hends 5 _ h5 (by decide)) (hends 6 _ h6 (by decide))
      huj huo hod (by omega) (by omega) hf
  have htj := CleanRAMGraphSeedSuccLoop.junction_before u t base (base+K) (2*a.size) a huj le_rfl (by omega) htf
  refine ⟨t,1+j+k,Runs.seq hu ht,by omega,htj,hts,ht17,ht19,?_,?_,htb.trans hub⟩
  · intro r hh
    exact (congrArg Fin.val (run_frame ht (table_preserves r (by simp at hh ⊢; tauto)))).trans (hureg r hh)
  · intro p hp
    rw [htf _ (by unfold Outside at *; omega),huf _ (by unfold Outside at *; omega)]

#print axioms tables_runs
end AssemblyP1.CleanRAMGraphTables
