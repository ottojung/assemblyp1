import AssemblyP1.CleanRAMGraphAnySeed

/-! Shared graph tables and the branch flag, with the actual
controller registers retained for the representative scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphTableReady
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphJunction (JunctionAt)
open CleanRAMGraphSeedSucc (TablesAt)
open CleanRAMGraphAnySeed
open CleanRAMReachNeighborRead CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .seq CleanRAMGraphTables.code CleanRAMGraphAnySeed.code

theorem any_preserves (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,31]) :
    preserves r CleanRAMGraphAnySeed.code := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [CleanRAMGraphAnySeed.code,CleanRAMGraphAnySeed.setup,loopCode,CleanRAMGraphAnySeed.body,
      CleanRAMGraphAnySeed.advance,block,preserves,preservesInstr,Arith.instr]

set_option maxHeartbeats 1200000 in
theorem ready_runs (s : State w) (arc out inc : ℕ) (a : Array (Arc L K))
    (h16 : regVal s 16=arc) (h24 : regVal s 24=out)
    (h20 : regVal s 20=inc) (h21 : regVal s 21=K) (h28 : regVal s 28=a.size)
    (h5 : EndpointsAt s arc 5 (tailAt a)) (h6 : EndpointsAt s arc 6 (headAt a))
    (ho : RowsAt s out (rows (tailAt a))) (hi : RowsAt s inc (rows (headAt a)))
    (hod : ∀ v : Fin K,(row (rows (tailAt a)) v).length ≤ 4)
    (hid : ∀ v : Fin K,(row (rows (headAt a)) v).length ≤ 4)
    (ha : arc+7*a.size≤ out) (hs : out+5*(K+1)≤ inc)
    (hf : inc+5*(K+1)+K+2*a.size+1<2^w) :
    let base := inc+5*(K+1)
    ∃ t k,Runs code s t k ∧ k≤34*K+91*a.size+43 ∧
      JunctionAt t base a ∧ TablesAt t (base+K) a ∧
      regVal t 30=boolWord (hasSeed a (sharedTables a).seed) ∧
      regVal t 17=base ∧ regVal t 19=base+K+2*a.size ∧
      (∀ r∈[(16 : Reg),20,21,24,28,29,31],regVal t r=regVal s r) ∧
      (∀ p,Outside p base (K+2*a.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let base := inc+5*(K+1)
  obtain ⟨u,j,hu,hj,huj,hut,hu17,hu19,hureg,huf,hub⟩ :=
    CleanRAMGraphTables.tables_runs s arc out inc a h16 h24 h20 h21 h28 h5 h6 ho hi hod hid ha hs hf
  obtain ⟨t,k,ht,hk,ht30,htm,htb⟩ :=
    any_runs u base a hu17 ((hureg 21 (by decide)).trans h21) ((hureg 28 (by decide)).trans h28) hut hf
  have hreg (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,31]) : regVal t r=regVal u r :=
    congrArg Fin.val (run_frame ht (any_preserves r hr))
  refine ⟨t,1+j+k,Runs.seq hu ht,by omega,?_,?_,ht30,
    (hreg 17 (by decide)).trans hu17,(hreg 19 (by decide)).trans hu19,?_,?_,htb.trans hub⟩
  · intro v
    rw [htm]
    exact huj v
  · intro i
    unfold CleanRAMGraphSeedSuccStore.RowAt
    rw [htm]
    exact hut i
  · intro r hr
    have h1 : r∈[(16 : Reg),17,19,20,21,24,28,29,31] := by simp at hr ⊢; tauto
    have h2 : r∈[(16 : Reg),20,21,24,28,29,30,31] := by simp at hr ⊢; tauto
    exact (hreg r h1).trans (hureg r h2)
  · intro p hp
    rw [htm,huf p hp]

#print axioms ready_runs
end AssemblyP1.CleanRAMGraphTableReady
