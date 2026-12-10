import AssemblyP1.CleanRAMGraphSeedSuccLoop

/-! Complete materialization of the source shared edge tables.
The output base is the actual end of the junction-word array. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSeedSucc
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMGraphJunction CleanRAMGraphSeedSuccStore CleanRAMGraphSeedSuccBody CleanRAMGraphSeedSuccLoop
open CleanRAMReachNeighborRead CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def TablesAt (s : State w) (dst : ℕ) (a : Array (Arc L K)) : Prop :=
  ∀ i : Fin a.size, CleanRAMGraphSeedSuccStore.RowAt s (dst+2*i.val)
    ((sharedTables a).seed.getD i.val false) ((sharedTables a).succ.getD i.val none)

def setup : List Instr := [.mov 27 16,.mov 26 28]
def code : Code := .seq (block setup) CleanRAMGraphSeedSuccLoop.code

theorem table_runs (s : State w) (arc out base : ℕ) (a : Array (Arc L K))
    (h16 : regVal s 16=arc) (h24 : regVal s 24=out) (h17 : regVal s 17=base)
    (h19 : regVal s 19=base+K) (h28 : regVal s 28=a.size)
    (h5 : EndpointsAt s arc 5 (tailAt a)) (h6 : EndpointsAt s arc 6 (headAt a))
    (hj : JunctionAt s base a) (ho : RowsAt s out (rows (tailAt a)))
    (hod : ∀ v : Fin K,(row (rows (tailAt a)) v).length ≤ 4)
    (hsrc : arc+7*a.size≤ base) (hout : out+5*(K+1)≤ base)
    (hf : base+K+2*a.size+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤73*a.size+7 ∧ TablesAt t (base+K) a ∧
      regVal t 19=base+K+2*a.size ∧ regVal t 17=base ∧ regVal t 24=out ∧
      (∀ p,Outside p (base+K) (2*a.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 5 := block_runs _ _
  have hur : CleanRAMGraphSeedSuccStore.Ready u arc (base+K) a.size :=
    ⟨h16,h19,h28⟩
  let xs := List.finRange a.size
  have hp := CleanRAMReachCheckLoop.pairs_of_ends u arc (tailAt a) (headAt a) h5 h6
  obtain ⟨t,k,ht,hk,htr,htd,ht17,ht24,htf,htb⟩ :=
    CleanRAMGraphSeedSuccLoop.loop_runs u arc (base+K) out base a xs
      (by simpa [xs] using hur) h17 h24 hp hj ho hod
      (by simp [xs]; omega) (by omega) le_rfl (by simpa [xs] using hf) (by omega)
  refine ⟨t,1+5+k,Runs.seq hu ht,?_,?_,?_,ht17,ht24,?_,htb⟩
  · simp [xs] at hk
    omega
  · intro i
    let ps := xs.map fun i=>(seedValue a i,succValue a i)
    have hh := records_get t (base+K) ps htd i.val (by simp [ps,xs])
    simp only [ps,xs,List.getElem_map,List.getElem_finRange] at hh
    rw [seed_eq,succ_eq]
    exact hh
  · simpa [xs] using htr.dest
  · intro p hp'
    exact htf p (by simpa [xs] using hp')

#print axioms table_runs
end AssemblyP1.CleanRAMGraphSeedSucc
