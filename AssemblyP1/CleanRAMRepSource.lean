import AssemblyP1.CleanRAMRepLoop
import AssemblyP1.CleanNearIndex

/-! The compacted list is exactly junctionIndices, not merely a set of
representatives. Occurrence order and repeated IDs are preserved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepSource
open CleanRAMJunctionSummary CleanRAMJunctionTables CleanRAMRepLoop CleanRAMRepEmit
open CleanLocalJunctions CleanNearIndex ResearchQuestions
variable {G K : ℕ}

theorem collect_map (nodes edges : Fin G → Fin K) (f g : ℕ → Bool) (rs : List (Fin G)) :
    collect f g (rs.map (fun r=>((nodes r).val,(edges r).val))) =
      (rs.filter (fun r=>f (nodes r).val || g (nodes r).val)).map (fun r=>(edges r).val) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,collect,ih,emit,List.filter_cons]
    cases h : (f (nodes r).val || g (nodes r).val) <;> simp

theorem collect_source (D : DNAGenome) (nodes edges : Fin D.len → Fin K) :
    collect (outFlags D nodes edges) (inFlags D nodes edges) (pairs nodes edges)=
      junctionIndices D nodes edges := by
  unfold pairs
  rw [List.ofFn_eq_map,collect_map]
  unfold junctionIndices
  congr 1
  apply List.filter_congr
  intro r _
  rw [out_eq D nodes edges (nodes r),in_eq D nodes edges (nodes r)]

#print axioms collect_source
end AssemblyP1.CleanRAMRepSource
