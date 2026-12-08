import AssemblyP1.CleanStackRuntimeWordRam
import AssemblyP1.CleanActualScanBounds
import AssemblyP1.CleanExplicitOutput

/-! Runtime bounds for the realizer on every validated weight vector,
including a negative result of the tour checker. No statistical event or
realizability premise enters the bound. -/
set_option autoImplicit false
namespace AssemblyP1.CleanWinnerRuntime
open CleanStackEuler CleanStackRuntime CleanStackRuntimeWordRam
open CleanWeightedRealizer CleanLargeCountVector CleanDenseSpelling
open CleanObservedGraph CleanVertexIndex CleanLargeScore CleanActualScanBounds
open CleanFixedTrie SourceFaithfulIs ResearchQuestions
variable {m E : ℕ}

theorem run_output_le (g : EGraph m E) (start : Fin m) (fuel : ℕ) :
    (run g (init g start) fuel).outRev.length ≤ CleanStackEuler.total g := by
  have hc := conserved_run g (init g start) (init_conserved g start) fuel
  have hs := sum_conserved g _ hc
  rw [List.length_append] at hs
  omega

/-- The weighted traversal cost needs only the degree bound, not balance,
connectivity or success of the checker. -/
theorem cleanWorkWR_le (g : EGraph m E) (start : Fin m)
    (hdeg : ∀ v,(g.adj v).length≤4) :
    cleanWorkWR g start ≤ m + 10*E + 37*CleanStackEuler.total g + 17 := by
  have hlen := run_output_le g start (2*CleanStackEuler.total g+1)
  have hr := traversal_costWR_le g start hdeg
  unfold cleanWorkWR
  rw [bucketsOps_eq,initRem_ops,totalOps_eq,checkerCostWR_eq,spellCost_eq]
  omega

/-- Include both conversions of the selected list to indexed arrays,
the tour word-map pass, and the final guard. The extra six passes
on each of the input and output lists cover repeated length/sum scans
(including checkTour), range construction, and spelling materialization.
This overcharges spelling
if the checker returns false. -/
def realizeVisits {L K : ℕ} (xs : Weighted L K) : ℕ :=
  let g := graph xs
  8*xs.length+1+
    if hE : 0<xs.length then
      cleanWorkWR g (g.tail ⟨0,hE⟩)+7*(denseTour g hE).length+2
    else 0

theorem realizeVisits_le {L : ℕ} (es : List (DNARead L × Entry))
    (weight : Arc L (vertexDictionary es).next → ℕ)
    (hn : (es.map Prod.fst).Nodup) (hL : 0<L) :
    realizeVisits (ws es weight)≤
      (vertexDictionary es).next+18*(ws es weight).length+
        44*CleanLargeCountVector.total (ws es weight)+20 := by
  unfold realizeVisits
  dsimp only
  split_ifs with hE
  · have hd := ws_degree_le_four es weight hn hL
    have hw := cleanWorkWR_le (graph (ws es weight)) ((graph (ws es weight)).tail ⟨0,hE⟩) hd
    have hl := run_output_le (graph (ws es weight)) ((graph (ws es weight)).tail ⟨0,hE⟩)
      (2*CleanStackEuler.total (graph (ws es weight))+1)
    rw [graph_total] at hw hl
    unfold denseTour
    rw [graph_total]
    omega
  · omega

#print axioms run_output_le
#print axioms cleanWorkWR_le
#print axioms realizeVisits_le
end AssemblyP1.CleanWinnerRuntime
