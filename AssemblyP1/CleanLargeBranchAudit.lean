import AssemblyP1.CleanLargeScore
import AssemblyP1.CleanLargeLengthSelection
import AssemblyP1.CleanLinearRuntime

/-!
# Large-branch audit: height loop versus `largeCost` (issue #506, clean model)

Clean model only. `CleanLinearRuntime.largeCost` charges the large generator
`8 * hmax * (Ecard + logN)` under the work guard. This module checks the
shape of that charge against the executable scan:

* `bestLength` scans `List.range (hmax+1)`, i.e. `hmax+1` heights, not `hmax`;
  so the model is short by one height's worth `8 * (Ecard + logN)` whenever
  that quantity is positive;
* each height builds the count vector over the actual arc list, whose length
  is `Ecard` on a nodup sample; the holdout pair list has exactly that length
  and the representative pair list at most that length.

What is *not* discharged here: the per-arc constant `8`. It is an accounting
choice for `evaluateLength` (vector, validate, representative pairs, minimum
and pair checks, sparse score), not an operation count of those functions.
The one-height shortfall and the per-height arc counts are the precise parts
that can be checked now.

No noise model, no manuscript.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLargeBranchAudit

open AssemblyP1.CleanLinearRuntime
open AssemblyP1.CleanLargeLengthSelection
open AssemblyP1.CleanLargeCountVector
open AssemblyP1.CleanLargeScore
open AssemblyP1.CleanObservedGraph
open AssemblyP1.CleanFixedTrie
open AssemblyP1.CleanVertexIndex
open SourceFaithfulIs ResearchQuestions

variable {L K a : ℕ}

/-! ## Height loop -/

/-- `bestLength` evaluates exactly `hmax+1` heights. -/
theorem heights_length (hmax : ℕ) : (List.range (hmax + 1)).length = hmax + 1 := by
  simp

theorem largeCost_eq (hmax Ecard logN : ℕ) :
    largeCost hmax Ecard logN = 8 * hmax * (Ecard + logN) := by
  unfold largeCost
  ring

/-- One extra height is exactly the missing term. -/
theorem largeCost_succ_height (hmax Ecard logN : ℕ) :
    8 * (hmax + 1) * (Ecard + logN) = largeCost hmax Ecard logN + 8 * (Ecard + logN) := by
  rw [largeCost_eq]
  ring

/-- The charged `hmax` heights are strictly fewer than the `hmax+1` heights
actually scanned when the per-height parameter is positive. -/
theorem largeCost_lt_height_scan (hmax Ecard logN : ℕ) (hpos : 0 < Ecard + logN) :
    largeCost hmax Ecard logN < 8 * (hmax + 1) * (Ecard + logN) := by
  rw [largeCost_succ_height]
  omega

/-! ## Per-height arc scans -/

/-- The count vector of one height has one entry per actual arc. -/
theorem vector_arcList_length (n h : ℕ) (es : List (DNARead L × Entry))
    (observed : Arc L (vertexDictionary es).next → ℕ) :
    (vector n h (arcList es) observed).length = es.length := by
  rw [vector_length, arcList_length]

/-- On a nodup sample that length is exactly the `Ecard` used by the work
guard, i.e. the guard charges the real per-height arc scan. -/
theorem vector_arcList_length_card (n h : ℕ) (es : List (DNARead L × Entry))
    (observed : Arc L (vertexDictionary es).next → ℕ)
    (hnd : (es.map Prod.fst).Nodup) :
    (vector n h (arcList es) observed).length = (es.map Prod.fst).toFinset.card := by
  rw [vector_arcList_length]
  have h := List.toFinset_card_of_nodup hnd
  rw [List.length_map] at h
  omega

/-- The holdout pair scan has one pair per arc, with no filtering. -/
theorem holdoutPairs_length (xs : Weighted L K) : (holdoutPairs xs).length = xs.length := by
  simp [holdoutPairs]

/-- The representative pair scan is no longer than the arc list. -/
theorem repPairs_length_le (isRep : Arc L K → Bool) (xs : Weighted L K) :
    (repPairs isRep xs).length ≤ xs.length := by
  unfold repPairs
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- Combined per-height picture on a nodup sample: vector and holdout scans
are exactly `Ecard` arcs, the representative scan is at most `Ecard`. -/
theorem perHeight_arc_scans (n h : ℕ) (es : List (DNARead L × Entry))
    (observed : Arc L (vertexDictionary es).next → ℕ)
    (isRep : Arc L (vertexDictionary es).next → Bool)
    (hnd : (es.map Prod.fst).Nodup) :
    let xs := vector n h (arcList es) observed
    xs.length = (es.map Prod.fst).toFinset.card ∧
      (holdoutPairs xs).length = (es.map Prod.fst).toFinset.card ∧
      (repPairs isRep xs).length ≤ (es.map Prod.fst).toFinset.card := by
  intro xs
  have hlen := vector_arcList_length_card n h es observed hnd
  have hrep := repPairs_length_le isRep xs
  exact ⟨hlen, by rw [holdoutPairs_length, hlen], by rw [hlen] at hrep; exact hrep⟩

#print axioms heights_length
#print axioms largeCost_succ_height
#print axioms largeCost_lt_height_scan
#print axioms vector_arcList_length_card
#print axioms holdoutPairs_length
#print axioms repPairs_length_le
#print axioms perHeight_arc_scans

end AssemblyP1.CleanLargeBranchAudit
