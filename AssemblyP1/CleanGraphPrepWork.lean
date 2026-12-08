import AssemblyP1.CleanArrayPropagation
import AssemblyP1.CleanIndexedOverwrite
import AssemblyP1.CleanCircularMatcher

/-! Table, payload, and fallback pass bounds for concrete graph preparation (#506).

Scope: the actual array passes that build the degree, junction, first-arc,
successor, and seed tables; the payload allocation plus per-arc updates; and
the fallback lexicographic scan. All counts are explicit iteration, cell, or
comparison budgets in `K` (vertices), `E = arcs.size`, `L` (read length),
and `capacity`. They mirror the selection definitions
(`outDegArr`/`inDegArr` folds, `isJuncArr`/`succArr`/`isSeedArr` `ofFn`s,
`firstArr` folds, `capacity`/`payloadRecords`/`collect`, `fallbackIdx`).

Explicitly excluded and NOT duplicated here:
* the representative write counter (`E` writes) and the chain/outer-loop
  visits including stops (`3E`) — proved in selection by
  `CleanGraphAssignmentCost` / `CleanGraphAssignmentVisits`;
* the representative outer-fold visits themselves;
* any end-to-end wall-clock claim. Abstract budgets are not runtime.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphPrepWork

open AssemblyP1.CleanArrayPropagation
open AssemblyP1.CleanObservedGraph
open AssemblyP1.CleanIndexedOverwrite
open AssemblyP1.CleanCircularMatcher

variable {L K : ℕ}
variable (arcs : Array (Arc L K))

/-! ## Degree, junction, first-arc, successor, and seed passes -/

/-- One visit per arc: the `outDegArr` fold iterates `finRange arcs.size`. -/
def degOutVisits : ℕ := (List.finRange arcs.size).length

theorem degOutVisits_eq : degOutVisits arcs = arcs.size := by
  simp [degOutVisits]

/-- One visit per arc: the `inDegArr` fold iterates `finRange arcs.size`. -/
def degInVisits : ℕ := (List.finRange arcs.size).length

theorem degInVisits_eq : degInVisits arcs = arcs.size := by
  simp [degInVisits]

/-- One visit per vertex: `isJuncArr` is `ofFn` over `Fin K`. -/
def juncVisits (_arcs : Array (Arc L K)) : ℕ := K

theorem juncVisits_eq : juncVisits (K := K) arcs = K := rfl

/-- One visit per arc: the `firstOutArr` fold iterates `finRange arcs.size`. -/
def firstOutVisits : ℕ := (List.finRange arcs.size).length

theorem firstOutVisits_eq : firstOutVisits arcs = arcs.size := by
  simp [firstOutVisits]

/-- One visit per arc: the `firstInArr` fold iterates `finRange arcs.size`. -/
def firstInVisits : ℕ := (List.finRange arcs.size).length

theorem firstInVisits_eq : firstInVisits arcs = arcs.size := by
  simp [firstInVisits]

/-- One evaluation per arc: `succArr` is `ofFn` over `Fin arcs.size`. -/
def succVisits : ℕ := (List.finRange arcs.size).length

theorem succVisits_eq : succVisits arcs = arcs.size := by
  simp [succVisits]

/-- One evaluation per arc: `isSeedArr` is `ofFn` over `Fin arcs.size`. -/
def seedVisits : ℕ := (List.finRange arcs.size).length

theorem seedVisits_eq : seedVisits arcs = arcs.size := by
  simp [seedVisits]

/-- Total pass visits for all table-building traversals. -/
def tablePassVisits : ℕ :=
  degOutVisits arcs + degInVisits arcs + firstOutVisits arcs
    + firstInVisits arcs + juncVisits arcs + succVisits arcs + seedVisits arcs

/-- Exact table-pass visit count: six arc sweeps and one vertex sweep. -/
theorem tablePassVisits_eq :
    tablePassVisits arcs = 6 * arcs.size + K := by
  unfold tablePassVisits
  rw [degOutVisits_eq, degInVisits_eq, firstOutVisits_eq, firstInVisits_eq,
    juncVisits_eq, succVisits_eq, seedVisits_eq]
  omega

/-- Allocated cells for the two degree seeds (`replicate K 0` twice). -/
def degAlloc (_arcs : Array (Arc L K)) : ℕ := 2 * K

/-- Allocated cells for the two first-arc seeds (`replicate K none` twice). -/
def firstAlloc (_arcs : Array (Arc L K)) : ℕ := 2 * K

theorem tableAlloc_eq : degAlloc (K := K) arcs + firstAlloc (K := K) arcs = 4 * K := by
  simp [degAlloc, firstAlloc]
  omega

/-! ## Payload allocation and per-arc updates (mirrors selection) -/

/-- Maximum actually present ID plus one; same fold as selection `capacity`. -/
def payCap : ℕ :=
  (arcs.toList.map (fun e => e.entry.id + 1)).foldl max 0

/-- One record per arc; same shape as selection `payloadRecords`. -/
def payRecords (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) :
    List (ℕ × (ℕ × Bool)) :=
  (List.finRange arcs.size).map fun i =>
    ((arcs[i.val]'i.isLt).entry.id, (rep i, flag i))

theorem payRecords_length (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) :
    (payRecords arcs rep flag).length = arcs.size := by
  simp [payRecords]

/-- Update visits for the payload fold: one `update` per record. -/
def payUpdateVisits (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) : ℕ :=
  (payRecords arcs rep flag).length

theorem payUpdateVisits_eq (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) :
    payUpdateVisits arcs rep flag = arcs.size := by
  simp [payUpdateVisits, payRecords_length]

/-- Allocated cells for the payload table (`replicate capacity none`). -/
theorem payAlloc_size (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) :
    (collect (payCap arcs) (payRecords arcs rep flag)).size = payCap arcs := by
  simp

/-! ## Fallback lexicographic scan -/

/-- Fold steps of the `fallbackIdx` scan: one per arc. -/
def fbSteps : ℕ := (List.finRange arcs.size).length

theorem fbSteps_eq : fbSteps arcs = arcs.size := by
  simp [fbSteps]

/-- Each compared word has exactly `L` letters. -/
theorem wordLength_eq (i : Fin arcs.size) :
    (readWord (wordAt arcs i)).length = L := by
  simp [readWord]

/-- Letter-comparison budget for the fallback scan: `E` steps of at most
`L` letter comparisons each. -/
def fbLetterBudget : ℕ := arcs.size * L

theorem fbLetterBudget_eq : fbLetterBudget (L := L) arcs = arcs.size * L := rfl

/-! ## Combined explicit bound -/

/-- Exact sum of the table, payload, and fallback pass budgets. -/
def prepPartsWork (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) : ℕ :=
  tablePassVisits arcs + (degAlloc arcs + firstAlloc arcs)
    + payCap arcs + payUpdateVisits arcs rep flag + fbLetterBudget arcs

theorem prepPartsWork_eq (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool) :
    prepPartsWork arcs rep flag
      = 6 * arcs.size + K + 4 * K + payCap arcs + arcs.size + arcs.size * L := by
  unfold prepPartsWork
  rw [tablePassVisits_eq, tableAlloc_eq, payUpdateVisits_eq, fbLetterBudget_eq]

/-- Simplified form: `O(K + E * L + capacity)` with explicit constants,
valid for nonempty reads. No representative visits are included. -/
theorem prepPartsWork_le (rep : Fin arcs.size → ℕ) (flag : Fin arcs.size → Bool)
    (hL : 1 ≤ L) :
    prepPartsWork arcs rep flag ≤ 5 * K + payCap arcs + 8 * (arcs.size * L) := by
  rw [prepPartsWork_eq]
  have hE : arcs.size ≤ arcs.size * L := by
    calc arcs.size = arcs.size * 1 := by omega
      _ ≤ arcs.size * L := Nat.mul_le_mul_left _ hL
  omega

end AssemblyP1.CleanGraphPrepWork
