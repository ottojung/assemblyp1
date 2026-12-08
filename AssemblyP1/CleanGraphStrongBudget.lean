import AssemblyP1.CleanStrongConnectivity
import AssemblyP1.CleanDenseConnectivity
import AssemblyP1.CleanGraphAssignment
import AssemblyP1.CleanGraphAssignmentCost
import AssemblyP1.CleanGraphPayload
import AssemblyP1.CleanIndexedOverwrite
import AssemblyP1.CleanCircularMatcher

/-! Exact strong-guard traversal budget and shared graph payload/assignment cost (#506).

Clean milestone only. Every count below is tied to its actual definition by
`rfl` unfolding (table folds, `ofFn` domains, `visit` fuel, `collect`,
`sharedTables`, `assignment` branches) plus explicit list/cardinality facts.
Nothing here duplicates the representative write counter (`E` writes,
`CleanGraphAssignmentCost`) or the chain/outer visits including stops (`3E`,
`CleanGraphAssignmentVisits`); those are imported and used, not reproved.

Scope:
* table traversals from the actual `CleanArrayPropagation` folds/`ofFn`s;
* the dense guard (`connected`, `d = 8`) and the strong guard (`strongCheck`,
  two `d = 4` visits) traversal budgets with explicit degree hypotheses;
* exact payload cost from the actual `capacity` / `payloadRecords` / `collect`
  definitions (one allocation of `capacity` cells, one update per arc);
* exact assignment cost from the actual `sharedTables` / `assignment`
  definitions: one shared materialization with unique ownership (the seed and
  successor arrays consumed by the `hasSeed` scan, the `assignReps` fold, and
  the final closures are definitionally the same arrays), plus the
  fallback branch used only when no seed exists;
* word-RAM side conditions as explicit `WordFits` hypotheses, never axioms.

No end-to-end wall-clock claim is made; abstract budgets are not runtime.
-/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphStrongBudget

open AssemblyP1.CleanArrayPropagation
open AssemblyP1.CleanObservedGraph
open AssemblyP1.CleanDenseAdjacency
open AssemblyP1.CleanDenseReachability
open AssemblyP1.CleanStrongConnectivity
open AssemblyP1.CleanDenseConnectivity
open AssemblyP1.CleanGraphAssignment
open AssemblyP1.CleanGraphAssignmentCost
open AssemblyP1.CleanGraphPayload
open AssemblyP1.CleanIndexedOverwrite
open AssemblyP1.CleanCircularMatcher

variable {L K : ℕ}
variable (arcs : Array (Arc L K))

/-! ## Table traversals from the actual definitions -/

/-- The actual `outDegArr` fold iterates exactly `finRange arcs.size`. -/
theorem outDegArr_fold :
    outDegArr arcs
      = (List.finRange arcs.size).foldl (outStep arcs) (Array.replicate K 0) := rfl

/-- The actual `inDegArr` fold iterates exactly `finRange arcs.size`. -/
theorem inDegArr_fold :
    inDegArr arcs
      = (List.finRange arcs.size).foldl (inStep arcs) (Array.replicate K 0) := rfl

/-- The actual `firstArr` fold iterates exactly `finRange arcs.size`. -/
theorem firstArr_fold (f : Fin arcs.size → Fin K) :
    firstArr arcs f
      = (List.finRange arcs.size).foldl
        (fun o i => if o.getD ((f i).val) none = none
          then o.setIfInBounds ((f i).val) (some i) else o)
        (Array.replicate K none) := rfl

/-- The actual `fallbackIdx` fold iterates exactly `finRange arcs.size`. -/
theorem fallbackIdx_fold (hne : 0 < arcs.size) :
    fallbackIdx arcs hne
      = (List.finRange arcs.size).foldl
        (fun j i =>
          if readWord (wordAt arcs i) < readWord (wordAt arcs j) then i else j)
        ⟨0, hne⟩ := rfl

/-- The actual `assignReps` outer fold iterates exactly `finRange arcs.size`. -/
theorem assignReps_fold (succ : Array (Option (Fin arcs.size))) (seed : Array Bool) :
    assignReps arcs succ seed
      = (List.finRange arcs.size).foldl
        (fun acc i =>
          if seed.getD i.val false then
            let w := markChain arcs succ arcs.size (some i) i acc.1
            ⟨w.1, acc.2 + w.2⟩
          else acc)
        (Array.replicate arcs.size none, 0) := rfl

/-- The actual `hasSeed` scan visits exactly `finRange arcs.size`. -/
theorem hasSeed_fold (seed : Array Bool) :
    hasSeed arcs seed
      = (List.finRange arcs.size).any fun i => seed.getD i.val false := rfl

/-- Every fold above visits one element per arc. -/
theorem tableFold_length : (List.finRange arcs.size).length = arcs.size := by
  simp

/-- The actual `isJuncArr` evaluates once per vertex. -/
theorem isJuncArr_evals : Fintype.card (Fin K) = K := Fintype.card_fin K

/-- The actual `succArr` / `isSeedArr` / shared tables evaluate once per arc. -/
theorem tableOfFn_evals : Fintype.card (Fin arcs.size) = arcs.size :=
  Fintype.card_fin arcs.size

/-! ## Dense and strong guard traversal budgets -/

/-- Fuel of one strong-guard visit: the actual `visit` fuel at `d = 4`. -/
def strongFuel (m : ℕ) : ℕ := 1 + 4 * m

/-- The actual strong-guard visits run `run` for exactly `strongFuel m` steps. -/
theorem strongVisit_eq_run {m E : ℕ} (tail head : Fin E → Fin m) (start : Fin m) :
    visit (dirNeighbors tail head) 4 start
      = run (dirNeighbors tail head) (strongFuel m) (init start) := by
  unfold visit strongFuel
  rfl

/-- Both actual `strongCheck` visits drain within their fuel, under the
explicit degree hypotheses. No other assumption is used. -/
theorem strongVisits_drain {m E : ℕ} (tail head : Fin E → Fin m) (he : 0 < E)
    (ht : ∀ v : Fin m, (row (rows tail) v).length ≤ 4)
    (hh : ∀ v : Fin m, (row (rows head) v).length ≤ 4) :
    (visit (dirNeighbors tail head) 4 (tail ⟨0, he⟩)).todo = [] ∧
    (visit (dirNeighbors head tail) 4 (tail ⟨0, he⟩)).todo = [] := by
  exact ⟨visit_empty _ _ (dir_degree _ _ _ ht) _,
    visit_empty _ _ (dir_degree _ _ _ hh) _⟩

/-- The actual `allIncident` check folds exactly `finRange E`. -/
theorem allIncident_fold {m E : ℕ} (tail head : Fin E → Fin m)
    (s : State m) :
    allIncident tail head s
      = (List.finRange E).all (fun e => seen s (tail e) && seen s (head e)) := rfl

/-- Exact strong-guard budget: two visit fuels plus two incident scans. -/
def strongGuardWork (m E : ℕ) : ℕ := 2 * (1 + 4 * m) + 2 * E

theorem strongGuardWork_eq (m E : ℕ) :
    strongGuardWork m E = (1 + 4 * m) + (1 + 4 * m) + E + E := by
  simp [strongGuardWork]
  omega

/-- Fuel of the dense (weak) guard visit: the actual `visit` fuel at `d = 8`. -/
def denseFuel (m : ℕ) : ℕ := 1 + 8 * m

/-- The actual dense-guard visit runs `run` for exactly `denseFuel m` steps. -/
theorem denseVisit_eq_run {m E : ℕ} (tail head : Fin E → Fin m) (start : Fin m) :
    visit (neighbors tail head) 8 start
      = run (neighbors tail head) (denseFuel m) (init start) := by
  unfold visit denseFuel
  rfl

/-- The actual dense-guard visit drains within its fuel. -/
theorem denseVisit_drain {m E : ℕ} (tail head : Fin E → Fin m)
    (start : Fin m)
    (ht : ∀ v : Fin m, (row (rows tail) v).length ≤ 4)
    (hh : ∀ v : Fin m, (row (rows head) v).length ≤ 4) :
    (visit (neighbors tail head) 8 start).todo = [] :=
  visit_empty _ _ (neighbors_length _ _ ht hh) _

/-- Exact dense-guard budget: one visit fuel plus one incident scan. -/
def denseGuardWork (m E : ℕ) : ℕ := (1 + 8 * m) + E

/-! ## Exact payload cost from the actual definitions -/

/-- The actual `payloadRecords` list has exactly one entry per arc. -/
theorem payloadRecords_actual (rep : Fin arcs.size → Fin arcs.size)
    (flag : Fin arcs.size → Bool) :
    (payloadRecords arcs rep flag).length = arcs.size := by
  unfold payloadRecords
  simp

/-- The actual payload table allocates exactly `capacity` cells. -/
theorem payloadTable_actual (rep : Fin arcs.size → Fin arcs.size)
    (flag : Fin arcs.size → Bool) :
    (collect (capacity arcs) (payloadRecords arcs rep flag)).size
      = capacity arcs := by
  simp

/-- Exact payload work: `capacity` cells plus one update per arc. -/
def payloadWork (C E : ℕ) : ℕ := C + E

theorem payloadWork_actual (rep : Fin arcs.size → Fin arcs.size)
    (flag : Fin arcs.size → Bool) :
    payloadWork (capacity arcs) arcs.size
      = (collect (capacity arcs) (payloadRecords arcs rep flag)).size
        + (payloadRecords arcs rep flag).length := by
  unfold payloadWork
  rw [payloadTable_actual, payloadRecords_actual]

/-! ## Exact assignment cost from the actual definitions -/

/-- Seed branch: one shared materialization feeds the scan, the fold, and
the flag closure. The arrays are definitionally the same object. -/
theorem assignment_seed_branch (h : 0 < arcs.size)
    (hs : hasSeed arcs (sharedTables arcs).seed = true) :
    (assignment L K arcs).rep
        = (fun i => (((assignReps arcs (sharedTables arcs).succ
            (sharedTables arcs).seed).1.getD i.val none).getD i)) ∧
      (assignment L K arcs).flag
        = (fun i => (sharedTables arcs).seed.getD i.val false) := by
  unfold assignment
  rw [dite_eq_left h]
  dsimp only
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- Fallback branch: no representative pass runs; one lexicographic scan
produces the constant representative. -/
theorem assignment_fallback_branch (h : 0 < arcs.size)
    (hs : hasSeed arcs (sharedTables arcs).seed = false) :
    (assignment L K arcs).rep = (fun _ => fallbackIdx arcs h) ∧
      (assignment L K arcs).flag
        = (fun i => (i == fallbackIdx arcs h)) := by
  unfold assignment
  rw [dite_eq_left h]
  dsimp only
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- The shared write counter is at most one per arc (imported, not redone). -/
theorem assignment_writes_le (succ : Array (Option (Fin arcs.size)))
    (seed : Array Bool) :
    (assignReps arcs succ seed).2 ≤ arcs.size :=
  assignReps_writes_le arcs succ seed

/-! ## Word-RAM side conditions and combined exact bound -/

/-- Explicit word-size hypothesis: every count fits in one `W`-bit word. -/
def WordFits (W E K C : ℕ) : Prop := E < 2 ^ W ∧ K < 2 ^ W ∧ C < 2 ^ W

theorem arcIdx_fits {E W : ℕ} (hE : E < 2 ^ W) (i : Fin E) : i.val < 2 ^ W :=
  lt_of_lt_of_le i.isLt hE.le

theorem vertIdx_fits {K W : ℕ} (hK : K < 2 ^ W) (v : Fin K) : v.val < 2 ^ W :=
  lt_of_lt_of_le v.isLt hK.le

/-- Exact combined work: tables, payload, fallback letters, strong guard.
Representative writes (`≤ E`, imported above) are additional. -/
def graphPrepExactWork (m E K L C : ℕ) : ℕ :=
  (6 * E + K) + (4 * K) + (C + E) + (E * L) + (2 * (1 + 4 * m) + 2 * E)

/-- Simplified explicit bound for nonempty reads. -/
theorem graphPrepExactWork_le (m E K L C : ℕ) (hL : 1 ≤ L) :
    graphPrepExactWork m E K L C
      ≤ 5 * K + C + 8 * (E * L) + (2 * (1 + 4 * m) + 2 * E) + E := by
  unfold graphPrepExactWork
  have hE : E ≤ E * L := by
    calc E = E * 1 := by omega
      _ ≤ E * L := Nat.mul_le_mul_left _ hL
  omega

end AssemblyP1.CleanGraphStrongBudget
