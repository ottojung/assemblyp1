import AssemblyP1.CleanLinearRuntime
import AssemblyP1.CleanACRotation
import AssemblyP1.CleanFixedTrie

/-!
# Shared input/table audit for the clean runtime envelope (Milestone 1, #506)

Clean model only. Narrow slice owned by the runtime branch:
input representation, one shared log table, concrete shortcut scan,
and the global word-RAM envelope. Suffix-automaton amortization and
graph-array propagation are owned by the sibling worktrees and are
explicitly **not** claimed here.

* input is `n` reads of length `L`: `n*L` cells plus one row handle per
  read; array indexing is a single word operation;
* the shortcut uses the verified materialized single-pattern matcher
  (`CleanACRotation`): build `≤ L+1` nodes / `2*(L+1)` visits and at most
  `4*L` visits per scanned read — no KMP hypothesis needed on this branch;
* near and large log tables are built **once** for
  `max (3*L/2) hmax`: the single build costs no more than the sum of the
  two abstract budgets already charged in `CleanLinearRuntime`;
* the shared-table main-branch cost is pointwise `≤ costAlong`, so the
  existing `costAlong_le` envelope covers it with no new constant.

No noise model, no manuscript claims.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSharedInputAudit

open CleanLinearRuntime CleanACRotation CleanFixedTrie CleanACStream
open CleanCircularMatcher CleanFullLength
open SourceFaithfulIs ResearchQuestions

variable {L : ℕ }

/-! ## Input representation: `n*L` cells, `O(1)` array access -/

/-- Total read cells for `n` reads of length `L`. -/
def inputCells (n L : ℕ) : ℕ := n * L

/-- Materialization pass: one word write per cell plus one row handle. -/
def inputMaterialize (n L : ℕ) : ℕ := n * L + n

theorem inputMaterialize_le (n L : ℕ) (hL : 1 ≤ L) :
    inputMaterialize n L ≤ 2 * (n * L) := by
  unfold inputMaterialize
  have hn : n ≤ n * L := by
    conv_lhs => rw [← Nat.mul_one n]
    exact Nat.mul_le_mul_left n hL
  omega

theorem inputCells_le_materialize (n L : ℕ) :
    inputCells n L ≤ inputMaterialize n L := by
  unfold inputCells inputMaterialize
  omega

/-- Empty input costs nothing. -/
theorem inputMaterialize_zero (L : ℕ) : inputMaterialize 0 L = 0 := by
  simp [inputMaterialize]

/-! ## Concrete shortcut scan via the verified materialized matcher -/

/-- Build visits for the single anchor record: `2*(L+1)` by
`buildVisits_uniform` with one length-`L` word. -/
theorem anchor_build_visits (u : DNARead L) :
    buildVisits (anchorRecords u) = 2 * (L + 1) := by
  have h := buildVisits_uniform (anchorRecords u) L (anchor_uniform u)
  simpa [anchorRecords] using h

/-- Per-read scan visits through the materialized table: at most `4*L`. -/
theorem perRead_scan_le (hL : 0 < L) (v : DNARead L) :
    scanVisits (circularText (readGenome hL v) L) ≤ 4 * L :=
  scan_work hL v

/-- Whole shortcut pass: one anchor build plus `n` circular scans. -/
def shortcutActual (n L : ℕ) : ℕ := 2 * (L + 1) + n * (4 * L)

theorem shortcutActual_le (n L : ℕ) (hL : 1 ≤ L) :
    shortcutActual n L ≤ 6 * (n * L + L) := by
  unfold shortcutActual
  nlinarith

theorem shortcutActual_zero (L : ℕ) : shortcutActual 0 L = 2 * (L + 1) := by
  simp [shortcutActual]

/-! ## One shared log table instead of two -/

/-- Single shared table budget for `max (3*L/2) hmax`. -/
def sharedLogTableCost (hmax L n C₁ : ℕ) : ℕ :=
  max (3 * L / 2) hmax * (C₁ * (Nat.log 2 (n + L + 2) + 1))

theorem sharedLog_le_sum (hmax L n C₁ : ℕ) :
    sharedLogTableCost hmax L n C₁ ≤
      nearLogTableCost L n C₁ + largeLogTableCost hmax n L C₁ := by
  unfold sharedLogTableCost nearLogTableCost largeLogTableCost
  rcases le_total (3 * L / 2) hmax with h | h
  · rw [max_eq_right h]
    exact Nat.le_add_left _ _
  · rw [max_eq_left h]
    exact Nat.le_add_right _ _

/-- The shared table covers every near height index. -/
theorem shared_covers_near (hmax _L _n _C₁ j : ℕ)
    (hj : j ≤ 3 * _L / 2) : j ≤ max (3 * _L / 2) hmax :=
  le_trans hj (le_max_left _ _)

/-- The shared table covers every large height index. -/
theorem shared_covers_large (hmax _L _n _C₁ j : ℕ)
    (hj : j ≤ hmax) : j ≤ max (3 * _L / 2) hmax :=
  le_trans hj (le_max_right _ _)

/-! ## Shared-table main-branch cost inside the existing envelope -/

/-- Guard-dependent large enumeration without its own table: the shared
table above already covers all height indices. -/
def sharedLargeBranchCost (hmax Ecard n L K' : ℕ) : ℕ :=
  if largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
  then largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1)
  else 1

theorem sharedLargeBranch_le (hmax Ecard n L K' : ℕ) :
    sharedLargeBranchCost hmax Ecard n L K' ≤
      largeBranchCost hmax Ecard n L K' (Nat.log 2 (n + L + 2) + 1) := by
  unfold sharedLargeBranchCost largeBranchCost
  split_ifs with h
  · omega
  · omega

/-- Guard-dependent shared table charge: the joint `max` table is built
only when the large branch passes its work guard; otherwise only the
near table is charged. This keeps the shared cost pointwise below the
separately-charged `costAlong` on every path. -/
def sharedLogCharged (hmax Ecard L n K' C₁ : ℕ) : ℕ :=
  if largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
  then sharedLogTableCost hmax L n C₁
  else nearLogTableCost L n C₁

/-- Main-branch cost with the single shared table charged once. -/
def sharedMainCost (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard K' C₁ : ℕ) : ℕ :=
  (decodeCapped n sBits).2 + preprocCost P n L + nearCost P L n t +
    sharedLogCharged hmax Ecard L n K' C₁ +
    sharedLargeBranchCost hmax Ecard n L K' + (n + L)

theorem sharedMain_le_costAlong (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard K' C₁ : ℕ) :
    sharedMainCost P sBits n L t hmax Ecard K' C₁ ≤
      costAlong P sBits n L t hmax Ecard K' C₁ .main := by
  have htab := sharedLog_le_sum hmax L n C₁
  have hmain : costAlong P sBits n L t hmax Ecard K' C₁ .main =
      (decodeCapped n sBits).2 + preprocCost P n L + nearCost P L n t +
        nearLogTableCost L n C₁ + largeBranchCost hmax Ecard n L K' C₁ +
        (n + L) := rfl
  rw [hmain]
  unfold sharedMainCost sharedLogCharged sharedLargeBranchCost largeBranchCost
  split_ifs with h
  · omega
  · omega

theorem sharedMain_le_envelope (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard K' C₁ : ℕ) (hL : 2 ≤ L) (hn : 64 * L ≤ n) :
    sharedMainCost P sBits n L t hmax Ecard K' C₁ ≤
      totalConst P K' C₁ * (n * L) + sBits.length + L := by
  have h := costAlong_le P sBits n L t hmax Ecard K' C₁ hL hn .main
  have hle := sharedMain_le_costAlong P sBits n L t hmax Ecard K' C₁
  show sharedMainCost P sBits n L t hmax Ecard K' C₁ ≤ _
  have hcost : costAlong P sBits n L t hmax Ecard K' C₁ .main ≤
      totalConst P K' C₁ * (n * L) + sBits.length + L := h
  omega

#print axioms inputMaterialize_le
#print axioms inputCells_le_materialize
#print axioms anchor_build_visits
#print axioms perRead_scan_le
#print axioms shortcutActual_le
#print axioms sharedLog_le_sum
#print axioms sharedLargeBranch_le
#print axioms sharedMain_le_costAlong
#print axioms sharedMain_le_envelope

end AssemblyP1.CleanSharedInputAudit
