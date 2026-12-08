import AssemblyP1.CleanTableCost
import AssemblyP1.CleanLogArray

/-!
Bound the arithmetic work of actual logTable entries, including both
series, bit scans, repeated doubling, ratio setup, and array writes.
The charge counts named bounded-word primitives, not compiled Lean
instructions. A fixed-factor allowance covers loop control, allocation
and reference management. Multiplication and division use the unit-cost
word-RAM model with a sufficiently large constant in the word width.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLogTableActualCost

open AssemblyP1.CleanLogPrecision
open AssemblyP1.CleanLogLoop
open AssemblyP1.CleanIntegerLog
open AssemblyP1.CleanTableCost
open AssemblyP1.CleanLogArray
open AssemblyP1.CleanLinearRuntime

/-- Charge one named bounded-word primitive. -/
def op (_x : ℕ) : ℕ := 1
def log2Cost (j : ℕ) : ℕ := Nat.log2 j + 1
def pow2Cost (k : ℕ) : ℕ := k

/-! ## Full logTable entry: bits twice, scale power, corrected primitives, write -/

/-- One unfolding with every primitive charged: the denominator `2*k+1`
needs its own multiply and add. -/
def seriesStepCostFull (D : ℕ) (p : ℕ × ℕ) (q k : ℕ) : ℕ :=
  op p.1 + op q + op (p.1 * q) + op (p.1 * q / D) +
    op p.2 + op (2 * p.1) + op (2 * k) + op (2 * k + 1) +
    op (2 * p.1 / (2 * k + 1)) + op (p.2 + 2 * p.1 / (2 * k + 1))

theorem seriesStepCostFull_eq (D : ℕ) (p : ℕ × ℕ) (q k : ℕ) :
    seriesStepCostFull D p q k = 10 := rfl

/-- Corrected series recursion. -/
def seriesPairCostFull (D z q : ℕ) : ℕ → ℕ
  | 0 => op z
  | k + 1 => seriesStepCostFull D (seriesPair D z q k) q k + seriesPairCostFull D z q k

theorem seriesPairCostFull_eq (D z q M : ℕ) :
    seriesPairCostFull D z q M = 10 * M + 1 := by
  induction M with
  | zero => rfl
  | succ k ih =>
    show seriesStepCostFull D (seriesPair D z q k) q k + seriesPairCostFull D z q k = _
    rw [seriesStepCostFull_eq, ih]
    ring

/-- Corrected ratio setup with every primitive: `2*b`, `a+2*b`, `D*a`,
first division, `a^2`, `(a+2*b)^2`, `D*a^2`, second division. -/
def ratioSetupCostFull (D a b : ℕ) : ℕ :=
  op (2 * b) + op (a + 2 * b) + op (D * a) + op (D * a / (a + 2 * b)) +
    op (a ^ 2) + op ((a + 2 * b) ^ 2) + op (D * a ^ 2) +
    op (D * a ^ 2 / (a + 2 * b) ^ 2)

theorem ratioSetupCostFull_eq (D a b : ℕ) : ratioSetupCostFull D a b = 8 := rfl

/-- Corrected `ratioFixed`. -/
def ratioFixedCostFull (D M a b : ℕ) : ℕ :=
  ratioSetupCostFull D a b +
    seriesPairCostFull D (D * a / (a + 2 * b)) (D * a ^ 2 / (a + 2 * b) ^ 2) M

theorem ratioFixedCostFull_eq (D M a b : ℕ) :
    ratioFixedCostFull D M a b = 10 * M + 9 := by
  unfold ratioFixedCostFull
  rw [ratioSetupCostFull_eq, seriesPairCostFull_eq]
  ring

/-- Corrected `logInt` cost. -/
def logIntCostFull (D M j : ℕ) : ℕ :=
  log2Cost j + pow2Cost (Nat.log2 j) + op (2 ^ Nat.log2 j) +
    op (Nat.log2 j * ratioFixed D M 1 1) + ratioFixedCostFull D M 1 1 +
    op (j - 2 ^ Nat.log2 j) +
      ratioFixedCostFull D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) +
    op (Nat.log2 j * ratioFixed D M 1 1 +
      ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j))

theorem logIntCostFull_eq (D M j : ℕ) :
    logIntCostFull D M j = 2 * Nat.log2 j + 20 * M + 23 := by
  unfold logIntCostFull log2Cost pow2Cost
  rw [ratioFixedCostFull_eq, ratioFixedCostFull_eq]
  simp only [op]
  ring

/-- Computing `bits H`: one comparison for `max 2 H`, the bit scan, one add. -/
def bitsCostFull (H : ℕ) : ℕ := 1 + log2Cost (max 2 H) + 1

theorem bitsCostFull_eq (H : ℕ) : bitsCostFull H = Nat.log2 (max 2 H) + 3 := by
  unfold bitsCostFull log2Cost
  ring

/-- Materializing `2^(4*bits H)`: one multiply for `4*bits H` plus repeated
doubling. A shift would be cheaper. -/
def scalePowCostFull (H : ℕ) : ℕ := 1 + 4 * bits H

/-- Full per-entry envelope for `logTable H j`: `bits H` twice, the scale
power, the corrected `logInt` (with `2*log2 j` bounded by the max index),
the iteration-count multiplication, and the output array write.
Stated as a conservative closed form. -/
def fullEntryCharge (H : ℕ) : ℕ := 96 * bits H + 24

theorem fullEntryCharge_eq (H : ℕ) : fullEntryCharge H = 96 * bits H + 24 := rfl

/-- The envelope covers the actual component sum. -/
theorem fullComponents_le (H : ℕ) :
    2 * bitsCostFull H + scalePowCostFull H +
      (2 * Nat.log2 (max 2 H) + 20 * (4 * bits H) + 23) + 2 ≤
      fullEntryCharge H := by
  unfold fullEntryCharge bitsCostFull scalePowCostFull log2Cost bits
  omega

/-- The full charge dominates the corrected `logInt` part for every index. -/
theorem fullEntryCharge_dominates_logInt (H j : ℕ) (hjH : j ≤ max 2 H) :
    logIntCostFull (scaleInt H) (4 * bits H) j ≤ fullEntryCharge H := by
  have hcomp := fullComponents_le H
  have hk : Nat.log2 j ≤ Nat.log2 (max 2 H) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hjH
  have hlog : logIntCostFull (scaleInt H) (4 * bits H) j ≤
      2 * Nat.log2 (max 2 H) + 20 * (4 * bits H) + 23 := by
    rw [logIntCostFull_eq]
    omega
  omega

/-- Three times the earlier per-entry charge covers the corrected one. -/
theorem fullEntryCharge_le_three_work (H : ℕ) :
    fullEntryCharge H ≤ 3 * (entryWork H + 1) := by
  rw [fullEntryCharge_eq, entryWork_eq]
  have hb : 8 ≤ bits H := by unfold bits; omega
  omega

/-- Full table cost at input precision. -/
def tableActualCostFull (n L cap : ℕ) : ℕ :=
  (max 2 cap + 1) * fullEntryCharge (n + L)

/-- The full table costs at most three times the existing array work. -/
theorem tableActualCostFull_le_three_work (n L cap : ℕ) :
    tableActualCostFull n L cap ≤ 3 * work n L cap := by
  unfold tableActualCostFull work
  have h := fullEntryCharge_le_three_work (n + L)
  calc (max 2 cap + 1) * fullEntryCharge (n + L)
      ≤ (max 2 cap + 1) * (3 * (entryWork (n + L) + 1)) :=
        Nat.mul_le_mul_left _ h
    _ = 3 * ((max 2 cap + 1) * (entryWork (n + L) + 1)) := by ring

#print axioms seriesStepCostFull_eq
#print axioms seriesPairCostFull_eq
#print axioms ratioSetupCostFull_eq
#print axioms ratioFixedCostFull_eq
#print axioms logIntCostFull_eq
#print axioms fullEntryCharge_eq
#print axioms fullComponents_le
#print axioms fullEntryCharge_dominates_logInt
#print axioms fullEntryCharge_le_three_work
#print axioms tableActualCostFull_le_three_work

end AssemblyP1.CleanLogTableActualCost
