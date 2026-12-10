import AssemblyP1.CleanTableCost

/-! Materialize exactly the needed logarithm entries. Precision is fixed
by the input size, not by the candidate-length cap. -/
namespace AssemblyP1.CleanLogArray
open CleanTableCost CleanLogPrecision

def build (n L cap : ℕ) : Array ℕ :=
  Array.ofFn (fun j : Fin (max 2 cap + 1) => logTable (n+L) j.val)

theorem size_build (n L cap : ℕ) :
    (build n L cap).size = max 2 cap + 1 := by simp [build]

theorem lookup_build (n L cap j : ℕ) (hj : j ≤ max 2 cap) :
    (build n L cap)[j]! = logTable (n+L) j := by
  rw [getElem!_pos _ _ (by rw [size_build]; omega)]
  simp [build]

/-- Charge all entries, including index zero and one array write each,
at input-derived precision. This uses the existing entry-work model. -/
def work (n L cap : ℕ) : ℕ :=
  (max 2 cap+1)*(entryWork (n+L)+1)

theorem work_le (n L cap : ℕ) :
    work n L cap ≤ (max 2 cap+1)*(513*(Nat.log 2 (n+L+2)+1)) := by
  have hb := bits_le_8_mul n L (n+L) (by omega)
  have hw := entryWork_le_sixtyfour (n+L)
  unfold work
  apply Nat.mul_le_mul_left
  omega

#print axioms work_le
#print axioms size_build
#print axioms lookup_build
end AssemblyP1.CleanLogArray
