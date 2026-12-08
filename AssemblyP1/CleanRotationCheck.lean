import Mathlib.Tactic

/-!
# Linear rotation shortcut check (Milestone 1, #506)
Source: `docs/research/clean-linear-all-lengths-506.md` §1. Clean model only.
The first shortcut of the algorithm: if every read is a rotation of the first
read, return that read. Correctness of the check below is verified; its
linear-time execution is stated as an explicit cost hypothesis (standard
substring search, e.g. Knuth–Morris–Pratt, not a hidden oracle and not
claimed as a Mathlib implementation).

* `isRotationOf u v`: `∃ d < u.length, v = drop d (u ++ u) |>.take v.length`;
* `rotationCheck u v`: executable `Bool` decision via `List.find?`;
* `rotationCheck_correct`: `= true ↔ isRotationOf` (for `v.length = u.length`);
* `rotScanCost cKMP n L`: total cost of checking `n` reads, `≤ cKMP * (n*L)`,
  i.e. exactly the shape of the `P.cScan * (n*L)` scan budget already
  charged in `CleanLinearRuntime` / `CleanWorkAccounting`.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanRotationCheck

variable {α : Type} [DecidableEq α]

/-- `v` is a rotation of `u`: `v` occurs in the doubled word `u ++ u` at a
start `d < u.length`. -/
def isRotationOf (u v : List α) : Prop :=
  ∃ d, d < u.length ∧ v = ((u ++ u).drop d).take v.length

/-- Executable rotation check: search the `u.length` candidate starts. -/
def rotationCheck (u v : List α) : Bool :=
  (List.range u.length).any fun d => decide (v = ((u ++ u).drop d).take v.length)

theorem rotationCheck_eq_true (u v : List α) :
    rotationCheck u v = true ↔ isRotationOf u v := by
  unfold rotationCheck isRotationOf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, heq⟩
    rw [List.mem_range] at hd
    exact ⟨d, hd, of_decide_eq_true heq⟩
  · rintro ⟨d, hd, heq⟩
    exact ⟨d, List.mem_range.mpr hd, decide_eq_true heq⟩

omit [DecidableEq α] in
/-- A word is a rotation of itself (displacement `0`). -/
theorem isRotationOf_refl (u : List α) (h : 0 < u.length) :
    isRotationOf u u := by
  refine ⟨0, h, ?_⟩
  simp

/-- The shortcut scan checks each of the `n` reads against the first read. -/
def allRotationsCheck (u : List α) (rs : List (List α)) : Bool :=
  rs.all (rotationCheck u)

/-- If the scan accepts, every read is a rotation of the first. -/
theorem allRotationsCheck_all (u : List α) (rs : List (List α))
    (h : allRotationsCheck u rs = true) (v : List α) (hv : v ∈ rs) :
    isRotationOf u v := by
  unfold allRotationsCheck at h
  have hall := List.all_eq_true.mp h
  exact (rotationCheck_eq_true u v).mp (hall v hv)

/-! ## Linear cost (explicit standard-algorithm hypothesis) -/

/-- Cost of one rotation check with a linear-time substring routine
(Knuth–Morris–Pratt on the doubled word): at most `cKMP * u.length`
bounded-word operations. This is a hypothesis about the standard algorithm,
not a claim about the naive `List.find?` above (which is only the
correctness reference). -/
def rotCheckCost (cKMP L : ℕ) : ℕ := cKMP * L

/-- Checking `n` length-`L` reads costs at most `cKMP * (n * L)`: exactly the
shape of the shared `P.cScan * (n * L)` scan budget, so taking
`P.cScan ≥ cKMP` covers the shortcut scan. -/
theorem rotScanCost_le (cKMP n L : ℕ) :
    n * rotCheckCost cKMP L ≤ cKMP * (n * L) := by
  unfold rotCheckCost
  ring_nf
  rw [Nat.mul_assoc]

/-! ## Concrete executable checks -/

example : rotationCheck [0, 1, 2] [1, 2, 0] = true := by decide
example : rotationCheck [0, 1, 2] [2, 1, 0] = false := by decide
example : rotationCheck [0, 0, 1, 0, 1] [1, 0, 1, 0, 0] = true := by decide
example : allRotationsCheck [0, 1] [[1, 0], [0, 1], [1, 0]] = true := by decide
example : allRotationsCheck [0, 1] [[1, 0], [1, 1]] = false := by decide

#print axioms rotationCheck_eq_true
#print axioms isRotationOf_refl
#print axioms allRotationsCheck_all
#print axioms rotScanCost_le

end AssemblyP1.CleanRotationCheck
