import AssemblyP1.CleanRAMGraphBalance

/-!
# Shifted natural encoding for the signed graph balance update

Issue #506, clean model only.  A signed balance entry `z` with `|z| ≤ M` is
stored in one machine word as the shifted natural number `z + M`.  This module
proves that the unsigned two-endpoint RAM update of `CleanRAMGraphBalance` is
exactly the shifted encoding of the signed array update
`CleanArrayBalance.updateTwo`: adding the weight at the prefix endpoint and
subtracting it at the suffix endpoint.  The offset `M = n*h+h` is shown to fit
the actual clean machine width.

This is an operational refinement statement for the clean RAM model only.  It
does not claim a compiler correctness theorem, a full balance scan, or any
statistical result, and it does not touch the estimator or the noisy model.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AssemblyP1.CleanSignedBalanceOffset

open CleanRAMMachine CleanRAMArithmetic CleanRAMGraphBalance CleanArrayBalance
open CleanRAMSparseAccum

/-! ## Shifted encoding -/

/-- Shifted natural encoding: a signed entry `z` is stored as `z + M`.  When
`|z| ≤ M` this is the honest offset embedding into the naturals. -/
def shift (M : ℕ) (z : ℤ) : ℕ := (z + M).toNat

theorem shift_eq {M : ℕ} {z : ℤ} (h : |z| ≤ (M : ℤ)) :
    ((shift M z : ℕ) : ℤ) = z + M := by
  have hz : 0 ≤ z + M := by
    have := (abs_le.mp h).1
    linarith
  exact Int.toNat_of_nonneg hz

theorem shift_add {M : ℕ} {z : ℤ} {k : ℕ}
    (hz : |z| ≤ (M : ℤ)) (hzk : |z + k| ≤ (M : ℤ)) :
    shift M (z + k) = shift M z + k := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, shift_eq hzk, shift_eq hz]
  ring

theorem shift_sub {M : ℕ} {z : ℤ} {k : ℕ}
    (hz : |z| ≤ (M : ℤ)) (hzk : |z - k| ≤ (M : ℤ)) :
    shift M (z - k) = shift M z - k := by
  have hle : k ≤ shift M z := by
    have h1 : (k : ℤ) ≤ z + M := by
      have := (abs_le.mp hzk).1
      linarith
    rw [← shift_eq hz] at h1
    exact_mod_cast h1
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub hle, shift_eq hzk, shift_eq hz]
  ring

/-! ## Signed array update at a distinct edge -/

/-- At a self-loop the signed array update leaves the entry unchanged. -/
theorem get_updateTwo_same (a : Array ℤ) (i : Fin a.size) (w : ℤ) :
    (updateTwo a i i w)[i.val]'(by rw [size_updateTwo]; exact i.isLt) = a[i.val] := by
  unfold updateTwo
  rw [Array.getElem_set_self, Array.getElem_set_self]
  ring

/-- Signed-offset relation for a distinct edge: the fixed six-instruction RAM
body turns the shifted encoding of `a` into the shifted encoding of
`updateTwo a i j wt` at both endpoints, with an exact frame elsewhere. -/
theorem offset_updateTwo_distinct {w : ℕ} (s : State w) (a : Array ℤ)
    (i j wt M : ℕ) (hiw : i < 2^w) (hjw : j < 2^w) (hwt : wt < 2^w)
    (hia : i < a.size) (hja : j < a.size) (hij : i ≠ j)
    (hMi : |a[i]'hia| ≤ (M : ℤ)) (hMi' : |a[i]'hia + (wt : ℤ)| ≤ (M : ℤ))
    (hMj : |a[j]'hja| ≤ (M : ℤ)) (hMj' : |a[j]'hja - (wt : ℤ)| ≤ (M : ℤ))
    (hshift_i : shift M (a[i]'hia) < 2^w) (hshift_j : shift M (a[j]'hja) < 2^w)
    (hadd : shift M (a[i]'hia) + wt < 2^w) (hsub : wt ≤ shift M (a[j]'hja))
    (hi : regVal s rI = i) (hj : regVal s rJ = j) (hw : regVal s rW = wt)
    (hmi : s.mem (encode w i) = encode w (shift M (a[i]'hia)))
    (hmj : s.mem (encode w j) = encode w (shift M (a[j]'hja))) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧
      t.mem (encode w i) = encode w (shift M
        ((updateTwo a ⟨i, hia⟩ ⟨j, hja⟩ (wt : ℤ))[i]'
          (by rw [size_updateTwo]; exact hia))) ∧
      t.mem (encode w j) = encode w (shift M
        ((updateTwo a ⟨i, hia⟩ ⟨j, hja⟩ (wt : ℤ))[j]'
          (by rw [size_updateTwo]; exact hja))) ∧
      (∀ addr, addr ≠ encode w i → addr ≠ encode w j → t.mem addr = s.mem addr) := by
  obtain ⟨t, hrun, hti, htj, hframe⟩ :=
    update_runs_distinct s i j wt (shift M (a[i]'hia)) (shift M (a[j]'hja))
      hij hiw hjw hwt hshift_i hshift_j hi hj hw hmi hmj hadd hsub
  have hijF : (⟨i, hia⟩ : Fin a.size) ≠ ⟨j, hja⟩ := by
    intro h
    exact hij (congrArg Fin.val h)
  refine ⟨t, hrun, ?_, ?_, hframe⟩
  · rw [get_updateTwo_left _ _ _ _ hijF]
    rw [← shift_add hMi hMi'] at hti
    exact hti
  · rw [get_updateTwo_right _ _ _ _ hijF]
    rw [← shift_sub hMj hMj'] at htj
    exact htj

/-- Signed-offset relation at a self-loop: the RAM body restores memory, and
the signed array update leaves the entry at the loop vertex unchanged. -/
theorem offset_updateTwo_same {w : ℕ} (s : State w) (a : Array ℤ)
    (i wt M : ℕ) (hiw : i < 2^w) (hwt : wt < 2^w) (hia : i < a.size)
    (_hMi : |a[i]'hia| ≤ (M : ℤ)) (hshift : shift M (a[i]'hia) < 2^w)
    (hadd : shift M (a[i]'hia) + wt < 2^w)
    (hi : regVal s rI = i) (hj : regVal s rJ = i) (hw : regVal s rW = wt)
    (hm : s.mem (encode w i) = encode w (shift M (a[i]'hia))) :
    ∃ t, Runs updateCode s t (2 * updateInstrs.length + 1) ∧ t.mem = s.mem ∧
      (updateTwo a ⟨i, hia⟩ ⟨i, hia⟩ (wt : ℤ))[i]'
        (by rw [size_updateTwo]; exact hia) = a[i]'hia := by
  obtain ⟨t, hrun, hmem⟩ :=
    update_runs_same s i wt (shift M (a[i]'hia)) hiw hwt hshift hi hj hw hm hadd
  exact ⟨t, hrun, hmem, get_updateTwo_same a ⟨i, hia⟩ (wt : ℤ)⟩

/-! ## Actual width

The offset used by the clean balance is `M = n*h+h`.  Twice the offset is
below the filter bound, hence below the actual machine width. -/

theorem two_mul_offset_fit (n L h : ℕ) (hL : 2 ≤ L) (hh : h ≤ n) :
    2 * (n * h + h) < 2 ^ width n L := by
  have hpoly : 2 * (n * h + h) ≤ 32 * (n + L) * (n + L) + 32 * (n + L) := by
    nlinarith
  exact hpoly.trans_lt (filter_bound_fit n L hL)

/-- Magnitude bounds at the actual offset `M = n*h+h`: an entry of magnitude
at most `n*h` stays within `M` after either update direction. -/
theorem offset_abs_bounds {n h : ℕ} (vi : ℤ) (hvi : |vi| ≤ ((n * h : ℕ) : ℤ)) :
    |vi| ≤ ((n * h + h : ℕ) : ℤ) ∧
    |vi + (h : ℤ)| ≤ ((n * h + h : ℕ) : ℤ) ∧
    |vi - (h : ℤ)| ≤ ((n * h + h : ℕ) : ℤ) := by
  have hM : ((n * h : ℕ) : ℤ) ≤ ((n * h + h : ℕ) : ℤ) := by
    push_cast
    omega
  have hh0 : |(h : ℤ)| = (h : ℤ) := abs_of_nonneg (by exact_mod_cast Nat.zero_le h)
  refine ⟨hvi.trans hM, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [hh0]
    calc |vi| + (h : ℤ) ≤ ((n * h : ℕ) : ℤ) + h := add_le_add hvi (le_refl (h : ℤ))
      _ = ((n * h + h : ℕ) : ℤ) := by push_cast; ring
  · have hsub : vi - (h : ℤ) = vi + (-(h : ℤ)) := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, hh0]
    calc |vi| + (h : ℤ) ≤ ((n * h : ℕ) : ℤ) + h := add_le_add hvi (le_refl (h : ℤ))
      _ = ((n * h + h : ℕ) : ℤ) := by push_cast; ring

/-- Actual word fits for the shifted encoding at `M = n*h+h`: both the stored
entry and the stored entry plus one weight are actual-width words, and the
subtraction never saturates. -/
theorem shift_actual_fits (n L h : ℕ) (hL : 2 ≤ L) (hh : h ≤ n) (vi : ℤ)
    (hvi : |vi| ≤ ((n * h : ℕ) : ℤ)) :
    shift (n * h + h) vi < 2 ^ width n L ∧
    shift (n * h + h) vi + h < 2 ^ width n L ∧
    h ≤ shift (n * h + h) vi := by
  have hM : |vi| ≤ ((n * h + h : ℕ) : ℤ) := (offset_abs_bounds vi hvi).1
  have hshift : ((shift (n * h + h) vi : ℕ) : ℤ) = vi + (n * h + h : ℕ) :=
    shift_eq hM
  have hviU : vi ≤ ((n * h : ℕ) : ℤ) := (abs_le.mp hvi).2
  have hviL : -(((n * h : ℕ)) : ℤ) ≤ vi := (abs_le.mp hvi).1
  have h2M := two_mul_offset_fit n L h hL hh
  have hlt : ((2 * (n * h + h) : ℕ) : ℤ) < ((2 ^ width n L : ℕ) : ℤ) := by
    exact_mod_cast h2M
  refine ⟨?_, ?_, ?_⟩
  · have hle : ((shift (n * h + h) vi : ℕ) : ℤ) ≤ ((2 * (n * h + h) : ℕ) : ℤ) := by
      rw [hshift]
      push_cast
      omega
    exact_mod_cast lt_of_le_of_lt hle hlt
  · have hle : ((shift (n * h + h) vi + h : ℕ) : ℤ) ≤ ((2 * (n * h + h) : ℕ) : ℤ) := by
      push_cast
      rw [hshift]
      omega
    exact_mod_cast lt_of_le_of_lt hle hlt
  · have h1 : (h : ℤ) ≤ vi + (n * h + h : ℕ) := by
      push_cast
      omega
    rw [← hshift] at h1
    exact_mod_cast h1

#print axioms shift_eq
#print axioms shift_add
#print axioms shift_sub
#print axioms get_updateTwo_same
#print axioms offset_updateTwo_distinct
#print axioms offset_updateTwo_same
#print axioms two_mul_offset_fit
#print axioms offset_abs_bounds
#print axioms shift_actual_fits

end AssemblyP1.CleanSignedBalanceOffset
