import AssemblyP1.Noisy5BLStatistic

/-!
# Order-`≤ 9` one-hot profiles and uniqueness up to rotation (#506, §4.3)

This module formalizes the word-level part of §4.3 of
`full-read-nstar-sharp-506.md`: the order-`≤ 9` one-hot counts
`D_{t,c}` at distinct offsets, and the statement that they determine a
length-`L` word up to rotation.

Proved here:

* `DcountW_shift`: the counts are invariant under a simultaneous shift of
  all offsets (so the `t 0 = 0` normalization used by the concrete query
  index loses nothing);
* `profileEq_of_profileEq0`: hence the normalized profile determines the
  unnormalized audited profile;
* `uniqueProfile_of_le_nine`: for `L ≤ 9` the order-`≤ 9` profile contains
  the full order-`L` profile, which determines the word up to rotation.

The general-`L` phase reconstruction of the audited note is stated as the
explicit hypothesis `UniqueProfile`; `UniqueProfile` is *proved* for
`L ≤ 9` and remains open for `L > 9`.
-/

namespace AssemblyP1.Noisy5BLUniqueness

open Finset
open SourceFaithfulIs ResearchQuestions PopulationReduction
open scoped BigOperators Classical

variable {L : ℕ}

/-- The one-hot count `D_{t,c}(w) = #{x : w_{x+t_i} = c_i ∀ i}` of the pattern
`c` at offsets `t`, for a circular word `w`. -/
def DcountW (w : Fin L → DNA) {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L) : ℕ :=
  (Finset.univ.filter (fun x : Fin L => ∀ i : Fin r, w (x + t i) = c i)).card

/-- The audited §4.3 hypothesis: order-`≤ 9` one-hot counts agree at every
tuple of pairwise distinct offsets. -/
def ProfileEq (w w' : Fin L → DNA) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → r ≤ 9 → ∀ (t : Fin r → Fin L),
    Function.Injective t → ∀ c : Fin r → DNA, DcountW w c t = DcountW w' c t

/-- The normalized profile used by the concrete query index: offsets `t` are
injective and `t 0 = 0`. -/
def ProfileEq0 (hL : 0 < L) (w w' : Fin L → DNA) : Prop :=
  ∀ (r : ℕ) (hr1 : 1 ≤ r), r ≤ 9 → ∀ (t : Fin r → Fin L),
    Function.Injective t → t ⟨0, hr1⟩ = ⟨0, hL⟩ →
      ∀ c : Fin r → DNA, DcountW w c t = DcountW w' c t

/-- Rotation of circular words in the repository's forward-shift direction
(`PopulationReduction.RotEquiv` unfolded for equal lengths). -/
def IsRot (hL : 0 < L) (D S : Fin L → DNA) : Prop :=
  ∃ k : ℕ, ∀ i : Fin L, D ⟨(i.val + k) % L, Nat.mod_lt _ hL⟩ = S i

/-- Joint translation of all offsets leaves the one-hot counts unchanged. -/
theorem DcountW_shift (hL : 0 < L) (w : Fin L → DNA) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin L) (s : Fin L) :
    DcountW w c (fun i => t i + s) = DcountW w c t := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  unfold DcountW
  refine Finset.card_bij (fun x _ => x + s) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i
    have h : x + (t i + s) = x + s + t i := by abel
    rw [← h]
    exact hx i
  · intro x1 _ x2 _ h
    exact add_right_cancel h
  · intro y hy
    refine ⟨y - s, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro i
      have h : y - s + (t i + s) = y + t i := by abel
      rw [h]
      exact hy i
    · abel

/-- The normalized profile implies the audited profile: shift every offset
tuple by `−t 0`. -/
theorem profileEq_of_profileEq0 (hL : 0 < L) {w w' : Fin L → DNA}
    (h : ProfileEq0 hL w w') : ProfileEq w w' := by
  have : NeZero L := ⟨hL.ne'⟩
  intro r hr1 hr9 t ht c
  have h0 : t ⟨0, hr1⟩ + (-t ⟨0, hr1⟩) = (⟨0, hL⟩ : Fin L) := by
    rw [add_neg_cancel]
    rfl
  have ht' : Function.Injective (fun i => t i + (-t ⟨0, hr1⟩)) :=
    fun i j hij => ht (add_right_cancel hij)
  have h := h r hr1 hr9 (fun i => t i + (-t ⟨0, hr1⟩)) ht' h0 c
  rwa [DcountW_shift hL, DcountW_shift hL] at h

/-- At `t = id` the pattern `w` is matched at `x = 0`, so its count is
positive. -/
theorem self_count_pos (hL : 0 < L) (w : Fin L → DNA) :
    0 < DcountW w w (fun i => i) := by
  classical
  unfold DcountW
  apply Finset.card_pos.mpr
  refine ⟨⟨0, hL⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have h : (⟨0, hL⟩ : Fin L) + i = i := by
    apply Fin.ext
    rw [Fin.val_add, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  rw [h]

/-- For `L ≤ 9`, the audited profile determines the word up to rotation: the
order-`L` instance at `t = id` is included, and it already pins the word. -/
theorem isRot_of_profileEq_of_le_nine (hL : 0 < L) (h9 : L ≤ 9)
    {w w' : Fin L → DNA} (h : ProfileEq w w') : IsRot hL w' w := by
  have hr1 : 1 ≤ L := hL
  have hkey := h L hr1 h9 (fun i => i) Function.injective_id w
  have hpos : 0 < DcountW w' w (fun i => i) := by
    rw [← hkey]
    exact self_count_pos hL w
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  refine ⟨x.val, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp hx).2 i
  rw [← hi]
  congr 1
  apply Fin.ext
  simp [Fin.val_add, Nat.add_comm]

/-- The uniqueness statement used by the §4.4 decoder: the audited profile
determines the word up to rotation. -/
def UniqueProfile (L : ℕ) (hL : 0 < L) : Prop :=
  ∀ w w' : Fin L → DNA, ProfileEq w w' → IsRot hL w' w

/-- `UniqueProfile` for `L ≤ 9` (unconditional). -/
theorem uniqueProfile_of_le_nine (hL : 0 < L) (h9 : L ≤ 9) :
    UniqueProfile L hL :=
  fun _ _ h => isRot_of_profileEq_of_le_nine hL h9 h

end AssemblyP1.Noisy5BLUniqueness
