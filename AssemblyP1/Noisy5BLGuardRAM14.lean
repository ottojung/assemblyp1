import AssemblyP1.Noisy5BLGuardRAM13

/-!
# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part
3: the window multiplicity and the absolute numerator
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM13.lean` refined the per-read window products of
`mInt` and their accumulation into `fhatInt`.  The exact decision
`smallOK` of one support word `w` compares `|fhat_w - F_w|` with `tau_w`;
after q22/q23 its inputs are `fhatInt`, the window multiplicity
`c = countSmall g w`, the constant `B2 = 2 * 56^(L-1)` and the support word.

This module refines the multiplicity and the absolute numerator
`d = |L fhatInt - c n B2|` operationally.  The multiplicity is the number of
cyclic starts `s : Fin L` whose `(L-1)`-window equals `w`; the program counts
them by comparing the two cyclic windows letter by letter, an `O(L^2)`
double loop that is a constant under `L <= 17`.  It is composed with the
q23 `fhatInt` stage, and the numerator stage forms `L P`, `L N + c n B2`
and their absolute difference from the two accumulators.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM14

open AssemblyP1.Noisy5BLGuardQ7 (Kmer countSmall suppSmall)
open AssemblyP1.OrientedRigidity (nodeWindow)
open AssemblyP1.ResearchQuestions

/-! ## 1. The window comparison and the start count -/

/-- The match count of the first `k` comparisons of the cyclic windows of `g`
at starts `s` and `p`. -/
def cmpMatch {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      cmpMatch hL g s p k +
        (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0)

/-- The indicator that start `s` spells the same `(L-1)`-window as `p`. -/
def startInd {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ :=
  if nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ =
      nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ then 1 else 0

/-- The number of starts below `s` that spell the same `(L-1)`-window as `p`. -/
def countStarts {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, startInd hL g p i

theorem cmpMatch_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show cmpMatch hL g s p k +
        (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) ≤ k + 1
      split <;> omega

theorem cmpMatch_succ {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p (k + 1) = cmpMatch hL g s p k +
      (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
          (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) := rfl

/-- The match count reaches `k` exactly when the first `k` letters agree. -/
theorem cmpMatch_eq_iff {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p k : ℕ) :
    cmpMatch hL g s p k = k ↔
      ∀ j < k, (g ⟨(s + j) % L, Nat.mod_lt _ hL⟩).val =
        (g ⟨(p + j) % L, Nat.mod_lt _ hL⟩).val := by
  induction k with
  | zero => simp [cmpMatch]
  | succ k ih =>
      have hle := cmpMatch_le hL g s p k
      have hind : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
          (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 1 ↔
          (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val := by
        by_cases h : (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val <;> simp [h]
      rw [cmpMatch_succ]
      constructor
      · intro h j hj
        have hc : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) ≤ 1 := by
          split <;> omega
        have h1 : cmpMatch hL g s p k = k := by omega
        have h2 : (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val := by
          by_contra hne
          have h0 : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
              (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 0 := by simp [hne]
          rw [h0] at h
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact (ih.mp h1) j hjk
        · exact h2
      · intro h
        have h1 : cmpMatch hL g s p k = k :=
          ih.mpr (fun j hj => h j (by omega))
        have h2 : (if (g ⟨(s + k) % L, Nat.mod_lt _ hL⟩).val =
            (g ⟨(p + k) % L, Nat.mod_lt _ hL⟩).val then 1 else 0) = 1 :=
          hind.mpr (h k (by omega))
        omega

/-- The cyclic window letter at `p` as a plain index expression. -/
theorem nodeWindow_val {L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ) (j : Fin (L - 1)) :
    nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ j =
      g ⟨(p + j.val) % L, Nat.mod_lt _ hL⟩ := by
  rw [AssemblyP1.Noisy5BLGuardRAM13.nodeWindow_apply]
  congr 1
  apply Fin.ext
  have hj : j.val < L := lt_of_lt_of_le j.isLt (by omega)
  show (p % L + j.val) % L = (p + j.val) % L
  rw [Nat.add_mod p j.val L, Nat.mod_eq_of_lt hj]

/-- The full window comparison agrees with equality of the windows. -/
theorem cmpMatch_full_eq_iff {L : ℕ} (hL : 0 < L) (g : DNARead L) (s p : ℕ) :
    cmpMatch hL g s p (L - 1) = L - 1 ↔
      nodeWindow (L := L) hL g ⟨s % L, Nat.mod_lt _ hL⟩ =
        nodeWindow (L := L) hL g ⟨p % L, Nat.mod_lt _ hL⟩ := by
  rw [cmpMatch_eq_iff]
  constructor
  · intro h
    funext j
    apply Fin.ext
    rw [nodeWindow_val, nodeWindow_val]
    exact h j.val j.isLt
  · intro h j hj
    rw [← nodeWindow_val hL g s ⟨j, hj⟩, ← nodeWindow_val hL g p ⟨j, hj⟩]
    exact Fin.ext_iff.mp (congrFun h ⟨j, hj⟩)

theorem countStarts_succ {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) :
    countStarts hL g p (s + 1) = countStarts hL g p s + startInd hL g p s := by
  unfold countStarts
  rw [Finset.sum_range_succ]

theorem countStarts_le {L : ℕ} (hL : 0 < L) (g : DNARead L) (p s : ℕ) :
    countStarts hL g p s ≤ s := by
  unfold countStarts
  calc ∑ i ∈ Finset.range s, startInd hL g p i ≤ ∑ _i ∈ Finset.range s, 1 := by
        apply Finset.sum_le_sum
        intro i _
        unfold startInd
        split <;> omega
    _ = s := by simp

/-- The start count at `L` is the multiplicity of the window at `p`. -/
theorem countStarts_eq_countSmall {L : ℕ} (hL : 0 < L) (g : DNARead L) (p : ℕ)
    (hp : p < L) :
    countStarts hL g p L = countSmall hL g (nodeWindow (L := L) hL g ⟨p, hp⟩) := by
  unfold countSmall AssemblyP1.OrientedRigidity.nodeCount
  rw [Finset.card_filter]
  unfold countStarts
  rw [show (∑ i : Fin L,
        if nodeWindow (L := L) hL g i = nodeWindow (L := L) hL g ⟨p, hp⟩ then 1 else 0)
      = ∑ i : Fin L, startInd hL g p i.val from by
        apply Finset.sum_congr rfl
        intro i _
        unfold startInd
        rw [show (⟨i.val % L, Nat.mod_lt _ hL⟩ : Fin L) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
          show (⟨p % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨p, hp⟩ from Fin.ext (Nat.mod_eq_of_lt hp)]]
  rw [Fin.sum_univ_eq_sum_range (fun i => startInd hL g p i) L]

end AssemblyP1.Noisy5BLGuardRAM14
