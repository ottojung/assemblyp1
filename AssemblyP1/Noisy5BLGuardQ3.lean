import AssemblyP1.Noisy5BLGuardQ2

/-!
# The variance bound behind `(Q)` at `h = L` (#506 milestone 3, exactly `epsilon = 1/20`)

`docs/research/lean-506-guard-q3-506.md` gives the corrected paper proof of
`Var(Z*) <= L^2/2` at `h = L`.  The earlier explicit estimate
`0.106 L + 0.0217 L^2` is false (at `S = AA`, `L = 2`) and is not used here.

The proof, for one fixed clean window `W`, is the exact identity

`Var_W(Z*) = kappa * L + 2 * (sum_{a,b} M_ab^2 - sum_i sum_{a,b} M_i(a,b)^2)`

with `kappa = 931/5625`, where `M_i(a,b) = E[eta_{ia} eta_{ib}]` and
`M_ab = sum_i M_i(a,b)`.  Dropping the negative term and using
`sum_{a,b} M_ab^2 <= 551 L^2/90000` gives
`Var_W(Z*) <= (931/5625) L + (551/45000) L^2 <= L^2/2`.

This module formalizes: the product-expectation (pairing) lemma over
independent coordinates, the one-position channel moments in coordinate
form, the exact per-position constant `kappa`, the `M_ab` bound, and the
resulting variance bound at `h = L`.  No `sorry`, `admit` or `axiom` is
used.  Exactly `epsilon = 1/20`; no other noise rate is considered.
-/

namespace AssemblyP1.Noisy5BLGuardQ3

open Finset
open scoped BigOperators
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.Noisy5BLGuardLag
open AssemblyP1.Noisy5BLGuardQ2
open AssemblyP1.NoisyReadModel
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.FiniteReadRecovery

noncomputable section

/-! ## Generic product expectations (`avgP`) -/

/-- Linearity of `avgP` over a finite sum. -/
theorem avgP_sum {W ι : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (s : Finset ι) (g : ι → (Fin n → W) → ℝ) :
    avgP p (fun r => ∑ i ∈ s, g i r) = ∑ i ∈ s, avgP p (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [avgP_const p hp]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, avgP_add, ih]

/-- Product expectation over all coordinates for coordinate laws `p i`. -/
theorem avgP_prod_univ {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f : Fin n → W → ℝ) :
    avgP p (fun r => ∏ i, f i (r i)) = ∏ i, ∑ w, p i w * f i w := by
  unfold avgP
  have h : ∀ r : Fin n → W,
      (∏ i, p i (r i)) * (∏ i, f i (r i)) = ∏ i, p i (r i) * f i (r i) := by
    intro r
    rw [Finset.prod_mul_distrib]
  simp_rw [h]
  have hprod := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset W))
    (fun i w => p i w * f i w)
  rw [Fintype.piFinset_univ] at hprod
  exact hprod.symm

/-- Product expectation over any set of distinct coordinates. -/
theorem avgP_prod_subset {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (s : Finset (Fin n)) (f : Fin n → W → ℝ) :
    avgP p (fun r => ∏ i ∈ s, f i (r i)) = ∏ i ∈ s, ∑ w, p i w * f i w := by
  have h := avgP_prod_univ p (fun i w => if i ∈ s then f i w else 1)
  have hL : (fun r : Fin n → W => ∏ i ∈ s, f i (r i)) =
      (fun r => ∏ i, if i ∈ s then f i (r i) else 1) := by
    funext r
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun j _ hj => by simp [hj])]
    apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  have hR : (∏ i, ∑ w, p i w * (if i ∈ s then f i w else (1 : ℝ))) =
      ∏ i ∈ s, ∑ w, p i w * f i w := by
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun j _ hj => by
      have h1 : (∑ w, p j w * (if j ∈ s then f j w else (1 : ℝ))) = ∑ w, p j w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [ite_eq_right hj]
        ring
      rw [h1, (hp j).2])]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro w _
    rw [ite_eq_left hi]
  rw [← hL, hR] at h
  exact h

/-- Expectation of a function of one coordinate. -/
theorem avgP_coord {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (i : Fin n) (f : W → ℝ) :
    avgP p (fun r => f (r i)) = ∑ w, p i w * f w := by
  simpa using avgP_prod_subset p hp {i} (fun _ => f)

/-- Expectation of a product over two distinct coordinates. -/
theorem avgP_pair {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) {i j : Fin n} (hij : i ≠ j) (f g : W → ℝ) :
    avgP p (fun r => f (r i) * g (r j)) =
      (∑ w, p i w * f w) * (∑ w, p j w * g w) := by
  have h := avgP_prod_subset p hp {i, j}
    (fun k w => if k = j then g w else f w)
  have hfun : (fun r : Fin n → W => f (r i) * g (r j)) =
      (fun r => ∏ k ∈ ({i, j} : Finset (Fin n)),
        (if k = j then g (r k) else f (r k))) := by
    funext r
    rw [Finset.prod_pair hij]
    simp [hij, Ne.symm hij]
  rw [hfun, h, Finset.prod_pair hij]
  simp [hij, Ne.symm hij]

/-- Mean of a sum of centred coordinate functions is zero. -/
theorem avgP_sum_mean_zero {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (u : Fin n → W → ℝ)
    (hu : ∀ i, ∑ w, p i w * u i w = 0) :
    avgP p (fun r => ∑ i, u i (r i)) = 0 := by
  rw [avgP_sum p hp Finset.univ (fun i r => u i (r i))]
  simp [avgP_coord p hp, hu]

/-- Second moment of a sum of centred coordinate functions. -/
theorem avgP_sq_sum {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (u : Fin n → W → ℝ)
    (hu : ∀ i, ∑ w, p i w * u i w = 0) :
    avgP p (fun r => (∑ i, u i (r i)) ^ 2) =
      ∑ i, ∑ w, p i w * (u i w) ^ 2 := by
  classical
  have hexp : (fun r : Fin n → W => (∑ i, u i (r i)) ^ 2) =
      (fun r => ∑ i, ∑ j, u i (r i) * u j (r j)) := by
    funext r
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, avgP_sum p hp Finset.univ
    (fun i r => ∑ j, u i (r i) * u j (r j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [avgP_sum p hp Finset.univ (fun j r => u i (r i) * u j (r j))]
  rw [Finset.sum_eq_single i]
  · have hfun : (fun r : Fin n → W => u i (r i) * u i (r i)) =
        (fun r => (fun w => u i w * u i w) (r i)) := rfl
    rw [hfun]
    have h := avgP_coord p hp i (fun w => u i w * u i w)
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · intro j _ hji
    rw [avgP_pair p hp (Ne.symm hji), hu i, hu j, mul_zero]
  · simp

/-- Cross moment of two sums of centred coordinate functions. -/
theorem avgP_mul_sum {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (u v : Fin n → W → ℝ)
    (hu : ∀ i, ∑ w, p i w * u i w = 0) (hv : ∀ i, ∑ w, p i w * v i w = 0) :
    avgP p (fun r => (∑ i, u i (r i)) * (∑ i, v i (r i))) =
      ∑ i, ∑ w, p i w * (u i w * v i w) := by
  classical
  have hexp : (fun r : Fin n → W => (∑ i, u i (r i)) * (∑ i, v i (r i))) =
      (fun r => ∑ i, ∑ j, u i (r i) * v j (r j)) := by
    funext r
    rw [Finset.sum_mul_sum]
  rw [hexp, avgP_sum p hp Finset.univ (fun i r => ∑ j, u i (r i) * v j (r j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [avgP_sum p hp Finset.univ (fun j r => u i (r i) * v j (r j))]
  rw [Finset.sum_eq_single i]
  · have hfun : (fun r : Fin n → W => u i (r i) * v i (r i)) =
        (fun r => (fun w => u i w * v i w) (r i)) := rfl
    rw [hfun]
    have h := avgP_coord p hp i (fun w => u i w * v i w)
    rw [h]
  · intro j _ hji
    rw [avgP_pair p hp (Ne.symm hji), hu i, hv j, zero_mul]
  · simp

/-- Splitting off coordinate `0`: expectation of a product of a function of
coordinate `0` and a function of the remaining coordinates factors. -/
theorem avgP_cons_mul {W : Type*} [Fintype W] {n : ℕ} (p : Fin (n + 1) → W → ℝ)
    (g : W → ℝ) (h : (Fin n → W) → ℝ) :
    avgP p (fun r => g (r 0) * h (fun i => r i.succ)) =
      (∑ x, p 0 x * g x) * avgP (fun i : Fin n => p i.succ) h := by
  rw [avgP_succ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have hx : p 0 x * avgP (fun i : Fin n => p i.succ)
        (fun r => g (((Fin.cons x r : Fin (n + 1) → W) 0)) *
          h (fun i => (Fin.cons x r : Fin (n + 1) → W) i.succ)) =
      (p 0 x * g x) *
        avgP (fun i : Fin n => p i.succ) h := by
    have hcons : ∀ r : Fin n → W,
        g (((Fin.cons x r : Fin (n + 1) → W) 0)) *
            h (fun i => (Fin.cons x r : Fin (n + 1) → W) i.succ) =
          g x * h r := by
      intro r
      simp
    simp_rw [hcons]
    rw [avgP_mul]
    ring
  exact hx

/-- **The four-slot pairing lemma** for independent coordinates with
possibly different laws.  The off-diagonal sums are written as a product
of sums minus the diagonal, which is the form used below. -/
theorem avgP_pairing {W : Type*} [Fintype W] : ∀ (n : ℕ) (p : Fin n → W → ℝ),
    (∀ i, IsPmf (p i)) → ∀ (u v : Fin n → W → ℝ),
    (∀ i, ∑ w, p i w * u i w = 0) → (∀ i, ∑ w, p i w * v i w = 0) →
    avgP p (fun r => (∑ i, u i (r i)) ^ 2 * (∑ i, v i (r i)) ^ 2) =
      (∑ i, ∑ w, p i w * ((u i w) ^ 2 * (v i w) ^ 2)) +
      ((∑ i, ∑ w, p i w * (u i w) ^ 2) * (∑ i, ∑ w, p i w * (v i w) ^ 2) -
        ∑ i, (∑ w, p i w * (u i w) ^ 2) * (∑ w, p i w * (v i w) ^ 2)) +
      2 * ((∑ i, ∑ w, p i w * (u i w * v i w)) ^ 2 -
        ∑ i, (∑ w, p i w * (u i w * v i w)) ^ 2) := by
  intro n
  induction n with
  | zero =>
      intro p hp u v _ _
      have h0 : (fun r : Fin 0 → W =>
          (∑ i, u i (r i)) ^ 2 * (∑ i, v i (r i)) ^ 2) = fun _ => (0 : ℝ) := by
        funext r
        simp
      rw [h0, avgP_const p hp]
      simp
  | succ n ih =>
      intro p hp u v hu hv
      classical
      set pt : Fin n → W → ℝ := fun i => p i.succ with hpt
      set ut : Fin n → W → ℝ := fun i => u i.succ with hut
      set vt : Fin n → W → ℝ := fun i => v i.succ with hvt
      have hpt_pmf : ∀ i, IsPmf (pt i) := fun i => hp i.succ
      have hut0 : ∀ i, ∑ w, pt i w * ut i w = 0 := fun i => hu i.succ
      have hvt0 : ∀ i, ∑ w, pt i w * vt i w = 0 := fun i => hv i.succ
      have ih_rest := ih pt hpt_pmf ut vt hut0 hvt0
      -- Tail sums.
      set A : (Fin n → W) → ℝ := fun r => ∑ i, ut i (r i) with hA
      set B : (Fin n → W) → ℝ := fun r => ∑ i, vt i (r i) with hB
      have hEA : avgP pt A = 0 := avgP_sum_mean_zero pt hpt_pmf ut hut0
      have hEB : avgP pt B = 0 := avgP_sum_mean_zero pt hpt_pmf vt hvt0
      have hEA2 : avgP pt (fun r => (A r) ^ 2) =
          ∑ i, ∑ w, pt i w * (ut i w) ^ 2 := avgP_sq_sum pt hpt_pmf ut hut0
      have hEB2 : avgP pt (fun r => (B r) ^ 2) =
          ∑ i, ∑ w, pt i w * (vt i w) ^ 2 := avgP_sq_sum pt hpt_pmf vt hvt0
      have hEAB : avgP pt (fun r => A r * B r) =
          ∑ i, ∑ w, pt i w * (ut i w * vt i w) :=
        avgP_mul_sum pt hpt_pmf ut vt hut0 hvt0
      -- Pointwise expansion, separating coordinate 0 from the tail.
      have hfun : (fun r : Fin (n + 1) → W =>
            (∑ i, u i (r i)) ^ 2 * (∑ i, v i (r i)) ^ 2) =
          (fun r => (1 : ℝ) * (A (fun i => r i.succ) ^ 2 * B (fun i => r i.succ) ^ 2)
            + ((v 0 (r 0)) ^ 2) * (A (fun i => r i.succ)) ^ 2
            + ((u 0 (r 0)) ^ 2) * (B (fun i => r i.succ)) ^ 2
            + (4 * u 0 (r 0) * v 0 (r 0)) * (A (fun i => r i.succ) * B (fun i => r i.succ))
            + ((u 0 (r 0)) ^ 2 * (v 0 (r 0)) ^ 2) * (1 : ℝ)
            + (v 0 (r 0)) * (2 * A (fun i => r i.succ) ^ 2 * B (fun i => r i.succ))
            + (u 0 (r 0)) * (2 * A (fun i => r i.succ) * B (fun i => r i.succ) ^ 2)
            + (u 0 (r 0) * (v 0 (r 0)) ^ 2) * (2 * A (fun i => r i.succ))
            + ((u 0 (r 0)) ^ 2 * v 0 (r 0)) * (2 * B (fun i => r i.succ))) := by
        funext r
        have hs1 : (∑ i, u i (r i)) = u 0 (r 0) + A (fun i => r i.succ) := by
          rw [Fin.sum_univ_succ, hA, hut]
        have hs2 : (∑ i, v i (r i)) = v 0 (r 0) + B (fun i => r i.succ) := by
          rw [Fin.sum_univ_succ, hB, hvt]
        rw [hs1, hs2]
        ring
      -- Evaluate the nine terms.
      have hterm1 : avgP p (fun r => (1 : ℝ) *
            (A (fun i => r i.succ) ^ 2 * B (fun i => r i.succ) ^ 2)) =
          avgP pt (fun r => (A r) ^ 2 * (B r) ^ 2) := by
        rw [avgP_cons_mul p (fun _ => (1 : ℝ))
          (fun r => (A r) ^ 2 * (B r) ^ 2)]
        simp only [hpt]
        simp [(hp 0).2]
      have hterm2 : avgP p (fun r => ((v 0 (r 0)) ^ 2) * (A (fun i => r i.succ)) ^ 2) =
          (∑ w, p 0 w * (v 0 w) ^ 2) * (∑ i, ∑ w, pt i w * (ut i w) ^ 2) := by
        rw [show (fun r : Fin (n + 1) → W => ((v 0 (r 0)) ^ 2) * (A (fun i => r i.succ)) ^ 2) =
          (fun r => (fun w => (v 0 w) ^ 2) (r 0) * (fun r => (A r) ^ 2) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => (v 0 w) ^ 2) (fun r => (A r) ^ 2), hEA2]
      have hterm3 : avgP p (fun r => ((u 0 (r 0)) ^ 2) * (B (fun i => r i.succ)) ^ 2) =
          (∑ w, p 0 w * (u 0 w) ^ 2) * (∑ i, ∑ w, pt i w * (vt i w) ^ 2) := by
        rw [show (fun r : Fin (n + 1) → W => ((u 0 (r 0)) ^ 2) * (B (fun i => r i.succ)) ^ 2) =
          (fun r => (fun w => (u 0 w) ^ 2) (r 0) * (fun r => (B r) ^ 2) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => (u 0 w) ^ 2) (fun r => (B r) ^ 2), hEB2]
      have hterm4 : avgP p (fun r => (4 * u 0 (r 0) * v 0 (r 0)) *
            (A (fun i => r i.succ) * B (fun i => r i.succ))) =
          4 * (∑ w, p 0 w * (u 0 w * v 0 w)) *
            (∑ i, ∑ w, pt i w * (ut i w * vt i w)) := by
        rw [show (fun r : Fin (n + 1) → W => (4 * u 0 (r 0) * v 0 (r 0)) *
            (A (fun i => r i.succ) * B (fun i => r i.succ))) =
          (fun r => (fun w => 4 * u 0 w * v 0 w) (r 0) *
            (fun r => A r * B r) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => 4 * u 0 w * v 0 w) (fun r => A r * B r), hEAB]
        have h4 : (∑ w, p 0 w * (4 * u 0 w * v 0 w)) =
            4 * ∑ w, p 0 w * (u 0 w * v 0 w) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          ring
        rw [h4]
      have hterm5 : avgP p (fun r => ((u 0 (r 0)) ^ 2 * (v 0 (r 0)) ^ 2) * (1 : ℝ)) =
          ∑ w, p 0 w * ((u 0 w) ^ 2 * (v 0 w) ^ 2) := by
        rw [show (fun r : Fin (n + 1) → W =>
            ((u 0 (r 0)) ^ 2 * (v 0 (r 0)) ^ 2) * (1 : ℝ)) =
          (fun r => (fun w => (u 0 w) ^ 2 * (v 0 w) ^ 2) (r 0) *
            (fun _ => (1 : ℝ)) (fun i : Fin n => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => (u 0 w) ^ 2 * (v 0 w) ^ 2) (fun _ => (1 : ℝ)),
          avgP_const pt hpt_pmf, mul_one]
      have hterm6 : avgP p (fun r => (v 0 (r 0)) *
            (2 * A (fun i => r i.succ) ^ 2 * B (fun i => r i.succ))) = 0 := by
        rw [show (fun r : Fin (n + 1) → W => (v 0 (r 0)) *
            (2 * A (fun i => r i.succ) ^ 2 * B (fun i => r i.succ))) =
          (fun r => (fun w => v 0 w) (r 0) *
            (fun r => 2 * A r ^ 2 * B r) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => v 0 w) (fun r => 2 * A r ^ 2 * B r), hv 0,
          zero_mul]
      have hterm7 : avgP p (fun r => (u 0 (r 0)) *
            (2 * A (fun i => r i.succ) * B (fun i => r i.succ) ^ 2)) = 0 := by
        rw [show (fun r : Fin (n + 1) → W => (u 0 (r 0)) *
            (2 * A (fun i => r i.succ) * B (fun i => r i.succ) ^ 2)) =
          (fun r => (fun w => u 0 w) (r 0) *
            (fun r => 2 * A r * B r ^ 2) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => u 0 w) (fun r => 2 * A r * B r ^ 2), hu 0,
          zero_mul]
      have hterm8 : avgP p (fun r => (u 0 (r 0) * (v 0 (r 0)) ^ 2) *
            (2 * A (fun i => r i.succ))) = 0 := by
        rw [show (fun r : Fin (n + 1) → W => (u 0 (r 0) * (v 0 (r 0)) ^ 2) *
            (2 * A (fun i => r i.succ))) =
          (fun r => (fun w => u 0 w * (v 0 w) ^ 2) (r 0) *
            (fun r => 2 * A r) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => u 0 w * (v 0 w) ^ 2) (fun r => 2 * A r)]
        have h2A : avgP pt (fun r => 2 * A r) = 0 := by
          rw [avgP_mul, hEA, mul_zero]
        rw [h2A, mul_zero]
      have hterm9 : avgP p (fun r => ((u 0 (r 0)) ^ 2 * v 0 (r 0)) *
            (2 * B (fun i => r i.succ))) = 0 := by
        rw [show (fun r : Fin (n + 1) → W => ((u 0 (r 0)) ^ 2 * v 0 (r 0)) *
            (2 * B (fun i => r i.succ))) =
          (fun r => (fun w => (u 0 w) ^ 2 * v 0 w) (r 0) *
            (fun r => 2 * B r) (fun i => r i.succ)) from rfl,
          avgP_cons_mul p (fun w => (u 0 w) ^ 2 * v 0 w) (fun r => 2 * B r)]
        have h2B : avgP pt (fun r => 2 * B r) = 0 := by
          rw [avgP_mul, hEB, mul_zero]
        rw [h2B, mul_zero]
      -- Split the right-hand aggregate sums at coordinate 0.
      have hD : (∑ i, ∑ w, p i w * ((u i w) ^ 2 * (v i w) ^ 2)) =
          (∑ w, p 0 w * ((u 0 w) ^ 2 * (v 0 w) ^ 2)) +
            ∑ i, ∑ w, pt i w * ((ut i w) ^ 2 * (vt i w) ^ 2) := by
        rw [Fin.sum_univ_succ]
      have hU2 : (∑ i, ∑ w, p i w * (u i w) ^ 2) =
          (∑ w, p 0 w * (u 0 w) ^ 2) + ∑ i, ∑ w, pt i w * (ut i w) ^ 2 := by
        rw [Fin.sum_univ_succ]
      have hV2 : (∑ i, ∑ w, p i w * (v i w) ^ 2) =
          (∑ w, p 0 w * (v 0 w) ^ 2) + ∑ i, ∑ w, pt i w * (vt i w) ^ 2 := by
        rw [Fin.sum_univ_succ]
      have hM : (∑ i, ∑ w, p i w * (u i w * v i w)) =
          (∑ w, p 0 w * (u 0 w * v 0 w)) +
            ∑ i, ∑ w, pt i w * (ut i w * vt i w) := by
        rw [Fin.sum_univ_succ]
      have hdiagUV : (∑ i, (∑ w, p i w * (u i w) ^ 2) *
            (∑ w, p i w * (v i w) ^ 2)) =
          (∑ w, p 0 w * (u 0 w) ^ 2) * (∑ w, p 0 w * (v 0 w) ^ 2) +
            ∑ i, (∑ w, pt i w * (ut i w) ^ 2) * (∑ w, pt i w * (vt i w) ^ 2) := by
        rw [Fin.sum_univ_succ]
      have hdiagM : (∑ i, (∑ w, p i w * (u i w * v i w)) ^ 2) =
          (∑ w, p 0 w * (u 0 w * v 0 w)) ^ 2 +
            ∑ i, (∑ w, pt i w * (ut i w * vt i w)) ^ 2 := by
        rw [Fin.sum_univ_succ]
      rw [hfun]
      repeat rw [avgP_add]
      rw [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7, hterm8, hterm9,
        hD, hU2, hV2, hM, hdiagUV, hdiagM]
      simp only [hpt, hut, hvt] at ih_rest ⊢
      linear_combination ih_rest

end

end AssemblyP1.Noisy5BLGuardQ3
