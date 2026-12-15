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
    rw [Finset.prod_pair hij, ite_eq_right hij, ite_eq_left rfl]
  rw [hfun, h, Finset.prod_pair hij]
  simp [hij]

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

/-! ## The centred channel factor at one coordinate -/

/-- The centred indicator of letter `a` at one coordinate, as a function of
the observed letter at that coordinate. -/
def etaCoord {L : ℕ} (W : DNARead L) (i : Fin L) (a x : DNA) : ℝ :=
  (if x = a then (1 : ℝ) else 0) - baseChannel (1 / 20) (W i) a

theorem etaCoord_apply {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) (y : DNARead L) :
    etaCoord W i a (y i) = eta W i a y := rfl

/-- The coordinate laws of the product channel with clean template `W`. -/
def chanLaws {L : ℕ} (W : DNARead L) (i : Fin L) : DNA → ℝ :=
  fun a => baseChannel (1 / 20) (W i) a

theorem chanLaws_isPmf {L : ℕ} (W : DNARead L) (i : Fin L) : IsPmf (chanLaws W i) :=
  ⟨fun a => baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _,
    baseChannel_sum _ _⟩

/-- One-position indicator expectation under the channel. -/
theorem sum_chan_indicator {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ x : DNA, baseChannel (1 / 20) (W i) x * (if x = a then (1 : ℝ) else 0)) =
      baseChannel (1 / 20) (W i) a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [ite_eq_right hb, mul_zero]
  · simp

/-- `etaCoord` has channel mean zero. -/
theorem sum_etaCoord {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ x : DNA, chanLaws W i x * etaCoord W i a x) = 0 := by
  simp only [chanLaws, etaCoord]
  have hpt : ∀ x : DNA, baseChannel (1 / 20) (W i) x *
        ((if x = a then (1 : ℝ) else 0) - baseChannel (1 / 20) (W i) a) =
      baseChannel (1 / 20) (W i) x * (if x = a then (1 : ℝ) else 0) -
        baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) x := by
    intro x
    ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib,
    sum_chan_indicator]
  have h2 : (∑ x : DNA, baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) x) =
      baseChannel (1 / 20) (W i) a := by
    rw [← Finset.mul_sum, baseChannel_sum, mul_one]
  rw [h2, sub_self]

/-- The channel second moment of `etaCoord`: `E eta^2 = q (1 - q)`. -/
theorem sum_etaCoord_sq {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ x : DNA, baseChannel (1 / 20) (W i) x * (etaCoord W i a x) ^ 2) =
      baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a) := by
  simp only [etaCoord]
  set q : ℝ := baseChannel (1 / 20) (W i) a with hq
  have hpt : ∀ x : DNA, baseChannel (1 / 20) (W i) x *
        ((if x = a then (1 : ℝ) else 0) - q) ^ 2 =
      baseChannel (1 / 20) (W i) x * (if x = a then (1 : ℝ) else 0) -
        2 * q * (baseChannel (1 / 20) (W i) x * (if x = a then (1 : ℝ) else 0)) +
        q ^ 2 * baseChannel (1 / 20) (W i) x := by
    intro x
    by_cases h : x = a <;> simp [h] <;> ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_chan_indicator]
  have h2 : (∑ x : DNA, 2 * q * (baseChannel (1 / 20) (W i) x *
        (if x = a then (1 : ℝ) else 0))) = 2 * q * q := by
    rw [← Finset.mul_sum, sum_chan_indicator]
  have h3 : (∑ x : DNA, q ^ 2 * baseChannel (1 / 20) (W i) x) = q ^ 2 := by
    rw [← Finset.mul_sum, baseChannel_sum, mul_one]
  rw [h2, h3]
  ring

/-- The channel cross moment of two different letters. -/
theorem sum_etaCoord_mul {L : ℕ} (W : DNARead L) (i : Fin L) {a b : DNA} (hab : a ≠ b) :
    (∑ x : DNA, baseChannel (1 / 20) (W i) x *
        (etaCoord W i a x * etaCoord W i b x)) =
      -(baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) b) := by
  simp only [etaCoord]
  set qa : ℝ := baseChannel (1 / 20) (W i) a with hqa
  set qb : ℝ := baseChannel (1 / 20) (W i) b with hqb
  have hpt : ∀ x : DNA, baseChannel (1 / 20) (W i) x *
        (((if x = a then (1 : ℝ) else 0) - qa) * ((if x = b then (1 : ℝ) else 0) - qb)) =
      baseChannel (1 / 20) (W i) x *
          ((if x = a then (1 : ℝ) else 0) * (if x = b then (1 : ℝ) else 0)) -
        qb * (baseChannel (1 / 20) (W i) x * (if x = a then (1 : ℝ) else 0)) -
        qa * (baseChannel (1 / 20) (W i) x * (if x = b then (1 : ℝ) else 0)) +
        qa * qb * baseChannel (1 / 20) (W i) x := by
    intro x
    ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : DNA, baseChannel (1 / 20) (W i) x *
        ((if x = a then (1 : ℝ) else 0) * (if x = b then (1 : ℝ) else 0))) = 0 := by
    have h0 : ∀ x : DNA, baseChannel (1 / 20) (W i) x *
        ((if x = a then (1 : ℝ) else 0) * (if x = b then (1 : ℝ) else 0)) = 0 := by
      intro x
      by_cases h : x = a
      · have hnb : x ≠ b := fun hb => hab (h.symm.trans hb)
        rw [ite_eq_right hnb, mul_zero, mul_zero]
      · rw [ite_eq_right h, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl (fun x _ => h0 x)]
    simp
  have h2 : (∑ x : DNA, qb * (baseChannel (1 / 20) (W i) x *
        (if x = a then (1 : ℝ) else 0))) = qb * qa := by
    rw [← Finset.mul_sum, sum_chan_indicator, ← hqa]
  have h3 : (∑ x : DNA, qa * (baseChannel (1 / 20) (W i) x *
        (if x = b then (1 : ℝ) else 0))) = qa * qb := by
    rw [← Finset.mul_sum, sum_chan_indicator, ← hqb]
  have h4 : (∑ x : DNA, qa * qb * baseChannel (1 / 20) (W i) x) = qa * qb := by
    rw [← Finset.mul_sum, baseChannel_sum, mul_one]
  rw [h1, h2, h3, h4]
  ring

/-! ## Per-position channel power sums -/

theorem baseChannel_self (c : DNA) : baseChannel (1 / 20) c c = 19 / 20 := by
  norm_num [baseChannel]

theorem baseChannel_ne {c a : DNA} (h : a ≠ c) : baseChannel (1 / 20) c a = 1 / 60 := by
  unfold baseChannel
  rw [ite_eq_right (Ne.symm h)]
  norm_num

/-- The `k`-th power sum of a 5% channel row: `(19/20)^k + 3 (1/60)^k`. -/
theorem sum_baseChannel_pow (c : DNA) (k : ℕ) :
    (∑ a : DNA, (baseChannel (1 / 20) c a) ^ k) =
      (19 / 20 : ℝ) ^ k + 3 * (1 / 60 : ℝ) ^ k := by
  classical
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset DNA)
    (fun a => (baseChannel (1 / 20) c a) ^ k) (Finset.mem_univ c)
  rw [← hsplit]
  have herase : (∑ a ∈ Finset.univ.erase c, (baseChannel (1 / 20) c a) ^ k) =
      3 * (1 / 60 : ℝ) ^ k := by
    have hterm : ∀ a ∈ Finset.univ.erase c, (baseChannel (1 / 20) c a) ^ k =
        (1 / 60 : ℝ) ^ k := by
      intro a ha
      have hne : a ≠ c := (Finset.mem_erase.mp ha).1
      rw [baseChannel_ne hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : (Finset.univ.erase c).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      have h4 : Fintype.card DNA = 4 := by decide
      rw [h4]
    rw [hcard, nsmul_eq_mul]
    norm_num
  rw [herase, baseChannel_self]

theorem sum_baseChannel_sq (c : DNA) :
    (∑ a : DNA, (baseChannel (1 / 20) c a) ^ 2) = 271 / 300 := by
  rw [sum_baseChannel_pow]
  norm_num

theorem sum_baseChannel_cube (c : DNA) :
    (∑ a : DNA, (baseChannel (1 / 20) c a) ^ 3) = 15433 / 18000 := by
  rw [sum_baseChannel_pow]
  norm_num

theorem sum_baseChannel_mul_one_sub (c : DNA) :
    (∑ a : DNA, baseChannel (1 / 20) c a * (1 - baseChannel (1 / 20) c a)) = 29 / 300 := by
  have hpt : ∀ a : DNA, baseChannel (1 / 20) c a * (1 - baseChannel (1 / 20) c a) =
      baseChannel (1 / 20) c a - (baseChannel (1 / 20) c a) ^ 2 := fun a => by ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib,
    baseChannel_sum, sum_baseChannel_sq]
  norm_num

/-- Pointwise in the observed letter: `sum_a eta_a(x)^2 = 1 - 2 q_x + sum_a q_a^2`. -/
theorem sum_etaCoord_sq_apply {L : ℕ} (W : DNARead L) (i : Fin L) (x : DNA) :
    (∑ a : DNA, (etaCoord W i a x) ^ 2) =
      1 - 2 * baseChannel (1 / 20) (W i) x +
        ∑ a : DNA, (baseChannel (1 / 20) (W i) a) ^ 2 := by
  have hpt : ∀ a : DNA, (etaCoord W i a x) ^ 2 =
      (if x = a then (1 : ℝ) else 0) -
        2 * baseChannel (1 / 20) (W i) a * (if x = a then (1 : ℝ) else 0) +
        (baseChannel (1 / 20) (W i) a) ^ 2 := by
    intro a
    unfold etaCoord
    by_cases h : x = a
    · rw [ite_eq_left h]
      ring
    · rw [ite_eq_right h]
      ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h1 : (∑ a : DNA, (if x = a then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
    · simp
  have h2 : (∑ a : DNA, 2 * baseChannel (1 / 20) (W i) a *
        (if x = a then (1 : ℝ) else 0)) = 2 * baseChannel (1 / 20) (W i) x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), mul_zero]
    · simp
  rw [h1, h2]

/-- **The summed fourth moment at one position**:
`sum_{a,b} E[eta_a^2 eta_b^2] = kappa + (29/300)^2` with `kappa = 931/5625`. -/
theorem sum_ab_etaCoord {L : ℕ} (W : DNARead L) (i : Fin L) :
    (∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
        ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) =
      931 / 5625 + (29 / 300 : ℝ) ^ 2 := by
  classical
  set s2 : ℝ := ∑ a : DNA, (baseChannel (1 / 20) (W i) a) ^ 2 with hs2
  have hs2val : s2 = 271 / 300 := sum_baseChannel_sq _
  have hswap : (∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
        ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) =
      ∑ x : DNA, chanLaws W i x *
        ((∑ a : DNA, (etaCoord W i a x) ^ 2) * (∑ b : DNA, (etaCoord W i b x) ^ 2)) := by
    calc (∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2))
        = ∑ b : DNA, ∑ a : DNA, ∑ x : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := Finset.sum_comm
      _ = ∑ b : DNA, ∑ x : DNA, ∑ a : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
      _ = ∑ x : DNA, ∑ b : DNA, ∑ a : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := Finset.sum_comm
      _ = ∑ x : DNA, ∑ a : DNA, ∑ b : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
      _ = ∑ x : DNA, chanLaws W i x *
            ((∑ a : DNA, (etaCoord W i a x) ^ 2) *
              (∑ b : DNA, (etaCoord W i b x) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
  rw [hswap]
  have hterm : ∀ x : DNA, chanLaws W i x *
        ((∑ a : DNA, (etaCoord W i a x) ^ 2) * (∑ b : DNA, (etaCoord W i b x) ^ 2)) =
      (1 + s2) ^ 2 * baseChannel (1 / 20) (W i) x -
        4 * (1 + s2) * (baseChannel (1 / 20) (W i) x * baseChannel (1 / 20) (W i) x) +
        4 * (baseChannel (1 / 20) (W i) x * (baseChannel (1 / 20) (W i) x) ^ 2) := by
    intro x
    rw [sum_etaCoord_sq_apply W i x, ← hs2]
    simp only [chanLaws]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hq2 : (∑ x : DNA, baseChannel (1 / 20) (W i) x * baseChannel (1 / 20) (W i) x) =
      s2 := by
    rw [hs2]
    apply Finset.sum_congr rfl
    intro x _
    rw [pow_two]
  have hq3 : (∑ x : DNA, baseChannel (1 / 20) (W i) x *
        (baseChannel (1 / 20) (W i) x) ^ 2) = 15433 / 18000 := by
    have h3 : ∀ x : DNA, baseChannel (1 / 20) (W i) x *
        (baseChannel (1 / 20) (W i) x) ^ 2 = (baseChannel (1 / 20) (W i) x) ^ 3 :=
      fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => h3 x)]
    exact sum_baseChannel_cube _
  have e1 : (∑ x : DNA, (1 + s2) ^ 2 * baseChannel (1 / 20) (W i) x) = (1 + s2) ^ 2 := by
    rw [← Finset.mul_sum, baseChannel_sum, mul_one]
  have e2 : (∑ x : DNA, 4 * (1 + s2) *
        (baseChannel (1 / 20) (W i) x * baseChannel (1 / 20) (W i) x)) =
      4 * (1 + s2) * s2 := by
    rw [← Finset.mul_sum, hq2]
  have e3 : (∑ x : DNA, 4 * (baseChannel (1 / 20) (W i) x *
        (baseChannel (1 / 20) (W i) x) ^ 2)) = 4 * (15433 / 18000 : ℝ) := by
    rw [← Finset.mul_sum, hq3]
  rw [e1, e2, e3, hs2val]
  norm_num

/-! ## The summed covariances `sigmaW`, `mW`, `MW` and their bound -/

/-- `sigma_a = sum_i q_{ia} (1 - q_{ia})`: the window variance of `X_a`. -/
def sigmaW {L : ℕ} (W : DNARead L) (a : DNA) : ℝ :=
  ∑ i : Fin L, baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)

/-- `m_{ab} = sum_i q_{ia} q_{ib}` for `a != b`. -/
def mW {L : ℕ} (W : DNARead L) (a b : DNA) : ℝ :=
  ∑ i : Fin L, baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) b

/-- The summed covariance `M_{ab} = sigma_a` on the diagonal, `-m_{ab}` off it. -/
def MW {L : ℕ} (W : DNARead L) (a b : DNA) : ℝ :=
  if a = b then sigmaW W a else -mW W a b

theorem baseChannel_le_one (c a : DNA) : baseChannel (1 / 20) c a ≤ 1 := by
  by_cases h : c = a
  · rw [h, baseChannel_self]
    norm_num
  · rw [baseChannel_ne (Ne.symm h)]
    norm_num

theorem q_mul_one_sub_nonneg (c a : DNA) :
    0 ≤ baseChannel (1 / 20) c a * (1 - baseChannel (1 / 20) c a) := by
  apply mul_nonneg (baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _)
  have h := baseChannel_le_one c a
  linarith

theorem q_mul_one_sub_le (c a : DNA) :
    baseChannel (1 / 20) c a * (1 - baseChannel (1 / 20) c a) ≤ 19 / 400 := by
  by_cases h : c = a
  · subst h
    rw [baseChannel_self]
    norm_num
  · rw [baseChannel_ne (Ne.symm h)]
    norm_num

theorem q_mul_le {a b : DNA} (hab : a ≠ b) (c : DNA) :
    baseChannel (1 / 20) c a * baseChannel (1 / 20) c b ≤ 19 / 1200 := by
  by_cases ha : c = a
  · have hb : c ≠ b := fun h => hab (ha.symm.trans h)
    have hca : baseChannel (1 / 20) c a = 19 / 20 := by
      rw [ha]
      exact baseChannel_self a
    rw [hca, baseChannel_ne (Ne.symm hb)]
    norm_num
  · by_cases hb : c = b
    · have hcb : baseChannel (1 / 20) c b = 19 / 20 := by
        rw [hb]
        exact baseChannel_self b
      rw [baseChannel_ne (Ne.symm ha), hcb]
      norm_num
    · rw [baseChannel_ne (Ne.symm ha), baseChannel_ne (Ne.symm hb)]
      norm_num

theorem sigmaW_nonneg {L : ℕ} (W : DNARead L) (a : DNA) : 0 ≤ sigmaW W a :=
  Finset.sum_nonneg (fun _i _ => q_mul_one_sub_nonneg _ _)

theorem sigmaW_le {L : ℕ} (W : DNARead L) (a : DNA) :
    sigmaW W a ≤ 19 * (L : ℝ) / 400 := by
  unfold sigmaW
  calc (∑ i : Fin L, baseChannel (1 / 20) (W i) a *
        (1 - baseChannel (1 / 20) (W i) a))
      ≤ ∑ _i : Fin L, (19 / 400 : ℝ) :=
        Finset.sum_le_sum (fun _i _ => q_mul_one_sub_le _ _)
    _ = 19 * (L : ℝ) / 400 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem sigmaW_sum {L : ℕ} (W : DNARead L) :
    (∑ a : DNA, sigmaW W a) = 29 * (L : ℝ) / 300 := by
  unfold sigmaW
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin L, (∑ a : DNA, baseChannel (1 / 20) (W i) a *
      (1 - baseChannel (1 / 20) (W i) a)) = 29 / 300 :=
    fun i => sum_baseChannel_mul_one_sub _
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mW_nonneg {L : ℕ} (W : DNARead L) (a b : DNA) : 0 ≤ mW W a b :=
  Finset.sum_nonneg (fun _i _ => mul_nonneg
    (baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _)
    (baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _))

theorem mW_le {L : ℕ} (W : DNARead L) {a b : DNA} (hab : a ≠ b) :
    mW W a b ≤ 19 * (L : ℝ) / 1200 := by
  unfold mW
  calc (∑ i : Fin L, baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) b)
      ≤ ∑ _i : Fin L, (19 / 1200 : ℝ) :=
        Finset.sum_le_sum (fun _i _ => q_mul_le hab _)
    _ = 19 * (L : ℝ) / 1200 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem sum_mW_erase {L : ℕ} (W : DNARead L) (a : DNA) :
    (∑ b ∈ Finset.univ.erase a, mW W a b) = sigmaW W a := by
  classical
  unfold mW sigmaW
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  have hsplit : baseChannel (1 / 20) (W i) a +
      (∑ b ∈ Finset.univ.erase a, baseChannel (1 / 20) (W i) b) = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact baseChannel_sum _ _
  have hinner : (∑ b ∈ Finset.univ.erase a, baseChannel (1 / 20) (W i) b) =
      1 - baseChannel (1 / 20) (W i) a := by linarith
  rw [hinner]

/-- **The `M` bound**: `sum_{a,b} M_{ab}^2 <= 551 L^2 / 90000`. -/
theorem sum_MW_sq_le {L : ℕ} (W : DNARead L) :
    (∑ a : DNA, ∑ b : DNA, (MW W a b) ^ 2) ≤ 551 * (L : ℝ) ^ 2 / 90000 := by
  classical
  have hsplit : (∑ a : DNA, ∑ b : DNA, (MW W a b) ^ 2) =
      (∑ a : DNA, (sigmaW W a) ^ 2) +
        ∑ a : DNA, ∑ b ∈ Finset.univ.erase a, (mW W a b) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have h := Finset.add_sum_erase (Finset.univ : Finset DNA)
      (fun b => (MW W a b) ^ 2) (Finset.mem_univ a)
    rw [← h]
    have hdiag : MW W a a = sigmaW W a := ite_eq_left rfl
    rw [hdiag]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
    have hMW : MW W a b = -mW W a b := ite_eq_right (Ne.symm hbne)
    rw [hMW]
    ring
  rw [hsplit]
  have hdiag_le : (∑ a : DNA, (sigmaW W a) ^ 2) ≤
      (19 * (L : ℝ) / 400) * (29 * (L : ℝ) / 300) := by
    calc (∑ a : DNA, (sigmaW W a) ^ 2)
        ≤ ∑ a : DNA, (19 * (L : ℝ) / 400) * sigmaW W a := by
          apply Finset.sum_le_sum
          intro a _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (sigmaW_le W a) (sigmaW_nonneg W a)
      _ = (19 * (L : ℝ) / 400) * (∑ a : DNA, sigmaW W a) := by rw [Finset.mul_sum]
      _ = (19 * (L : ℝ) / 400) * (29 * (L : ℝ) / 300) := by rw [sigmaW_sum]
  have hoff_le : (∑ a : DNA, ∑ b ∈ Finset.univ.erase a, (mW W a b) ^ 2) ≤
      (19 * (L : ℝ) / 1200) * (29 * (L : ℝ) / 300) := by
    have hterm : ∀ a : DNA, (∑ b ∈ Finset.univ.erase a, (mW W a b) ^ 2) ≤
        (19 * (L : ℝ) / 1200) * sigmaW W a := by
      intro a
      rw [← sum_mW_erase W a, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hb
      have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mW_le W (Ne.symm hbne)) (mW_nonneg W a b)
    calc (∑ a : DNA, ∑ b ∈ Finset.univ.erase a, (mW W a b) ^ 2)
        ≤ ∑ a : DNA, (19 * (L : ℝ) / 1200) * sigmaW W a :=
          Finset.sum_le_sum (fun a _ => hterm a)
      _ = (19 * (L : ℝ) / 1200) * (∑ a : DNA, sigmaW W a) := by rw [Finset.mul_sum]
      _ = (19 * (L : ℝ) / 1200) * (29 * (L : ℝ) / 300) := by rw [sigmaW_sum]
  have hearith : (19 * (L : ℝ) / 400) * (29 * (L : ℝ) / 300) +
        (19 * (L : ℝ) / 1200) * (29 * (L : ℝ) / 300) =
      551 * (L : ℝ) ^ 2 / 90000 := by ring
  linarith

/-! ## The window variance identity and the bound `Var(Z*) <= L^2/2` -/

theorem avgP_chanLaws_eq {L : ℕ} (W : DNARead L) (f : DNARead L → ℝ) :
    avgP (fun i => baseChannel (1 / 20) (W i)) f = avgP (chanLaws W) f := rfl

theorem windowMean_eq_avgP {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) (t : Fin S.len) :
    windowMean S f t = avgP (chanLaws (S.window L t)) f := by
  unfold windowMean avgP chanLaws
  simp only [readChannel]

/-- The channel mean count at one window. -/
theorem sum_baseChannel_eq_window {L : ℕ} (W : DNARead L) (a : DNA) :
    (∑ i : Fin L, baseChannel (1 / 20) (W i) a) =
      (L : ℝ) / 60 + lam5 * (readCount W a : ℝ) := by
  have hpt : ∀ i : Fin L, baseChannel (1 / 20) (W i) a =
      1 / 60 + lam5 * (if W i = a then (1 : ℝ) else 0) := by
    intro i
    by_cases h : W i = a
    · have hca : baseChannel (1 / 20) (W i) a = 19 / 20 := by
        rw [h]
        exact baseChannel_self _
      rw [hca, ite_eq_left h]
      norm_num [lam5]
    · rw [baseChannel_ne (Ne.symm h), ite_eq_right h]
      norm_num
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← readCount_cast, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At `h = L` every window has the same channel letter means `mLetter`. -/
theorem sum_q_eq_mLetter {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (t : Fin S.len) (a : DNA) :
    (∑ i : Fin L, baseChannel (1 / 20) (S.window L t i) a) = mLetter S L a := by
  rw [sum_baseChannel_eq_window]
  have hrc : readCount (S.window L t) a = genomeCount S a := by
    rw [← hSL]
    exact readCount_window_full S t a
  rw [hrc]
  have hL0 : (L : ℝ) ≠ 0 := by
    rw [← hSL]
    exact_mod_cast (Nat.ne_of_gt S.len_pos)
  unfold mLetter genomeFreq
  rw [hSL]
  field_simp

/-- At `h = L`, `Z*` of one read is the sum of squared centred sums. -/
theorem Zstar_eq_sum_etaCoord {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (t : Fin S.len)
    (y : DNARead L) :
    Zstar S y = ∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2 := by
  unfold Zstar
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [readCount_cast, ← sum_q_eq_mLetter S hSL t a, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- The window mean of `Z*` at `h = L` is `29L/300`. -/
theorem windowMean_Zstar {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (t : Fin S.len) :
    windowMean S (Zstar (L := L) S) t = 29 * (L : ℝ) / 300 := by
  rw [windowMean_eq_avgP]
  have hfun : (Zstar (L := L) S) =
      (fun y => ∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) :=
    funext fun y => Zstar_eq_sum_etaCoord S hSL t y
  rw [hfun, avgP_sum _ (fun i => chanLaws_isPmf _ i)]
  have hterm : ∀ a : DNA, avgP (chanLaws (S.window L t))
        (fun y => (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) =
      sigmaW (S.window L t) a := by
    intro a
    rw [avgP_sq_sum _ (fun i => chanLaws_isPmf _ i) _ (fun i => sum_etaCoord _ i a)]
    unfold sigmaW
    apply Finset.sum_congr rfl
    intro i _
    simp only [chanLaws]
    exact sum_etaCoord_sq _ i a
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  exact sigmaW_sum _

/-- The one-position covariance `M_i(a,b) = E[eta_{ia} eta_{ib}]`. -/
def Mi {L : ℕ} (W : DNARead L) (i : Fin L) (a b : DNA) : ℝ :=
  ∑ x : DNA, chanLaws W i x * (etaCoord W i a x * etaCoord W i b x)

theorem sum_Mi {L : ℕ} (W : DNARead L) (a b : DNA) :
    (∑ i : Fin L, Mi W i a b) = MW W a b := by
  classical
  by_cases hab : a = b
  · subst hab
    have hMW : MW W a a = sigmaW W a := ite_eq_left rfl
    rw [hMW]
    unfold Mi sigmaW
    apply Finset.sum_congr rfl
    intro i _
    simp only [chanLaws]
    simp_rw [← pow_two]
    exact sum_etaCoord_sq W i a
  · have hMW : MW W a b = -mW W a b := ite_eq_right hab
    rw [hMW]
    unfold Mi mW
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [chanLaws]
    exact sum_etaCoord_mul W i hab

/-- The pairing lemma specialized to `etaCoord`. -/
theorem pairing_eta {L : ℕ} (W : DNARead L) (a b : DNA) :
    avgP (chanLaws W) (fun y => (∑ i : Fin L, etaCoord W i a (y i)) ^ 2 *
        (∑ i : Fin L, etaCoord W i b (y i)) ^ 2) =
      (∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) +
      (sigmaW W a * sigmaW W b -
        ∑ i : Fin L, (baseChannel (1 / 20) (W i) a *
            (1 - baseChannel (1 / 20) (W i) a)) *
          (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b))) +
      2 * ((MW W a b) ^ 2 - ∑ i : Fin L, (Mi W i a b) ^ 2) := by
  have h : avgP (chanLaws W) (fun y => (∑ i : Fin L, etaCoord W i a (y i)) ^ 2 *
        (∑ i : Fin L, etaCoord W i b (y i)) ^ 2) =
      (∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) +
      ((∑ i : Fin L, ∑ x : DNA, chanLaws W i x * (etaCoord W i a x) ^ 2) *
        (∑ i : Fin L, ∑ x : DNA, chanLaws W i x * (etaCoord W i b x) ^ 2) -
        ∑ i : Fin L, (∑ x : DNA, chanLaws W i x * (etaCoord W i a x) ^ 2) *
          (∑ x : DNA, chanLaws W i x * (etaCoord W i b x) ^ 2)) +
      2 * ((∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
            (etaCoord W i a x * etaCoord W i b x)) ^ 2 -
        ∑ i : Fin L, (∑ x : DNA, chanLaws W i x *
            (etaCoord W i a x * etaCoord W i b x)) ^ 2) :=
    avgP_pairing L (chanLaws W) (fun i => chanLaws_isPmf W i)
      (fun i x => etaCoord W i a x) (fun i x => etaCoord W i b x)
      (fun i => sum_etaCoord W i a) (fun i => sum_etaCoord W i b)
  rw [h]
  have hv : ∀ (i : Fin L) (c : DNA), (∑ x : DNA, chanLaws W i x *
        (etaCoord W i c x) ^ 2) =
      baseChannel (1 / 20) (W i) c * (1 - baseChannel (1 / 20) (W i) c) := by
    intro i c
    simp only [chanLaws]
    exact sum_etaCoord_sq W i c
  have hMi : ∀ i : Fin L, (∑ x : DNA, chanLaws W i x *
        (etaCoord W i a x * etaCoord W i b x)) = Mi W i a b := fun _ => rfl
  simp_rw [hv, hMi]
  rw [show (∑ i : Fin L, baseChannel (1 / 20) (W i) a *
        (1 - baseChannel (1 / 20) (W i) a)) = sigmaW W a from rfl,
    show (∑ i : Fin L, baseChannel (1 / 20) (W i) b *
        (1 - baseChannel (1 / 20) (W i) b)) = sigmaW W b from rfl,
    ← sum_Mi W a b]

theorem avgP_Zw_sq {L : ℕ} (W : DNARead L) :
    avgP (chanLaws W) (fun y => (∑ a : DNA, (∑ i : Fin L, etaCoord W i a (y i)) ^ 2) ^ 2) =
      (L : ℝ) * (931 / 5625 + (29 / 300 : ℝ) ^ 2) +
        ((29 * (L : ℝ) / 300) ^ 2 - (L : ℝ) * (29 / 300 : ℝ) ^ 2) +
        2 * ((∑ a : DNA, ∑ b : DNA, (MW W a b) ^ 2) -
          ∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, (Mi W i a b) ^ 2) := by
  classical
  have hT1 : (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
        ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) =
      (L : ℝ) * (931 / 5625 + (29 / 300 : ℝ) ^ 2) := by
    have hswap1 : (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) =
        ∑ i : Fin L, ∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := by
      calc (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
              ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2))
          = ∑ a : DNA, ∑ i : Fin L, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
              ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
        _ = ∑ i : Fin L, ∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
              ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2) := Finset.sum_comm
    rw [hswap1]
    have hterm : ∀ i : Fin L, (∑ a : DNA, ∑ b : DNA, ∑ x : DNA, chanLaws W i x *
          ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) =
        931 / 5625 + (29 / 300 : ℝ) ^ 2 := fun i => sum_ab_etaCoord W i
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hT2a : (∑ a : DNA, ∑ b : DNA, sigmaW W a * sigmaW W b) =
      (29 * (L : ℝ) / 300) ^ 2 := by
    rw [← Finset.sum_mul_sum, sigmaW_sum, pow_two]
  have hT2b : (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L,
        (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
        (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b))) =
      (L : ℝ) * (29 / 300 : ℝ) ^ 2 := by
    have hswap2 : (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L,
          (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
          (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b))) =
        ∑ i : Fin L, ∑ a : DNA, ∑ b : DNA,
          (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
          (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)) := by
      calc (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L,
              (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
              (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)))
          = ∑ a : DNA, ∑ i : Fin L, ∑ b : DNA,
              (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
              (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
        _ = ∑ i : Fin L, ∑ a : DNA, ∑ b : DNA,
              (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
              (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)) :=
            Finset.sum_comm
    rw [hswap2]
    have hterm : ∀ i : Fin L, (∑ a : DNA, ∑ b : DNA,
          (baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a)) *
          (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b))) =
        (29 / 300 : ℝ) ^ 2 := by
      intro i
      rw [← Finset.sum_mul_sum, sum_baseChannel_mul_one_sub, pow_two]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hT2 : (∑ a : DNA, ∑ b : DNA, (sigmaW W a * sigmaW W b -
        ∑ i : Fin L, (baseChannel (1 / 20) (W i) a *
            (1 - baseChannel (1 / 20) (W i) a)) *
          (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)))) =
      (29 * (L : ℝ) / 300) ^ 2 - (L : ℝ) * (29 / 300 : ℝ) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hT2a, hT2b]
  have hT3 : (∑ a : DNA, ∑ b : DNA, 2 * ((MW W a b) ^ 2 -
        ∑ i : Fin L, (Mi W i a b) ^ 2)) =
      2 * ((∑ a : DNA, ∑ b : DNA, (MW W a b) ^ 2) -
        ∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, (Mi W i a b) ^ 2) := by
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hfun : (fun y : DNARead L => (∑ a : DNA, (∑ i : Fin L, etaCoord W i a (y i)) ^ 2) ^ 2) =
      (fun y => ∑ a : DNA, ∑ b : DNA,
        (∑ i : Fin L, etaCoord W i a (y i)) ^ 2 *
          (∑ i : Fin L, etaCoord W i b (y i)) ^ 2) := by
    funext y
    rw [sq, Finset.sum_mul_sum]
  calc avgP (chanLaws W) (fun y => (∑ a : DNA, (∑ i : Fin L, etaCoord W i a (y i)) ^ 2) ^ 2)
      = ∑ a : DNA, ∑ b : DNA, avgP (chanLaws W)
          (fun y => (∑ i : Fin L, etaCoord W i a (y i)) ^ 2 *
            (∑ i : Fin L, etaCoord W i b (y i)) ^ 2) := by
        rw [hfun, avgP_sum _ (fun i => chanLaws_isPmf W i)]
        apply Finset.sum_congr rfl
        intro a _
        exact avgP_sum _ (fun i => chanLaws_isPmf W i) _ _
    _ = ∑ a : DNA, ∑ b : DNA, ((∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) +
          (sigmaW W a * sigmaW W b -
            ∑ i : Fin L, (baseChannel (1 / 20) (W i) a *
                (1 - baseChannel (1 / 20) (W i) a)) *
              (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b))) +
          2 * ((MW W a b) ^ 2 - ∑ i : Fin L, (Mi W i a b) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact pairing_eta W a b
    _ = (∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, ∑ x : DNA, chanLaws W i x *
            ((etaCoord W i a x) ^ 2 * (etaCoord W i b x) ^ 2)) +
          (∑ a : DNA, ∑ b : DNA, (sigmaW W a * sigmaW W b -
            ∑ i : Fin L, (baseChannel (1 / 20) (W i) a *
                (1 - baseChannel (1 / 20) (W i) a)) *
              (baseChannel (1 / 20) (W i) b * (1 - baseChannel (1 / 20) (W i) b)))) +
          (∑ a : DNA, ∑ b : DNA, 2 * ((MW W a b) ^ 2 -
            ∑ i : Fin L, (Mi W i a b) ^ 2)) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (L : ℝ) * (931 / 5625 + (29 / 300 : ℝ) ^ 2) +
          ((29 * (L : ℝ) / 300) ^ 2 - (L : ℝ) * (29 / 300 : ℝ) ^ 2) +
          2 * ((∑ a : DNA, ∑ b : DNA, (MW W a b) ^ 2) -
            ∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, (Mi W i a b) ^ 2) := by
        rw [hT1, hT2, hT3]

/-- **The variance identity** at one window: `Var_W(Z*)` in centred form. -/
theorem windowVar_Zstar_eq {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (t : Fin S.len) :
    windowVar S (Zstar (L := L) S) t =
      (931 / 5625) * (L : ℝ) + 2 * ((∑ a : DNA, ∑ b : DNA, (MW (S.window L t) a b) ^ 2) -
        ∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, (Mi (S.window L t) i a b) ^ 2) := by
  rw [windowVar_eq_avgP]
  simp only [avgP_chanLaws_eq]
  have hmean : avgP (chanLaws (S.window L t)) (Zstar S) = 29 * (L : ℝ) / 300 := by
    rw [← windowMean_eq_avgP]
    exact windowMean_Zstar S hSL t
  rw [hmean]
  have hpt : ∀ y : DNARead L, (Zstar S y - 29 * (L : ℝ) / 300) ^ 2 =
      (∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) ^ 2 -
        (2 * (29 * (L : ℝ) / 300)) *
          (∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) +
        (29 * (L : ℝ) / 300) ^ 2 := by
    intro y
    rw [Zstar_eq_sum_etaCoord S hSL t y]
    ring
  rw [funext hpt, avgP_add, avgP_sub, avgP_mul,
    avgP_const (chanLaws (S.window L t)) (fun i => chanLaws_isPmf _ i)]
  have hmean2 : avgP (chanLaws (S.window L t))
        (fun y => ∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) =
      29 * (L : ℝ) / 300 := by
    rw [← windowMean_eq_avgP]
    have hfun : (fun y : DNARead L =>
          ∑ a : DNA, (∑ i : Fin L, etaCoord (S.window L t) i a (y i)) ^ 2) =
        (Zstar S) :=
      funext fun y => (Zstar_eq_sum_etaCoord S hSL t y).symm
    rw [hfun]
    exact windowMean_Zstar S hSL t
  rw [hmean2, avgP_Zw_sq]
  ring

/-- **The window variance bound**: `Var_W(Z*) <= L^2/2` at `h = L`. -/
theorem windowVar_Zstar_le {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (t : Fin S.len) :
    windowVar S (Zstar (L := L) S) t ≤ (L : ℝ) ^ 2 / 2 := by
  rw [windowVar_Zstar_eq S hSL t]
  have hMi_nn : 0 ≤ ∑ a : DNA, ∑ b : DNA, ∑ i : Fin L, (Mi (S.window L t) i a b) ^ 2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hMW := sum_MW_sq_le (S.window L t)
  have hL1nat : 1 ≤ L := by
    have h := S.len_pos
    omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1nat
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hLle : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h := mul_nonneg hLnn (by linarith : (0 : ℝ) ≤ (L : ℝ) - 1)
    nlinarith
  have h2 : (931 : ℝ) / 5625 * (L : ℝ) ≤ (931 / 5625 : ℝ) * (L : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hLle (by norm_num)
  have hL2nn : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg _
  linarith

/-- **The variance bound behind `(Q)`**: `Var(Z*) <= L^2/2` at `h = L`. -/
theorem varNoisy_Zstar_le {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    varNoisy S (Zstar (L := L) S) ≤ (L : ℝ) ^ 2 / 2 :=
  varNoisy_le_of_window S (Zstar (L := L) S) (29 * (L : ℝ) / 300) ((L : ℝ) ^ 2 / 2)
    (fun t => windowMean_Zstar S hSL t) (fun t => windowVar_Zstar_le S hSL t)

end

end AssemblyP1.Noisy5BLGuardQ3
