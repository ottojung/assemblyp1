import AssemblyP1.Noisy5BLGuardCore

/-!
# The random half of the strong guard: the letter-count variance is false
(#506 milestone 3)

`docs/research/full-read-bl-guard-strong-506.md` (audited) proves the strong
whole-read length guard from Lemma CV
(`Var_S(X_a) <= (27/100) L` for every letter `a` and every truth length
`h >= L`), Lemma Q0, Proposition CONC and the error bound of the test `Psi_U`.
This module checks the part of that chain that is true for the repository's
read model, and **refutes Lemma CV** with an exact counterexample.

The read model of this repository is the uniform-start *contiguous* circular
window (`SourceFaithfulIs.Genome.window`) followed by the 5% product channel
(`noisy5Law`).  For that model the clean letter count `C_a` is the number of
`a` in a length-`L` window, and its variance is **not** the hypergeometric
variance `L p_a (1-p_a) (h-L)/(h-1)` used in the source note (that formula is
the variance for a uniformly random `L`-subset of positions, not for a
contiguous window).  For `S = A^13 C^14` (`h = 27`), `L = 18` and `a = A`
the exact window-count variance is `34/3`, so

  `Var(X_a) >= lam5^2 * Var(C_a) = (196/225) * (34/3) = 6664/675 > 243/50
     = (27/100) * 18`,

which contradicts Lemma CV at a point inside the regime `L < h < 2L` used by
Proposition CONC (`L = 18`, `h = 27`).

What is kernel-checked here:

* `noisy5Law_eq_window`: `noisy5Law S L y` is the start average of the product
  channel of the window, `(1/h) sum_t readChannel (1/20) (S.window L t) y`;
* `sum_readChannel_count`: the conditional letter mean
  `E[X_a | W] = L/60 + lam5 * C_a(W)`;
* `varNoisy_ge_lam_sq_varWindow`: the law-of-total-variance lower bound
  `Var(X_a) >= lam5^2 * Var_t(C_a(t))`;
* `lemma_CV_counterexample`: the numerical refutation above.

Consequently Lemma Q0's concentration inputs, Proposition CONC (its `(UM)`
and `(Q)` parts use Lemma CV) and the error bound of `Psi_U` cannot be
completed as stated at the audited constants; this is recorded in
`docs/research/lean-506-guard-random.md`.  No `sorry`, `axiom` or `admit` is
used.
-/

namespace AssemblyP1.Noisy5BLGuardRandom

open Finset FiniteReadRecovery ResearchQuestions ResearchPopulation SourceFaithfulIs
open NoisyReadModel Noisy5AdjacentLower Noisy5Reversal Noisy5BLGuardCore
open scoped BigOperators Classical

/-- Expectation of `f` under the 5% noisy read law. -/
noncomputable def expect {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) : ℝ :=
  ∑ y : DNARead L, noisy5Law S L y * f y

/-- Variance of `f` under the 5% noisy read law. -/
noncomputable def varNoisy {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) : ℝ :=
  expect S (fun y => f y ^ 2) - (expect S f) ^ 2

/-- Variance of a function of the uniform clean window start. -/
noncomputable def varWindow (S : DNAGenome) (F : Fin S.len → ℝ) : ℝ :=
  (1 / (S.len : ℝ)) * ∑ t : Fin S.len, F t ^ 2 -
    ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, F t) ^ 2

/-- The noisy read law is the average over windows of the product channel. -/
theorem noisy5Law_eq_window (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    noisy5Law S L y =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len, readChannel (1 / 20) (S.window L t) y := by
  classical
  have hpos : (S.len : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt S.len_pos)
  simp only [noisy5Law, noisyLaw, transform, ResearchPopulation.readLaw,
    FiniteReadRecoveryGenome.circularReadPMF]
  have hdist : ∀ x : DNARead L,
      (∑ t : Fin S.len, (if S.window L t = x then 1 / (S.len : ℝ) else 0)) *
          readChannel (1 / 20) x y =
        ∑ t : Fin S.len,
          (if S.window L t = x then 1 / (S.len : ℝ) else 0) *
            readChannel (1 / 20) x y :=
    fun x => Finset.sum_mul ..
  simp_rw [hdist]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (S.window L t)]
  · simp
  · intro x _ hx
    have hx' : ¬ (S.window L t = x) := fun h => hx h.symm
    simp [hx']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Expectation as a window average of channel expectations. -/
theorem expect_eq_window {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) :
    expect S f = (1 / (S.len : ℝ)) *
      ∑ t : Fin S.len, ∑ y : DNARead L,
        readChannel (1 / 20) (S.window L t) y * f y := by
  unfold expect
  simp_rw [noisy5Law_eq_window]
  calc (∑ x : DNARead L,
        (1 / (S.len : ℝ) * ∑ t : Fin S.len, readChannel (1 / 20) (S.window L t) x) * f x)
      = ∑ x : DNARead L, ∑ t : Fin S.len,
          (1 / (S.len : ℝ)) * (readChannel (1 / 20) (S.window L t) x * f x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ t : Fin S.len, ∑ x : DNARead L,
          (1 / (S.len : ℝ)) * (readChannel (1 / 20) (S.window L t) x * f x) :=
        Finset.sum_comm
    _ = ∑ t : Fin S.len,
          (1 / (S.len : ℝ)) * ∑ x : DNARead L,
            readChannel (1 / 20) (S.window L t) x * f x := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
    _ = (1 / (S.len : ℝ)) * ∑ t : Fin S.len, ∑ x : DNARead L,
          readChannel (1 / 20) (S.window L t) x * f x := by
        rw [Finset.mul_sum]

/-- The channel marginal of an indicator of one output letter. -/
theorem sum_readChannel_indicator {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ y : DNARead L,
        readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0)) =
      baseChannel (1 / 20) (W i) a := by
  classical
  have hfac : ∀ y : DNARead L,
      readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0) =
        ∏ j : Fin L, (baseChannel (1 / 20) (W j) (y j) *
          (if j = i then (if y j = a then (1 : ℝ) else 0) else 1)) := by
    intro y
    unfold readChannel
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hfac]
  have hsp := NoisyReadModel.sum_product
    (fun j : Fin L => fun b : DNA =>
      baseChannel (1 / 20) (W j) b *
        (if j = i then (if b = a then (1 : ℝ) else 0) else 1))
  rw [hsp]
  have hterm : ∀ j : Fin L,
      (∑ b : DNA, baseChannel (1 / 20) (W j) b *
        (if j = i then (if b = a then (1 : ℝ) else 0) else 1)) =
        if j = i then baseChannel (1 / 20) (W j) a else 1 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji, baseChannel_sum]
  rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_ite_eq']
  simp

/-- The letter count as a sum of indicators, cast to `ℝ`. -/
theorem readCount_cast {L : ℕ} (y : DNARead L) (a : DNA) :
    (readCount y a : ℝ) = ∑ i : Fin L, if y i = a then (1 : ℝ) else 0 := by
  unfold readCount
  rw [Finset.card_filter]
  push_cast
  simp

/-- Conditional letter mean under the product channel:
`E[X_a | W] = L/60 + lam5 * C_a(W)`. -/
theorem sum_readChannel_count {L : ℕ} (W : DNARead L) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * (readCount y a : ℝ)) =
      (L : ℝ) / 60 + lam5 * (readCount W a : ℝ) := by
  classical
  calc (∑ y : DNARead L, readChannel (1 / 20) W y * (readCount y a : ℝ))
      = ∑ y : DNARead L, ∑ i : Fin L,
          readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [readCount_cast, Finset.mul_sum]
    _ = ∑ i : Fin L, ∑ y : DNARead L,
          readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ i : Fin L, baseChannel (1 / 20) (W i) a := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sum_readChannel_indicator]
    _ = (L : ℝ) / 60 + lam5 * (readCount W a : ℝ) := by
        rw [readCount_cast]
        have hb : ∀ i : Fin L,
            baseChannel (1 / 20) (W i) a =
              (1 / 60 : ℝ) + lam5 * (if W i = a then (1 : ℝ) else 0) := by
          intro i
          by_cases hi : W i = a
          · norm_num [baseChannel, lam5, hi]
          · norm_num [baseChannel, lam5, hi]
        simp_rw [hb]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Cauchy-Schwarz / nonnegative variance for a probability weight:
the second moment dominates the square of the mean. -/
theorem channel_sq_sum_ge {L : ℕ} (W : DNARead L) (f : DNARead L → ℝ) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * f y) ^ 2 ≤
      ∑ y : DNARead L, readChannel (1 / 20) W y * (f y) ^ 2 := by
  classical
  set m : ℝ := ∑ y : DNARead L, readChannel (1 / 20) W y * f y with hm
  have hnn : ∀ y : DNARead L, 0 ≤ readChannel (1 / 20) W y := fun y =>
    Finset.prod_nonneg (fun j _ =>
      baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _)
  have h1 : ∑ y : DNARead L, readChannel (1 / 20) W y = 1 := readChannel_sum (1 / 20) W
  have h2 : 0 ≤ ∑ y : DNARead L, readChannel (1 / 20) W y * (f y - m) ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hnn y) (sq_nonneg _))
  have hexp : ∑ y : DNARead L, readChannel (1 / 20) W y * (f y - m) ^ 2 =
      (∑ y : DNARead L, readChannel (1 / 20) W y * (f y) ^ 2) - m ^ 2 := by
    have hterm : ∀ y : DNARead L,
        readChannel (1 / 20) W y * (f y - m) ^ 2 =
          readChannel (1 / 20) W y * (f y) ^ 2
            - (2 * m) * (readChannel (1 / 20) W y * f y)
            + m ^ 2 * readChannel (1 / 20) W y := by
      intro y
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h1]
    simp only [mul_one]
    rw [hm]
    ring
  nlinarith [h2, hexp]

/-- Expectation of the letter count:
`E[X_a] = L/60 + lam5 * E[C_a]`, `E[C_a]` the mean window count. -/
theorem expect_count {L : ℕ} (S : DNAGenome) (a : DNA) :
    expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) =
      (L : ℝ) / 60 + lam5 *
        ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, (readCount (S.window L t) a : ℝ)) := by
  rw [expect_eq_window (L := L)]
  simp_rw [sum_readChannel_count]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hh : (S.len : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt S.len_pos)
  field_simp

/-- Second moment of the letter count dominates the window second moment of
its conditional mean. -/
theorem expect_count_sq_ge {L : ℕ} (S : DNAGenome) (a : DNA) :
    (1 / (S.len : ℝ)) *
        ∑ t : Fin S.len,
          ((L : ℝ) / 60 + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 ≤
      expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ) ^ 2) := by
  rw [expect_eq_window (L := L)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  rw [← sum_readChannel_count (S.window L t) a]
  exact channel_sq_sum_ge (S.window L t) (fun y => (readCount y a : ℝ))

/-- Shifting a finite family by a constant and scaling: the variance is
`lam^2` times the variance of the family. -/
theorem var_shift_fin {N : ℕ} (hN : 0 < N) (c lam : ℝ) (d : Fin N → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, (c + lam * d i) ^ 2 -
        (c + lam * ((1 / (N : ℝ)) * ∑ i : Fin N, d i)) ^ 2 =
      lam ^ 2 * ((1 / (N : ℝ)) * ∑ i : Fin N, d i ^ 2 -
        ((1 / (N : ℝ)) * ∑ i : Fin N, d i) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h2 : ∑ i : Fin N, (c + lam * d i) ^ 2 =
      (N : ℝ) * c ^ 2 + 2 * c * lam * (∑ i : Fin N, d i) +
        lam ^ 2 * (∑ i : Fin N, d i ^ 2) := by
    calc ∑ i : Fin N, (c + lam * d i) ^ 2
        = ∑ i : Fin N, (c ^ 2 + 2 * c * lam * d i + lam ^ 2 * d i ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i : Fin N, c ^ 2 + ∑ i : Fin N, 2 * c * lam * d i +
            ∑ i : Fin N, lam ^ 2 * d i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (N : ℝ) * c ^ 2 + 2 * c * lam * (∑ i : Fin N, d i) +
            lam ^ 2 * (∑ i : Fin N, d i ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  rw [h2]
  field_simp
  ring

/-- Law-of-total-variance lower bound for the letter count:
`Var(X_a) >= lam5^2 * Var_t(C_a(t))`. -/
theorem varNoisy_ge_lam_sq_varWindow {L : ℕ} (S : DNAGenome) (a : DNA) :
    lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  let d : Fin S.len → ℝ := fun t => (readCount (S.window L t) a : ℝ)
  let c : ℝ := (L : ℝ) / 60
  have hshift := var_shift_fin S.len_pos c lam5 d
  have h2 : (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (c + lam5 * d t) ^ 2 ≤
      expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ) ^ 2) := by
    simpa only [d, c] using expect_count_sq_ge S a
  have h1 : expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) =
      c + lam5 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t) := by
    simpa only [d, c] using expect_count S a
  have hvar : varWindow S d =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t ^ 2 -
        ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t) ^ 2 := rfl
  rw [hvar]
  have hshift' : lam5 ^ 2 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t ^ 2 -
        ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t) ^ 2) =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (c + lam5 * d t) ^ 2 -
        (c + lam5 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, d t)) ^ 2 :=
    hshift.symm
  rw [hshift']
  unfold varNoisy
  rw [h1]
  linarith

/-! ## The concrete counterexample `S = A^13 C^14`, `L = 18`, `a = A` -/

/-- The block genome `A^13 C^14` of length 27. -/
def block27 : DNAGenome where
  len := 27
  len_pos := by norm_num
  sym := fun i => if i.val < 13 then 0 else 1

/-- Total window count of `A` (double counting: `L * 13`). -/
theorem block27_sum :
    (∑ t : Fin block27.len, readCount (block27.window 18 t) 0) = 234 := by
  decide

/-- Second moment of the window count of `A`. -/
theorem block27_sum_sq :
    (∑ t : Fin block27.len, (readCount (block27.window 18 t) 0) ^ 2) = 2334 := by
  decide

/-- Exact window-count variance for the block genome. -/
theorem varWindow_block27 :
    varWindow block27 (fun t => (readCount (block27.window 18 t) 0 : ℝ)) = 34 / 3 := by
  unfold varWindow
  have h1 : (∑ t : Fin block27.len,
      (readCount (block27.window 18 t) 0 : ℝ)) = 234 := by
    simpa using congrArg (fun z : ℕ => (z : ℝ)) block27_sum
  have h2 : (∑ t : Fin block27.len,
      (readCount (block27.window 18 t) 0 : ℝ) ^ 2) = 2334 := by
    simpa using congrArg (fun z : ℕ => (z : ℝ)) block27_sum_sq
  rw [h1, h2]
  norm_num [block27]

/-- `lam5^2 * Var(C_A) = 6664/675` for the block genome. -/
theorem lam5_sq_varWindow_block27 :
    lam5 ^ 2 * varWindow block27
      (fun t => (readCount (block27.window 18 t) 0 : ℝ)) = 6664 / 675 := by
  rw [varWindow_block27, lam5_sq]
  norm_num

/-- **Lemma CV is false** for the repository's contiguous-window read model at
`epsilon = 1/20`: the claimed bound `Var(X_a) <= (27/100) L` fails for
`S = A^13 C^14`, `L = 18`, `a = A` (inside `L < h < 2L`). -/
theorem lemma_CV_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (a : DNA), L ≤ S.len →
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
          (27 / 100) * (L : ℝ)) := by
  intro h
  have hc := h block27 18 0 (by norm_num [block27])
  have hge := varNoisy_ge_lam_sq_varWindow (L := 18) block27 0
  rw [lam5_sq_varWindow_block27] at hge
  norm_num at hc ⊢
  linarith

/-- The exact numerical refutation, in positive form. -/
theorem lemma_CV_counterexample :
    (27 / 100 : ℝ) * (18 : ℝ) <
      varNoisy (L := 18) block27 (fun y : DNARead 18 => (readCount y 0 : ℝ)) := by
  have hge := varNoisy_ge_lam_sq_varWindow (L := 18) block27 0
  rw [lam5_sq_varWindow_block27] at hge
  have hb : (27 / 100 : ℝ) * (18 : ℝ) < 6664 / 675 := by norm_num
  linarith

#print axioms noisy5Law_eq_window
#print axioms sum_readChannel_count
#print axioms channel_sq_sum_ge
#print axioms expect_count
#print axioms expect_count_sq_ge
#print axioms var_shift_fin
#print axioms varNoisy_ge_lam_sq_varWindow
#print axioms varWindow_block27
#print axioms lemma_CV_false
#print axioms lemma_CV_counterexample

end AssemblyP1.Noisy5BLGuardRandom
