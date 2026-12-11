import AssemblyP1.Noisy5ChannelAlgebra
import AssemblyP1.CleanBoundaryL
import AssemblyP1.CleanSharpLower
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Adjacent one-C lower bound at exactly 5% noise (milestone 3 of #506,
algorithm-independent part).

For `2 ≤ L ≤ g`, let `S = runGenome (g-1)` (length `g`) and
`T = runGenome g` (length `g+1`): the primitive singleton-fibre genomes
`A^(g-1)C` and `A^gC` of `CleanAdjacentLower`/`CleanBoundaryL`, now read
through the 5% channel `noisyLaw (1/20)`. Writing `P0` for the all-`A`
product law and `Z` for the sum of the `L` centred one-coordinate
likelihood-ratio increments (`57`, `1/57`, `1` ratios; variance
`v5 = 45472/855` each under `P0`), the two noisy laws are
`q_j = P0 (1 + Z/j)` for `j = g, g+1`. Hence, with `q_{g+1}/P0 ≥ 1/57`,

  `KL(q_g ‖ q_{g+1}) ≤ χ²(q_g,q_{g+1}) ≤ 57 · L · v5 / (g² (g+1)²)`,

and binary testing (`ρ ≥ exp(-KL/2)`, Jensen) forces
`log (1/(4δ)) ≤ KLbound · n` for every randomized estimator with maximal
error `≤ δ` on the two truths. Packaged with `B = g+1 > L` and `δ ≤ 1/8`:

  `B⁴ log(1/δ) / (684 · v5 · L) ≤ n`,

i.e. `N* ≥ c B⁴ t / L` with `t = log₂(1/δ)` and an explicit absolute `c`
(the `log(1/δ)` form above is `t` up to the factor `ln 2`). This is the
adjacent-length lower bound of `docs/research/bounded-defect-all-lengths-506.md`
§7 and `docs/research/gap-elimination-markers-506.md` §6, formalized here
for the finite-output randomized comparator `Feasible5` (the noisy analogue
of `CleanMinimaxDefinition.Feasible`, with the same `InClass` promise class).

Not claimed: any 5% upper bound or algorithm (milestone 2 is still open),
and no `B = L` lower bound `Ω(L (t + log L))` — no note on `main` states
that bound with a proof (only subclass sufficient budgets of that scale),
so it is left open here rather than formalized from a conjecture. -/
namespace AssemblyP1.Noisy5AdjacentLower

open Finset FiniteReadRecovery EmpiricalDivergence
open SourceFaithfulIs ResearchQuestions ResearchPopulation UnbridgeableIdentifiability
open NoisyReadModel CleanAdjacentLower
open scoped BigOperators Classical

/-- The single-coordinate likelihood-ratio variance at 5% noise. -/
noncomputable def v5 : ℝ := 45472 / 855

theorem v5_pos : 0 < v5 := by unfold v5; norm_num

/-- The noisy read law at exactly 5% symmetric substitution noise. -/
noncomputable def noisy5Law (S : DNAGenome) (L : ℕ) : DNARead L → ℝ :=
  noisyLaw (1 / 20) S L

theorem noisy5Law_isPmf (S : DNAGenome) (L : ℕ) : IsPmf (noisy5Law S L) :=
  noisyLaw_isPmf (1 / 20) (by norm_num) (by norm_num) S L

theorem noisy5Law_pos (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    0 < noisy5Law S L y :=
  noisyLaw_pos (1 / 20) (by norm_num) (by norm_num) S L y

/-- The all-`A` product law `P0`: the noisy law of the all-`A` clean read. -/
noncomputable def base5 (L : ℕ) (y : DNARead L) : ℝ :=
  readChannel (1 / 20) (allA L) y

theorem base5_pos (L : ℕ) (y : DNARead L) : 0 < base5 L y := by
  unfold base5 readChannel
  apply Finset.prod_pos
  intro i _
  unfold baseChannel
  split <;> norm_num

theorem base5_eq_prod (L : ℕ) (y : DNARead L) :
    base5 L y = ∏ i : Fin L, baseChannel (1 / 20) 0 (y i) := by
  simp [base5, readChannel, allA]

/-- One-coordinate likelihood ratio `K_C(a)/K_A(a)` at 5% noise. -/
noncomputable def ratio5 (a : DNA) : ℝ :=
  if a = 1 then 57 else if a = 0 then 1 / 57 else 1

/-- Centred ratio increment `ratio5 a - 1`. -/
noncomputable def inc5 (a : DNA) : ℝ := ratio5 a - 1

/-- The sum of centred increments over a read. -/
noncomputable def Z5 {L : ℕ} (y : DNARead L) : ℝ := ∑ k : Fin L, inc5 (y k)

theorem ratio5_ge (a : DNA) : (1 : ℝ) / 57 ≤ ratio5 a := by
  fin_cases a <;> simp [ratio5] <;> norm_num

theorem baseChannel_oneC_ratio (a : DNA) :
    baseChannel (1 / 20) 1 a = baseChannel (1 / 20) 0 a * ratio5 a := by
  fin_cases a <;> simp [baseChannel, ratio5] <;> norm_num

/-- The one-`C` clean read has channel ratio `ratio5` at the `C` position. -/
theorem readChannel_oneC (L : ℕ) (k : Fin L) (y : DNARead L) :
    readChannel (1 / 20) (oneC L k) y = base5 L y * ratio5 (y k) := by
  classical
  have hfac : ∀ i : Fin L,
      baseChannel (1 / 20) (oneC L k i) (y i) =
        baseChannel (1 / 20) (allA L i) (y i) *
          (if i = k then ratio5 (y k) else 1) := by
    intro i
    by_cases hi : i = k
    · rw [hi]
      simp only [ite_true]
      have h1 : oneC L k k = 1 := by simp [oneC]
      have h0 : allA L k = 0 := rfl
      rw [h1, h0]
      exact baseChannel_oneC_ratio (y k)
    · simp only [ite_eq_right hi, mul_one]
      have h1 : oneC L k i = 0 := by simp [oneC, hi]
      have h0 : allA L i = 0 := rfl
      rw [h1, h0]
  unfold readChannel base5
  calc ∏ i : Fin L, baseChannel (1 / 20) (oneC L k i) (y i)
      = ∏ i : Fin L, (baseChannel (1 / 20) (allA L i) (y i) *
          (if i = k then ratio5 (y k) else 1)) :=
        Finset.prod_congr rfl (fun i _ => hfac i)
    _ = (∏ i : Fin L, baseChannel (1 / 20) (allA L i) (y i)) *
          (∏ i : Fin L, (if i = k then ratio5 (y k) else 1)) :=
        Finset.prod_mul_distrib
    _ = _ := by
        rw [Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        rfl

theorem Z5_eq {L : ℕ} (y : DNARead L) :
    Z5 y = (∑ k : Fin L, ratio5 (y k)) - (L : ℝ) := by
  unfold Z5 inc5
  rw [Finset.sum_sub_distrib]
  simp

/-- Density of the noisy one-`C` law `runGenome m` (length `m+1`) relative
to the all-`A` product law: `q = P0 (1 + Z/(m+1))`. -/
theorem noisy5Law_runGenome_eq (m L : ℕ) (hL : L ≤ m + 1) (y : DNARead L) :
    noisy5Law (runGenome m) L y =
      base5 L y * (1 + Z5 y / (((m + 1 : ℕ)) : ℝ)) := by
  classical
  have hJne : (((m + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  have hzero : ∀ w : DNARead L, w ≠ allA L → (∀ k : Fin L, w ≠ oneC L k) →
      readLaw (runGenome m) L w * readChannel (1 / 20) w y = 0 := by
    intro w h1 h2
    rw [runGenome_readLaw_other m L hL w h1 h2, zero_mul]
  have hsumk : (∑ k : Fin L,
        readLaw (runGenome m) L (oneC L k) * readChannel (1 / 20) (oneC L k) y) =
      (base5 L y / (((m + 1 : ℕ)) : ℝ)) * ∑ k : Fin L, ratio5 (y k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [runGenome_readLaw_oneC m L hL k, readChannel_oneC]
    field_simp
  have hcast : (((m + 1 - L : ℕ)) : ℝ) = (((m + 1 : ℕ)) : ℝ) - (L : ℝ) :=
    Nat.cast_sub hL
  unfold noisy5Law noisyLaw transform
  rw [sum_allA_oneC L _ hzero, runGenome_readLaw_allA m L hL, hsumk, Z5_eq, hcast]
  have hbase : readChannel (1 / 20) (allA L) y = base5 L y := rfl
  rw [hbase]
  field_simp
  ring

/-- Each density factor `q_j/P0 = 1 + Z/j` is at least `1/57` (for `j ≥ L`). -/
theorem one_add_Z5_div_ge (j L : ℕ) (hL : 0 < L) (hj : L ≤ j) (y : DNARead L) :
    (1 : ℝ) / 57 ≤ 1 + Z5 y / (j : ℝ) := by
  have hJpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjR : (L : ℝ) ≤ j := by exact_mod_cast hj
  have hS : (L : ℝ) / 57 ≤ ∑ k : Fin L, ratio5 (y k) := by
    calc (L : ℝ) / 57 = ∑ _k : Fin L, (1 / 57 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin L, ratio5 (y k) :=
          Finset.sum_le_sum (fun k _ => ratio5_ge (y k))
  have heq : 1 + Z5 y / (j : ℝ) =
      (((j : ℝ) - L) + ∑ k : Fin L, ratio5 (y k)) / (j : ℝ) := by
    rw [Z5_eq]
    field_simp
    ring
  rw [heq, le_div_iff₀ hJpos]
  nlinarith [_root_.sq_nonneg ((j : ℝ) - L)]

/-! ## Product-measure marginals and the second moment of `Z` -/

theorem prod_expect_single {L : ℕ} (p : DNA → ℝ) (hp : ∑ a : DNA, p a = 1)
    (f : DNA → ℝ) (k : Fin L) :
    ∑ y : DNARead L, (∏ i : Fin L, p (y i)) * f (y k) = ∑ a : DNA, p a * f a := by
  classical
  have hfactor : ∀ y : DNARead L,
      (∏ i : Fin L, p (y i)) * f (y k) =
        ∏ i : Fin L, (p (y i) * (if i = k then f (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl (fun y _ => hfactor y),
    sum_product (fun i a => p a * (if i = k then f a else 1))]
  have hsum : ∀ i : Fin L,
      (∑ a : DNA, p a * (if i = k then f a else 1)) =
        if i = k then ∑ a : DNA, p a * f a else 1 := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, hp]
  rw [Finset.prod_congr rfl (fun i _ => hsum i), Finset.prod_ite_eq']
  simp

theorem prod_expect_pair {L : ℕ} (p : DNA → ℝ) (hp : ∑ a : DNA, p a = 1)
    (f g : DNA → ℝ) {k l : Fin L} (hkl : k ≠ l) :
    ∑ y : DNARead L, (∏ i : Fin L, p (y i)) * f (y k) * g (y l) =
      (∑ a : DNA, p a * f a) * (∑ a : DNA, p a * g a) := by
  classical
  have hfactor : ∀ y : DNARead L,
      (∏ i : Fin L, p (y i)) * f (y k) * g (y l) =
        ∏ i : Fin L, (p (y i) *
          ((if i = k then f (y i) else 1) * (if i = l then g (y i) else 1))) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
    ring
  rw [Finset.sum_congr rfl (fun y _ => hfactor y),
    sum_product (fun i a => p a *
      ((if i = k then f a else 1) * (if i = l then g a else 1)))]
  have hsum : ∀ i : Fin L,
      (∑ a : DNA, p a * ((if i = k then f a else 1) * (if i = l then g a else 1))) =
        (if i = k then ∑ a : DNA, p a * f a else 1) *
          (if i = l then ∑ a : DNA, p a * g a else 1) := by
    intro i
    by_cases hik : i = k
    · subst hik
      simp [hkl]
    · by_cases hil : i = l
      · subst hil
        simp [Ne.symm hkl]
      · simp [hik, hil, hp]
  rw [Finset.prod_congr rfl (fun i _ => hsum i), Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

theorem inc5_mean : ∑ a : DNA, baseChannel (1 / 20) 0 a * inc5 a = 0 := by
  norm_num [Fin.sum_univ_succ, baseChannel, inc5, ratio5]

theorem inc5_second :
    ∑ a : DNA, baseChannel (1 / 20) 0 a * (inc5 a) ^ 2 = v5 := by
  unfold v5
  norm_num [Fin.sum_univ_succ, baseChannel, inc5, ratio5]

/-- `E_{P0}[Z^2] = L · v5`: the increments are centred and independent
under the product law `P0`. -/
theorem Z5_second_moment (L : ℕ) :
    ∑ y : DNARead L, base5 L y * (Z5 y) ^ 2 = (L : ℝ) * v5 := by
  classical
  have hp : ∑ a : DNA, baseChannel (1 / 20) 0 a = 1 := baseChannel_sum (1 / 20) 0
  have hterm : ∀ y : DNARead L,
      base5 L y * (Z5 y) ^ 2 =
        ∑ k : Fin L, ∑ l : Fin L, base5 L y * inc5 (y k) * inc5 (y l) := by
    intro y
    have hexp : (Z5 y) ^ 2 =
        ∑ k : Fin L, ∑ l : Fin L, inc5 (y k) * inc5 (y l) := by
      unfold Z5
      rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hinner : ∀ k l : Fin L,
      (∑ y : DNARead L, base5 L y * inc5 (y k) * inc5 (y l)) =
        if k = l then v5 else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true]
      have hreshape : ∀ y : DNARead L,
          base5 L y * inc5 (y k) * inc5 (y k) =
            (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) * (inc5 (y k)) ^ 2 := by
        intro y
        rw [base5_eq_prod]
        ring
      rw [Finset.sum_congr rfl (fun y _ => hreshape y),
        prod_expect_single (fun a => baseChannel (1 / 20) 0 a) hp
          (fun a => (inc5 a) ^ 2) k]
      exact inc5_second
    · rw [ite_eq_right hkl]
      have hreshape : ∀ y : DNARead L,
          base5 L y * inc5 (y k) * inc5 (y l) =
            (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) * inc5 (y k) * inc5 (y l) := by
        intro y
        rw [base5_eq_prod]
      rw [Finset.sum_congr rfl (fun y _ => hreshape y),
        prod_expect_pair (fun a => baseChannel (1 / 20) 0 a) hp inc5 inc5 hkl,
        inc5_mean, zero_mul]
  calc ∑ y : DNARead L, base5 L y * (Z5 y) ^ 2
      = ∑ y : DNARead L, ∑ k : Fin L, ∑ l : Fin L,
          base5 L y * inc5 (y k) * inc5 (y l) :=
        Finset.sum_congr rfl (fun y _ => hterm y)
    _ = ∑ k : Fin L, ∑ l : Fin L, ∑ y : DNARead L,
          base5 L y * inc5 (y k) * inc5 (y l) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
    _ = ∑ k : Fin L, ∑ l : Fin L, (if k = l then v5 else 0) :=
        Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun l _ => hinner k l))
    _ = ∑ _k : Fin L, v5 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_ite_eq]
        simp
    _ = (L : ℝ) * v5 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ## Chi-square and KL bounds for the adjacent pair -/

/-- Chi-square bound for the adjacent noisy one-`C` pair:
`χ²(q_g, q_{g+1}) ≤ 57 · L · v5 / (g² (g+1)²)`. -/
theorem noisy5_adjacent_chiSq_le (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    ∑ y : DNARead L,
        (noisy5Law (runGenome (g - 1)) L y - noisy5Law (runGenome g) L y) ^ 2 /
          noisy5Law (runGenome g) L y ≤
      57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) := by
  classical
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hhpos : (0 : ℝ) < (((g + 1 : ℕ)) : ℝ) := by positivity
  have hcast : (((g - 1) + 1 : ℕ) : ℝ) = (g : ℝ) := by
    have e : (g - 1) + 1 = g := by omega
    rw [e]
  have hf1 : ∀ y : DNARead L, noisy5Law (runGenome (g - 1)) L y =
      base5 L y * (1 + Z5 y / (g : ℝ)) := by
    intro y
    have h := noisy5Law_runGenome_eq (g - 1) L (by omega) y
    rwa [hcast] at h
  have hf2 : ∀ y : DNARead L, noisy5Law (runGenome g) L y =
      base5 L y * (1 + Z5 y / (((g + 1 : ℕ)) : ℝ)) :=
    fun y => noisy5Law_runGenome_eq g L (by omega) y
  have hterm : ∀ y : DNARead L,
      (noisy5Law (runGenome (g - 1)) L y - noisy5Law (runGenome g) L y) ^ 2 /
          noisy5Law (runGenome g) L y ≤
        (57 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (base5 L y * (Z5 y) ^ 2) := by
    intro y
    have hB : 0 < base5 L y := base5_pos L y
    have hu : (1 : ℝ) / 57 ≤ 1 + Z5 y / (((g + 1 : ℕ)) : ℝ) :=
      one_add_Z5_div_ge (g + 1) L (by omega) (by omega) y
    have hu0 : (0 : ℝ) < 1 + Z5 y / (((g + 1 : ℕ)) : ℝ) :=
      (by norm_num : (0 : ℝ) < 1 / 57).trans_le hu
    have hinv : (1 : ℝ) / (1 + Z5 y / (((g + 1 : ℕ)) : ℝ)) ≤ 57 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 57) hu
      simpa using h
    have heq : (noisy5Law (runGenome (g - 1)) L y -
          noisy5Law (runGenome g) L y) ^ 2 / noisy5Law (runGenome g) L y =
        (base5 L y * (Z5 y) ^ 2 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (1 / (1 + Z5 y / (((g + 1 : ℕ)) : ℝ))) := by
      rw [hf1 y, hf2 y]
      have hBne : base5 L y ≠ 0 := hB.ne'
      have hgne : (g : ℝ) ≠ 0 := hgpos.ne'
      have hhne : (((g + 1 : ℕ)) : ℝ) ≠ 0 := hhpos.ne'
      field_simp
      push_cast
      field_simp
      ring
    rw [heq]
    have hnn : 0 ≤ base5 L y * (Z5 y) ^ 2 /
        ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) := by positivity
    calc (base5 L y * (Z5 y) ^ 2 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (1 / (1 + Z5 y / (((g + 1 : ℕ)) : ℝ)))
        ≤ (base5 L y * (Z5 y) ^ 2 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) * 57 :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = (57 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (base5 L y * (Z5 y) ^ 2) := by ring
  calc ∑ y : DNARead L,
        (noisy5Law (runGenome (g - 1)) L y - noisy5Law (runGenome g) L y) ^ 2 /
          noisy5Law (runGenome g) L y
      ≤ ∑ y : DNARead L, (57 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (base5 L y * (Z5 y) ^ 2) :=
        Finset.sum_le_sum (fun y _ => hterm y)
    _ = (57 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) *
          (∑ y : DNARead L, base5 L y * (Z5 y) ^ 2) := by
        rw [Finset.mul_sum]
    _ = 57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) := by
        rw [Z5_second_moment]
        field_simp

/-- Per-read KL bound for the adjacent noisy one-`C` pair. -/
theorem noisy5_adjacent_kl (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g) :
    divergence (noisy5Law (runGenome (g - 1)) L) (noisy5Law (runGenome g) L) ≤
      57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) :=
  (CleanSharpLower.kl_le_chiSq _ _ (noisy5Law_isPmf _ _) (noisy5Law_isPmf _ _)
    (fun _w _ => noisy5Law_pos _ _ _)).trans
    (noisy5_adjacent_chiSq_le g L hL hg)

/-! ## Testing lower bound (Jensen affinity form, no `KL ≤ 1` side condition) -/

/-- For everywhere-positive pmfs, `exp (-KL/2) ≤ ρ` by Jensen for `log`. -/
theorem exp_neg_half_divergence_le_hellinger {W : Type*} [Fintype W] [Nonempty W]
    (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hppos : ∀ w, 0 < p w) (hqpos : ∀ w, 0 < q w) :
    Real.exp (-(divergence p q) / 2) ≤ hellinger p q := by
  classical
  have hmem : ∀ w ∈ (Finset.univ : Finset W),
      Real.sqrt (q w / p w) ∈ Set.Ioi (0 : ℝ) := by
    intro w _
    exact Real.sqrt_pos.mpr (div_pos (hqpos w) (hppos w))
  have hJ := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
    (t := (Finset.univ : Finset W)) (w := p)
    (p := fun w => Real.sqrt (q w / p w)) (fun w _ => hp.1 w) hp.2 hmem
  simp only [smul_eq_mul] at hJ
  have hLHS : (∑ w : W, p w * Real.log (Real.sqrt (q w / p w))) =
      -(divergence p q) / 2 := by
    rw [divergence_eq_log p q hp hq]
    have hterm : ∀ w : W, p w * Real.log (Real.sqrt (q w / p w)) =
        -(p w * (Real.log (p w) - Real.log (q w))) / 2 := by
      intro w
      rw [Real.log_sqrt (div_nonneg (hqpos w).le (hppos w).le),
        Real.log_div (hqpos w).ne' (hppos w).ne']
      ring
    rw [Finset.sum_congr rfl (fun w _ => hterm w), ← Finset.sum_div,
      Finset.sum_neg_distrib]
  have hRHS : (∑ w : W, p w * Real.sqrt (q w / p w)) = hellinger p q := by
    unfold hellinger
    apply Finset.sum_congr rfl
    intro w _
    calc p w * Real.sqrt (q w / p w)
        = (p w / Real.sqrt (p w)) * Real.sqrt (q w) := by
          rw [Real.sqrt_div (hqpos w).le (p w)]
          ring
      _ = Real.sqrt (p w) * Real.sqrt (q w) := by
          rw [Real.div_sqrt]
      _ = Real.sqrt (p w * q w) := (Real.sqrt_mul (hp.1 w) (q w)).symm
  have hρpos : 0 < hellinger p q := by
    unfold hellinger
    exact Finset.sum_pos
      (fun w _ => Real.sqrt_pos.mpr (mul_pos (hppos w) (hqpos w)))
      Finset.univ_nonempty
  rw [hLHS, hRHS] at hJ
  have hexp := Real.exp_le_exp.mpr hJ
  rwa [Real.exp_log hρpos] at hexp

/-- `log (1/(4δ)) ≤ C · n` whenever `KL ≤ C` (any `C ≥ 0`) and a binary test
has maximal error `≤ δ`. Unlike `CleanSharpLower.kl_testing_lower` this
keeps the `exp(-KL/2)` affinity form, so no `C ≤ 1` hypothesis is needed. -/
theorem testing_lower_of_divergence_le {W : Type*} [Fintype W] [Nonempty W]
    (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hppos : ∀ w, 0 < p w) (hqpos : ∀ w, 0 < q w)
    (C : ℝ) (_hC : 0 ≤ C) (hKL : divergence p q ≤ C)
    (n : ℕ) (f : (Fin n → W) → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (δ : ℝ) (_hδ0 : 0 < δ)
    (herr : max (∑ t, tupleLikelihood p n t * (1 - f t))
      (∑ t, tupleLikelihood q n t * f t) ≤ δ) :
    Real.log (1 / (4 * δ)) ≤ C * (n : ℝ) := by
  have haff := AssemblyMinimax.iid_binary_risk p q hp hq n f hf
  have hρ2 : (hellinger p q) ^ (2 * n) ≤ 4 * δ := by
    have h := haff.trans herr
    linarith
  have haffexp : Real.exp (-C / 2) ≤ hellinger p q :=
    (Real.exp_le_exp.mpr (by linarith [hKL])).trans
      (exp_neg_half_divergence_le_hellinger p q hp hq hppos hqpos)
  have hpow : Real.exp (-(C * (n : ℝ))) ≤ (hellinger p q) ^ (2 * n) := by
    have he : Real.exp (-(C * (n : ℝ))) = (Real.exp (-C / 2)) ^ (2 * n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le haffexp (2 * n)
  have hle : Real.exp (-(C * (n : ℝ))) ≤ 4 * δ := hpow.trans hρ2
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  have hinv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  linarith

/-! ## Randomized comparator and packaged `N*` lower bound -/

/-- Exact randomized comparator lower bound at 5% noise for `B = g+1 > L`:
`log (1/(4δ)) ≤ (57 L v5 / (g² (g+1)²)) · n`. -/
theorem noisy5_randomized_testing_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome → ℝ) (Cfin : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ Cfin, A r D = 1)
    (hsup : ∀ S, CleanBoundaryL.InClass (g + 1) L S →
      ∑ r, tupleLikelihood (noisy5Law S L) n r *
        CleanBoundaryL.errorMass A Cfin r S ≤ δ) :
    Real.log (1 / (4 * δ)) ≤
      (57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) * (n : ℝ) := by
  classical
  let S0 := runGenome (g - 1)
  let T0 := runGenome g
  let f : (Fin n → DNARead L) → ℝ := fun r => CleanBoundaryL.outputMass A Cfin r S0
  have hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1 := by
    intro r
    refine ⟨CleanBoundaryL.outputMass_nonneg A Cfin hA r S0, ?_⟩
    have h1 := CleanBoundaryL.outputMass_add_error A Cfin hA r S0
    have h2 := CleanBoundaryL.errorMass_nonneg A Cfin hA r S0
    linarith
  have hlaw : readLaw S0 L ≠ readLaw T0 L := by
    intro he
    have hrot := SingletonLengthSeparation.equal_law_rotation S0 T0 L hL
      (run_primitive _) (fibre_one_positive _ L (by omega))
      (run_primitive _) (fibre_one_positive _ L (by omega)) he.symm
    have e1 := hrot.1
    change g + 1 = (g - 1) + 1 at e1
    omega
  have hmain : max
      (∑ r, tupleLikelihood (noisy5Law S0 L) n r * (1 - f r))
      (∑ r, tupleLikelihood (noisy5Law T0 L) n r * f r) ≤ δ := by
    have h1 : ∑ r, tupleLikelihood (noisy5Law S0 L) n r * (1 - f r) =
        ∑ r, tupleLikelihood (noisy5Law S0 L) n r *
          CleanBoundaryL.errorMass A Cfin r S0 := by
      apply Finset.sum_congr rfl
      intro r _
      have h := CleanBoundaryL.outputMass_add_error A Cfin hA r S0
      have hfr : f r = CleanBoundaryL.outputMass A Cfin r S0 := rfl
      rw [hfr]
      have he : 1 - CleanBoundaryL.outputMass A Cfin r S0 =
          CleanBoundaryL.errorMass A Cfin r S0 := by linarith
      rw [he]
    have h2 : ∑ r, tupleLikelihood (noisy5Law T0 L) n r * f r ≤
        ∑ r, tupleLikelihood (noisy5Law T0 L) n r *
          CleanBoundaryL.errorMass A Cfin r T0 := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _
        (tupleLikelihood_nonneg _ _ _ (noisy5Law_isPmf T0 L).1)
      have hle1 := CleanBoundaryL.outputMass_add_le_one A Cfin hA r S0 T0 hlaw
      have hle2 := CleanBoundaryL.outputMass_add_error A Cfin hA r T0
      have hfr : f r = CleanBoundaryL.outputMass A Cfin r S0 := rfl
      rw [hfr]
      linarith
    rw [h1]
    exact max_le (hsup S0 (CleanBoundaryL.runGenome_mem_class_of_le g L hL hg))
      (h2.trans (hsup T0 (CleanBoundaryL.runGenome_mem_class_of_le' g L hL hg)))
  exact testing_lower_of_divergence_le (noisy5Law S0 L) (noisy5Law T0 L)
    (noisy5Law_isPmf _ _) (noisy5Law_isPmf _ _)
    (fun w => noisy5Law_pos _ _ w) (fun w => noisy5Law_pos _ _ w)
    _ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg L))
        v5_pos.le) (by positivity))
    (noisy5_adjacent_kl g L hL hg) n f hf δ hδ0 hmain

/-- Packaged bound with `B = g+1`: `B⁴ log(1/δ) / (684 · v5 · L) ≤ n` for every
randomized comparator with error `≤ δ ≤ 1/8` on `InClass B L`. -/
theorem noisy5_randomized_minimax_lower (g L : ℕ) (hL : 2 ≤ L) (hg : L ≤ g)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (A : (Fin n → DNARead L) → DNAGenome → ℝ) (Cfin : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ Cfin, A r D = 1)
    (hsup : ∀ S, CleanBoundaryL.InClass (g + 1) L S →
      ∑ r, tupleLikelihood (noisy5Law S L) n r *
        CleanBoundaryL.errorMass A Cfin r S ≤ δ) :
    (((g + 1 : ℕ)) : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) ≤ (n : ℝ) := by
  classical
  have hv5pos : 0 < v5 := v5_pos
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hBpos : (0 : ℝ) < (((g + 1 : ℕ)) : ℝ) := by positivity
  have htest := noisy5_randomized_testing_lower g L hL hg δ hδ0 n A Cfin hA hsup
  have hlog : Real.log (1 / δ) / 3 ≤ Real.log (1 / (4 * δ)) := by
    have h4δ : Real.log (4 * δ) = Real.log 4 + Real.log δ :=
      Real.log_mul (by norm_num) hδ0.ne'
    have hinv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
      rw [one_div, Real.log_inv]
    have hinvδ : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
    have hlog8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hinv, hinvδ, h4δ, hlog4]
    nlinarith [hlog8, hlog8']
  have hCbpos : 0 < 57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) := by
    positivity
  have hn : Real.log (1 / (4 * δ)) /
      (57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) ≤ (n : ℝ) :=
    (div_le_iff₀ hCbpos).mpr (htest.trans_eq (mul_comm _ _))
  have hg2 : (((g + 1 : ℕ)) : ℝ) ^ 2 / 4 ≤ (g : ℝ) ^ 2 := by
    push_cast
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    nlinarith [sq_nonneg ((g : ℝ) - 1)]
  have hdenpos : (0 : ℝ) < 57 * (L : ℝ) * v5 := by positivity
  have hnum : ((((g + 1 : ℕ)) : ℝ) ^ 2 / 4) * (((g + 1 : ℕ)) : ℝ) ^ 2 /
        (57 * (L : ℝ) * v5) ≤
      ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) / (57 * (L : ℝ) * v5) := by
    rw [div_le_div_iff_of_pos_right hdenpos]
    exact mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)
  have hlognn : 0 ≤ Real.log (1 / δ) / 3 := by
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    linarith
  have hCb_eq : Real.log (1 / (4 * δ)) /
        (57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) =
      Real.log (1 / (4 * δ)) *
        (((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) / (57 * (L : ℝ) * v5)) := by
    field_simp
  have htarget_eq : (((g + 1 : ℕ)) : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) =
      (Real.log (1 / δ) / 3) *
        (((((g + 1 : ℕ)) : ℝ) ^ 2 / 4) * (((g + 1 : ℕ)) : ℝ) ^ 2 /
          (57 * (L : ℝ) * v5)) := by
    have hv5ne : v5 ≠ 0 := hv5pos.ne'
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    field_simp
    ring
  calc (((g + 1 : ℕ)) : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ))
      = (Real.log (1 / δ) / 3) *
          (((((g + 1 : ℕ)) : ℝ) ^ 2 / 4) * (((g + 1 : ℕ)) : ℝ) ^ 2 /
            (57 * (L : ℝ) * v5)) := htarget_eq
    _ ≤ Real.log (1 / (4 * δ)) *
          (((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2) / (57 * (L : ℝ) * v5)) :=
        mul_le_mul hlog hnum (by positivity) (hlognn.trans hlog)
    _ = Real.log (1 / (4 * δ)) /
          (57 * (L : ℝ) * v5 / ((g : ℝ) ^ 2 * (((g + 1 : ℕ)) : ℝ) ^ 2)) :=
        hCb_eq.symm
    _ ≤ (n : ℝ) := hn

/-! ## Feasibility and the noisy minimax threshold -/

/-- A valid 5%-noise comparator: a finite probability kernel, with no
computation restriction, whose error mass against every truth in
`InClass B L` is at most `δ` under the noisy law. This is the noisy
analogue of `CleanMinimaxDefinition.Feasible`, with the same promise
class and randomized-output convention. -/
def Feasible5 (B L n : ℕ) (δ : ℝ) : Prop :=
  ∃ (Cfin : Finset DNAGenome) (A : (Fin n → DNARead L) → DNAGenome → ℝ),
    (∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ Cfin, A r D = 1) ∧
    ∀ S, CleanBoundaryL.InClass B L S →
      ∑ r, tupleLikelihood (noisy5Law S L) n r *
        CleanBoundaryL.errorMass A Cfin r S ≤ δ

/-- The noisy minimax sample threshold, conditional on feasibility at some
sample size (existence is not proved here: a uniform upper bound is
milestone 2). Mirrors `CleanMinimaxDefinition.Nstar`. -/
noncomputable def Nstar5 (B L : ℕ) (δ : ℝ) (h : ∃ n, Feasible5 B L n δ) : ℕ :=
  Nat.find h

theorem Nstar5_feasible (B L : ℕ) (δ : ℝ) (h : ∃ n, Feasible5 B L n δ) :
    Feasible5 B L (Nstar5 B L δ h) δ := Nat.find_spec h

/-- Every feasible sample size at `B > L` pays the adjacent-length lower
bound `B⁴ log(1/δ) / (684 · v5 · L)`. -/
theorem feasible5_lower (B L n : ℕ) (hL : 2 ≤ L) (hBL : L < B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5 B L n δ) :
    ((B : ℝ)) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) ≤ (n : ℝ) := by
  obtain ⟨Cfin, A, hA, hsup⟩ := h
  have hg1 : (B - 1) + 1 = B := by omega
  have hsup' : ∀ S, CleanBoundaryL.InClass ((B - 1) + 1) L S →
      ∑ r, tupleLikelihood (noisy5Law S L) n r *
        CleanBoundaryL.errorMass A Cfin r S ≤ δ := by
    rw [hg1]
    exact hsup
  have hres := noisy5_randomized_minimax_lower (B - 1) L hL (by omega) δ hδ0 hδ
    n A Cfin hA hsup'
  rwa [hg1] at hres

/-- The threshold form: conditional on feasibility somewhere, `Nstar5`
itself is at least the adjacent-length lower bound. -/
theorem Nstar5_lower (B L : ℕ) (hL : 2 ≤ L) (hBL : L < B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : ∃ n, Feasible5 B L n δ) :
    ((B : ℝ)) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) ≤
      ((Nstar5 B L δ h : ℕ) : ℝ) :=
  feasible5_lower B L _ hL hBL δ hδ0 hδ (Nstar5_feasible B L δ h)

#print axioms noisy5_adjacent_kl
#print axioms testing_lower_of_divergence_le
#print axioms noisy5_randomized_minimax_lower
#print axioms Nstar5_lower

end AssemblyP1.Noisy5AdjacentLower
