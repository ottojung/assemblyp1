import AssemblyP1.Noisy5BLTail
import AssemblyP1.Noisy5AdjacentLower

/-!
# The concrete per-query statistic `T_{t,c}` for the `B = L` upper bound (#506)

This module defines

`T_{t,c}(Y) = (1/L) ∑_{x : Fin L} ∏_{i} M(c i, Y (x + t i))`

in the repository's exact 5% noisy read model `noisy5Law S L`, and proves the
three analytic inputs left open by `AssemblyP1.Noisy5BLTail`:

* the mean identity `E[T] = D_{t,c}(S)/L` (rotation-independent),
* the uniform bound `|T| ≤ α^r ≤ B₁`,
* the variance assembly `Var(T) ≤ V₉/L`,

from which the per-query Bernstein tail `hper` follows.
-/

namespace AssemblyP1.Noisy5BLStatistic

open Finset
open SourceFaithfulIs ResearchQuestions ResearchPopulation NoisyReadModel Noisy5ChannelAlgebra
open FiniteReadRecovery FiniteReadRecoveryGenome
open Noisy5BLUpperConcentration Noisy5BLTail Noisy5AdjacentLower
open scoped BigOperators Classical

variable {L : ℕ}

/-- The one-read statistic `T_{t,c}` of §4.1 of the audited note. -/
noncomputable def Tstat {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (Y : DNARead L) : ℝ :=
  (1 / (L : ℝ)) * ∑ x : Fin L, ∏ i : Fin r, M5R (c i) (Y (x + t i))

/-- The one-hot count `D_{t,c}(S) = #{x : S_{x+t_i} = c_i ∀ i}` (circular
positions, so it is defined for every genome length). -/
noncomputable def Dcount (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin L) : ℕ :=
  (Finset.univ.filter (fun x : Fin L =>
    ∀ i : Fin r, S.cycl (x.val + (t i).val) = c i)).card

/-- The `x`-summand of `T_{t,c}`: `Z_x(Y) = ∏_i M(c_i, Y_{x+t_i})`. -/
noncomputable def Zstat {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (x : Fin L) (Y : DNARead L) : ℝ :=
  ∏ i : Fin r, M5R (c i) (Y (x + t i))

theorem Tstat_eq_sum {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (Y : DNARead L) :
    Tstat c t Y = (1 / (L : ℝ)) * ∑ x : Fin L, Zstat c t x Y := rfl

/-- Uniform bound `|Z_x| ≤ α^r`. -/
theorem abs_Zstat_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (x : Fin L) (Y : DNARead L) : |Zstat c t x Y| ≤ alpha5 ^ r := by
  unfold Zstat
  calc |∏ i : Fin r, M5R (c i) (Y (x + t i))|
      = ∏ i : Fin r, |M5R (c i) (Y (x + t i))| := Finset.abs_prod _ _
    _ ≤ ∏ _i : Fin r, alpha5 :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => M5R_abs_le _ _)
    _ = alpha5 ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem alpha5_ge_one : 1 ≤ alpha5 := by unfold alpha5; norm_num

/-- Uniform bound `|T_{t,c}| ≤ α^r`. -/
theorem abs_Tstat_le_alpha {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (Y : DNARead L) (hL : 0 < L) : |Tstat c t Y| ≤ alpha5 ^ r := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [Tstat_eq_sum]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))]
  have hsum : |∑ x : Fin L, Zstat c t x Y| ≤ (L : ℝ) * alpha5 ^ r := by
    calc |∑ x : Fin L, Zstat c t x Y|
        ≤ ∑ x : Fin L, |Zstat c t x Y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Fin L, alpha5 ^ r :=
          Finset.sum_le_sum (fun x _ => abs_Zstat_le c t x Y)
      _ = (L : ℝ) * alpha5 ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (L : ℝ)) * |∑ x : Fin L, Zstat c t x Y|
      ≤ (1 / (L : ℝ)) * ((L : ℝ) * alpha5 ^ r) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = alpha5 ^ r := by field_simp

/-- Uniform bound against the audited constant `B₁ = α⁹`. -/
theorem abs_Tstat_le_bernB1 {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (Y : DNARead L) (hL : 0 < L) (hr : r ≤ 9) : |Tstat c t Y| ≤ bernB1 := by
  refine (abs_Tstat_le_alpha c t Y hL).trans ?_
  have h := pow_le_pow_right₀ alpha5_ge_one hr
  simpa [bernB1] using h

/-- `D_{t,c}(S) ≤ L`. -/
theorem Dcount_le (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin L) : Dcount S c t ≤ L := by
  unfold Dcount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Centred uniform bound: `|T − D/L| ≤ 2·B₁`. -/
theorem abs_centered_Tstat_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (S : DNAGenome) (Y : DNARead L) (hL : 0 < L) (hr : r ≤ 9) :
    |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)| ≤ 2 * bernB1 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hD : (Dcount S c t : ℝ) ≤ (L : ℝ) := by exact_mod_cast Dcount_le S c t
  have hD0 : (0 : ℝ) ≤ (Dcount S c t : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (Dcount S c t : ℝ) / (L : ℝ) := div_nonneg hD0 hLr.le
  have hm1 : (Dcount S c t : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLr]; exact hD
  have hB1 : 1 ≤ bernB1 := by
    have h : (1 : ℝ) ≤ alpha5 ^ 9 := one_le_pow₀ alpha5_ge_one
    simpa [bernB1] using h
  have htri : |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)|
      ≤ |Tstat c t Y| + |(Dcount S c t : ℝ) / (L : ℝ)| := by
    have := abs_add_le (Tstat c t Y) (-((Dcount S c t : ℝ) / (L : ℝ)))
    simpa [sub_eq_add_neg, abs_neg] using this
  calc |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)|
      ≤ |Tstat c t Y| + |(Dcount S c t : ℝ) / (L : ℝ)| := htri
    _ ≤ bernB1 + 1 := by
        apply add_le_add (abs_Tstat_le_bernB1 c t Y hL hr)
        rw [abs_of_nonneg hm0]
        exact hm1
    _ ≤ bernB1 + bernB1 := by linarith
    _ = 2 * bernB1 := by ring

/-- **Product expectation over one read.** For distinct coordinates `k i`,
the expectation of `∏ i f i (Y (k i))` under the product channel is the
product of the one-coordinate expectations. -/
theorem sum_readChannel_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (u : DNARead L)
    (k : ι → Fin L) (hk : Function.Injective k) (f : ι → DNA → ℝ) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y * ∏ i : ι, f i (Y (k i)))
      = ∏ i : ι, ∑ a : DNA, baseChannel (1 / 20) (u (k i)) a * f i a := by
  classical
  set G : Fin L → DNA → ℝ := fun j a =>
    baseChannel (1 / 20) (u j) a *
      (if h : ∃ i, k i = j then f (Classical.choose h) a else 1) with hG
  have hInt : ∀ Y : DNARead L,
      readChannel (1 / 20) u Y * ∏ i : ι, f i (Y (k i)) =
        ∏ j : Fin L, G j (Y j) := by
    intro Y
    have h1 : (∏ j : Fin L, G j (Y j)) =
        (∏ j : Fin L, baseChannel (1 / 20) (u j) (Y j)) *
        (∏ j : Fin L,
          if h : ∃ i, k i = j then f (Classical.choose h) (Y j) else 1) := by
      rw [hG]
      exact Finset.prod_mul_distrib
    have h2 : (∏ j : Fin L,
          if h : ∃ i, k i = j then f (Classical.choose h) (Y j) else 1)
        = ∏ i : ι, f i (Y (k i)) := by
      have hsubset : Finset.univ.image k ⊆ (Finset.univ : Finset (Fin L)) :=
        Finset.subset_univ _
      rw [← Finset.prod_sdiff hsubset]
      have hcomp : (∏ j ∈ (Finset.univ \ Finset.univ.image k),
          (if h : ∃ i, k i = j then f (Classical.choose h) (Y j) else 1)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hnot : ¬ ∃ i, k i = j := by
          intro h
          obtain ⟨i, hi⟩ := h
          exact (Finset.mem_sdiff.mp hj).2
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        rw [dite_eq_right hnot]
      rw [hcomp, one_mul]
      rw [Finset.prod_image (fun x _ y _ hxy => hk hxy)]
      apply Finset.prod_congr rfl
      intro i _
      have hex : ∃ i', k i' = k i := ⟨i, rfl⟩
      rw [dite_eq_left hex, show Classical.choose hex = i from hk (Classical.choose_spec hex)]
    rw [h1, h2, readChannel]
  rw [Finset.sum_congr rfl (fun Y _ => hInt Y), NoisyReadModel.sum_product]
  have hsubset : Finset.univ.image k ⊆ (Finset.univ : Finset (Fin L)) :=
    Finset.subset_univ _
  have hsplit : (∏ j : Fin L, ∑ a : DNA, G j a) =
      (∏ i : ι, ∑ a : DNA, baseChannel (1 / 20) (u (k i)) a * f i a) *
      (∏ j ∈ (Finset.univ \ Finset.univ.image k),
        ∑ a : DNA, baseChannel (1 / 20) (u j) a) := by
    have h1 : (∏ j ∈ (Finset.univ : Finset (Fin L)), ∑ a : DNA, G j a) =
        (∏ j ∈ (Finset.univ \ Finset.univ.image k), ∑ a : DNA, G j a) *
        (∏ j ∈ Finset.univ.image k, ∑ a : DNA, G j a) :=
      (Finset.prod_sdiff hsubset).symm
    rw [h1]
    have h2 : (∏ j ∈ Finset.univ.image k, ∑ a : DNA, G j a) =
        ∏ i : ι, ∑ a : DNA, G (k i) a := by
      rw [Finset.prod_image]
      intro x _ y _ hxy
      exact hk hxy
    rw [h2]
    have h3 : (∏ i : ι, ∑ a : DNA, G (k i) a) =
        ∏ i : ι, ∑ a : DNA, baseChannel (1 / 20) (u (k i)) a * f i a := by
      apply Finset.prod_congr rfl
      intro i _
      have hex : ∃ i', k i' = k i := ⟨i, rfl⟩
      have hc : Classical.choose hex = i := hk (Classical.choose_spec hex)
      simp only [hG, dite_eq_left hex, hc]
    rw [h3]
    have h4 : (∏ j ∈ (Finset.univ \ Finset.univ.image k),
        ∑ a : DNA, G j a) =
        ∏ j ∈ (Finset.univ \ Finset.univ.image k),
          ∑ a : DNA, baseChannel (1 / 20) (u j) a := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ∉ Finset.univ.image k := (Finset.mem_sdiff.mp hj).2
      have hnot : ¬ ∃ i, k i = j := by
        intro h
        obtain ⟨i, hi⟩ := h
        exact hji (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp only [hG, dite_eq_right hnot, mul_one]
    rw [h4, mul_comm]
  rw [hsplit]
  have h5 : (∏ j ∈ (Finset.univ \ Finset.univ.image k),
      ∑ a : DNA, baseChannel (1 / 20) (u j) a) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    exact baseChannel_sum (1 / 20) (u j)
  rw [h5, mul_one]

/-- Mean of one summand on a clean read. -/
theorem expect_Zstat {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (x : Fin L) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y * Zstat c t x Y)
      = ∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0) := by
  simp only [Zstat]
  rw [sum_readChannel_mul_prod u (fun i => x + t i)
    (fun i j hij => ht (add_left_cancel hij)) (fun i => M5R (c i))]
  apply Finset.prod_congr rfl
  intro i _
  exact channel_expect_score (u (x + t i)) (c i)

/-- Linear rearrangement of a one-read statistic sum. -/
theorem expect_stat (p : DNARead L → ℝ) (g : Fin L → DNARead L → ℝ) :
    (∑ Y : DNARead L, p Y * ((1 / (L : ℝ)) * ∑ x : Fin L, g x Y))
      = (1 / (L : ℝ)) * ∑ x : Fin L, ∑ Y : DNARead L, p Y * g x Y := by
  have h1 : ∀ Y : DNARead L,
      p Y * ((1 / (L : ℝ)) * ∑ x : Fin L, g x Y) =
        (1 / (L : ℝ)) * (p Y * ∑ x : Fin L, g x Y) := by
    intro Y; ring
  calc (∑ Y : DNARead L, p Y * ((1 / (L : ℝ)) * ∑ x : Fin L, g x Y))
      = ∑ Y : DNARead L,
          (1 / (L : ℝ)) * (p Y * ∑ x : Fin L, g x Y) := by simp_rw [h1]
    _ = (1 / (L : ℝ)) * ∑ Y : DNARead L, p Y * ∑ x : Fin L, g x Y := by
        rw [← Finset.mul_sum]
    _ = (1 / (L : ℝ)) * ∑ Y : DNARead L, ∑ x : Fin L, p Y * g x Y := by
        congr 1
        apply Finset.sum_congr rfl
        intro Y _
        rw [Finset.mul_sum]
    _ = (1 / (L : ℝ)) * ∑ x : Fin L, ∑ Y : DNARead L, p Y * g x Y := by
        rw [Finset.sum_comm]

/-- **Mean identity, one clean read.** For a clean read `u` and distinct offsets,
the channel expectation of `T_{t,c}` is `(1/L)∑_x 1[u(x+t_i)=c_i ∀i]`. -/
theorem expect_T_clean {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (ht : Function.Injective t) (u : DNARead L) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y * Tstat c t Y)
      = (1 / (L : ℝ)) *
        ∑ x : Fin L, ∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0) := by
  have hprod : ∀ x : Fin L,
      (∑ Y : DNARead L, readChannel (1 / 20) u Y *
        ∏ i : Fin r, M5R (c i) (Y (x + t i)))
      = ∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0) := by
    intro x
    rw [sum_readChannel_mul_prod u (fun i => x + t i)
      (fun i j hij => ht (add_left_cancel hij)) (fun i => M5R (c i))]
    apply Finset.prod_congr rfl
    intro i _
    exact channel_expect_score (u (x + t i)) (c i)
  calc (∑ Y : DNARead L, readChannel (1 / 20) u Y * Tstat c t Y)
      = ∑ Y : DNARead L, readChannel (1 / 20) u Y *
          ((1 / (L : ℝ)) * ∑ x : Fin L, ∏ i : Fin r, M5R (c i) (Y (x + t i))) := by
        rfl
    _ = (1 / (L : ℝ)) * ∑ x : Fin L,
          ∑ Y : DNARead L, readChannel (1 / 20) u Y *
            ∏ i : Fin r, M5R (c i) (Y (x + t i)) :=
        expect_stat (readChannel (1 / 20) u)
          (fun x Y => ∏ i : Fin r, M5R (c i) (Y (x + t i)))
    _ = (1 / (L : ℝ)) *
          ∑ x : Fin L, ∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        exact hprod x

/-- The 5% noisy read law as the uniform average of the product channels at
the circular starts of the genome itself. -/
theorem noisy5Law_eq_avg_self (S : DNAGenome) (Y : DNARead S.len) :
    noisy5Law S S.len Y =
      (1 / (S.len : ℝ)) *
        ∑ ρ : Fin S.len, readChannel (1 / 20) (S.window S.len ρ) Y := by
  classical
  unfold noisy5Law noisyLaw transform readLaw circularReadPMF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc (∑ ρ : Fin S.len, ∑ X : DNARead S.len,
        (if S.window S.len ρ = X then 1 / (S.len : ℝ) else 0) *
          readChannel (1 / 20) X Y)
      = ∑ ρ : Fin S.len,
          (1 / (S.len : ℝ)) * readChannel (1 / 20) (S.window S.len ρ) Y := by
        apply Finset.sum_congr rfl
        intro ρ _
        rw [Finset.sum_eq_single (S.window S.len ρ)]
        · simp
        · intro X _ hX
          rw [ite_eq_right (fun h => hX h.symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ (S.window S.len ρ)) h
    _ = (1 / (S.len : ℝ)) *
        ∑ ρ : Fin S.len, readChannel (1 / 20) (S.window S.len ρ) Y := by
        rw [Finset.mul_sum]

/-- `cycl` only sees its argument modulo the genome length. -/
theorem cycl_add_mod (S : DNAGenome) (a b : ℕ) :
    S.cycl (a + b % S.len) = S.cycl (a + b) := by
  unfold Genome.cycl
  congr 1
  apply Fin.ext
  simp [Nat.add_mod]

/-- `cycl` only sees its argument modulo the genome length (left form). -/
theorem cycl_mod_add (S : DNAGenome) (a b : ℕ) :
    S.cycl (a % S.len + b) = S.cycl (a + b) := by
  unfold Genome.cycl
  congr 1
  apply Fin.ext
  simp [Nat.add_mod]

/-- A product of `0/1` indicators is the indicator of the conjunction. -/
theorem prod_ite_one_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i : ι, (if p i then (1 : ℝ) else 0)) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])

/-- The one-hot count as a real sum of indicator products. -/
theorem Dcount_cast_eq_sum (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) :
    (Dcount S c t : ℝ) =
      ∑ y : Fin S.len, ∏ i : Fin r,
        (if S.cycl (y.val + (t i).val) = c i then (1 : ℝ) else 0) := by
  classical
  rw [Dcount, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [prod_ite_one_eq]
  by_cases h : ∀ i : Fin r, S.cycl (x.val + (t i).val) = c i <;> simp [h]

/-- **Mean identity under the noisy law.** For a genome read at length equal
to its own length, `E[T_{t,c}] = D_{t,c}(S)/L`. -/
theorem expect_T_noisy_self (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) (ht : Function.Injective t) :
    (∑ Y : DNARead S.len, noisy5Law S S.len Y * Tstat c t Y)
      = (Dcount S c t : ℝ) / (S.len : ℝ) := by
  classical
  have hh : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hne : (S.len : ℝ) ≠ 0 := ne_of_gt hh
  have hA : (∑ Y : DNARead S.len, noisy5Law S S.len Y * Tstat c t Y)
      = (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len,
          ∑ Y : DNARead S.len,
            readChannel (1 / 20) (S.window S.len ρ) Y * Tstat c t Y := by
    simp_rw [noisy5Law_eq_avg_self S, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hB : (∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
        readChannel (1 / 20) (S.window S.len ρ) Y * Tstat c t Y)
      = ∑ ρ : Fin S.len, (1 / (S.len : ℝ)) *
          ∑ x : Fin S.len, ∏ i : Fin r,
            (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro ρ _
    exact expect_T_clean c t ht (S.window S.len ρ)
  have hC : ∀ x : Fin S.len,
      (∑ ρ : Fin S.len, ∏ i : Fin r,
        (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0))
      = ∑ y : Fin S.len, ∏ i : Fin r,
        (if S.cycl (y.val + (t i).val) = c i then (1 : ℝ) else 0) := by
    intro x
    have : NeZero S.len := ⟨S.len_pos.ne'⟩
    rw [← Equiv.sum_comp (Equiv.addRight x)
      (fun y : Fin S.len => ∏ i : Fin r,
        (if S.cycl (y.val + (t i).val) = c i then (1 : ℝ) else 0))]
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.prod_congr rfl
    intro i _
    have h1 : S.window S.len ρ (x + t i) = S.cycl (ρ.val + (x + t i).val) := rfl
    rw [h1]
    have e1 : S.cycl (ρ.val + (x + t i).val) =
        S.cycl (ρ.val + x.val + (t i).val) := by
      rw [Fin.val_add]
      exact (cycl_add_mod S ρ.val (x.val + (t i).val)).trans (by rw [Nat.add_assoc])
    have e2 : S.cycl (((ρ + x).val) + (t i).val) =
        S.cycl (ρ.val + x.val + (t i).val) := by
      rw [Fin.val_add]
      exact cycl_mod_add S (ρ.val + x.val) (t i).val
    have e3 : (Equiv.addRight x) ρ = ρ + x := rfl
    rw [e3, e1, e2]
  have hB2 : (∑ ρ : Fin S.len, (1 / (S.len : ℝ)) *
        ∑ x : Fin S.len, ∏ i : Fin r,
          (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0))
      = (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ x : Fin S.len, ∏ i : Fin r,
          (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
  have hS : (∑ ρ : Fin S.len, ∑ x : Fin S.len, ∏ i : Fin r,
        (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0))
      = (S.len : ℝ) * ∑ y : Fin S.len, ∏ i : Fin r,
        (if S.cycl (y.val + (t i).val) = c i then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    simp_rw [hC]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hA, hB, hB2, hS, Dcount_cast_eq_sum S c t]
  field_simp

/-! ## Variance of the per-query statistic -/

/-- Weighted Cauchy–Schwarz: `|∑ p·A·B| ≤ √(∑ p·A²)·√(∑ p·B²)` for `p ≥ 0`. -/
theorem abs_weighted_sum_mul_le {W : Type*} [Fintype W] (p A B : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) :
    |∑ w, p w * (A w * B w)|
      ≤ Real.sqrt (∑ w, p w * (A w) ^ 2) * Real.sqrt (∑ w, p w * (B w) ^ 2) := by
  classical
  set a : W → ℝ := fun w => Real.sqrt (p w) * A w with ha
  set b : W → ℝ := fun w => Real.sqrt (p w) * B w with hb
  have hpp : ∀ w, Real.sqrt (p w) * Real.sqrt (p w) = p w :=
    fun w => Real.mul_self_sqrt (hp w)
  have hsum : ∑ w, a w * b w = ∑ w, p w * (A w * B w) := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [ha, hb]
    calc (Real.sqrt (p w) * A w) * (Real.sqrt (p w) * B w)
        = (Real.sqrt (p w) * Real.sqrt (p w)) * (A w * B w) := by ring
      _ = p w * (A w * B w) := by rw [hpp w]
  have ha2 : ∑ w, a w ^ 2 = ∑ w, p w * (A w) ^ 2 := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [ha]
    rw [mul_pow, Real.sq_sqrt (hp w)]
  have hb2 : ∑ w, b w ^ 2 = ∑ w, p w * (B w) ^ 2 := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [hb]
    rw [mul_pow, Real.sq_sqrt (hp w)]
  have hsq : (∑ w, p w * (A w * B w)) ^ 2 ≤
      (∑ w, p w * (A w) ^ 2) * ∑ w, p w * (B w) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W) a b
    simpa [hsum, ha2, hb2] using h
  have hX : (0 : ℝ) ≤ ∑ w, p w * (A w) ^ 2 :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hp w) (sq_nonneg _))
  calc |∑ w, p w * (A w * B w)|
      = Real.sqrt ((∑ w, p w * (A w * B w)) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt ((∑ w, p w * (A w) ^ 2) * ∑ w, p w * (B w) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ w, p w * (A w) ^ 2) * Real.sqrt (∑ w, p w * (B w) ^ 2) :=
        Real.sqrt_mul hX _

/-- Covariance as a centred sum: `E[AB] − E[A]E[B] = E[(A−EA)(B−EB)]`. -/
theorem cov_eq_centered {W : Type*} [Fintype W] (p A B : W → ℝ)
    (hp : ∑ w, p w = 1) :
    (∑ w, p w * (A w * B w)) - (∑ w, p w * A w) * (∑ w, p w * B w)
      = ∑ w, p w * ((A w - ∑ w, p w * A w) * (B w - ∑ w, p w * B w)) := by
  have h : ∀ w : W,
      p w * ((A w - ∑ w, p w * A w) * (B w - ∑ w, p w * B w))
        = p w * (A w * B w)
          - (∑ w, p w * A w) * (p w * B w)
          - (∑ w, p w * B w) * (p w * A w)
          + (∑ w, p w * A w) * (∑ w, p w * B w) * p w := by
    intro w; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  ring

/-- Mean of the `x` summand under a read law `p`. -/
noncomputable def mZ {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (x : Fin L) : ℝ :=
  ∑ Y : DNARead L, p Y * Zstat c t x Y

/-- Mean of `T_{t,c}` under a read law `p`. -/
noncomputable def mT {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) : ℝ :=
  ∑ Y : DNARead L, p Y * Tstat c t Y

/-- Covariance of two summands under a read law `p`, in product form. -/
noncomputable def covZ {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (x x' : Fin L) : ℝ :=
  (∑ Y : DNARead L, p Y * (Zstat c t x Y * Zstat c t x' Y)) -
    mZ c t p x * mZ c t p x'

/-- The read channel is nonnegative at every read. -/
theorem readChannel_nonneg (u : DNARead L) (Y : DNARead L) :
    0 ≤ readChannel (1 / 20) u Y := by
  unfold readChannel
  apply Finset.prod_nonneg
  intro i _
  exact baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _

/-- The mean of `T` is the average of the summand means. -/
theorem mT_eq {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) :
    mT c t p = (1 / (L : ℝ)) * ∑ x : Fin L, mZ c t p x := by
  unfold mT mZ
  rw [show (∑ Y : DNARead L, p Y * Tstat c t Y)
      = ∑ Y : DNARead L,
          p Y * ((1 / (L : ℝ)) * ∑ x : Fin L, Zstat c t x Y) from by
        apply Finset.sum_congr rfl
        intro Y _
        rw [Tstat_eq_sum]]
  rw [expect_stat]

/-- Second moment of one summand is at most `α^{2r}`. -/
theorem sum_Zstat_sq_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (hp : IsPmf p) (x : Fin L) :
    (∑ Y : DNARead L, p Y * (Zstat c t x Y) ^ 2) ≤ alpha5 ^ (2 * r) := by
  have hK : (0 : ℝ) ≤ alpha5 ^ (2 * r) := pow_nonneg alpha5_pos.le _
  have hZ : ∀ Y : DNARead L, (Zstat c t x Y) ^ 2 ≤ alpha5 ^ (2 * r) := by
    intro Y
    have h := abs_Zstat_le c t x Y
    rw [← sq_abs (Zstat c t x Y)]
    calc |Zstat c t x Y| ^ 2 ≤ (alpha5 ^ r) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = alpha5 ^ (2 * r) := by rw [← pow_mul]; congr 1; omega
  calc (∑ Y : DNARead L, p Y * (Zstat c t x Y) ^ 2)
      ≤ ∑ Y : DNARead L, p Y * alpha5 ^ (2 * r) :=
        Finset.sum_le_sum (fun Y _ => mul_le_mul_of_nonneg_left (hZ Y) (hp.1 Y))
    _ = alpha5 ^ (2 * r) := by
        have h := Finset.sum_mul (s := (Finset.univ : Finset (DNARead L)))
          (f := p) (a := alpha5 ^ (2 * r))
        rw [← h, hp.2, one_mul]

/-- Variance of one summand is at most `α^{2r}`. -/
theorem var_Zstat_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (hp : IsPmf p) (x : Fin L) :
    (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2)
      ≤ alpha5 ^ (2 * r) := by
  have hsq := sum_Zstat_sq_le c t p hp x
  have hm : (∑ Y : DNARead L, p Y * Zstat c t x Y) = mZ c t p x := rfl
  have hp1 : (∑ Y : DNARead L, p Y) = 1 := hp.2
  have hvar : (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2)
      = (∑ Y : DNARead L, p Y * (Zstat c t x Y) ^ 2) - (mZ c t p x) ^ 2 := by
    calc (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2)
        = ∑ Y : DNARead L, (p Y * (Zstat c t x Y) ^ 2
            - 2 * mZ c t p x * (p Y * Zstat c t x Y)
            + (mZ c t p x) ^ 2 * p Y) := by
          apply Finset.sum_congr rfl
          intro Y _
          ring
      _ = (∑ Y : DNARead L, p Y * (Zstat c t x Y) ^ 2)
            - 2 * mZ c t p x * (∑ Y : DNARead L, p Y * Zstat c t x Y)
            + (mZ c t p x) ^ 2 * (∑ Y : DNARead L, p Y) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ Y : DNARead L, p Y * (Zstat c t x Y) ^ 2) - (mZ c t p x) ^ 2 := by
          rw [hm, hp1]; ring
  rw [hvar]
  nlinarith [hsq, sq_nonneg (mZ c t p x)]

/-- Pair expectation when the two coordinate sets are disjoint. -/
theorem expect_Zstat_pair {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (x x' : Fin L)
    (hsep : ∀ i j, x + t i ≠ x' + t j) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y * (Zstat c t x Y * Zstat c t x' Y))
      = (∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0)) *
        (∏ i : Fin r, (if u (x' + t i) = c i then (1 : ℝ) else 0)) := by
  classical
  set k : Sum (Fin r) (Fin r) → Fin L :=
    Sum.elim (fun i => x + t i) (fun i => x' + t i) with hkdef
  set f : Sum (Fin r) (Fin r) → DNA → ℝ :=
    Sum.elim (fun i => M5R (c i)) (fun i => M5R (c i)) with hfdef
  have hk : Function.Injective k := by
    intro s1 s2 h
    rcases s1 with i | i <;> rcases s2 with j | j
    · have h1 : x + t i = x + t j := h
      have h2 : t i = t j := add_left_cancel h1
      rw [ht h2]
    · exact absurd h (hsep i j)
    · exact absurd h.symm (hsep j i)
    · have h1 : x' + t i = x' + t j := h
      have h2 : t i = t j := add_left_cancel h1
      rw [ht h2]
  have hZ : ∀ Y : DNARead L,
      Zstat c t x Y * Zstat c t x' Y = ∏ s : Sum (Fin r) (Fin r), f s (Y (k s)) := by
    intro Y
    simp only [Zstat, hkdef, hfdef]
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  calc (∑ Y : DNARead L, readChannel (1 / 20) u Y * (Zstat c t x Y * Zstat c t x' Y))
      = ∑ Y : DNARead L, readChannel (1 / 20) u Y *
          ∏ s : Sum (Fin r) (Fin r), f s (Y (k s)) := by
        apply Finset.sum_congr rfl
        intro Y _
        rw [hZ Y]
    _ = ∏ s : Sum (Fin r) (Fin r),
          ∑ a : DNA, baseChannel (1 / 20) (u (k s)) a * f s a :=
        sum_readChannel_mul_prod u k hk f
    _ = (∏ i : Fin r, (if u (x + t i) = c i then (1 : ℝ) else 0)) *
        (∏ i : Fin r, (if u (x' + t i) = c i then (1 : ℝ) else 0)) := by
        rw [Fintype.prod_sum_type]
        congr 1
        · apply Finset.prod_congr rfl
          intro i _
          exact channel_expect_score (u (x + t i)) (c i)
        · apply Finset.prod_congr rfl
          intro i _
          exact channel_expect_score (u (x' + t i)) (c i)

/-- Covariance is zero when the coordinate sets are disjoint. -/
theorem covZ_eq_zero_of_sep {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (x x' : Fin L)
    (hsep : ∀ i j, x + t i ≠ x' + t j) :
    covZ c t (readChannel (1 / 20) u) x x' = 0 := by
  unfold covZ mZ
  rw [expect_Zstat_pair c t ht u x x' hsep, ← expect_Zstat c t ht u x,
    ← expect_Zstat c t ht u x']
  ring

/-- Absolute covariance bound `|Cov| ≤ α^{2r}`. -/
theorem covZ_abs_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (hp : IsPmf p) (x x' : Fin L) :
    |covZ c t p x x'| ≤ alpha5 ^ (2 * r) := by
  have hcent : covZ c t p x x' =
      ∑ Y : DNARead L, p Y *
        ((Zstat c t x Y - mZ c t p x) * (Zstat c t x' Y - mZ c t p x')) := by
    unfold covZ mZ
    rw [cov_eq_centered p (fun Y => Zstat c t x Y) (fun Y => Zstat c t x' Y) hp.2]
  rw [hcent]
  have hA : (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2)
      ≤ alpha5 ^ (2 * r) := var_Zstat_le c t p hp x
  have hB : (∑ Y : DNARead L, p Y * (Zstat c t x' Y - mZ c t p x') ^ 2)
      ≤ alpha5 ^ (2 * r) := var_Zstat_le c t p hp x'
  have hK : (0 : ℝ) ≤ alpha5 ^ (2 * r) := pow_nonneg alpha5_pos.le _
  have hmain := abs_weighted_sum_mul_le p
    (fun Y => Zstat c t x Y - mZ c t p x)
    (fun Y => Zstat c t x' Y - mZ c t p x') hp.1
  have hSA : Real.sqrt (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2)
      ≤ Real.sqrt (alpha5 ^ (2 * r)) := Real.sqrt_le_sqrt hA
  have hSB : Real.sqrt (∑ Y : DNARead L, p Y * (Zstat c t x' Y - mZ c t p x') ^ 2)
      ≤ Real.sqrt (alpha5 ^ (2 * r)) := Real.sqrt_le_sqrt hB
  calc |∑ Y : DNARead L, p Y *
        ((Zstat c t x Y - mZ c t p x) * (Zstat c t x' Y - mZ c t p x'))|
      ≤ Real.sqrt (∑ Y : DNARead L, p Y * (Zstat c t x Y - mZ c t p x) ^ 2) *
        Real.sqrt (∑ Y : DNARead L, p Y * (Zstat c t x' Y - mZ c t p x') ^ 2) := hmain
    _ ≤ Real.sqrt (alpha5 ^ (2 * r)) * Real.sqrt (alpha5 ^ (2 * r)) :=
        mul_le_mul hSA hSB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = alpha5 ^ (2 * r) := Real.mul_self_sqrt hK

/-- Variance decomposition into summand covariances. -/
theorem var_Tstat_eq {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (p : DNARead L → ℝ) (hp : IsPmf p) :
    (∑ Y : DNARead L, p Y * (Tstat c t Y - mT c t p) ^ 2)
      = (1 / (L : ℝ) ^ 2) *
        ∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x' := by
  have hT2 : (∑ Y : DNARead L, p Y * (Tstat c t Y) ^ 2)
      = (1 / (L : ℝ) ^ 2) *
        ∑ x : Fin L, ∑ x' : Fin L,
          ∑ Y : DNARead L, p Y * (Zstat c t x Y * Zstat c t x' Y) := by
    calc (∑ Y : DNARead L, p Y * (Tstat c t Y) ^ 2)
        = ∑ Y : DNARead L,
            p Y * ((1 / (L : ℝ)) * ∑ x : Fin L, Zstat c t x Y) ^ 2 := by
          apply Finset.sum_congr rfl
          intro Y _
          rw [Tstat_eq_sum]
      _ = ∑ Y : DNARead L, (1 / (L : ℝ) ^ 2) *
            (p Y * (∑ x : Fin L, Zstat c t x Y) ^ 2) := by
          apply Finset.sum_congr rfl
          intro Y _
          ring
      _ = (1 / (L : ℝ) ^ 2) *
            ∑ Y : DNARead L, p Y * (∑ x : Fin L, Zstat c t x Y) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (1 / (L : ℝ) ^ 2) *
            ∑ Y : DNARead L,
              p Y * ∑ x : Fin L, ∑ x' : Fin L,
                Zstat c t x Y * Zstat c t x' Y := by
          congr 1
          apply Finset.sum_congr rfl
          intro Y _
          congr 1
          rw [sq, Finset.sum_mul_sum]
      _ = (1 / (L : ℝ) ^ 2) *
            ∑ Y : DNARead L, ∑ x : Fin L, ∑ x' : Fin L,
              p Y * (Zstat c t x Y * Zstat c t x' Y) := by
          congr 1
          apply Finset.sum_congr rfl
          intro Y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = (1 / (L : ℝ) ^ 2) *
            ∑ x : Fin L, ∑ x' : Fin L,
              ∑ Y : DNARead L, p Y * (Zstat c t x Y * Zstat c t x' Y) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
  have hmT2 : (mT c t p) ^ 2
      = (1 / (L : ℝ) ^ 2) *
        ∑ x : Fin L, ∑ x' : Fin L, mZ c t p x * mZ c t p x' := by
    rw [mT_eq]
    rw [mul_pow]
    have hcoef : (1 / (L : ℝ)) ^ 2 = 1 / (L : ℝ) ^ 2 := by ring
    rw [hcoef]
    congr 1
    rw [sq, Finset.sum_mul_sum]
  have hvar : (∑ Y : DNARead L, p Y * (Tstat c t Y - mT c t p) ^ 2)
      = (∑ Y : DNARead L, p Y * (Tstat c t Y) ^ 2) - (mT c t p) ^ 2 := by
    calc (∑ Y : DNARead L, p Y * (Tstat c t Y - mT c t p) ^ 2)
        = ∑ Y : DNARead L, (p Y * (Tstat c t Y) ^ 2
            - 2 * mT c t p * (p Y * Tstat c t Y)
            + (mT c t p) ^ 2 * p Y) := by
          apply Finset.sum_congr rfl
          intro Y _
          ring
      _ = (∑ Y : DNARead L, p Y * (Tstat c t Y) ^ 2)
            - 2 * mT c t p * (∑ Y : DNARead L, p Y * Tstat c t Y)
            + (mT c t p) ^ 2 * (∑ Y : DNARead L, p Y) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ Y : DNARead L, p Y * (Tstat c t Y) ^ 2) - (mT c t p) ^ 2 := by
          rw [show (∑ Y : DNARead L, p Y * Tstat c t Y) = mT c t p from rfl, hp.2]
          ring
  rw [hvar, hT2, hmT2]
  unfold covZ
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]

/-- The product read channel is a pmf. -/
theorem readChannel_isPmf (u : DNARead L) : IsPmf (readChannel (1 / 20) u) := by
  constructor
  · intro Y
    exact readChannel_nonneg u Y
  · unfold readChannel
    rw [NoisyReadModel.sum_product]
    simp [baseChannel_sum]

/-- **Variance bound for the per-query statistic** on one clean read:
`Var(T) ≤ V₉/L` for `r ≤ 9` and `L ≥ 2`. -/
theorem var_Tstat_channel_le {r : ℕ} (c : Fin r → DNA) (t : Fin r → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (hL : 2 ≤ L) (hr : r ≤ 9) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y *
        (Tstat c t Y - mT c t (readChannel (1 / 20) u)) ^ 2)
      ≤ bernV9 / (L : ℝ) := by
  classical
  have : NeZero L := ⟨by omega⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set p : DNARead L → ℝ := readChannel (1 / 20) u with hpdef
  have hp : IsPmf p := readChannel_isPmf u
  set D : Finset (Fin L) :=
    Finset.univ.image (fun ij : Fin r × Fin r => t ij.1 - t ij.2) with hD
  have hDcard : D.card ≤ r ^ 2 := by
    calc D.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_image_le
      _ = r ^ 2 := by
          rw [Finset.card_univ, Fintype.card_prod]
          simp
          ring
  have hDcast : (D.card : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast hDcard
  have hx : ∀ x : Fin L,
      (∑ x' : Fin L, |covZ c t p x x'|) ≤ (D.card : ℝ) * alpha5 ^ (2 * r) := by
    intro x
    have hsub : (Finset.univ.filter (fun x' : Fin L => covZ c t p x x' ≠ 0))
        ⊆ D.image (fun d => x + d) := by
      intro x' hx'
      have hne : covZ c t p x x' ≠ 0 := (Finset.mem_filter.mp hx').2
      by_contra hnot
      apply hne
      apply covZ_eq_zero_of_sep c t ht u x x'
      intro i j hij
      apply hnot
      have h1 : x' = (x + t i) - t j := (eq_sub_iff_add_eq).mpr hij.symm
      have h2 : x' = x + (t i - t j) := by simpa [add_sub_assoc] using h1
      exact Finset.mem_image.mpr ⟨t i - t j, by
        rw [hD]
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, h2.symm⟩
    calc (∑ x' : Fin L, |covZ c t p x x'|)
        = ∑ x' ∈ Finset.univ.filter (fun x' : Fin L => covZ c t p x x' ≠ 0),
            |covZ c t p x x'| := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x' _
          by_cases h : covZ c t p x x' = 0 <;> simp [h]
      _ ≤ ∑ x' ∈ D.image (fun d => x + d), |covZ c t p x x'| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x' _ _ => abs_nonneg _)
      _ ≤ ∑ _x' ∈ D.image (fun d => x + d), alpha5 ^ (2 * r) :=
          Finset.sum_le_sum (fun x' _ => covZ_abs_le c t p hp x x')
      _ = (D.card : ℝ) * alpha5 ^ (2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.card_image_of_injective]
          intro d1 d2 hd
          exact add_left_cancel hd
  have hmain : (∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x')
      ≤ (L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r) := by
    calc (∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x')
        ≤ ∑ x : Fin L, ∑ x' : Fin L, |covZ c t p x x'| := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro x' _
          exact le_abs_self _
      _ ≤ ∑ _x : Fin L, (D.card : ℝ) * alpha5 ^ (2 * r) :=
          Finset.sum_le_sum (fun x _ => hx x)
      _ = (L : ℝ) * (D.card : ℝ) * alpha5 ^ (2 * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hDcast hLpos.le
          · exact pow_nonneg alpha5_pos.le _
  rw [var_Tstat_eq c t p hp]
  have hKle : alpha5 ^ (2 * r) ≤ alpha5 ^ 18 :=
    pow_le_pow_right₀ alpha5_ge_one (by omega)
  have hr2 : (r : ℝ) ^ 2 ≤ 81 := by
    have hr9 : (r : ℝ) ≤ 9 := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    calc (r : ℝ) ^ 2 ≤ 9 ^ 2 := pow_le_pow_left₀ hr0 hr9 2
      _ = 81 := by norm_num
  calc (1 / (L : ℝ) ^ 2) * ∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x'
      ≤ (1 / (L : ℝ) ^ 2) * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (r : ℝ) ^ 2 * alpha5 ^ (2 * r) / (L : ℝ) := by
        have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        have hLinv : (L : ℝ) * ((L : ℝ)⁻¹) ^ 2 = (L : ℝ)⁻¹ := by
          rw [sq, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
        calc (1 / (L : ℝ) ^ 2) * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r))
            = ((L : ℝ)⁻¹) ^ 2 * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by
              rw [one_div, inv_pow]
          _ = ((L : ℝ) * ((L : ℝ)⁻¹) ^ 2) * ((r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by
              ring
          _ = (L : ℝ)⁻¹ * ((r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by rw [hLinv]
          _ = (r : ℝ) ^ 2 * alpha5 ^ (2 * r) / (L : ℝ) := by
              rw [div_eq_mul_inv]
              ring
    _ ≤ bernV9 / (L : ℝ) := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        calc (r : ℝ) ^ 2 * alpha5 ^ (2 * r)
            ≤ 81 * alpha5 ^ 18 :=
              mul_le_mul hr2 hKle (pow_nonneg alpha5_pos.le _) (by norm_num)
          _ = bernV9 := by unfold bernV9; ring

/-- The fixed-rotation indicator sum is exactly `D_{t,c}(S)`. -/
theorem sum_indicator_window_eq_Dcount (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) (ρ : Fin S.len) :
    (∑ x : Fin S.len, ∏ i : Fin r,
        (if S.window S.len ρ (x + t i) = c i then (1 : ℝ) else 0))
      = (Dcount S c t : ℝ) := by
  classical
  have : NeZero S.len := ⟨S.len_pos.ne'⟩
  rw [Dcount_cast_eq_sum S c t]
  rw [← Equiv.sum_comp (Equiv.addRight ρ)
    (fun y : Fin S.len => ∏ i : Fin r,
      (if S.cycl (y.val + (t i).val) = c i then (1 : ℝ) else 0))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  have h1 : S.window S.len ρ (x + t i) = S.cycl (ρ.val + (x + t i).val) := rfl
  rw [h1]
  have e1 : S.cycl (ρ.val + (x + t i).val) =
      S.cycl (ρ.val + x.val + (t i).val) := by
    rw [Fin.val_add]
    exact (cycl_add_mod S ρ.val (x.val + (t i).val)).trans (by rw [Nat.add_assoc])
  have e2 : S.cycl (((Equiv.addRight ρ) x).val + (t i).val) =
      S.cycl (ρ.val + x.val + (t i).val) := by
    have hx : (Equiv.addRight ρ) x = x + ρ := rfl
    rw [hx, Fin.val_add]
    rw [cycl_mod_add S (x.val + ρ.val) (t i).val]
    congr 2
    rw [Nat.add_comm x.val ρ.val]
  rw [e1, e2]

/-- Fixed-rotation mean of `T` is `D_{t,c}(S)/L`. -/
theorem expect_T_clean_eq_Dcount (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) (ht : Function.Injective t) (ρ : Fin S.len) :
    (∑ Y : DNARead S.len,
        readChannel (1 / 20) (S.window S.len ρ) Y * Tstat c t Y)
      = (Dcount S c t : ℝ) / (S.len : ℝ) := by
  rw [expect_T_clean c t ht, sum_indicator_window_eq_Dcount]
  ring

/-- **Variance under the noisy law** `Var(T) ≤ V₉/L`, for `r ≤ 9`, `L ≥ 2`. -/
theorem var_Tstat_noisy_le (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) (ht : Function.Injective t)
    (hL : 2 ≤ S.len) (hr : r ≤ 9) :
    (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
      ≤ bernV9 / (S.len : ℝ) := by
  classical
  have hh : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hstep : (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
      = (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
          readChannel (1 / 20) (S.window S.len ρ) Y *
            (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2 := by
    simp_rw [noisy5Law_eq_avg_self S, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hstep]
  have hper : ∀ ρ : Fin S.len,
      (∑ Y : DNARead S.len, readChannel (1 / 20) (S.window S.len ρ) Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
        ≤ bernV9 / (S.len : ℝ) := by
    intro ρ
    have hv := var_Tstat_channel_le c t ht (S.window S.len ρ) hL hr
    have hm : mT c t (readChannel (1 / 20) (S.window S.len ρ)) =
        (Dcount S c t : ℝ) / (S.len : ℝ) := expect_T_clean_eq_Dcount S c t ht ρ
    rwa [hm] at hv
  calc (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
          readChannel (1 / 20) (S.window S.len ρ) Y *
            (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2
      ≤ (1 / (S.len : ℝ)) * ∑ _ρ : Fin S.len, bernV9 / (S.len : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun ρ _ => hper ρ)
    _ = bernV9 / (S.len : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Per-query Bernstein tail for the concrete statistic.** This is exactly
the `hper` hypothesis of `simultaneous_success_of_per_query`, for the
deviation event of `T_{t,c}` around its mean `D_{t,c}(S)/L`. -/
theorem per_query_tail_noisy (S : DNAGenome) {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin S.len) (ht : Function.Injective t)
    (hL : 2 ≤ S.len) (hr : r ≤ 9) (n : ℕ) :
    eventProb (noisy5Law S S.len) n
      (fun R : Fin n → DNARead S.len =>
        (n : ℝ) / (2 * (S.len : ℝ)) ≤
          |∑ i, (Tstat c t (R i) - (Dcount S c t : ℝ) / (S.len : ℝ))|)
      ≤ 2 * Real.exp (-((n : ℝ) / (bernCB * (S.len : ℝ)))) := by
  apply per_query_tail_of_bound_var (p := noisy5Law S S.len)
    (Y := fun Y => Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ))
    (noisy5Law_isPmf S S.len) ?_ S.len hL ?_ ?_ n
  · have h1 := expect_T_noisy_self S c t ht
    have hp1 := (noisy5Law_isPmf S S.len).2
    calc (∑ Y : DNARead S.len, noisy5Law S S.len Y *
          (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)))
        = ∑ Y : DNARead S.len, (noisy5Law S S.len Y * Tstat c t Y
            - (Dcount S c t : ℝ) / (S.len : ℝ) * noisy5Law S S.len Y) := by
          apply Finset.sum_congr rfl
          intro Y _
          ring
      _ = (∑ Y : DNARead S.len, noisy5Law S S.len Y * Tstat c t Y)
            - (Dcount S c t : ℝ) / (S.len : ℝ) *
              (∑ Y : DNARead S.len, noisy5Law S S.len Y) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [h1, hp1]; ring
  · intro Y
    exact abs_centered_Tstat_le c t S Y S.len_pos hr
  · exact var_Tstat_noisy_le S c t ht hL hr

/-- A query of the `B = L` order-`≤ 9` one-hot family: a size `r`, a pattern
`c` and distinct offsets `t` in `Fin L`. -/
structure Query (L : ℕ) where
  r : ℕ
  c : Fin r → DNA
  t : Fin r → Fin L
  hr1 : 1 ≤ r
  hr9 : r ≤ 9
  ht : Function.Injective t

/-- The per-query good event: the empirical average of `T` is within
`1/(2L)` of its mean `D/L`. -/
noncomputable def GoodEvent (S : DNAGenome) (n : ℕ) (q : Query S.len)
    (R : Fin n → DNARead S.len) : Prop :=
  |∑ i, (Tstat q.c q.t (R i) - (Dcount S q.c q.t : ℝ) / (S.len : ℝ))|
    < (n : ℝ) / (2 * (S.len : ℝ))

/-- **Main theorem without `hper`.** For a finite query index `Q`, if each
query is one of the order-`≤9` one-hot queries and `|Q| ≤ Qcnt L`, then at the
audited threshold all queries succeed with probability `≥ 1−δ`; the per-query
Bernstein tail is discharged from the concrete mean, bound and variance
theorems rather than assumed. -/
theorem simultaneous_success_of_statistic {Q : Type*} [Fintype Q]
    (S : DNAGenome) (hL : 2 ≤ S.len) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (query : Q → Query S.len)
    (hcard : Fintype.card Q ≤ Qcnt S.len) (n : ℕ)
    (hn : 14000 * (S.len : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (S.len : ℝ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ q : Q, GoodEvent S n (query q) R) := by
  apply simultaneous_success_of_per_query (noisy5Law S S.len)
    (noisy5Law_isPmf S S.len) n (fun q R => GoodEvent S n (query q) R)
    S.len hL δ hδ0 hδ hcard
  · intro q
    have hcongr : eventProb (noisy5Law S S.len) n
        (fun R => ¬ GoodEvent S n (query q) R)
        = eventProb (noisy5Law S S.len) n
          (fun R => (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat (query q).c (query q).t (R i)
              - (Dcount S (query q).c (query q).t : ℝ) / (S.len : ℝ))|) :=
      eventProb_congr _ _ _ _ (fun R => by unfold GoodEvent; exact not_lt)
    rw [hcongr]
    exact per_query_tail_noisy S (query q).c (query q).t (query q).ht hL
      (query q).hr9 n
  · exact hn

/-- Concrete query index for the `B = L` order-`≤ 9` one-hot family:
order `r = i+1`, a pattern and injective offsets with `t 0 = 0`. -/
def QueryIdx (L : ℕ) (hL : 0 < L) : Type :=
  Σ i : Fin 9,
    { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
      Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ }

instance (L : ℕ) (hL : 0 < L) : Fintype (QueryIdx L hL) := by
  classical
  unfold QueryIdx
  infer_instance

/-- The query index as a `Query`. -/
noncomputable def queryOf (L : ℕ) (hL : 0 < L) (q : QueryIdx L hL) : Query L :=
  { r := q.1.val + 1
    c := q.2.1.2
    t := q.2.1.1
    hr1 := Nat.succ_le_succ (Nat.zero_le _)
    hr9 := by have h := q.1.isLt; omega
    ht := q.2.2.1 }

/-- `Qcnt` is the sum over `Fin 9` of the order-`r` terms. -/
theorem Qcnt_eq_fin (L : ℕ) :
    Qcnt L = ∑ i : Fin 9, 4 ^ (i.val + 1) * L ^ i.val := by
  unfold Qcnt
  symm
  refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr9 : r ≤ 9 := (Finset.mem_Icc.mp hr).2
    refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only []
    omega
  · intro i _
    have h : i.val + 1 - 1 = i.val := by omega
    rw [h]

/-- The concrete query index has at most `Qcnt L` elements. -/
theorem card_QueryIdx_le (L : ℕ) (hL : 0 < L) :
    Fintype.card (QueryIdx L hL) ≤ Qcnt L := by
  classical
  change Fintype.card (Σ i : Fin 9,
      { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
        Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ }) ≤ Qcnt L
  rw [Fintype.card_sigma]
  have hfib : ∀ i : Fin 9,
      Fintype.card { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
        Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ }
      ≤ 4 ^ (i.val + 1) * L ^ i.val := by
    intro i
    have hcard : Fintype.card
        { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ }
        ≤ Fintype.card ((Fin i.val → Fin L) × (Fin (i.val + 1) → DNA)) := by
      apply Fintype.card_le_of_injective
        (fun q : { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ } =>
          (fun j => q.1.1 j.succ, q.1.2))
      intro q1 q2 h
      apply Subtype.ext
      apply Prod.ext
      · funext k
        by_cases hk : k = 0
        · subst hk
          exact q1.2.2.trans q2.2.2.symm
        · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hk
          have hjk : q1.1.1 j.succ = q2.1.1 j.succ :=
            congrFun (congrArg Prod.fst h) j
          rw [hj]
          exact hjk
      · have hpair : q1.1.2 = q2.1.2 := by
          simpa using congrArg Prod.snd h
        exact hpair
    refine hcard.trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp
    ring
  calc (∑ i : Fin 9, Fintype.card
        { p : (Fin (i.val + 1) → Fin L) × (Fin (i.val + 1) → DNA) //
          Function.Injective p.1 ∧ p.1 ⟨0, Nat.succ_pos _⟩ = ⟨0, hL⟩ })
      ≤ ∑ i : Fin 9, 4 ^ (i.val + 1) * L ^ i.val :=
        Finset.sum_le_sum (fun i _ => hfib i)
    _ = Qcnt L := (Qcnt_eq_fin L).symm

/-- **Simultaneous success for the concrete query index, without `hper`.**
This is `simultaneous_success_of_per_query` with the per-query Bernstein tail
discharged from the concrete statistic and the query count proved for
`QueryIdx`. -/
theorem simultaneous_success_of_query_index (S : DNAGenome) (hL : 2 ≤ S.len)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (n : ℕ)
    (hn : 14000 * (S.len : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (S.len : ℝ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ q : QueryIdx S.len S.len_pos, GoodEvent S n (queryOf S.len S.len_pos q) R) :=
  simultaneous_success_of_statistic S hL δ hδ0 hδ (queryOf S.len S.len_pos)
    (card_QueryIdx_le S.len S.len_pos) n hn

end AssemblyP1.Noisy5BLStatistic

#print axioms AssemblyP1.Noisy5BLStatistic.expect_T_noisy_self
#print axioms AssemblyP1.Noisy5BLStatistic.abs_centered_Tstat_le
#print axioms AssemblyP1.Noisy5BLStatistic.var_Tstat_noisy_le
#print axioms AssemblyP1.Noisy5BLStatistic.per_query_tail_noisy
#print axioms AssemblyP1.Noisy5BLStatistic.simultaneous_success_of_statistic
#print axioms AssemblyP1.Noisy5BLStatistic.card_QueryIdx_le
#print axioms AssemblyP1.Noisy5BLStatistic.simultaneous_success_of_query_index
