import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.Noisy5BLGuardRandom
import AssemblyP1.FiniteBoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The random half of the length guard after the Lemma CV refutation
(#506 milestone 3, exactly `epsilon = 1/20`)

`docs/research/full-read-bl-guard-repair-506.md` (independently audited, PASS
with repairs R-1..R-8) replaces the refuted Lemma CV by the exact variance
identity and the variance dichotomy.  This module formalizes the exact-moment
part of that repair for the repository's contiguous circular uniform-start read
model at exactly `epsilon = 1/20`, reusing `noisy5Law`, `readCount`,
`genomeCount`, `genomeFreq`, `lam5`, `Wblock` and the channel calculus of the
existing `Noisy5BL` modules.

Kernel-checked here:

* `sum_window_readCount`: the window incidence identity
  `sum_t C_a(S.window L t) = L * c_a(S)`;
* `sum_readChannel_count_sq`: the conditional second moment
  `E[X_a^2 | W] = (L/60 + lam5 C_a(W))^2 + 59L/3600 + 112 C_a(W)/3600`;
* `varNoisy_eq`: the exact variance identity (Proposition 1.2 of the repair
  note), `Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a)`;
* `sum_varNoisy_eq`: its four-letter sum
  `sum_a Var(X_a) = 29L/300 + (196/225) W_block(S)`;
* `varNoisy_le_of_Wblock_le`: Lemma CV_cond,
  `W_block(S) <= L/4 -> Var(X_a) <= 955L/3600 <= 27L/100`.

No `sorry`, `admit` or `axiom` is used.  The concentration of the
variance-excess statistic and the reject-side decision are included
(`Ustat`, `avg_Ustat`, `U_sound`, `U_reject_correct`); the accept side
(Lemma VE item 4) and the assembled guard theorem remain separate
obligations (see `docs/research/lean-506-guard-random.md`).
-/

namespace AssemblyP1.Noisy5BLGuardRandomRepair

open Finset AssemblyP1.Noisy5BLGuardCore AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5BLStatistic AssemblyP1.Noisy5BLGuardRandom AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.FiniteBoundedDifferences AssemblyP1.FiniteReadRecovery
open scoped BigOperators

/-! ## Reindexing a cyclic shift -/

/-- Summing over a cyclic shift of `Fin h` does not change the sum. -/
theorem sum_fin_shift {h : ℕ} (hh : 0 < h) (f : Fin h → ℕ) (d : ℕ) :
    (∑ t : Fin h, f ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩) = ∑ t : Fin h, f t := by
  have hne : NeZero h := ⟨Nat.ne_of_gt hh⟩
  have hshift : ∀ t : Fin h,
      (@ZMod.finEquiv h hne ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩) =
        (@ZMod.finEquiv h hne t) + (d : ZMod h) := by
    intro t
    apply @ZMod.val_injective h hne
    rw [@ZMod.val_add h hne, ZMod.val_natCast]
    rw [show (@ZMod.finEquiv h hne ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩).val =
        (t.val + d) % h from by
      cases h with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl]
    rw [show (@ZMod.finEquiv h hne t).val = t.val from by
      cases h with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl]
    exact Nat.ModEq.add_left t.val (Nat.mod_modEq d h).symm
  calc (∑ t : Fin h, f ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩)
      = ∑ t : Fin h,
          f ((@ZMod.finEquiv h hne).symm ((@ZMod.finEquiv h hne t) + (d : ZMod h))) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← hshift]
        simp
    _ = ∑ z : ZMod h, f ((@ZMod.finEquiv h hne).symm (z + (d : ZMod h))) := by
        exact Equiv.sum_comp (@ZMod.finEquiv h hne).toEquiv
          (fun z => f ((@ZMod.finEquiv h hne).symm (z + (d : ZMod h))))
    _ = ∑ z : ZMod h, f ((@ZMod.finEquiv h hne).symm z) := by
        exact Equiv.sum_comp (Equiv.addRight (d : ZMod h))
          (fun z => f ((@ZMod.finEquiv h hne).symm z))
    _ = ∑ t : Fin h, f t := by
        exact (Equiv.sum_comp (@ZMod.finEquiv h hne).toEquiv
          (fun z => f ((@ZMod.finEquiv h hne).symm z))).symm.trans (by simp)

/-- Window incidence: the total count of `a` over all length-`L` windows is
`L` times the genome count of `a`. -/
theorem sum_window_readCount (S : DNAGenome) (L : ℕ) (a : DNA) :
    (∑ t : Fin S.len, readCount (S.window L t) a) = L * genomeCount S a := by
  classical
  have hcount : ∀ t : Fin S.len,
      readCount (S.window L t) a =
        ∑ j : Fin L, if S.cycl (t.val + j.val) = a then 1 else 0 := by
    intro t
    unfold readCount
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [Finset.sum_congr rfl (fun t _ => hcount t), Finset.sum_comm]
  have hinner : ∀ j : Fin L,
      (∑ t : Fin S.len, if S.cycl (t.val + j.val) = a then 1 else 0) =
        genomeCount S a := by
    intro j
    have h := sum_fin_shift S.len_pos
      (fun t : Fin S.len => if S.sym t = a then 1 else 0) j.val
    rw [genomeCount, Finset.card_filter]
    exact h
  simp_rw [hinner]
  simp

/-! ## The conditional second moment of a letter count -/

/-- The product-channel expectation of two distinct letter indicators. -/
theorem chan_pair {L : ℕ} (W : DNARead L) (k : Fin 2 → Fin L)
    (hk : Function.Injective k) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y *
        ∏ t : Fin 2, (if y (k t) = a then (1 : ℝ) else 0)) =
      ∏ t : Fin 2, baseChannel (1 / 20) (W (k t)) a := by
  classical
  have h := sum_readChannel_mul_prod W k hk (fun _ a' => if a' = a then (1 : ℝ) else 0)
  rw [h]
  apply Finset.prod_congr rfl
  intro t _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The product-channel expectation of two distinct letter indicators at
coordinates `i != j` is the product of the marginals. -/
theorem chan_pair' {L : ℕ} (W : DNARead L) {i j : Fin L} (hij : i ≠ j) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y *
        ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0))) =
      baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a := by
  classical
  let k : Fin 2 → Fin L := fun t => if t = 0 then i else j
  have hk : Function.Injective k := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [k]
  have hp := chan_pair W k hk a
  simpa [k, Fin.prod_univ_two] using hp

/-- Conditional second moment of a letter count under the product channel. -/
theorem sum_readChannel_count_sq {L : ℕ} (W : DNARead L) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * (readCount y a : ℝ) ^ 2) =
      ((L : ℝ) / 60 + lam5 * (readCount W a : ℝ)) ^ 2 +
        (59 * (L : ℝ) / 3600 + 112 * (readCount W a : ℝ) / 3600) := by
  classical
  have hsq : ∀ y : DNARead L, (readCount y a : ℝ) ^ 2 =
      ∑ i : Fin L, ∑ j : Fin L,
        ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0)) := by
    intro y
    rw [readCount_cast, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  have hswap1 : (∑ y : DNARead L, readChannel (1 / 20) W y *
        ∑ i : Fin L, ∑ j : Fin L,
          ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0)))
      = ∑ i : Fin L, ∑ y : DNARead L, readChannel (1 / 20) W y *
        ∑ j : Fin L,
          ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap1]
  have hswap2 : ∀ i : Fin L,
      (∑ y : DNARead L, readChannel (1 / 20) W y *
        ∑ j : Fin L,
          ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0)))
      = ∑ j : Fin L, ∑ y : DNARead L, readChannel (1 / 20) W y *
          ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0)) := by
    intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hswap2]
  have hpair : ∀ i j : Fin L,
      (∑ y : DNARead L, readChannel (1 / 20) W y *
          ((if y i = a then (1 : ℝ) else 0) * (if y j = a then (1 : ℝ) else 0))) =
        (if i = j then baseChannel (1 / 20) (W i) a
          else baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hone : ∀ y : DNARead L,
          ((if y i = a then (1 : ℝ) else 0) * (if y i = a then (1 : ℝ) else 0)) =
            (if y i = a then (1 : ℝ) else 0) := by
        intro y
        by_cases h : y i = a <;> simp [h]
      simp_rw [hone]
      exact sum_readChannel_indicator W i a
    · rw [ite_eq_right hij]
      exact chan_pair' W hij a
  simp_rw [hpair]
  have hsplit : ∀ i : Fin L,
      (∑ j : Fin L, (if i = j then baseChannel (1 / 20) (W i) a
          else baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a)) =
        (∑ j : Fin L, baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a) +
          (baseChannel (1 / 20) (W i) a - baseChannel (1 / 20) (W i) a ^ 2) := by
    intro i
    have hcongr : (∑ j : Fin L, (if i = j then baseChannel (1 / 20) (W i) a
          else baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a)) =
        ∑ j : Fin L, (baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a +
          (if i = j then
            (baseChannel (1 / 20) (W i) a - baseChannel (1 / 20) (W i) a ^ 2) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp
        ring
      · simp [h]
    rw [hcongr, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hji : i ≠ j := fun h => hj h.symm
      simp [hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hsquare : (∑ i : Fin L, ∑ j : Fin L,
      baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W j) a) =
        (∑ i : Fin L, baseChannel (1 / 20) (W i) a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsquare]
  have hbsum : (∑ i : Fin L, baseChannel (1 / 20) (W i) a) =
      (L : ℝ) / 60 + lam5 * (readCount W a : ℝ) := by
    calc (∑ i : Fin L, baseChannel (1 / 20) (W i) a)
        = ∑ i : Fin L, ∑ y : DNARead L, readChannel (1 / 20) W y *
            (if y i = a then (1 : ℝ) else 0) := by
          simp_rw [sum_readChannel_indicator]
      _ = ∑ y : DNARead L, ∑ i : Fin L, readChannel (1 / 20) W y *
            (if y i = a then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ y : DNARead L, readChannel (1 / 20) W y *
            ∑ i : Fin L, (if y i = a then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ y : DNARead L, readChannel (1 / 20) W y * (readCount y a : ℝ) := by
          simp_rw [readCount_cast]
      _ = (L : ℝ) / 60 + lam5 * (readCount W a : ℝ) := sum_readChannel_count W a
  rw [hbsum]
  have hdiag : (∑ i : Fin L,
      (baseChannel (1 / 20) (W i) a - baseChannel (1 / 20) (W i) a ^ 2)) =
        59 * (L : ℝ) / 3600 + 112 * (readCount W a : ℝ) / 3600 := by
    have hterm : ∀ i : Fin L,
        baseChannel (1 / 20) (W i) a - baseChannel (1 / 20) (W i) a ^ 2 =
          (59 / 3600 : ℝ) + (if W i = a then (19 / 400 - 59 / 3600 : ℝ) else 0) := by
      intro i
      by_cases h : W i = a <;> norm_num [baseChannel, lam5, h]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hconst : (∑ _i : Fin L, (59 / 3600 : ℝ)) = 59 * (L : ℝ) / 3600 := by
      simp
      ring
    rw [hconst]
    have hcard : (∑ i : Fin L, (if W i = a then (19 / 400 - 59 / 3600 : ℝ) else 0)) =
        (19 / 400 - 59 / 3600 : ℝ) * (readCount W a : ℝ) := by
      unfold readCount
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcard]
    ring
  rw [hdiag]

/-! ## The exact variance identity -/

/-- Second moment of a letter count under the noisy read law, in window form. -/
theorem expect_count_sq {L : ℕ} (S : DNAGenome) (a : DNA) :
    expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ) ^ 2) =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
          ((L : ℝ) / 60 + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 +
        (59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600) := by
  rw [expect_eq_window]
  simp_rw [sum_readChannel_count_sq]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ t : Fin S.len, (readCount (S.window L t) a : ℝ)) =
      (L : ℝ) * (genomeCount S a : ℝ) := by
    exact_mod_cast sum_window_readCount S L a
  have hconst : (∑ t : Fin S.len, (59 * (L : ℝ) / 3600)) =
      (S.len : ℝ) * (59 * (L : ℝ) / 3600) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hc : (∑ t : Fin S.len, (112 * (readCount (S.window L t) a : ℝ) / 3600)) =
      (112 / 3600) * ((L : ℝ) * (genomeCount S a : ℝ)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
    ring
  have hQ : (∑ t : Fin S.len,
        (59 * (L : ℝ) / 3600 + 112 * (readCount (S.window L t) a : ℝ) / 3600)) =
      (S.len : ℝ) * (59 * (L : ℝ) / 3600) +
        (112 / 3600) * ((L : ℝ) * (genomeCount S a : ℝ)) := by
    rw [Finset.sum_add_distrib, hconst, hc]
  have htail : (1 / (S.len : ℝ)) * ((S.len : ℝ) * (59 * (L : ℝ) / 3600) +
        (112 / 3600) * ((L : ℝ) * (genomeCount S a : ℝ))) =
      59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600 := by
    unfold genomeFreq
    have hh : (S.len : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt S.len_pos)
    field_simp
  calc (1 / (S.len : ℝ)) * (∑ t : Fin S.len,
          ((L : ℝ) / 60 + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 +
        ∑ t : Fin S.len,
          (59 * (L : ℝ) / 3600 + 112 * (readCount (S.window L t) a : ℝ) / 3600))
      = (1 / (S.len : ℝ)) * (∑ t : Fin S.len,
          ((L : ℝ) / 60 + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2) +
        (1 / (S.len : ℝ)) * ((S.len : ℝ) * (59 * (L : ℝ) / 3600) +
          (112 / 3600) * ((L : ℝ) * (genomeCount S a : ℝ))) := by
        rw [hQ]
        ring
    _ = _ := by rw [htail]

/-- **Proposition 1.2 of the repair note** (exact variance identity): for every
circular `S`, `h >= L >= 2` and letter `a`,
`Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a)`. -/
theorem varNoisy_eq {L : ℕ} (S : DNAGenome) (a : DNA) :
    varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) =
      59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600 +
        lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) := by
  have hsum : (∑ t : Fin S.len, (readCount (S.window L t) a : ℝ)) =
      (L : ℝ) * (genomeCount S a : ℝ) := by
    exact_mod_cast sum_window_readCount S L a
  have hw : (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
      (readCount (S.window L t) a : ℝ) = (L : ℝ) * genomeFreq S a := by
    rw [hsum]
    unfold genomeFreq
    ring
  have hshift := var_shift_fin S.len_pos ((L : ℝ) / 60) lam5
    (fun t => (readCount (S.window L t) a : ℝ))
  have hshiftw : (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        (((L : ℝ) / 60) + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 -
      (((L : ℝ) / 60) + lam5 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        (readCount (S.window L t) a : ℝ))) ^ 2 =
        lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) := by
    simpa only [varWindow] using hshift
  unfold varNoisy
  rw [expect_count_sq, expect_count]
  calc (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        (((L : ℝ) / 60) + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 +
        (59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600) -
      (((L : ℝ) / 60) + lam5 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        (readCount (S.window L t) a : ℝ))) ^ 2
      = (59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600) +
          ((1 / (S.len : ℝ)) * ∑ t : Fin S.len,
            (((L : ℝ) / 60) + lam5 * (readCount (S.window L t) a : ℝ)) ^ 2 -
          (((L : ℝ) / 60) + lam5 * ((1 / (S.len : ℝ)) * ∑ t : Fin S.len,
            (readCount (S.window L t) a : ℝ))) ^ 2) := by
        ring
    _ = (59 * (L : ℝ) / 3600 + 112 * (L : ℝ) * genomeFreq S a / 3600) +
          lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) := by
        rw [hshiftw]

/-! ## The summed identity and the variance dichotomy -/

/-- Expanding the sum of squared deviations from an arbitrary centre. -/
theorem sum_sq_sub {N : ℕ} (F : Fin N → ℝ) (m : ℝ) :
    (∑ i : Fin N, (F i - m) ^ 2) =
      (∑ i, F i ^ 2) - 2 * m * (∑ i, F i) + (N : ℝ) * m ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hlin : (∑ x : Fin N, 2 * F x * m) = 2 * m * (∑ x, F x) := by
    calc (∑ x : Fin N, 2 * F x * m)
        = ∑ x : Fin N, (2 * m) * F x := by
          apply Finset.sum_congr rfl
          intro x _; ring
      _ = 2 * m * (∑ x, F x) := by rw [Finset.mul_sum]
  rw [hlin]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The sum of squared deviations from the empirical mean. -/
theorem sum_sq_sub_mean {N : ℕ} (hN : 0 < N) (F : Fin N → ℝ) :
    (∑ i : Fin N, (F i - (1 / (N : ℝ)) * ∑ i, F i) ^ 2) =
      (∑ i, F i ^ 2) - (1 / (N : ℝ)) * (∑ i, F i) ^ 2 := by
  rw [sum_sq_sub]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  ring

/-- The window variance as the mean squared deviation from its mean. -/
theorem varWindow_eq_centered (S : DNAGenome) (F : Fin S.len → ℝ) :
    varWindow S F = (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
      (F t - (1 / (S.len : ℝ)) * ∑ t : Fin S.len, F t) ^ 2 := by
  unfold varWindow
  have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
  have hexp_m : ∀ m : ℝ, (∑ x : Fin S.len, (F x - m) ^ 2) =
      (∑ x, F x ^ 2) - 2 * m * (∑ x, F x) + (S.len : ℝ) * m ^ 2 := by
    intro m
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hlin : (∑ x : Fin S.len, 2 * F x * m) = 2 * m * (∑ x, F x) := by
      calc (∑ x : Fin S.len, 2 * F x * m)
          = ∑ x : Fin S.len, (2 * m) * F x := by
            apply Finset.sum_congr rfl
            intro x _; ring
        _ = 2 * m * (∑ x, F x) := by rw [Finset.mul_sum]
    rw [hlin]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hexp_m]
  field_simp; ring

/-- The window variance is nonnegative. -/
theorem varWindow_nonneg (S : DNAGenome) (F : Fin S.len → ℝ) :
    0 ≤ varWindow S F := by
  rw [varWindow_eq_centered]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun t _ => sq_nonneg _)

/-- The letter frequency is nonnegative. -/
theorem genomeFreq_nonneg (S : DNAGenome) (a : DNA) : 0 ≤ genomeFreq S a := by
  unfold genomeFreq
  positivity

/-- The mean window count of `a` is `L * p_a`. -/
theorem mean_window_readCount (S : DNAGenome) (L : ℕ) (a : DNA) :
    (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (readCount (S.window L t) a : ℝ) =
      (L : ℝ) * genomeFreq S a := by
  have hsum : (∑ t : Fin S.len, (readCount (S.window L t) a : ℝ)) =
      (L : ℝ) * (genomeCount S a : ℝ) := by
    exact_mod_cast sum_window_readCount S L a
  rw [hsum]
  unfold genomeFreq
  ring

/-- `sum_a Var_t(C_a) = W_block(S)`. -/
theorem sum_varWindow_eq_Wblock (S : DNAGenome) (L : ℕ) :
    (∑ a : DNA, varWindow S (fun t => (readCount (S.window L t) a : ℝ))) =
      Wblock S L := by
  simp_rw [varWindow_eq_centered, mean_window_readCount, ← Finset.mul_sum]
  have hW : Wblock S L = (1 / (S.len : ℝ)) * ∑ t : Fin S.len, ∑ a : DNA,
      ((readCount (S.window L t) a : ℝ) - (L : ℝ) * genomeFreq S a) ^ 2 := by
    unfold Wblock
    ring
  rw [hW]
  congr 1
  exact Finset.sum_comm

/-- The four-letter sum of the noisy letter-count variances:
`sum_a Var(X_a) = 29L/300 + (196/225) W_block(S)`. -/
theorem sum_varNoisy_eq (S : DNAGenome) (L : ℕ) :
    (∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ))) =
      29 * (L : ℝ) / 300 + lam5 ^ 2 * Wblock S L := by
  simp_rw [varNoisy_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _a : DNA, (59 * (L : ℝ) / 3600 : ℝ)) = 4 * (59 * (L : ℝ) / 3600) := by
    simp
  have h2 : (∑ a : DNA, (112 * (L : ℝ) * genomeFreq S a / 3600 : ℝ)) =
      (112 * (L : ℝ) / 3600) * ∑ a : DNA, genomeFreq S a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h3 : (∑ a : DNA,
        lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ))) =
      lam5 ^ 2 * Wblock S L := by
    rw [← Finset.mul_sum, sum_varWindow_eq_Wblock]
  rw [h1, h2, h3, genomeFreq_sum]
  ring

/-- **Lemma CV_cond of the repair note**: if `W_block(S) <= L/4` then every
letter count has variance at most `955L/3600`, hence at most `27L/100`. -/
theorem varNoisy_le_of_Wblock_le (S : DNAGenome) (L : ℕ) (a : DNA)
    (hD : Wblock S L ≤ (L : ℝ) / 4) :
    varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
        955 * (L : ℝ) / 3600 ∧
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
        27 * (L : ℝ) / 100 := by
  have hVarWin : varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤ Wblock S L := by
    rw [← sum_varWindow_eq_Wblock]
    exact Finset.single_le_sum
      (fun b _ => varWindow_nonneg S (fun t => (readCount (S.window L t) b : ℝ)))
      (Finset.mem_univ a)
  have hp : genomeFreq S a ≤ 1 := by
    have h := Finset.single_le_sum (fun b _ => genomeFreq_nonneg S b) (Finset.mem_univ a)
    rwa [genomeFreq_sum] at h
  have hle : varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
      59 * (L : ℝ) / 3600 + 112 * (L : ℝ) / 3600 + lam5 ^ 2 * ((L : ℝ) / 4) := by
    rw [varNoisy_eq]
    have h1 : 112 * (L : ℝ) * genomeFreq S a / 3600 ≤ 112 * (L : ℝ) * 1 / 3600 := by
      gcongr
    have h2 : lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤
        lam5 ^ 2 * ((L : ℝ) / 4) := by
      gcongr
      linarith
    linarith
  have hconst : 59 * (L : ℝ) / 3600 + 112 * (L : ℝ) / 3600 + lam5 ^ 2 * ((L : ℝ) / 4) =
      955 * (L : ℝ) / 3600 := by
    rw [lam5_sq]
    ring
  constructor
  · linarith
  · have hnum : (955 : ℝ) / 3600 ≤ 27 / 100 := by norm_num
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith

/-! ## The variance-excess statistic `U'` for `n` iid reads -/

/-- Expectation of a product of one function per tuple coordinate. -/
theorem avg_prod {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (F : Fin n → W → ℝ) :
    avg p n (fun r => ∏ i : Fin n, F i (r i)) = ∏ i : Fin n, ∑ w, p w * F i w := by
  unfold avg tupleLikelihood
  have h : ∀ r : Fin n → W,
      (∏ i, p (r i)) * (∏ i, F i (r i)) = ∏ i, p (r i) * F i (r i) := by
    intro r
    rw [← Finset.prod_mul_distrib]
  simp_rw [h]
  have hprod := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset W))
    (fun i w => p w * F i w)
  rw [Fintype.piFinset_univ] at hprod
  exact hprod.symm

/-- Expectation of a product over any set of distinct tuple coordinates. -/
theorem avg_prod_subset {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (s : Finset (Fin n)) (f : Fin n → W → ℝ) :
    avg p n (fun r => ∏ i ∈ s, f i (r i)) = ∏ i ∈ s, ∑ w, p w * f i w := by
  have h := avg_prod p n (fun j w => if j ∈ s then f j w else 1)
  have hL : (fun r : Fin n → W => ∏ i ∈ s, f i (r i)) =
      (fun r => ∏ j : Fin n, if j ∈ s then f j (r j) else 1) := by
    funext r
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun j _ hj => by simp [hj])]
    apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  have hR : (∏ j : Fin n, ∑ w, p w * (if j ∈ s then f j w else 1)) =
      ∏ i ∈ s, ∑ w, p w * f i w := by
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun j _ hj => by
      have h1 : (∑ w, p w * (if j ∈ s then f j w else (1:ℝ))) = ∑ w, p w := by
        apply Finset.sum_congr rfl
        intro w _
        rw [ite_eq_right hj]
        ring
      rw [h1, hp.2])]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro w _
    rw [ite_eq_left hi]
  rw [← hL, hR] at h
  exact h

/-- The tuple expectation of one coordinate. -/
theorem avg_coord {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (i : Fin n) (y : W → ℝ) :
    avg p n (fun r => y (r i)) = ∑ w, p w * y w := by
  simpa using avg_prod_subset p hp n {i} (fun _ => y)

/-- The tuple expectation of a product of two distinct coordinates. -/
theorem avg_pair {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    {i j : Fin n} (hij : i ≠ j) (y : W → ℝ) :
    avg p n (fun r => y (r i) * y (r j)) = (∑ w, p w * y w) ^ 2 := by
  have h := avg_prod_subset p hp n {i, j} (fun _ => y)
  simpa [Finset.prod_pair hij, sq] using h

/-- Linearity of `avg` over a finite sum. -/
theorem avg_sum {W ι : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (s : Finset ι) (g : ι → (Fin n → W) → ℝ) :
    avg p n (fun r => ∑ i ∈ s, g i r) = ∑ i ∈ s, avg p n (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact avg_const p hp n 0
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [avg_add, ih]

/-- The unbiased sample variance of one real coordinate of an iid tuple has
expectation equal to the variance of the coordinate. -/
theorem avg_sampleVar {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (hn : 2 ≤ n) (x : W → ℝ) :
    avg p n (fun r => (1 / ((n : ℝ) - 1)) * ∑ i : Fin n,
        (x (r i) - (1 / (n : ℝ)) * ∑ i : Fin n, x (r i)) ^ 2) =
      (∑ w, p w * x w ^ 2) - (∑ w, p w * x w) ^ 2 := by
  classical
  let μ : ℝ := ∑ w, p w * x w
  let y : W → ℝ := fun w => x w - μ
  have hμy : (∑ w, p w * y w) = 0 := by
    simp only [y]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have : (∑ w : W, p w * μ) = μ := by
      rw [← Finset.sum_mul, hp.2, one_mul]
    rw [this]
    simp [μ, sub_self]
  have hvy : (∑ w, p w * y w ^ 2) = (∑ w, p w * x w ^ 2) - μ ^ 2 := by
    have hterm : ∀ w : W, p w * y w ^ 2 =
        p w * x w ^ 2 - 2 * μ * (p w * x w) + μ ^ 2 * p w := by
      intro w
      simp only [y]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ w : W, 2 * μ * (p w * x w)) = 2 * μ * μ := by
      rw [← Finset.mul_sum]
    have h2 : (∑ w : W, μ ^ 2 * p w) = μ ^ 2 := by
      rw [← Finset.mul_sum, hp.2, mul_one]
    rw [h1, h2]
    ring
  have hcenter : ∀ r : Fin n → W,
      (∑ i : Fin n, (x (r i) - (1 / (n : ℝ)) * ∑ i : Fin n, x (r i)) ^ 2) =
        (∑ i : Fin n, y (r i) ^ 2) -
          (1 / (n : ℝ)) * (∑ i : Fin n, y (r i)) ^ 2 := by
    intro r
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
      linarith
    have hc : ∀ i : Fin n,
        x (r i) - (1 / (n : ℝ)) * ∑ i : Fin n, x (r i) =
          y (r i) - (1 / (n : ℝ)) * ∑ i : Fin n, y (r i) := by
      intro i
      simp only [y]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    simp_rw [hc]
    exact sum_sq_sub_mean (by omega) (fun i => y (r i))
  simp_rw [hcenter]
  have hA : avg p n (fun r => ∑ i : Fin n, y (r i) ^ 2) =
      (n : ℝ) * (∑ w, p w * y w ^ 2) := by
    rw [avg_sum p hp n Finset.univ (fun i r => y (r i) ^ 2)]
    have hv : ∀ i : Fin n, avg p n (fun r => y (r i) ^ 2) = ∑ w, p w * y w ^ 2 :=
      fun i => avg_coord p hp n i (fun w => y w ^ 2)
    simp_rw [hv]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hB : avg p n (fun r => (∑ i : Fin n, y (r i)) ^ 2) =
      (n : ℝ) * (∑ w, p w * y w ^ 2) := by
    have hsq : ∀ r : Fin n → W, (∑ i : Fin n, y (r i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, y (r i) * y (r j) := by
      intro r
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [avg_sum p hp n Finset.univ (fun i r => ∑ j : Fin n, y (r i) * y (r j))]
    have hinner : ∀ i : Fin n,
        avg p n (fun r => ∑ j : Fin n, y (r i) * y (r j)) =
          ∑ w, p w * y w ^ 2 := by
      intro i
      rw [avg_sum p hp n Finset.univ (fun j r => y (r i) * y (r j))]
      have hterm : ∀ j : Fin n, avg p n (fun r => y (r i) * y (r j)) =
          if i = j then (∑ w, p w * y w ^ 2) else 0 := by
        intro j
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          have hsq' : (fun r : Fin n → W => y (r i) * y (r i)) =
              (fun r => y (r i) ^ 2) := by
            funext r; ring
          rw [hsq']
          exact avg_coord p hp n i (fun w => y w ^ 2)
        · rw [ite_eq_right hij, avg_pair p hp n hij y, hμy]
          ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hji : i ≠ j := fun h => hj h.symm
        rw [ite_eq_right hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hfinal : avg p n (fun r => (1 / ((n : ℝ) - 1)) *
        ((∑ i : Fin n, y (r i) ^ 2) - (1 / (n : ℝ)) * (∑ i : Fin n, y (r i)) ^ 2)) =
      (1 / ((n : ℝ) - 1)) *
        ((n : ℝ) * (∑ w, p w * y w ^ 2) -
          (1 / (n : ℝ)) * ((n : ℝ) * (∑ w, p w * y w ^ 2))) := by
    rw [avg_mul, avg_sub, avg_mul, hA, hB]
  rw [hfinal]
  have hcollapse : (1 / ((n : ℝ) - 1)) *
      ((n : ℝ) * (∑ w, p w * y w ^ 2) -
        (1 / (n : ℝ)) * ((n : ℝ) * (∑ w, p w * y w ^ 2))) =
      ∑ w, p w * y w ^ 2 := by
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
      linarith
    field_simp
  rw [hcollapse, hvy]

/-- The empirical letter frequency of a family of reads. -/
noncomputable def Xbar {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)

/-- The variance-excess statistic `U'` of the repair note: the sum over the
four letters of the unbiased sample variances of the letter counts. -/
noncomputable def Ustat {L n : ℕ} (r : Fin n → DNARead L) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ a : DNA,
    ((readCount (r i) a : ℝ) -
      (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2

/-- **Lemma VE, expectation part**: `E[U'] = sum_a Var(X_a)`. -/
theorem avg_Ustat {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Ustat r) =
      ∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  simp only [Ustat]
  have hswap : ∀ r : Fin n → DNARead L,
      (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ a : DNA,
        ((readCount (r i) a : ℝ) -
          (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 =
      ∑ a : DNA, (1 / ((n : ℝ) - 1)) * ∑ i : Fin n,
        ((readCount (r i) a : ℝ) -
          (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 := by
    intro r
    calc (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ a : DNA,
          ((readCount (r i) a : ℝ) -
            (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2
        = ∑ i : Fin n, (1 / ((n : ℝ) - 1)) * ∑ a : DNA,
            ((readCount (r i) a : ℝ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 :=
          Finset.mul_sum ..
      _ = ∑ i : Fin n, ∑ a : DNA, (1 / ((n : ℝ) - 1)) *
            ((readCount (r i) a : ℝ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = ∑ a : DNA, ∑ i : Fin n, (1 / ((n : ℝ) - 1)) *
            ((readCount (r i) a : ℝ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 :=
          Finset.sum_comm
      _ = ∑ a : DNA, (1 / ((n : ℝ) - 1)) * ∑ i : Fin n,
            ((readCount (r i) a : ℝ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          exact (Finset.mul_sum Finset.univ
            (fun i : Fin n => ((readCount (r i) a : ℝ) -
              (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2)
            (1 / ((n : ℝ) - 1))).symm
  simp only [hswap]
  rw [avg_sum (noisy5Law S L) hp n Finset.univ
    (fun (a : DNA) (r : Fin n → DNARead L) =>
      (1 / ((n : ℝ) - 1)) * ∑ i : Fin n,
        ((readCount (r i) a : ℝ) -
          (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2)]
  apply Finset.sum_congr rfl
  intro a _
  exact avg_sampleVar (noisy5Law S L) hp n hn (fun y => (readCount y a : ℝ))

/-- A full-length window has the letter counts of the whole genome. -/
theorem readCount_window_full (S : DNAGenome) (t : Fin S.len) (a : DNA) :
    readCount (S.window S.len t) a = genomeCount S a := by
  have hcount : readCount (S.window S.len t) a =
      ∑ j : Fin S.len, if S.cycl (t.val + j.val) = a then 1 else 0 := by
    unfold readCount
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [hcount]
  have h := sum_fin_shift S.len_pos
    (fun j : Fin S.len => if S.sym j = a then 1 else 0) t.val
  rw [genomeCount, Finset.card_filter, ← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm]
  simp only [AssemblyP1.SourceFaithfulIs.Genome.cycl]
  by_cases hX : S.sym ⟨(↑j + ↑t) % S.len, Nat.mod_lt _ S.len_pos⟩ = a <;> simp [hX]

/-- At truth length equal to the read length the window variance vanishes. -/
theorem Wblock_self (S : DNAGenome) : Wblock S S.len = 0 := by
  unfold Wblock
  have h : ∀ (t : Fin S.len) (a : DNA),
      readCount (S.window S.len t) a = genomeCount S a :=
    fun t a => readCount_window_full S t a
  simp_rw [h]
  have hzero : (∑ _t : Fin S.len, ∑ a : DNA,
      ((genomeCount S a : ℝ) - (S.len : ℝ) * genomeFreq S a) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro a _
    have hz : (genomeCount S a : ℝ) - (S.len : ℝ) * genomeFreq S a = 0 := by
      unfold genomeFreq
      have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
      field_simp
      ring
    rw [hz]
    ring
  rw [hzero]
  simp

/-- The threshold `Theta = 29L/300 + 49L/450` of the variance-excess test. -/
noncomputable def Theta (L : ℕ) : ℝ := 29 * (L : ℝ) / 300 + 49 * (L : ℝ) / 450

/-- **Lemma VE item 1** (null case `h = L`): `E[U'] = 29L/300 = Theta - 49L/450`. -/
theorem U_null {L n : ℕ} (S : DNAGenome) (hSL : S.len = L) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Ustat r) = 29 * (L : ℝ) / 300 := by
  rw [avg_Ustat S hn, sum_varNoisy_eq]
  have hW : Wblock S L = 0 := by
    rw [← hSL]
    exact Wblock_self S
  rw [hW]
  ring

/-- **Lemma VE item 2** (dichotomy `D > L/4`):
`E[U'] > Theta + 49L/450`. -/
theorem U_dichotomy {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n)
    (hD : (L : ℝ) / 4 < Wblock S L) :
    Theta L + 49 * (L : ℝ) / 450 < avg (noisy5Law S L) n (fun r => Ustat r) := by
  rw [avg_Ustat S hn, sum_varNoisy_eq]
  have hconst : 29 * (L : ℝ) / 300 + lam5 ^ 2 * ((L : ℝ) / 4) =
      Theta L + 49 * (L : ℝ) / 450 := by
    rw [lam5_sq]
    unfold Theta
    ring
  have hle : lam5 ^ 2 * ((L : ℝ) / 4) < lam5 ^ 2 * Wblock S L := by
    apply mul_lt_mul_of_pos_left hD
    exact pow_pos lam5_pos 2
  linarith

/-! ## Bounded differences of `U'` -/

theorem readCount_le {L : ℕ} (X : DNARead L) (a : DNA) : readCount X a ≤ L := by
  unfold readCount
  simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin L => X i = a))

theorem abs_readCount_sub_le {L : ℕ} (X Y : DNARead L) (a : DNA) :
    |(readCount X a : ℝ) - (readCount Y a : ℝ)| ≤ (L : ℝ) := by
  have h1 : (readCount X a : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast readCount_le X a
  have h2 : (readCount Y a : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast readCount_le Y a
  have h0X : (0 : ℝ) ≤ (readCount X a : ℝ) := Nat.cast_nonneg _
  have h0Y : (0 : ℝ) ≤ (readCount Y a : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem Xbar_nonneg {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : 0 ≤ Xbar r a := by
  unfold Xbar
  positivity

theorem Xbar_le {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) (hn : 0 < n) :
    Xbar r a ≤ (L : ℝ) := by
  unfold Xbar
  have h : (∑ i : Fin n, (readCount (r i) a : ℝ)) ≤ ∑ _i : Fin n, (L : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast readCount_le (r i) a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * L) := by gcongr
    _ = (L : ℝ) := by field_simp

theorem abs_readCount_sub_Xbar_le {L n : ℕ} (r : Fin n → DNARead L) (i : Fin n)
    (a : DNA) (hn : 0 < n) :
    |(readCount (r i) a : ℝ) - Xbar r a| ≤ (L : ℝ) := by
  have h1 : (readCount (r i) a : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast readCount_le (r i) a
  have h0 : (0 : ℝ) ≤ (readCount (r i) a : ℝ) := Nat.cast_nonneg _
  have h2 := Xbar_nonneg r a
  have h3 := Xbar_le r a hn
  rw [abs_le]
  constructor <;> linarith

theorem abs_Xbar_sub_le {L n : ℕ} {r s : Fin n → DNARead L} {j : Fin n}
    (hagree : ∀ i, i ≠ j → r i = s i) (a : DNA) :
    |Xbar r a - Xbar s a| ≤ (L : ℝ) / (n : ℝ) := by
  have hdiff : Xbar r a - Xbar s a = (1 / (n : ℝ)) *
      ∑ i : Fin n, ((readCount (r i) a : ℝ) - (readCount (s i) a : ℝ)) := by
    unfold Xbar
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n,
      ((readCount (r i) a : ℝ) - (readCount (s i) a : ℝ))) =
      (readCount (r j) a : ℝ) - (readCount (s j) a : ℝ) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      rw [hagree i hij]
      simp
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hdiff, hsum, abs_mul]
  have hn : 0 ≤ (1 / (n : ℝ)) := by positivity
  rw [abs_of_nonneg hn]
  have hle := abs_readCount_sub_le (r j) (s j) a
  calc (1 / (n : ℝ)) * |(readCount (r j) a : ℝ) - (readCount (s j) a : ℝ)|
      ≤ (1 / (n : ℝ)) * (L : ℝ) := by gcongr
    _ = (L : ℝ) / (n : ℝ) := by ring

/-- `U'` has bounded differences `32 L^2 / n`: changing one read changes at
most the changed letter-count term and the `n - 1` terms through the empirical
mean, whose shift is at most `L/n`. -/
theorem Ustat_boundedDifferences {L n : ℕ} (hn : 2 ≤ n) :
    BoundedDifferences n (fun r : Fin n → DNARead L => Ustat r)
      (32 * (L : ℝ) ^ 2 / (n : ℝ)) := by
  intro j r s hagree
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  have hterm : ∀ (i : Fin n) (a : DNA),
      |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
        ((readCount (s i) a : ℝ) - Xbar s a) ^ 2| ≤
      if i = j then 2 * (L : ℝ) ^ 2 else 2 * (L : ℝ) ^ 2 / (n : ℝ) := by
    intro i a
    have hu : |(readCount (r i) a : ℝ) - Xbar r a| ≤ (L : ℝ) :=
      abs_readCount_sub_Xbar_le r i a (by omega)
    have hv : |(readCount (s i) a : ℝ) - Xbar s a| ≤ (L : ℝ) :=
      abs_readCount_sub_Xbar_le s i a (by omega)
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      have hu2 : ((readCount (r i) a : ℝ) - Xbar r a) ^ 2 ≤ (L : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hv2 : ((readCount (s i) a : ℝ) - Xbar s a) ^ 2 ≤ (L : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      have hu2n : 0 ≤ ((readCount (r i) a : ℝ) - Xbar r a) ^ 2 := sq_nonneg _
      have hv2n : 0 ≤ ((readCount (s i) a : ℝ) - Xbar s a) ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · rw [ite_eq_right hij]
      have hx : (readCount (r i) a : ℝ) = (readCount (s i) a : ℝ) := by
        rw [hagree i hij]
      have hd : |Xbar r a - Xbar s a| ≤ (L : ℝ) / (n : ℝ) := abs_Xbar_sub_le hagree a
      have hsum : |((readCount (r i) a : ℝ) - Xbar r a) +
          ((readCount (s i) a : ℝ) - Xbar s a)| ≤ 2 * (L : ℝ) := by
        calc |((readCount (r i) a : ℝ) - Xbar r a) +
            ((readCount (s i) a : ℝ) - Xbar s a)|
            ≤ |(readCount (r i) a : ℝ) - Xbar r a| +
              |(readCount (s i) a : ℝ) - Xbar s a| := abs_add_le _ _
          _ ≤ L + L := add_le_add hu hv
          _ = 2 * L := by ring
      have hdiff : ((readCount (r i) a : ℝ) - Xbar r a) -
          ((readCount (s i) a : ℝ) - Xbar s a) = -(Xbar r a - Xbar s a) := by
        rw [hx]
        ring
      have hfac : ((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2 =
          (((readCount (r i) a : ℝ) - Xbar r a) -
            ((readCount (s i) a : ℝ) - Xbar s a)) *
          (((readCount (r i) a : ℝ) - Xbar r a) +
            ((readCount (s i) a : ℝ) - Xbar s a)) := by ring
      rw [hfac, abs_mul, hdiff, abs_neg]
      calc |Xbar r a - Xbar s a| *
            |((readCount (r i) a : ℝ) - Xbar r a) +
              ((readCount (s i) a : ℝ) - Xbar s a)|
          ≤ ((L : ℝ) / (n : ℝ)) * (2 * (L : ℝ)) := by
            apply mul_le_mul hd hsum (abs_nonneg _) (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (n : ℝ) := by ring
  have hbound : (∑ i : Fin n, ∑ a : DNA,
      |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
        ((readCount (s i) a : ℝ) - Xbar s a) ^ 2|) ≤ 16 * (L : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    have hper : ∀ a : DNA,
        (∑ i : Fin n, |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2|) ≤
          2 * (L : ℝ) ^ 2 + ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ)) := by
      intro a
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hoff : (∑ i ∈ Finset.univ.erase j,
          |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
            ((readCount (s i) a : ℝ) - Xbar s a) ^ 2|) ≤
          ∑ i ∈ Finset.univ.erase j, 2 * (L : ℝ) ^ 2 / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        exact (hterm i a).trans_eq (by rw [ite_eq_right hij])
      have hon : |((readCount (r j) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s j) a : ℝ) - Xbar s a) ^ 2| ≤ 2 * (L : ℝ) ^ 2 :=
        (hterm j a).trans_eq (by rw [ite_eq_left rfl])
      have hcard : (∑ i ∈ Finset.univ.erase j, 2 * (L : ℝ) ^ 2 / (n : ℝ)) =
          ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      rw [hcard] at hoff
      linarith
    calc (∑ a : DNA, ∑ i : Fin n, |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2|)
        ≤ ∑ _a : DNA, (2 * (L : ℝ) ^ 2 + ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ))) := by
          apply Finset.sum_le_sum
          intro a _
          exact hper a
      _ = 4 * (2 * (L : ℝ) ^ 2 + ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          norm_num [show Fintype.card DNA = 4 from by decide]
      _ ≤ 16 * (L : ℝ) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
          have hfrac : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn0]
            linarith
          have hmul : ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ)) ≤ 2 * (L : ℝ) ^ 2 := by
            have h := mul_le_mul_of_nonneg_right hfrac (show (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2 by positivity)
            calc ((n : ℝ) - 1) * (2 * (L : ℝ) ^ 2 / (n : ℝ))
                = (((n : ℝ) - 1) / (n : ℝ)) * (2 * (L : ℝ) ^ 2) := by
                  field_simp
              _ ≤ 1 * (2 * (L : ℝ) ^ 2) := h
              _ = 2 * (L : ℝ) ^ 2 := one_mul _
          nlinarith [sq_nonneg (L : ℝ)]
  have hU : Ustat r - Ustat s = (1 / ((n : ℝ) - 1)) *
      ∑ i : Fin n, ∑ a : DNA,
        (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2) := by
    simp only [Ustat, Xbar]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
  rw [hU, abs_mul]
  have hcoef : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by positivity
  rw [abs_of_nonneg hcoef]
  have hsumabs : |∑ i : Fin n, ∑ a : DNA,
      (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
        ((readCount (s i) a : ℝ) - Xbar s a) ^ 2)| ≤ 16 * (L : ℝ) ^ 2 := by
    have h1 : |∑ i : Fin n, ∑ a : DNA,
        (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2)| ≤
        ∑ i : Fin n, |∑ a : DNA,
          (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
            ((readCount (s i) a : ℝ) - Xbar s a) ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ i : Fin n, |∑ a : DNA,
        (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2)|) ≤
        ∑ i : Fin n, ∑ a : DNA,
          |((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
            ((readCount (s i) a : ℝ) - Xbar s a) ^ 2| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.abs_sum_le_sum_abs _ _
    exact (h1.trans h2).trans hbound
  have hcoef_le : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hn1]
    field_simp
    linarith
  calc (1 / ((n : ℝ) - 1)) * |∑ i : Fin n, ∑ a : DNA,
        (((readCount (r i) a : ℝ) - Xbar r a) ^ 2 -
          ((readCount (s i) a : ℝ) - Xbar s a) ^ 2)|
      ≤ (1 / ((n : ℝ) - 1)) * (16 * (L : ℝ) ^ 2) := by gcongr
    _ ≤ (2 / (n : ℝ)) * (16 * (L : ℝ) ^ 2) := by gcongr
    _ = 32 * (L : ℝ) ^ 2 / (n : ℝ) := by ring

/-- **Lemma VE item 3** (soundness concentration), with the explicit
bounded-difference constant `32 L^2 / n` of `Ustat_boundedDifferences`:
for every truth with `W_block(S) > L/4` and `n` at the note's threshold,
`Pr[U' <= Theta] <= 2^{-(u+2)}`. -/
theorem U_sound {L n u : ℕ} (S : DNAGenome) (hL : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ))
    (hD : (L : ℝ) / 4 < Wblock S L) :
    eventProb (noisy5Law S L) n (fun r => Ustat r ≤ Theta L) ≤
      (1 / 2 : ℝ) ^ (u + 2) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hnpos : 0 < n := by omega
  have hLpos : (0 : ℝ) < L := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  let c : ℝ := 32 * (L : ℝ) ^ 2 / (n : ℝ)
  let a : ℝ := 49 * (L : ℝ) / 450
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hbd : BoundedDifferences n (fun r : Fin n → DNARead L => -Ustat r) c := by
    intro j r s hagree
    have h := Ustat_boundedDifferences (L := L) hn j r s hagree
    have he : (-Ustat r) - (-Ustat s) = -(Ustat r - Ustat s) := by ring
    rw [he, abs_neg]
    simpa [c] using h
  have htail := FiniteBoundedDifferences.tail_bound (noisy5Law S L) hp n hnpos
    (fun r : Fin n → DNARead L => -Ustat r) c hc hbd a ha
  have havg : avg (noisy5Law S L) n (fun r : Fin n → DNARead L => -Ustat r) =
      -avg (noisy5Law S L) n (fun r => Ustat r) := by
    have h := avg_mul (noisy5Law S L) n (fun r => Ustat r) (-1)
    simpa using h
  have hEU : Theta L + a < avg (noisy5Law S L) n (fun r => Ustat r) := by
    have h := U_dichotomy S hn hD
    simpa [a] using h
  have hmono : eventProb (noisy5Law S L) n (fun r => Ustat r ≤ Theta L) ≤
      eventProb (noisy5Law S L) n
        (fun r => avg (noisy5Law S L) n (fun r => -Ustat r) + a ≤ -Ustat r) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases h : Ustat r ≤ Theta L
    · have h2 : avg (noisy5Law S L) n (fun r => -Ustat r) + a ≤ -Ustat r := by
        rw [havg]
        linarith
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      by_cases h2 : avg (noisy5Law S L) n (fun r => -Ustat r) + a ≤ -Ustat r
      · rw [ite_eq_left h2]
        exact tupleLikelihood_nonneg _ _ _ hp.1
      · rw [ite_eq_right h2]
  refine hmono.trans (htail.trans ?_)
  have hE : ((u : ℝ) + 2) * Real.log 2 ≤
      2401 * (n : ℝ) / (103680000 * (L : ℝ) ^ 2) := by
    have hlog : Real.log 2 ≤ 7 / 10 := by
      linarith [Real.log_two_lt_d9]
    have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
    have hu2 : (u : ℝ) + 2 ≤ (5 / 3) * u := by linarith
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hstep1 : ((u : ℝ) + 2) * Real.log 2 ≤ (7 / 6) * u := by
      calc ((u : ℝ) + 2) * Real.log 2 ≤ ((5 / 3) * u) * (7 / 10) :=
            mul_le_mul hu2 hlog hlog_nn (by positivity)
        _ = (7 / 6) * u := by ring
    have hn' : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ) := hnth
    have h1 : (2 : ℝ) ^ 200 * 2401 * u * (L : ℝ) / (103680000 * 52500) ≤
        2401 * (n : ℝ) / (103680000 * (L : ℝ) ^ 2) := by
      have hpos : (0 : ℝ) ≤ 2401 / (103680000 * (L : ℝ) ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hn' hpos
      calc (2 : ℝ) ^ 200 * 2401 * u * (L : ℝ) / (103680000 * 52500)
          = (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 *
              (2401 / (103680000 * (L : ℝ) ^ 2)) := by
            field_simp
        _ ≤ (n : ℝ) * (2401 / (103680000 * (L : ℝ) ^ 2)) := hmul
        _ = 2401 * (n : ℝ) / (103680000 * (L : ℝ) ^ 2) := by ring
    have h2 : (7 / 6) * u ≤
        (2 : ℝ) ^ 200 * 2401 * u * (L : ℝ) / (103680000 * 52500) := by
      have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
      have hconst : (7 / 6 : ℝ) ≤
          (2 : ℝ) ^ 200 * 2401 * 2 / (103680000 * 52500) := by norm_num
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      nlinarith [hconst, hu0, hL2, mul_nonneg hu0 (le_of_lt hLpos)]
    linarith
  have hexp : Real.exp (-2 * a ^ 2 / ((n : ℝ) * c ^ 2)) ≤ (1 / 2 : ℝ) ^ (u + 2) := by
    have hEexpr : -2 * a ^ 2 / ((n : ℝ) * c ^ 2) =
        -(2401 * (n : ℝ) / (103680000 * (L : ℝ) ^ 2)) := by
      dsimp [a, c]
      field_simp
      ring
    have hpow : (1 / 2 : ℝ) ^ (u + 2) =
        Real.exp (-(((u : ℝ) + 2) * Real.log 2)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hEexpr, hpow]
    apply Real.exp_le_exp.mpr
    linarith
  exact hexp

/-- Complement rule for the finite iid event probability. -/
theorem eventProb_compl {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (E : (Fin n → W) → Prop) [DecidablePred E] :
    eventProb p n (fun r => ¬ E r) = 1 - eventProb p n E := by
  classical
  have hsplit : ∀ r : Fin n → W,
      (if ¬ E r then tupleLikelihood p n r else 0) =
        tupleLikelihood p n r - (if E r then tupleLikelihood p n r else 0) := by
    intro r
    by_cases h : E r <;> simp [h]
  unfold eventProb
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ r : Fin n → W, tupleLikelihood p n r) = 1 := by
    rw [sum_tupleLikelihood, hp.2, one_pow]
  rw [h1]

/-- **Decision form of Lemma VE item 3**: when `W_block(S) > L/4`, the
variance-excess conjunct rejects (`Theta < U'`) with probability at least
`1 - 2^{-(u+2)}` at the note's threshold.  This is the reject side of the
guard's `(U')` decision; the accept side (item 4) is not formalized. -/
theorem U_reject_correct {L n u : ℕ} (S : DNAGenome) (hL : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ))
    (hD : (L : ℝ) / 4 < Wblock S L) :
    1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r) := by
  classical
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hsound := U_sound S hL hn hu hnth hD
  have hcompl := eventProb_compl (noisy5Law S L) hp n (fun r => Theta L < Ustat r)
  simp only [not_lt] at hcompl
  linarith

end AssemblyP1.Noisy5BLGuardRandomRepair
