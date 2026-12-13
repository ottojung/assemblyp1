import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.Noisy5BLGuardRandom
import AssemblyP1.FiniteBoundedDifferences
import AssemblyP1.Noisy5BLTail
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
  `W_block(S) <= L/4 -> Var(X_a) <= 955L/3600 <= 27L/100`;
* `Wblock_eq_lag`: Proposition 1.3 of the repair note, the structural form
  `D(S) = sum_a [L p_a (1-p_a) + 2 sum_{k=1}^{L-1} (L-k) r_k(a)]` with
  `r_k(a) = lagGenome S k a a - p_a^2` (`lagSelf`), proved from the
  sliding-window second-moment identity `sum_sliding_sq`;
* `Udecide` with `Udecide_accept`, `Udecide_reject` and `U_decide_correct`:
  the `U'` conjunct of `Psi_U'` as a decision (accept at `h = L`, reject when
  `W_block(S) > L/4`);
* `PsiU_sound` and `PsiU_accept`: the assembled random-half guard with its
  non-`U'` conjuncts left as the explicit predicate `Other` (union bound).

No `sorry`, `admit` or `axiom` is used.  The concentration of the
variance-excess statistic and both one-sided decisions are included
(`Ustat`, `avg_Ustat`, `U_sound`, `U_reject_correct`, `U_tail`,
`U_accept_correct`); the full assembled guard theorem (the gate,
primitivity, `(V)`, `(S)`, `(UM)`, `(BND)` and `(Q)` conjuncts) remains a
separate obligation (see `docs/research/lean-506-guard-random.md`).  The accept
side is proved from the variance bounds `Var(sum_a X_a^2) <= 4L^3` and
`Var(sum_a m_a X_a) <= L^3/4`, which come from the bounded-differences
variance bound `avgP_sq_sub_avgP_le` for position-dependent product
measures and the window-mixture decomposition `varNoisy_eq_mix`.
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
guard's `(U')` decision; the accept side (item 4) is `U_tail` and
`U_accept_correct` below. -/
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

/-! ## A variance bound from bounded differences

The accept side (Lemma VE item 4) needs a variance bound for the per-read
quadratic statistics `sum_a X_a^2` and `sum_a m_a X_a`.  The existing
`FiniteBoundedDifferences` module proves the Hoeffding tail from bounded
differences; the next two lemmas prove the matching variance bound
`Var(f) <= n c^2 / 4` by the same product-measure induction, plus the
one-coordinate Popoviciu bound it uses. -/

/-- One-coordinate Popoviciu bound: if the oscillation of `X` is at most `c`,
then its variance under any probability law is at most `c^2/4`. -/
theorem var_le_oscillation_sq_div_four {W : Type*} [Fintype W] (p X : W → ℝ)
    (hp : IsPmf p) (c : ℝ) (hX : ∀ x y, |X x - X y| ≤ c) :
    (∑ w, p w * (X w - ∑ w, p w * X w) ^ 2) ≤ c ^ 2 / 4 := by
  classical
  have hne : (Finset.univ : Finset W).Nonempty := by
    by_contra! h
    have he : (Finset.univ : Finset W) = ∅ := h
    have hs := hp.2
    rw [he, Finset.sum_empty] at hs
    norm_num at hs
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (s := Finset.univ) X hne
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (s := Finset.univ) X hne
  have hba : 0 ≤ X b - X a := sub_nonneg.mpr (ha b (Finset.mem_univ b))
  have hab : X b - X a ≤ c := by
    have h := hX b a
    rw [abs_le] at h
    linarith [h.2]
  have hmid : ∀ w, (X w - (X a + X b) / 2) ^ 2 ≤ c ^ 2 / 4 := by
    intro w
    have h1 : X a ≤ X w := ha w (Finset.mem_univ w)
    have h2 : X w ≤ X b := hb w (Finset.mem_univ w)
    have h3 : |X w - (X a + X b) / 2| ≤ (X b - X a) / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc (X w - (X a + X b) / 2) ^ 2 = |X w - (X a + X b) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ ((X b - X a) / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ ≤ (c / 2) ^ 2 := by
          apply pow_le_pow_left₀ (by linarith) (by linarith)
      _ = c ^ 2 / 4 := by ring
  have hmean : (∑ w, p w * (X w - ∑ w, p w * X w) ^ 2) ≤
      ∑ w, p w * (X w - (X a + X b) / 2) ^ 2 := by
    set μ : ℝ := ∑ w, p w * X w with hμdef
    have h0 : (∑ w, p w * (X w - μ)) = 0 := by
      calc (∑ w, p w * (X w - μ)) = (∑ w, p w * X w) - ∑ w, p w * μ := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro w _; ring
        _ = μ - μ * 1 := by
            rw [← hμdef, ← Finset.sum_mul, hp.2]
            ring
        _ = 0 := by ring
    have hexp : (∑ w, p w * (X w - (X a + X b) / 2) ^ 2) =
        (∑ w, p w * (X w - μ) ^ 2) + (μ - (X a + X b) / 2) ^ 2 := by
      have hterm : ∀ w : W, p w * (X w - (X a + X b) / 2) ^ 2 =
          p w * (X w - μ) ^ 2 + 2 * (μ - (X a + X b) / 2) * (p w * (X w - μ)) +
            (μ - (X a + X b) / 2) ^ 2 * p w := by
        intro w; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, ← Finset.mul_sum,
        hp.2]
      ring
    rw [hexp]
    have : 0 ≤ (μ - (X a + X b) / 2) ^ 2 := sq_nonneg _
    linarith
  calc (∑ w, p w * (X w - ∑ w, p w * X w) ^ 2)
      ≤ ∑ w, p w * (X w - (X a + X b) / 2) ^ 2 := hmean
    _ ≤ ∑ w, p w * (c ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul_of_nonneg_left (hmid w) (hp.1 w)
    _ = c ^ 2 / 4 := by
        rw [← Finset.sum_mul, hp.2, one_mul]

/-- Variance bound for a function of `n` iid coordinates with bounded
differences `c`: `Var(f) <= n c^2 / 4`. -/
theorem avg_sq_sub_avg_le {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (f : (Fin n → W) → ℝ) (c : ℝ)
    (hf : BoundedDifferences n f c) :
    avg p n (fun r => (f r - avg p n f) ^ 2) ≤ (n : ℝ) * c ^ 2 / 4 := by
  induction n with
  | zero =>
      have h0 : (fun r : Fin 0 → W => (f r - avg p 0 f) ^ 2) = fun _ => 0 := by
        funext r
        have hc : f r = avg p 0 f := by
          have hfun : f = fun _ => f r := by funext q; congr; exact Subsingleton.elim _ _
          rw [hfun, avg_const p hp]
        rw [hc]; ring
      rw [h0, avg_const p hp]
      norm_num
  | succ n ih =>
      let g (x : W) (r : Fin n → W) := f (Fin.cons x r)
      let m (x : W) := avg p n (g x)
      let μ : ℝ := avg p (n + 1) f
      have hg (x : W) : BoundedDifferences n (g x) c := by
        intro j r s hrs
        apply hf j.succ (Fin.cons x r) (Fin.cons x s)
        intro i hi
        refine Fin.cases ?_ (fun k => ?_) i hi
        · intro _
          simp
        · intro hne
          simp only [Fin.cons_succ]
          apply hrs
          intro h
          exact hne (congrArg Fin.succ h)
      have hm (x y : W) : |m x - m y| ≤ c := by
        apply avg_abs_diff_le p hp
        intro r
        apply hf 0 (Fin.cons x r) (Fin.cons y r)
        intro i hi
        refine Fin.cases ?_ (fun k => ?_) i hi
        · intro hne; exact (hne rfl).elim
        · intro _; simp
      have hμ : μ = ∑ x, p x * m x := by
        have := avg_succ p n f
        simpa [μ, m, g] using this
      have hper (x : W) : avg p n (fun r => (g x r - μ) ^ 2) =
          avg p n (fun r => (g x r - m x) ^ 2) + (m x - μ) ^ 2 := by
        have hfun : (fun r => (g x r - μ) ^ 2) =
            (fun r => (g x r - m x) ^ 2 + 2 * (m x - μ) * (g x r - m x) +
              (m x - μ) ^ 2) := by
          funext r; ring
        rw [hfun, avg_add, avg_add, avg_mul, avg_const p hp]
        have h0 : avg p n (fun r => g x r - m x) = 0 := by
          rw [avg_sub, avg_const p hp]
          show m x - m x = 0
          ring
        rw [h0]
        ring
      have hsplit : avg p (n + 1) (fun r => (f r - μ) ^ 2) =
          (∑ x, p x * avg p n (fun r => (g x r - m x) ^ 2)) +
            ∑ x, p x * (m x - μ) ^ 2 := by
        rw [avg_succ]
        have hstep : ∀ x : W, p x * avg p n (fun r => (f (Fin.cons x r) - μ) ^ 2) =
            p x * avg p n (fun r => (g x r - m x) ^ 2) + p x * (m x - μ) ^ 2 := by
          intro x
          rw [show (fun r => (f (Fin.cons x r) - μ) ^ 2) = (fun r => (g x r - μ) ^ 2)
            from rfl]
          rw [hper x, mul_add]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib]
      rw [hsplit]
      have h1 : (∑ x, p x * avg p n (fun r => (g x r - m x) ^ 2)) ≤ (n : ℝ) * c ^ 2 / 4 := by
        have hle : ∀ x, avg p n (fun r => (g x r - m x) ^ 2) ≤ (n : ℝ) * c ^ 2 / 4 :=
          fun x => ih (g x) (hg x)
        calc (∑ x, p x * avg p n (fun r => (g x r - m x) ^ 2))
            ≤ ∑ x, p x * ((n : ℝ) * c ^ 2 / 4) := by
              apply Finset.sum_le_sum
              intro x _
              exact mul_le_mul_of_nonneg_left (hle x) (hp.1 x)
          _ = (n : ℝ) * c ^ 2 / 4 := by
              rw [← Finset.sum_mul, hp.2, one_mul]
      have h2 : (∑ x, p x * (m x - μ) ^ 2) ≤ c ^ 2 / 4 := by
        have hv := var_le_oscillation_sq_div_four p m hp c hm
        rw [← hμ] at hv
        exact hv
      have hcast : ((n + 1 : ℕ) : ℝ) * c ^ 2 / 4 = (n : ℝ) * c ^ 2 / 4 + c ^ 2 / 4 := by
        push_cast
        ring
      rw [hcast]
      linarith

/-! ## The noisy law as a mixture of window channels -/

/-- Mean of `f` under the product channel of one contiguous clean window. -/
noncomputable def windowMean {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ)
    (t : Fin S.len) : ℝ :=
  ∑ y : DNARead L, readChannel (1 / 20) (S.window L t) y * f y

/-- Variance of `f` under the product channel of one contiguous clean window. -/
noncomputable def windowVar {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ)
    (t : Fin S.len) : ℝ :=
  ∑ y : DNARead L, readChannel (1 / 20) (S.window L t) y * (f y - windowMean S f t) ^ 2

/-- Second moment minus the square of the mean is the product-channel variance. -/
theorem sum_channel_sq_sub_sq {L : ℕ} (W : DNARead L) (f : DNARead L → ℝ) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * (f y) ^ 2) -
      (∑ y : DNARead L, readChannel (1 / 20) W y * f y) ^ 2 =
      ∑ y : DNARead L,
        readChannel (1 / 20) W y * (f y - ∑ y : DNARead L, readChannel (1 / 20) W y * f y) ^ 2 := by
  classical
  set m : ℝ := ∑ y : DNARead L, readChannel (1 / 20) W y * f y with hm
  have hch : (∑ y : DNARead L, readChannel (1 / 20) W y) = 1 :=
    (readChannel_isPmf W).2
  calc (∑ y : DNARead L, readChannel (1 / 20) W y * (f y) ^ 2) - m ^ 2
      = ∑ y : DNARead L, (readChannel (1 / 20) W y * (f y) ^ 2 -
          2 * m * (readChannel (1 / 20) W y * f y) + m ^ 2 * readChannel (1 / 20) W y) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hch, hm]
        ring
    _ = ∑ y : DNARead L, readChannel (1 / 20) W y * (f y - m) ^ 2 := by
        apply Finset.sum_congr rfl
        intro y _
        ring

/-- Variance decomposition of the noisy read law into the average window
variance plus the variance of the window means. -/
theorem varNoisy_eq_mix {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) :
    varNoisy S f = (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowVar S f t +
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        (windowMean S f t - (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowMean S f t) ^ 2 := by
  classical
  have hh : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hhne : (S.len : ℝ) ≠ 0 := ne_of_gt hh
  unfold varNoisy
  rw [expect_eq_window S (fun y : DNARead L => f y ^ 2), expect_eq_window S f]
  have hsq : ∀ t : Fin S.len,
      (∑ y : DNARead L, readChannel (1 / 20) (S.window L t) y * (f y) ^ 2) =
        (windowMean S f t) ^ 2 + windowVar S f t := by
    intro t
    have h := sum_channel_sq_sub_sq (S.window L t) f
    simp only [windowMean, windowVar]
    linarith
  simp_rw [hsq]
  set m : Fin S.len → ℝ := fun t => windowMean S f t with hmdef
  set v : Fin S.len → ℝ := fun t => windowVar S f t with hvdef
  set M : ℝ := (1 / (S.len : ℝ)) * ∑ t, m t with hMdef
  have hvar : (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (m t - M) ^ 2 =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (m t) ^ 2 - M ^ 2 := by
    have hsum : (∑ t : Fin S.len, (m t - M) ^ 2) =
        (∑ t : Fin S.len, (m t) ^ 2) - (S.len : ℝ) * M ^ 2 := by
      rw [sum_sq_sub, hMdef]
      have : (∑ t : Fin S.len, m t) = (S.len : ℝ) * M := by
        rw [hMdef]
        field_simp
      rw [this]
      field_simp
      ring
    rw [hsum]
    field_simp
  calc (1 / (S.len : ℝ)) *
        ∑ t : Fin S.len, ((m t) ^ 2 + v t) - M ^ 2
      = (1 / (S.len : ℝ)) * ∑ t : Fin S.len, v t +
        ((1 / (S.len : ℝ)) * ∑ t : Fin S.len, (m t) ^ 2 - M ^ 2) := by
        rw [Finset.sum_add_distrib, mul_add]
        ring
    _ = (1 / (S.len : ℝ)) * ∑ t : Fin S.len, v t +
        (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (m t - M) ^ 2 := by
        rw [hvar]

/-- If every window mean is the same `m0` and every window variance is at
most `K`, then the noisy variance is at most `K`. -/
theorem varNoisy_le_of_window {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) (m0 K : ℝ)
    (hm : ∀ t : Fin S.len, windowMean S f t = m0)
    (hv : ∀ t : Fin S.len, windowVar S f t ≤ K) :
    varNoisy S f ≤ K := by
  classical
  have hh : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  rw [varNoisy_eq_mix]
  have hm' : ∀ t : Fin S.len, windowMean S f t - (1 / (S.len : ℝ)) *
      ∑ t : Fin S.len, windowMean S f t = 0 := by
    intro t
    simp_rw [hm]
    have hsum : (∑ t : Fin S.len, m0) = (S.len : ℝ) * m0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    ring
  have h2 : (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
      (windowMean S f t - (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowMean S f t) ^ 2 = 0 := by
    have hsum0 : (∑ t : Fin S.len,
        (windowMean S f t - (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowMean S f t) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hm' t]
      ring
    rw [hsum0, mul_zero]
  have h1 : (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowVar S f t ≤ K := by
    calc (1 / (S.len : ℝ)) * ∑ t : Fin S.len, windowVar S f t
        ≤ (1 / (S.len : ℝ)) * ∑ _t : Fin S.len, K := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun t _ => hv t)
      _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  rw [h2]
  linarith

/-! ## The same variance bound for non-identical coordinate laws -/

/-- Product expectation with a possibly different law at every coordinate. -/
noncomputable def avgP {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f : (Fin n → W) → ℝ) : ℝ :=
  ∑ r, (∏ i, p i (r i)) * f r

theorem avgP_succ {W : Type*} [Fintype W] {n : ℕ} (p : Fin (n + 1) → W → ℝ)
    (f : (Fin (n + 1) → W) → ℝ) :
    avgP p f = ∑ x, p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => f (Fin.cons x r)) := by
  classical
  unfold avgP
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => W)) _
    (fun r => (∏ i, p i (r i)) * f r) (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (∑ r : Fin n → W,
        (∏ i : Fin (n + 1), p i ((Fin.cons x r : Fin (n + 1) → W) i)) * f (Fin.cons x r)) =
      p 0 x * ∑ r : Fin n → W, (∏ i : Fin n, p i.succ (r i)) * f (Fin.cons x r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hprod : (∏ i : Fin (n + 1), p i ((Fin.cons x r : Fin (n + 1) → W) i)) =
        p 0 x * ∏ i : Fin n, p i.succ (r i) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hprod]
    ring
  exact hx

theorem avgP_const {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (c : ℝ) :
    avgP p (fun _ => c) = c := by
  unfold avgP
  rw [← Finset.sum_mul]
  have h : (∑ r : Fin n → W, ∏ i, p i (r i)) = 1 := by
    have h1 := FiniteProductMass.sum_weight_one p (fun i => (hp i).2)
    simpa [FiniteProductMass.weight] using h1
  rw [h, one_mul]

theorem avgP_add {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f g : (Fin n → W) → ℝ) :
    avgP p (fun r => f r + g r) = avgP p f + avgP p g := by
  unfold avgP
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem avgP_sub {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f g : (Fin n → W) → ℝ) :
    avgP p (fun r => f r - g r) = avgP p f - avgP p g := by
  unfold avgP
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem avgP_mul {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f : (Fin n → W) → ℝ) (a : ℝ) :
    avgP p (fun r => a * f r) = a * avgP p f := by
  unfold avgP
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem avgP_abs_diff_le {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i))
    (f g : (Fin n → W) → ℝ) (c : ℝ) (h : ∀ r, |f r - g r| ≤ c) :
    |avgP p f - avgP p g| ≤ c := by
  classical
  rw [← avgP_sub]
  unfold avgP
  calc |∑ r, (∏ i, p i (r i)) * (f r - g r)|
      ≤ ∑ r, |(∏ i, p i (r i)) * (f r - g r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n → W, (∏ i, p i (r i)) * c := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul]
        have hw : 0 ≤ ∏ i, p i (r i) :=
          Finset.prod_nonneg (fun i _ => (hp i).1 (r i))
        rw [abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (h r) hw
    _ = c := by
        rw [← Finset.sum_mul]
        have h1 : (∑ r : Fin n → W, ∏ i, p i (r i)) = 1 := by
          have h2 := FiniteProductMass.sum_weight_one p (fun i => (hp i).2)
          simpa [FiniteProductMass.weight] using h2
        rw [h1, one_mul]

/-- The bounded-differences variance bound for a product of possibly
different coordinate laws. -/
theorem avgP_sq_sub_avgP_le {W : Type*} [Fintype W] (n : ℕ) :
    ∀ (p : Fin n → W → ℝ), (∀ i, IsPmf (p i)) → ∀ (f : (Fin n → W) → ℝ) (c : ℝ),
      BoundedDifferences n f c → avgP p (fun r => (f r - avgP p f) ^ 2) ≤ (n : ℝ) * c ^ 2 / 4 := by
  induction n with
  | zero =>
      intro p hp f c hf
      have h0 : (fun r : Fin 0 → W => (f r - avgP p f) ^ 2) = fun _ => 0 := by
        funext r
        have hc : f r = avgP p f := by
          have hfun : f = fun _ => f r := by funext q; congr; exact Subsingleton.elim _ _
          rw [hfun, avgP_const p hp]
        rw [hc]; ring
      rw [h0, avgP_const p hp]
      norm_num
  | succ n ih =>
      intro p hp f c hf
      let g (x : W) (r : Fin n → W) := f (Fin.cons x r)
      let m (x : W) := avgP (fun i : Fin n => p i.succ) (g x)
      let μ : ℝ := avgP p f
      have hp0 : IsPmf (p 0) := hp 0
      have hpt : ∀ i : Fin n, IsPmf (p i.succ) := fun i => hp i.succ
      have hg (x : W) : BoundedDifferences n (g x) c := by
        intro j r s hrs
        apply hf j.succ (Fin.cons x r) (Fin.cons x s)
        intro i hi
        refine Fin.cases ?_ (fun k => ?_) i hi
        · intro _; simp
        · intro hne
          simp only [Fin.cons_succ]
          exact hrs k (fun h => hne (congrArg Fin.succ h))
      have hm (x y : W) : |m x - m y| ≤ c := by
        apply avgP_abs_diff_le (fun i : Fin n => p i.succ) hpt
        intro r
        apply hf 0 (Fin.cons x r) (Fin.cons y r)
        intro i hi
        refine Fin.cases ?_ (fun k => ?_) i hi
        · intro hne; exact (hne rfl).elim
        · intro _; simp
      have hμ : μ = ∑ x, p 0 x * m x := by
        have := avgP_succ p f
        simpa [μ, m, g] using this
      have hper (x : W) : avgP (fun i : Fin n => p i.succ) (fun r => (g x r - μ) ^ 2) =
          avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2) + (m x - μ) ^ 2 := by
        have hfun : (fun r => (g x r - μ) ^ 2) =
            (fun r => (g x r - m x) ^ 2 + 2 * (m x - μ) * (g x r - m x) + (m x - μ) ^ 2) := by
          funext r; ring
        rw [hfun, avgP_add, avgP_add, avgP_mul, avgP_const (fun i : Fin n => p i.succ) hpt]
        have h0 : avgP (fun i : Fin n => p i.succ) (fun r => g x r - m x) = 0 := by
          rw [avgP_sub, avgP_const (fun i : Fin n => p i.succ) hpt]
          show m x - m x = 0
          ring
        rw [h0]
        ring
      have hsplit : avgP p (fun r => (f r - μ) ^ 2) =
          (∑ x, p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2)) +
            ∑ x, p 0 x * (m x - μ) ^ 2 := by
        rw [avgP_succ]
        have hstep : ∀ x : W, p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => (f (Fin.cons x r) - μ) ^ 2) =
            p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2) + p 0 x * (m x - μ) ^ 2 := by
          intro x
          rw [show (fun r => (f (Fin.cons x r) - μ) ^ 2) = (fun r => (g x r - μ) ^ 2) from rfl]
          rw [hper x, mul_add]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib]
      rw [hsplit]
      have h1 : (∑ x, p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2)) ≤
          (n : ℝ) * c ^ 2 / 4 := by
        have hle : ∀ x, avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2) ≤
            (n : ℝ) * c ^ 2 / 4 := fun x => ih (fun i : Fin n => p i.succ) hpt (g x) c (hg x)
        calc (∑ x, p 0 x * avgP (fun i : Fin n => p i.succ) (fun r => (g x r - m x) ^ 2))
            ≤ ∑ x, p 0 x * ((n : ℝ) * c ^ 2 / 4) := by
              apply Finset.sum_le_sum
              intro x _
              exact mul_le_mul_of_nonneg_left (hle x) (hp0.1 x)
          _ = (n : ℝ) * c ^ 2 / 4 := by
              rw [← Finset.sum_mul, hp0.2, one_mul]
      have h2 : (∑ x, p 0 x * (m x - μ) ^ 2) ≤ c ^ 2 / 4 := by
        have hv := var_le_oscillation_sq_div_four (p 0) m hp0 c hm
        rw [← hμ] at hv
        exact hv
      have hcast : ((n + 1 : ℕ) : ℝ) * c ^ 2 / 4 = (n : ℝ) * c ^ 2 / 4 + c ^ 2 / 4 := by
        push_cast
        ring
      rw [hcast]
      linarith

/-! ## The quadratic and linear read statistics and their variances -/

/-- The quadratic letter-count statistic `Z = sum_a X_a^2`. -/
noncomputable def Zsum {L : ℕ} (r : DNARead L) : ℝ :=
  ∑ a : DNA, (readCount r a : ℝ) ^ 2

/-- The per-letter noisy mean `m_a = L/60 + lam5 * L * p_a`. -/
noncomputable def mLetter (S : DNAGenome) (L : ℕ) (a : DNA) : ℝ :=
  (L : ℝ) / 60 + lam5 * (L : ℝ) * genomeFreq S a

/-- The linear statistic `T = sum_a m_a X_a`. -/
noncomputable def Tsum (S : DNAGenome) {L : ℕ} (r : DNARead L) : ℝ :=
  ∑ a : DNA, mLetter S L a * (readCount r a : ℝ)

/-- A general pmf has second moment minus squared mean equal to its variance. -/
theorem sum_pmf_sq_sub_sq {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p)
    (f : W → ℝ) :
    (∑ w, p w * (f w) ^ 2) - (∑ w, p w * f w) ^ 2 =
      ∑ w, p w * (f w - ∑ w, p w * f w) ^ 2 := by
  classical
  set m : ℝ := ∑ w, p w * f w with hm
  calc (∑ w, p w * (f w) ^ 2) - m ^ 2
      = ∑ w, (p w * (f w) ^ 2 - 2 * m * (p w * f w) + m ^ 2 * p w) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp.2, hm]
        ring
    _ = ∑ w, p w * (f w - m) ^ 2 := by
        apply Finset.sum_congr rfl
        intro w _
        ring

/-- The genome frequency is at most one. -/
theorem genomeFreq_le_one (S : DNAGenome) (a : DNA) : genomeFreq S a ≤ 1 := by
  have h := Finset.single_le_sum (fun b _ => genomeFreq_nonneg S b) (Finset.mem_univ a)
  rwa [genomeFreq_sum] at h

theorem mLetter_nonneg (S : DNAGenome) (L : ℕ) (a : DNA) : 0 ≤ mLetter S L a := by
  unfold mLetter
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hp := genomeFreq_nonneg S a
  have hl := lam5_pos
  positivity

theorem mLetter_le (S : DNAGenome) (L : ℕ) (a : DNA) : mLetter S L a ≤ (L : ℝ) := by
  unfold mLetter
  have hp : genomeFreq S a ≤ 1 := genomeFreq_le_one S a
  have hp0 : 0 ≤ genomeFreq S a := genomeFreq_nonneg S a
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlam : lam5 = 14 / 15 := by norm_num [lam5]
  rw [hlam]
  nlinarith

/-- Changing one read coordinate changes one letter count by `+1` and one by `-1`. -/
theorem readCount_diff {L : ℕ} {r s : DNARead L} {j : Fin L}
    (h : ∀ i, i ≠ j → r i = s i) (a : DNA) :
    (readCount r a : ℝ) - readCount s a =
      (if r j = a then 1 else 0) - (if s j = a then 1 else 0) := by
  rw [readCount_cast, readCount_cast]
  have hsplit : ∀ x : DNARead L, (∑ i : Fin L, (if x i = a then (1 : ℝ) else 0)) =
      (if x j = a then 1 else 0) +
        ∑ i ∈ Finset.univ.erase j, (if x i = a then (1 : ℝ) else 0) := by
    intro x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    ring
  rw [hsplit r, hsplit s]
  have herase : (∑ i ∈ Finset.univ.erase j, (if r i = a then (1 : ℝ) else 0)) =
      ∑ i ∈ Finset.univ.erase j, (if s i = a then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_erase.mp hi).1]
  rw [herase]
  ring

/-- `T` has bounded differences `L`. -/
theorem Tsum_boundedDifferences (S : DNAGenome) (L : ℕ) :
    BoundedDifferences L (fun r : DNARead L => Tsum S r) (L : ℝ) := by
  intro j r s hagree
  have hdiff : Tsum S r - Tsum S s = mLetter S L (r j) - mLetter S L (s j) := by
    unfold Tsum
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ a : DNA, mLetter S L a * (readCount r a : ℝ) -
          mLetter S L a * (readCount s a : ℝ) =
        mLetter S L a * ((if r j = a then (1 : ℝ) else 0) -
          (if s j = a then (1 : ℝ) else 0)) := by
      intro a
      have hd := readCount_diff hagree a
      calc mLetter S L a * (readCount r a : ℝ) - mLetter S L a * (readCount s a : ℝ)
          = mLetter S L a * ((readCount r a : ℝ) - readCount s a) := by ring
        _ = mLetter S L a * ((if r j = a then (1 : ℝ) else 0) -
              (if s j = a then (1 : ℝ) else 0)) := by rw [hd]
    simp_rw [hterm, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ a : DNA, mLetter S L a * (if r j = a then (1 : ℝ) else 0)) =
        mLetter S L (r j) := by
      rw [Finset.sum_eq_single (r j)]
      · simp
      · intro a _ ha
        have hne : ¬ r j = a := fun h => ha h.symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h2 : (∑ a : DNA, mLetter S L a * (if s j = a then (1 : ℝ) else 0)) =
        mLetter S L (s j) := by
      rw [Finset.sum_eq_single (s j)]
      · simp
      · intro a _ ha
        have hne : ¬ s j = a := fun h => ha h.symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  rw [hdiff, abs_le]
  have h1 := mLetter_le S L (r j)
  have h2 := mLetter_nonneg S L (r j)
  have h3 := mLetter_le S L (s j)
  have h4 := mLetter_nonneg S L (s j)
  constructor <;> linarith

/-- `Z` has bounded differences `4L`. -/
theorem Zsum_boundedDifferences (L : ℕ) :
    BoundedDifferences L (fun r : DNARead L => Zsum r) (4 * (L : ℝ)) := by
  intro j r s hagree
  have hdiff : ∀ a, (readCount s a : ℝ) - readCount r a =
      (if s j = a then 1 else 0) - (if r j = a then 1 else 0) :=
    fun a => readCount_diff (r := s) (s := r) (j := j) (fun i hi => (hagree i hi).symm) a
  have hsum : (∑ a : DNA, |(if s j = a then (1 : ℝ) else 0) -
      (if r j = a then (1 : ℝ) else 0)|) ≤ 2 := by
    have hterm : ∀ a : DNA, |(if s j = a then (1 : ℝ) else 0) -
        (if r j = a then (1 : ℝ) else 0)| ≤
        (if s j = a then (1 : ℝ) else 0) + (if r j = a then (1 : ℝ) else 0) := by
      intro a
      by_cases h1 : s j = a <;> by_cases h2 : r j = a <;> simp [h1, h2]
    calc (∑ a : DNA, |(if s j = a then (1 : ℝ) else 0) - (if r j = a then (1 : ℝ) else 0)|)
        ≤ ∑ a : DNA, ((if s j = a then (1 : ℝ) else 0) + (if r j = a then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun a _ => hterm a)
      _ = 2 := by
          rw [Finset.sum_add_distrib]
          have h1 : (∑ a : DNA, (if s j = a then (1 : ℝ) else 0)) = 1 := by
            rw [Finset.sum_ite_eq (Finset.univ : Finset DNA) (s j) (fun _ => (1 : ℝ))]
            simp
          have h2 : (∑ a : DNA, (if r j = a then (1 : ℝ) else 0)) = 1 := by
            rw [Finset.sum_ite_eq (Finset.univ : Finset DNA) (r j) (fun _ => (1 : ℝ))]
            simp
          rw [h1, h2]
          norm_num
  calc |Zsum r - Zsum s|
      = |∑ a : DNA, ((readCount r a : ℝ) ^ 2 - (readCount s a : ℝ) ^ 2)| := by
        unfold Zsum
        rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ a : DNA, |(readCount r a : ℝ) ^ 2 - (readCount s a : ℝ) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : DNA, |(readCount r a : ℝ) - readCount s a| * (2 * (L : ℝ)) := by
        apply Finset.sum_le_sum
        intro a _
        have hXr : (readCount r a : ℝ) ≤ (L : ℝ) := by exact_mod_cast readCount_le r a
        have hXs : (readCount s a : ℝ) ≤ (L : ℝ) := by exact_mod_cast readCount_le s a
        have hXr0 : (0 : ℝ) ≤ (readCount r a : ℝ) := Nat.cast_nonneg _
        have hXs0 : (0 : ℝ) ≤ (readCount s a : ℝ) := Nat.cast_nonneg _
        have hfac : |(readCount r a : ℝ) ^ 2 - (readCount s a : ℝ) ^ 2| =
            |(readCount r a : ℝ) - readCount s a| *
              |(readCount r a : ℝ) + readCount s a| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [hfac]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith
    _ = (2 * (L : ℝ)) * ∑ a : DNA, |(readCount r a : ℝ) - readCount s a| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ = (2 * (L : ℝ)) * ∑ a : DNA, |(if s j = a then (1 : ℝ) else 0) -
          (if r j = a then (1 : ℝ) else 0)| := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [abs_sub_comm, hdiff a]
    _ ≤ (2 * (L : ℝ)) * 2 := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * (L : ℝ) := by ring

/-- The window variance is the product-law variance with the position-wise
channel laws. -/
theorem windowVar_eq_avgP {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) (t : Fin S.len) :
    windowVar S f t = avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i))
      (fun r : DNARead L =>
        (f r - avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i)) f) ^ 2) := by
  unfold windowVar windowMean avgP
  simp only [readChannel]

/-- The window variance of `Z` is at most `4L^3`. -/
theorem windowVar_Zsum_le {L : ℕ} (S : DNAGenome) (t : Fin S.len) :
    windowVar S (fun y : DNARead L => Zsum y) t ≤ 4 * (L : ℝ) ^ 3 := by
  rw [windowVar_eq_avgP]
  have hp : ∀ i : Fin L, IsPmf (fun a : DNA => baseChannel (1 / 20) (S.window L t i) a) :=
    fun i => ⟨fun a => baseChannel_nonneg _ (by norm_num) (by norm_num) _ _,
      baseChannel_sum _ _⟩
  have h := avgP_sq_sub_avgP_le (W := DNA) L
    (fun i : Fin L => baseChannel (1 / 20) (S.window L t i)) hp
    (fun r : DNARead L => Zsum r) (4 * (L : ℝ)) (Zsum_boundedDifferences L)
  calc avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i))
        (fun r : DNARead L =>
          (Zsum r - avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i)) Zsum) ^ 2)
      ≤ (L : ℝ) * (4 * (L : ℝ)) ^ 2 / 4 := h
    _ = 4 * (L : ℝ) ^ 3 := by ring

/-- The window variance of `T` is at most `L^3/4`. -/
theorem windowVar_Tsum_le {L : ℕ} (S : DNAGenome) (t : Fin S.len) :
    windowVar S (fun y : DNARead L => Tsum S y) t ≤ (L : ℝ) ^ 3 / 4 := by
  rw [windowVar_eq_avgP]
  have hp : ∀ i : Fin L, IsPmf (fun a : DNA => baseChannel (1 / 20) (S.window L t i) a) :=
    fun i => ⟨fun a => baseChannel_nonneg _ (by norm_num) (by norm_num) _ _,
      baseChannel_sum _ _⟩
  have h := avgP_sq_sub_avgP_le (W := DNA) L
    (fun i : Fin L => baseChannel (1 / 20) (S.window L t i)) hp
    (fun r : DNARead L => Tsum S r) (L : ℝ) (Tsum_boundedDifferences S L)
  calc avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i))
        (fun r : DNARead L =>
          (Tsum S r - avgP (fun i : Fin L => baseChannel (1 / 20) (S.window L t i)) (Tsum S)) ^ 2)
      ≤ (L : ℝ) * (L : ℝ) ^ 2 / 4 := h
    _ = (L : ℝ) ^ 3 / 4 := by ring

/-- At truth length equal to the read length, the window mean of `Z` does
not depend on the window. -/
theorem windowMean_Zsum_const {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    ∀ t : Fin S.len, windowMean S (fun y : DNARead L => Zsum y) t =
      ∑ a : DNA, (((L : ℝ) / 60 + lam5 * (genomeCount S a : ℝ)) ^ 2 +
        59 * (L : ℝ) / 3600 + 112 * (genomeCount S a : ℝ) / 3600) := by
  intro t
  unfold windowMean Zsum
  rw [show (∑ y : DNARead L, readChannel (1 / 20) (S.window L t) y * ∑ a : DNA,
        (readCount y a : ℝ) ^ 2) =
      ∑ a : DNA, ∑ y : DNARead L,
        readChannel (1 / 20) (S.window L t) y * (readCount y a : ℝ) ^ 2 by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_readChannel_count_sq]
  have hrc : readCount (S.window L t) a = genomeCount S a := by
    rw [← hSL]
    exact readCount_window_full S t a
  rw [hrc]
  ring

/-- At truth length equal to the read length, the window mean of `T` does
not depend on the window. -/
theorem windowMean_Tsum_const {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    ∀ t : Fin S.len, windowMean S (fun y : DNARead L => Tsum S y) t =
      ∑ a : DNA, mLetter S L a * ((L : ℝ) / 60 + lam5 * (genomeCount S a : ℝ)) := by
  intro t
  unfold windowMean Tsum
  rw [show (∑ y : DNARead L, readChannel (1 / 20) (S.window L t) y * ∑ a : DNA,
        mLetter S L a * (readCount y a : ℝ)) =
      ∑ a : DNA, ∑ y : DNARead L,
        readChannel (1 / 20) (S.window L t) y * (mLetter S L a * (readCount y a : ℝ)) by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro a _
  have hfac : ∀ y : DNARead L, readChannel (1 / 20) (S.window L t) y *
        (mLetter S L a * (readCount y a : ℝ)) =
      mLetter S L a * (readChannel (1 / 20) (S.window L t) y * (readCount y a : ℝ)) := by
    intro y; ring
  simp_rw [hfac]
  rw [← Finset.mul_sum, sum_readChannel_count]
  have hrc : readCount (S.window L t) a = genomeCount S a := by
    rw [← hSL]
    exact readCount_window_full S t a
  rw [hrc]

/-- `Var(Z) <= 4L^3` under the noisy read law at `h = L`. -/
theorem var_noisy_Zsum_le {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    (∑ y : DNARead L, noisy5Law S L y * (Zsum y - ∑ y : DNARead L, noisy5Law S L y * Zsum y) ^ 2)
      ≤ 4 * (L : ℝ) ^ 3 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hmix := varNoisy_le_of_window S (fun y : DNARead L => Zsum y) _ _
    (windowMean_Zsum_const S hSL) (fun t => windowVar_Zsum_le S t)
  have hvar_eq : (∑ y : DNARead L, noisy5Law S L y *
      (Zsum y - ∑ y : DNARead L, noisy5Law S L y * Zsum y) ^ 2) =
      varNoisy S (fun y : DNARead L => Zsum y) := by
    rw [show varNoisy S (fun y : DNARead L => Zsum y) =
        (∑ y : DNARead L, noisy5Law S L y * (Zsum y) ^ 2) -
          (∑ y : DNARead L, noisy5Law S L y * Zsum y) ^ 2 from rfl]
    exact (sum_pmf_sq_sub_sq (noisy5Law S L) hp Zsum).symm
  rwa [← hvar_eq] at hmix

/-- `Var(T) <= L^3/4` under the noisy read law at `h = L`. -/
theorem var_noisy_Tsum_le {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    (∑ y : DNARead L, noisy5Law S L y * (Tsum S y - ∑ y : DNARead L, noisy5Law S L y * Tsum S y) ^ 2)
      ≤ (L : ℝ) ^ 3 / 4 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hmix := varNoisy_le_of_window S (fun y : DNARead L => Tsum S y) _ _
    (windowMean_Tsum_const S hSL) (fun t => windowVar_Tsum_le S t)
  have hvar_eq : (∑ y : DNARead L, noisy5Law S L y *
      (Tsum S y - ∑ y : DNARead L, noisy5Law S L y * Tsum S y) ^ 2) =
      varNoisy S (fun y : DNARead L => Tsum S y) := by
    rw [show varNoisy S (fun y : DNARead L => Tsum S y) =
        (∑ y : DNARead L, noisy5Law S L y * (Tsum S y) ^ 2) -
          (∑ y : DNARead L, noisy5Law S L y * Tsum S y) ^ 2 from rfl]
    exact (sum_pmf_sq_sub_sq (noisy5Law S L) hp (Tsum S)).symm
  rwa [← hvar_eq] at hmix

/-! ## The accept side: the variance-excess statistic at `h = L` -/

/-- The per-read quadratic average `V = (1/n) sum_i Z_i`. -/
noncomputable def Vstat {L n : ℕ} (r : Fin n → DNARead L) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Zsum (r i)

/-- The empirical mean square `W = sum_a Xbar_a^2`. -/
noncomputable def Wstat {L n : ℕ} (r : Fin n → DNARead L) : ℝ :=
  ∑ a : DNA, (Xbar r a) ^ 2

/-- The per-read linear average `Tbar = (1/n) sum_i T_i`. -/
noncomputable def Tbar (S : DNAGenome) {L n : ℕ} (r : Fin n → DNARead L) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Tsum S (r i)

/-- Mean of `Z` under the noisy read law. -/
noncomputable def meanZ {L : ℕ} (S : DNAGenome) : ℝ :=
  ∑ y : DNARead L, noisy5Law S L y * Zsum y

/-- Mean of `T` under the noisy read law. -/
noncomputable def meanT {L : ℕ} (S : DNAGenome) : ℝ :=
  ∑ y : DNARead L, noisy5Law S L y * Tsum S y

/-- The variance-excess statistic is `n/(n-1)` times `V - W`. -/
theorem Ustat_eq {L n : ℕ} (r : Fin n → DNARead L) (hn : 2 ≤ n) :
    Ustat r = ((n : ℝ) / ((n : ℝ) - 1)) * (Vstat r - Wstat r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  have hper : ∀ a : DNA, (∑ i : Fin n,
      ((readCount (r i) a : ℝ) - (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2) =
      (∑ i : Fin n, (readCount (r i) a : ℝ) ^ 2) -
        (1 / (n : ℝ)) * (∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2 := by
    intro a
    exact sum_sq_sub_mean (by omega : 0 < n) (fun i => (readCount (r i) a : ℝ))
  unfold Ustat Vstat Wstat
  rw [Finset.sum_comm]
  simp_rw [hper]
  rw [Finset.sum_sub_distrib]
  have hZ : (∑ a : DNA, ∑ i : Fin n, (readCount (r i) a : ℝ) ^ 2) =
      ∑ i : Fin n, Zsum (r i) := by
    unfold Zsum
    rw [Finset.sum_comm]
  have hW : (∑ a : DNA, (1 / (n : ℝ)) * (∑ i : Fin n, (readCount (r i) a : ℝ)) ^ 2) =
      (1 / (n : ℝ)) * (n : ℝ) ^ 2 * ∑ a : DNA, (Xbar r a) ^ 2 := by
    rw [← Finset.mul_sum]
    have hx : ∀ a : DNA, (∑ i : Fin n, (readCount (r i) a : ℝ)) = (n : ℝ) * Xbar r a := by
      intro a
      unfold Xbar
      field_simp
    simp_rw [hx]
    have hsq : ∀ x : ℝ, ((n : ℝ) * x) ^ 2 = (n : ℝ) ^ 2 * x ^ 2 := by
      intro x; ring
    simp_rw [hsq]
    rw [← Finset.mul_sum]
    ring
  rw [hZ, hW]
  field_simp

/-- The sum of the four letter means is `L`. -/
theorem sum_mLetter (S : DNAGenome) (L : ℕ) : (∑ a : DNA, mLetter S L a) = (L : ℝ) := by
  unfold mLetter
  rw [Finset.sum_add_distrib]
  have h2 : (∑ a : DNA, lam5 * (L : ℝ) * genomeFreq S a) =
      lam5 * (L : ℝ) * ∑ a : DNA, genomeFreq S a := by
    rw [Finset.mul_sum]
  rw [h2, genomeFreq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card DNA : ℝ) = 4 := by
    rw [show Fintype.card DNA = 4 from by decide]
    norm_num
  rw [hcard]
  have hlam : lam5 = 14 / 15 := by norm_num [lam5]
  rw [hlam]
  ring

/-- The mean letter count is `m_a`. -/
theorem expect_readCount_eq_mLetter (S : DNAGenome) (L : ℕ) (a : DNA) :
    expect (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) = mLetter S L a := by
  rw [expect_count, mean_window_readCount]
  unfold mLetter
  ring

/-- The mean of `T` is the sum of the squared letter means. -/
theorem meanT_eq (S : DNAGenome) (L : ℕ) :
    meanT (L := L) S = ∑ a : DNA, (mLetter S L a) ^ 2 := by
  unfold meanT Tsum
  rw [show (∑ y : DNARead L, noisy5Law S L y * ∑ a : DNA, mLetter S L a * (readCount y a : ℝ)) =
      ∑ a : DNA, mLetter S L a * ∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro y _
    ring]
  have hexp : ∀ a : DNA,
      (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) = mLetter S L a :=
    fun a => expect_readCount_eq_mLetter S L a
  simp_rw [hexp]
  ring_nf

/-- The sum of the letter-count variances is `29L/300` at `h = L`. -/
theorem sum_varNoisy_self {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    (∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ))) =
      29 * (L : ℝ) / 300 := by
  rw [sum_varNoisy_eq]
  have hW : Wblock S L = 0 := by
    rw [← hSL]
    exact Wblock_self S
  rw [hW]
  ring

/-- The average of `V - W` is `29L(n-1)/(300n)`. -/
theorem avg_Vstat_sub_Wstat {L n : ℕ} (S : DNAGenome) (hSL : S.len = L) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Vstat r) - avg (noisy5Law S L) n (fun r => Wstat r) =
      29 * (L : ℝ) * ((n : ℝ) - 1) / (300 * (n : ℝ)) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  have hU : avg (noisy5Law S L) n (fun r => Ustat r) = 29 * (L : ℝ) / 300 :=
    U_null S hSL hn
  have hpoint : (fun r : Fin n → DNARead L => Ustat r) =
      (fun r => ((n : ℝ) / ((n : ℝ) - 1)) * (Vstat r - Wstat r)) := by
    funext r
    exact Ustat_eq r hn
  rw [hpoint, avg_mul, avg_sub] at hU
  have hnpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  have hcoef : (0 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn0 hnpos
  field_simp at hU ⊢
  linarith

/-- The average of `Tbar` is the mean of `T`. -/
theorem avg_Tbar {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Tbar S r) = meanT (L := L) S := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  unfold Tbar
  rw [avg_mul]
  have hsum : avg (noisy5Law S L) n (fun r => ∑ i : Fin n, Tsum S (r i)) =
      (n : ℝ) * meanT (L := L) S := by
    rw [avg_sum (noisy5Law S L) hp n Finset.univ (fun i r => Tsum S (r i))]
    have hcoord : ∀ i : Fin n, avg (noisy5Law S L) n (fun r => Tsum S (r i)) =
        meanT (L := L) S := by
      intro i
      unfold meanT
      exact avg_coord (noisy5Law S L) hp n i (fun y => Tsum S y)
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- The linear statistic summed against `Xbar` is `Tbar`. -/
theorem sum_mLetter_mul_Xbar {L n : ℕ} (S : DNAGenome) (r : Fin n → DNARead L) :
    (∑ a : DNA, mLetter S L a * Xbar r a) = Tbar S r := by
  unfold Tbar Xbar Tsum
  calc (∑ a : DNA, mLetter S L a *
        (1 / (n : ℝ) * ∑ i : Fin n, (readCount (r i) a : ℝ)))
      = ∑ a : DNA, (1 / (n : ℝ)) *
          (mLetter S L a * ∑ i : Fin n, (readCount (r i) a : ℝ)) := by
        apply Finset.sum_congr rfl
        intro a _; ring
    _ = (1 / (n : ℝ)) * ∑ a : DNA,
          (mLetter S L a * ∑ i : Fin n, (readCount (r i) a : ℝ)) := by
        rw [Finset.mul_sum]
    _ = (1 / (n : ℝ)) * ∑ a : DNA, ∑ i : Fin n,
          (mLetter S L a * (readCount (r i) a : ℝ)) := by
        simp_rw [Finset.mul_sum]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ a : DNA,
          (mLetter S L a * (readCount (r i) a : ℝ)) := by
        rw [Finset.sum_comm]

/-- `W` in terms of `Tbar`, the mean of `T`, and the squared errors of `Xbar`. -/
theorem Wstat_eq {L n : ℕ} (S : DNAGenome) (r : Fin n → DNARead L) :
    Wstat r = 2 * Tbar S r - meanT (L := L) S +
      ∑ a : DNA, (Xbar r a - mLetter S L a) ^ 2 := by
  unfold Wstat
  have hterm : ∀ a : DNA, (Xbar r a) ^ 2 =
      (mLetter S L a) ^ 2 + 2 * mLetter S L a * (Xbar r a - mLetter S L a) +
        (Xbar r a - mLetter S L a) ^ 2 := by
    intro a; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlin : (∑ a : DNA, 2 * mLetter S L a * (Xbar r a - mLetter S L a)) =
      2 * (Tbar S r - ∑ a : DNA, (mLetter S L a) ^ 2) := by
    rw [show (∑ a : DNA, 2 * mLetter S L a * (Xbar r a - mLetter S L a)) =
        2 * ∑ a : DNA, mLetter S L a * (Xbar r a - mLetter S L a) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _; ring]
    rw [show (∑ a : DNA, mLetter S L a * (Xbar r a - mLetter S L a)) =
        (∑ a : DNA, mLetter S L a * Xbar r a) - ∑ a : DNA, (mLetter S L a) ^ 2 by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring]
    rw [sum_mLetter_mul_Xbar]
  rw [hlin, meanT_eq]
  ring

/-- The average of `V` is the mean of `Z`. -/
theorem avg_Vstat {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Vstat r) = meanZ (L := L) S := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  unfold Vstat
  rw [avg_mul]
  have h : avg (noisy5Law S L) n (fun r => ∑ i : Fin n, Zsum (r i)) =
      (n : ℝ) * meanZ (L := L) S := by
    rw [avg_sum (noisy5Law S L) hp n Finset.univ (fun i r => Zsum (r i))]
    have hc : ∀ i : Fin n, avg (noisy5Law S L) n (fun r => Zsum (r i)) =
        meanZ (L := L) S := by
      intro i
      unfold meanZ
      exact avg_coord (noisy5Law S L) hp n i (fun y => Zsum y)
    simp_rw [hc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h]
  field_simp

/-- A second-moment bound for any function of an iid tuple. -/
theorem avg_sq_ge_sq_avg {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (f : (Fin n → W) → ℝ) :
    (avg p n f) ^ 2 ≤ avg p n (fun r => f r ^ 2) := by
  have hq : IsPmf (tupleLikelihood p n) :=
    ⟨fun r => tupleLikelihood_nonneg p n r hp.1, by rw [sum_tupleLikelihood, hp.2, one_pow]⟩
  have hcs := sum_pmf_sq_sub_sq (tupleLikelihood p n) hq f
  have hnn : 0 ≤ ∑ r : Fin n → W,
      tupleLikelihood p n r * (f r - ∑ r : Fin n → W, tupleLikelihood p n r * f r) ^ 2 :=
    Finset.sum_nonneg (fun r _ => mul_nonneg (hq.1 r) (sq_nonneg _))
  have h : (∑ r : Fin n → W, tupleLikelihood p n r * f r) ^ 2 ≤
      ∑ r : Fin n → W, tupleLikelihood p n r * f r ^ 2 := by
    nlinarith [hcs, hnn]
  simpa [avg] using h

/-- The average of `W` is at least the mean of `T`. -/
theorem avg_Wstat_ge_meanT {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) :
    meanT (L := L) S ≤ avg (noisy5Law S L) n (fun r => Wstat r) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  unfold Wstat
  rw [avg_sum (noisy5Law S L) hp n Finset.univ (fun a r => (Xbar r a) ^ 2)]
  rw [meanT_eq (L := L) S]
  apply Finset.sum_le_sum
  intro a _
  have hmean : avg (noisy5Law S L) n (fun r => Xbar r a) = mLetter S L a := by
    have hX : ∀ i : Fin n, avg (noisy5Law S L) n (fun r => (readCount (r i) a : ℝ)) =
        ∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) :=
      fun i => avg_coord (noisy5Law S L) hp n i (fun y => (readCount y a : ℝ))
    unfold Xbar
    rw [avg_mul, avg_sum (noisy5Law S L) hp n Finset.univ
      (fun i r => (readCount (r i) a : ℝ))]
    simp_rw [hX]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    have hexp : (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) = mLetter S L a :=
      expect_readCount_eq_mLetter S L a
    rw [hexp]
    field_simp
  rw [← hmean]
  exact avg_sq_ge_sq_avg (noisy5Law S L) hp n (fun r => Xbar r a)

/-- The second moment of the empirical letter frequency. -/
theorem avg_Xbar_sq {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) (a : DNA) :
    avg (noisy5Law S L) n (fun r => (Xbar r a) ^ 2) =
      (1 / (n : ℝ)) * (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) ^ 2) +
        (1 - 1 / (n : ℝ)) * (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) ^ 2 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set E2 : ℝ := ∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) ^ 2 with hE2
  set M2 : ℝ := (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) ^ 2 with hM2
  have hsq : ∀ r : Fin n → DNARead L, (Xbar r a) ^ 2 =
      (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((readCount (r i) a : ℝ) * (readCount (r j) a : ℝ)) := by
    intro r
    unfold Xbar
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [avg_mul]
  rw [avg_sum (noisy5Law S L) hp n Finset.univ
    (fun i r => ∑ j : Fin n, (readCount (r i) a : ℝ) * (readCount (r j) a : ℝ))]
  have hinner : ∀ i : Fin n,
      avg (noisy5Law S L) n
        (fun r => ∑ j : Fin n, (readCount (r i) a : ℝ) * (readCount (r j) a : ℝ)) =
      ∑ j : Fin n, (if i = j then E2 else M2) := by
    intro i
    rw [avg_sum (noisy5Law S L) hp n Finset.univ
      (fun j r => (readCount (r i) a : ℝ) * (readCount (r j) a : ℝ))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have heq : (fun r : Fin n → DNARead L =>
          (readCount (r i) a : ℝ) * (readCount (r i) a : ℝ)) =
          (fun r => ((readCount (r i) a : ℝ)) ^ 2) := by
        funext r; ring
      rw [heq]
      exact avg_coord (noisy5Law S L) hp n i (fun y => (readCount y a : ℝ) ^ 2)
    · rw [ite_eq_right hij]
      exact avg_pair (noisy5Law S L) hp n hij (fun y => (readCount y a : ℝ))
  simp_rw [hinner]
  have hpair : ∀ i : Fin n, (∑ j : Fin n, (if i = j then E2 else M2)) =
      E2 + ((n : ℝ) - 1) * M2 := by
    intro i
    have hsplit : ∀ j : Fin n, (if i = j then E2 else M2) =
        M2 + (if i = j then E2 - M2 else 0) := by
      intro j
      by_cases h : i = j <;> simp [h]
    calc (∑ j : Fin n, (if i = j then E2 else M2))
        = ∑ j : Fin n, (M2 + (if i = j then E2 - M2 else 0)) := by simp_rw [hsplit]
      _ = (∑ _j : Fin n, M2) + ∑ j : Fin n, (if i = j then E2 - M2 else 0) := by
          rw [Finset.sum_add_distrib]
      _ = (n : ℝ) * M2 + (E2 - M2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_ite_eq (Finset.univ) i (fun _ => E2 - M2)]
          simp
      _ = E2 + ((n : ℝ) - 1) * M2 := by ring
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The average of `W` is `sum_a m_a^2` plus the average letter variance. -/
theorem avg_Wstat {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) :
    avg (noisy5Law S L) n (fun r => Wstat r) =
      ∑ a : DNA, (mLetter S L a) ^ 2 +
        (1 / (n : ℝ)) * ∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  unfold Wstat
  rw [avg_sum (noisy5Law S L) hp n Finset.univ (fun a r => (Xbar r a) ^ 2)]
  have hper : ∀ a : DNA, avg (noisy5Law S L) n (fun r => (Xbar r a) ^ 2) =
      (mLetter S L a) ^ 2 + (1 / (n : ℝ)) *
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
    intro a
    rw [avg_Xbar_sq S hn a]
    have h1 : (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) ^ 2) =
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) +
          (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) ^ 2 := by
      rw [show varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) =
          (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ) ^ 2) -
            (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) ^ 2 from rfl]
      ring
    have h2 : (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) = mLetter S L a :=
      expect_readCount_eq_mLetter S L a
    rw [h1, h2]
    ring
  simp_rw [hper]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The deviation scale `t = 49L/900` of the variance-excess test. -/
noncomputable def tParam (L : ℕ) : ℝ := 49 * (L : ℝ) / 900

theorem Theta_eq (L : ℕ) : Theta L = 29 * (L : ℝ) / 300 + 2 * tParam L := by
  unfold Theta tParam
  ring

/-- At `h = L`, exceeding `Theta` forces one of the two Bernstein events. -/
theorem Ustat_gt_imp {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    {r : Fin n → DNARead L} (hU : Theta L < Ustat r) :
    (3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ∨
      (3 * tParam L / 4 <
        -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
    linarith
  have ht : 0 < tParam L := by unfold tParam; positivity
  have hcoef : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn0 hn1
  have hn8 : (8 : ℝ) ≤ n := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith)
    have h8big : (8 : ℝ) ≤ (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ 29 := by norm_num
      have h1 : (8 : ℝ) ≤ (2 : ℝ) ^ 29 * L := by
        calc (8 : ℝ) ≤ (2 : ℝ) ^ 29 := hpow
          _ = (2 : ℝ) ^ 29 * 1 := by ring
          _ ≤ (2 : ℝ) ^ 29 * L := by gcongr
      have h2 : (1 : ℝ) ≤ (u : ℝ) + Real.log (L : ℝ) := by linarith
      calc (8 : ℝ) = (8 : ℝ) * 1 := by ring
        _ ≤ ((2 : ℝ) ^ 29 * L) * ((u : ℝ) + Real.log (L : ℝ)) := by
            exact mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith [hnth]
  have hUVW := avg_Vstat_sub_Wstat S hSL hn
  have hZ : avg (noisy5Law S L) n (fun r => Vstat r) = meanZ (L := L) S := avg_Vstat S hn
  have hT : avg (noisy5Law S L) n (fun r => Tbar S r) = meanT (L := L) S := avg_Tbar S hn
  have hstep : (Vstat r - Wstat r) -
      (avg (noisy5Law S L) n (fun r => Vstat r) -
        avg (noisy5Law S L) n (fun r => Wstat r)) >
      2 * tParam L * ((n : ℝ) - 1) / (n : ℝ) := by
    have h1 := hU
    rw [Ustat_eq r hn, Theta_eq] at h1
    have hbase : ((n : ℝ) / ((n : ℝ) - 1)) *
        (avg (noisy5Law S L) n (fun r => Vstat r) -
          avg (noisy5Law S L) n (fun r => Wstat r)) = 29 * (L : ℝ) / 300 := by
      rw [hUVW]
      field_simp
    have h2 : ((n : ℝ) / ((n : ℝ) - 1)) * (Vstat r - Wstat r) >
        ((n : ℝ) / ((n : ℝ) - 1)) *
          (avg (noisy5Law S L) n (fun r => Vstat r) -
            avg (noisy5Law S L) n (fun r => Wstat r)) + 2 * tParam L := by
      rw [hbase]
      linarith
    have h2' : ((n : ℝ) / ((n : ℝ) - 1)) *
        ((Vstat r - Wstat r) -
          (avg (noisy5Law S L) n (fun r => Vstat r) -
            avg (noisy5Law S L) n (fun r => Wstat r))) > 2 * tParam L := by
      have he : ((n : ℝ) / ((n : ℝ) - 1)) *
          ((Vstat r - Wstat r) -
            (avg (noisy5Law S L) n (fun r => Vstat r) -
              avg (noisy5Law S L) n (fun r => Wstat r))) =
          ((n : ℝ) / ((n : ℝ) - 1)) * (Vstat r - Wstat r) -
            ((n : ℝ) / ((n : ℝ) - 1)) *
              (avg (noisy5Law S L) n (fun r => Vstat r) -
                avg (noisy5Law S L) n (fun r => Wstat r)) := by ring
      rw [he]
      linarith
    have h3 : 2 * tParam L / ((n : ℝ) / ((n : ℝ) - 1)) <
        (Vstat r - Wstat r) -
          (avg (noisy5Law S L) n (fun r => Vstat r) -
            avg (noisy5Law S L) n (fun r => Wstat r)) := by
      rw [div_lt_iff₀ hcoef]
      linarith
    have h4 : 2 * tParam L / ((n : ℝ) / ((n : ℝ) - 1)) =
        2 * tParam L * ((n : ℝ) - 1) / (n : ℝ) := by
      field_simp
    linarith [h3, h4]
  have hWavg : avg (noisy5Law S L) n (fun r => Wstat r) =
      ∑ a : DNA, (mLetter S L a) ^ 2 +
        (1 / (n : ℝ)) * ∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) :=
    avg_Wstat S hn
  have hSV : (1 / (n : ℝ)) *
      ∑ a : DNA, varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) =
      29 * (L : ℝ) / (300 * (n : ℝ)) := by
    rw [sum_varNoisy_self S hSL]
    field_simp
  have hE : 0 ≤ ∑ a : DNA, (Xbar r a - mLetter S L a) ^ 2 :=
    Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hkey : 3 * tParam L / 2 <
      2 * tParam L * ((n : ℝ) - 1) / (n : ℝ) - 29 * (L : ℝ) / (300 * (n : ℝ)) := by
    unfold tParam
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    field_simp
    nlinarith [hn8, hL0]
  have hAB : (Vstat r - meanZ (L := L) S) +
      (-(2 * (Tbar S r - meanT (L := L) S))) > 3 * tParam L / 2 := by
    have hWle : Wstat r - avg (noisy5Law S L) n (fun r => Wstat r) =
        2 * (Tbar S r - meanT (L := L) S) +
          ∑ a : DNA, (Xbar r a - mLetter S L a) ^ 2 -
            29 * (L : ℝ) / (300 * (n : ℝ)) := by
      rw [Wstat_eq S r, hWavg, hSV, meanT_eq]
      ring
    have hA : Vstat r - meanZ (L := L) S -
        (Wstat r - avg (noisy5Law S L) n (fun r => Wstat r)) >
        2 * tParam L * ((n : ℝ) - 1) / (n : ℝ) := by
      have h := hstep
      rw [hZ] at h
      linarith
    have heq : Vstat r - meanZ (L := L) S +
        (-(2 * (Tbar S r - meanT (L := L) S))) =
        (Vstat r - meanZ (L := L) S -
          (Wstat r - avg (noisy5Law S L) n (fun r => Wstat r))) +
          (∑ a : DNA, (Xbar r a - mLetter S L a) ^ 2) -
            29 * (L : ℝ) / (300 * (n : ℝ)) := by
      rw [hWle]
      ring
    rw [heq]
    linarith [hA, hE, hkey]
  by_cases hA : 3 * tParam L / 4 < Vstat r - meanZ (L := L) S
  · exact Or.inl hA
  · right
    have hTsum : (∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) =
        (n : ℝ) * (Tbar S r - meanT (L := L) S) := by
      rw [Finset.sum_sub_distrib]
      have hsum : (∑ i : Fin n, Tsum S (r i)) = (n : ℝ) * Tbar S r := by
        unfold Tbar
        field_simp
      rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hconv : -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S) =
        -(2 * (Tbar S r - meanT (L := L) S)) := by
      rw [hTsum]
      field_simp
    rw [hconv]
    by_contra hB
    have hB2 : -(2 * (Tbar S r - meanT (L := L) S)) ≤ 3 * tParam L / 4 := not_lt.mp hB
    linarith

/-! ## Bounds for the two statistics -/

theorem Zsum_nonneg {L : ℕ} (r : DNARead L) : 0 ≤ Zsum r :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem Zsum_le {L : ℕ} (r : DNARead L) : Zsum r ≤ (L : ℝ) ^ 2 := by
  unfold Zsum
  calc (∑ a : DNA, (readCount r a : ℝ) ^ 2) ≤ ∑ a : DNA, (L : ℝ) * (readCount r a : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have h := readCount_le r a
        have h0 : (0 : ℝ) ≤ (readCount r a : ℝ) := Nat.cast_nonneg _
        have h1 : (readCount r a : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
        calc (readCount r a : ℝ) ^ 2 = (readCount r a : ℝ) * (readCount r a : ℝ) := sq _
          _ ≤ (readCount r a : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left h1 h0
          _ = (L : ℝ) * (readCount r a : ℝ) := by ring
    _ = (L : ℝ) * ∑ a : DNA, (readCount r a : ℝ) := by rw [Finset.mul_sum]
    _ = (L : ℝ) * (L : ℝ) := by
        rw [show (∑ a : DNA, (readCount r a : ℝ)) = (L : ℝ) by
          exact_mod_cast readCount_sum r]
    _ = (L : ℝ) ^ 2 := by ring

theorem Tsum_nonneg (S : DNAGenome) {L : ℕ} (r : DNARead L) : 0 ≤ Tsum S r :=
  Finset.sum_nonneg (fun a _ =>
    mul_nonneg (mLetter_nonneg S L a) (Nat.cast_nonneg _))

theorem Tsum_le (S : DNAGenome) {L : ℕ} (r : DNARead L) : Tsum S r ≤ (L : ℝ) ^ 2 := by
  unfold Tsum
  calc (∑ a : DNA, mLetter S L a * (readCount r a : ℝ)) ≤
        ∑ a : DNA, (L : ℝ) * (readCount r a : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_right (mLetter_le S L a) (Nat.cast_nonneg _)
    _ = (L : ℝ) * ∑ a : DNA, (readCount r a : ℝ) := by rw [Finset.mul_sum]
    _ = (L : ℝ) * (L : ℝ) := by
        rw [show (∑ a : DNA, (readCount r a : ℝ)) = (L : ℝ) by
          exact_mod_cast readCount_sum r]
    _ = (L : ℝ) ^ 2 := by ring

theorem meanZ_nonneg {L : ℕ} (S : DNAGenome) : 0 ≤ meanZ (L := L) S := by
  unfold meanZ
  exact Finset.sum_nonneg (fun y _ =>
    mul_nonneg ((noisy5Law_isPmf S L).1 y) (Zsum_nonneg y))

theorem meanZ_le {L : ℕ} (S : DNAGenome) : meanZ (L := L) S ≤ (L : ℝ) ^ 2 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  unfold meanZ
  calc (∑ y : DNARead L, noisy5Law S L y * Zsum y) ≤
        ∑ y : DNARead L, noisy5Law S L y * (L : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (Zsum_le y) (hp.1 y)
    _ = (L : ℝ) ^ 2 := by rw [← Finset.sum_mul, hp.2, one_mul]

theorem meanT_nonneg {L : ℕ} (S : DNAGenome) : 0 ≤ meanT (L := L) S := by
  unfold meanT
  exact Finset.sum_nonneg (fun y _ =>
    mul_nonneg ((noisy5Law_isPmf S L).1 y) (Tsum_nonneg S y))

theorem meanT_le {L : ℕ} (S : DNAGenome) : meanT (L := L) S ≤ (L : ℝ) ^ 2 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  unfold meanT
  calc (∑ y : DNARead L, noisy5Law S L y * Tsum S y) ≤
        ∑ y : DNARead L, noisy5Law S L y * (L : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (Tsum_le S y) (hp.1 y)
    _ = (L : ℝ) ^ 2 := by rw [← Finset.sum_mul, hp.2, one_mul]

/-- The sum of centred `T` terms is `n` times the centred `Tbar`. -/
theorem sum_Tsum_sub_meanT (S : DNAGenome) {L n : ℕ} (r : Fin n → DNARead L)
    (hn : 2 ≤ n) :
    (∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) =
      (n : ℝ) * (Tbar S r - meanT (L := L) S) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n, Tsum S (r i)) = (n : ℝ) * Tbar S r := by
    unfold Tbar
    field_simp
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `(1/2)^k` as an exponential. -/
theorem half_pow_eq_exp (k : ℕ) :
    (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) := by
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The exponential of the Bernstein exponent is at most `(1/2)^(u+3)` at
the accept-side sample threshold. -/
theorem exp_neg_le_half_pow {A : ℝ} {n L u : ℕ} (hL : 2 ≤ L) (hA0 : 0 ≤ A)
    (hA : 2 ≤ (2 : ℝ) ^ 29 * A) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) * A / (L : ℝ)) ≤ (1 / 2 : ℝ) ^ (u + 3) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlog0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hstep1 : (2 : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤
      (2 : ℝ) ^ 29 * ((u : ℝ) + Real.log (L : ℝ)) * A := by
    have h1 : (2 : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤
        ((2 : ℝ) ^ 29 * A) * ((u : ℝ) + Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hA (by linarith)
    linarith
  have hstep2 : (2 : ℝ) ^ 29 * ((u : ℝ) + Real.log (L : ℝ)) * A ≤
      (n : ℝ) * A / (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hnth hA0
    have h2 := div_le_div_of_nonneg_right h1 hL0.le
    calc (2 : ℝ) ^ 29 * ((u : ℝ) + Real.log (L : ℝ)) * A
        = ((2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) * A / (L : ℝ) := by
          field_simp
      _ ≤ (n : ℝ) * A / (L : ℝ) := h2
  have hstep3 : ((u : ℝ) + 3) * Real.log 2 ≤ 2 * ((u : ℝ) + Real.log (L : ℝ)) := by
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h23 : ((u : ℝ) + 3) * Real.log 2 ≤ ((u : ℝ) + 3) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have h4 : ((u : ℝ) + 3) * (7 / 10) ≤ 2 * ((u : ℝ) + Real.log (L : ℝ)) := by
      nlinarith [hlog0, hu3]
    linarith
  have hfin : ((u : ℝ) + 3) * Real.log 2 ≤ (n : ℝ) * A / (L : ℝ) :=
    le_trans hstep3 (le_trans hstep1 hstep2)
  calc Real.exp (-(n : ℝ) * A / (L : ℝ))
      = Real.exp (-((n : ℝ) * A / (L : ℝ))) := by ring_nf
    _ ≤ Real.exp (-(((u : ℝ) + 3) * Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = (1 / 2 : ℝ) ^ (u + 3) := by
        rw [half_pow_eq_exp]
        congr 1
        rw [Nat.cast_add]
        ring

/-- The finite event probability does not depend on the `DecidablePred`
instance (all such instances are equal). -/
theorem eventProb_congr_dec {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (E : (Fin n → W) → Prop) (d1 d2 : DecidablePred E) :
    @eventProb W _ p n E d1 = @eventProb W _ p n E d2 := by
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : E r <;> simp [h]

/-- Lemma VE item 4: at `h = L` the variance-excess conjunct exceeds
`Theta` with probability at most `2^{-(u+2)}`. -/
theorem U_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r) ≤ (1 / 2 : ℝ) ^ (u + 2) := by
  classical
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have ht : 0 < tParam L := by unfold tParam; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- monotone reduction to the two events
  have hmono : eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r) ≤
      eventProb (noisy5Law S L) n (fun r =>
        (3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ∨
        (3 * tParam L / 4 <
          -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S))) := by
    have h1 := AssemblyP1.DirectSpectrumRecovery.eventProb_mono (noisy5Law S L) hp n
      (fun r : Fin n → DNARead L => Theta L < Ustat r)
      (fun r : Fin n → DNARead L =>
        (3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ∨
        (3 * tParam L / 4 <
          -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)))
      (fun r h => Ustat_gt_imp S hSL hL hn hu hnth h)
    convert h1 using 1
    all_goals exact eventProb_congr_dec (noisy5Law S L) n _ _ _
  have hunion := AssemblyP1.DirectSpectrumRecovery.eventProb_or_le (noisy5Law S L) hp n
    (fun r => 3 * tParam L / 4 < Vstat r - meanZ (L := L) S)
    (fun r => 3 * tParam L / 4 <
      -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S))
  -- first Bernstein event
  have hY1 : ∀ y : DNARead L, |Zsum y - meanZ (L := L) S| ≤ (L : ℝ) ^ 2 := by
    intro y
    have h1 := Zsum_nonneg y
    have h2 := Zsum_le y
    have h3 := meanZ_nonneg (L := L) S
    have h4 := meanZ_le (L := L) S
    rw [abs_le]
    constructor <;> linarith
  have hmean1 : (∑ y : DNARead L, noisy5Law S L y * (Zsum y - meanZ (L := L) S)) = 0 := by
    unfold meanZ
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, sub_self]
  have hvar1 : (∑ y : DNARead L, noisy5Law S L y * (Zsum y - meanZ (L := L) S) ^ 2) ≤
      4 * (L : ℝ) ^ 3 := var_noisy_Zsum_le S hSL
  have hbern1 := AssemblyP1.Noisy5BLTail.bernstein_one_sided (noisy5Law S L)
    (fun y : DNARead L => Zsum y - meanZ (L := L) S) hp hmean1 ((L : ℝ) ^ 2) (4 * (L : ℝ) ^ 3)
    (by positivity) hY1 hvar1 n (3 * tParam L / 4) (by positivity)
  have hsum1 : ∀ r : Fin n → DNARead L,
      (∑ i : Fin n, (Zsum (r i) - meanZ (L := L) S)) =
        (n : ℝ) * (Vstat r - meanZ (L := L) S) := by
    intro r
    rw [Finset.sum_sub_distrib]
    unfold Vstat
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmono1 : eventProb (noisy5Law S L) n
      (fun r => 3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ≤
      eventProb (noisy5Law S L) n
        (fun r => (n : ℝ) * (3 * tParam L / 4) ≤
          ∑ i : Fin n, (Zsum (r i) - meanZ (L := L) S)) := by
    have h1 := AssemblyP1.DirectSpectrumRecovery.eventProb_mono (noisy5Law S L) hp n
      (fun r : Fin n → DNARead L => 3 * tParam L / 4 < Vstat r - meanZ (L := L) S)
      (fun r : Fin n → DNARead L => (n : ℝ) * (3 * tParam L / 4) ≤
        ∑ i : Fin n, (Zsum (r i) - meanZ (L := L) S))
      (fun r h => by
        rw [hsum1 r]
        exact mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity))
    exact h1
  have hexp1 : Real.exp (-(n : ℝ) * (3 * tParam L / 4) ^ 2 /
      (2 * (4 * (L : ℝ) ^ 3) + 2 * ((L : ℝ) ^ 2) * (3 * tParam L / 4) / 3)) ≤
      (1 / 2 : ℝ) ^ (u + 3) := by
    have hA0 : (0 : ℝ) ≤ 2401 / (1440000 * (8 + 49 / 1800)) := by norm_num
    have hA : (2 : ℝ) ≤ (2 : ℝ) ^ 29 * (2401 / (1440000 * (8 + 49 / 1800))) := by norm_num
    have heq : -(n : ℝ) * (3 * tParam L / 4) ^ 2 /
        (2 * (4 * (L : ℝ) ^ 3) + 2 * ((L : ℝ) ^ 2) * (3 * tParam L / 4) / 3) =
        -(n : ℝ) * (2401 / (1440000 * (8 + 49 / 1800))) / (L : ℝ) := by
      unfold tParam
      field_simp
      ring
    rw [heq]
    exact exp_neg_le_half_pow hL hA0 hA hu hnth
  have hE1 : eventProb (noisy5Law S L) n
      (fun r => 3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ≤
      (1 / 2 : ℝ) ^ (u + 3) :=
    le_trans hmono1 (le_trans hbern1 hexp1)
  -- second Bernstein event
  have hY2 : ∀ y : DNARead L, |-(Tsum S y - meanT (L := L) S)| ≤ (L : ℝ) ^ 2 := by
    intro y
    have h1 := Tsum_nonneg S y
    have h2 := Tsum_le S y
    have h3 := meanT_nonneg (L := L) S
    have h4 := meanT_le (L := L) S
    rw [abs_neg, abs_le]
    constructor <;> linarith
  have hmean2 : (∑ y : DNARead L, noisy5Law S L y * -(Tsum S y - meanT (L := L) S)) = 0 := by
    rw [show (∑ y : DNARead L, noisy5Law S L y * -(Tsum S y - meanT (L := L) S)) =
        -(∑ y : DNARead L, noisy5Law S L y * (Tsum S y - meanT (L := L) S)) by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _; ring]
    rw [neg_eq_zero]
    unfold meanT
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, sub_self]
  have hvar2 : (∑ y : DNARead L, noisy5Law S L y * (-(Tsum S y - meanT (L := L) S)) ^ 2) ≤
      (L : ℝ) ^ 3 / 4 := by
    have hsq : ∀ y : DNARead L, (-(Tsum S y - meanT (L := L) S)) ^ 2 =
        (Tsum S y - meanT (L := L) S) ^ 2 := by
      intro y; ring
    simp_rw [hsq]
    exact var_noisy_Tsum_le S hSL
  have hbern2 := AssemblyP1.Noisy5BLTail.bernstein_one_sided (noisy5Law S L)
    (fun y : DNARead L => -(Tsum S y - meanT (L := L) S)) hp hmean2 ((L : ℝ) ^ 2) ((L : ℝ) ^ 3 / 4)
    (by positivity) hY2 hvar2 n (3 * tParam L / 8) (by positivity)
  have hmono2 : eventProb (noisy5Law S L) n
      (fun r => 3 * tParam L / 4 <
        -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) ≤
      eventProb (noisy5Law S L) n
        (fun r => (n : ℝ) * (3 * tParam L / 8) ≤
          ∑ i : Fin n, (-(Tsum S (r i) - meanT (L := L) S))) := by
    have h1 := AssemblyP1.DirectSpectrumRecovery.eventProb_mono (noisy5Law S L) hp n
      (fun r : Fin n → DNARead L => 3 * tParam L / 4 <
        -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S))
      (fun r : Fin n → DNARead L => (n : ℝ) * (3 * tParam L / 8) ≤
        ∑ i : Fin n, (-(Tsum S (r i) - meanT (L := L) S)))
      (fun r h => by
        have hT := sum_Tsum_sub_meanT (L := L) S r hn
        have h' : 3 * tParam L / 4 <
            -(2 / (n : ℝ)) * ((n : ℝ) * (Tbar S r - meanT (L := L) S)) := by
          rw [← hT]
          exact h
        have hsimp : -(2 / (n : ℝ)) * ((n : ℝ) * (Tbar S r - meanT (L := L) S)) =
            -2 * (Tbar S r - meanT (L := L) S) := by
          field_simp
        rw [hsimp] at h'
        have hmul := mul_lt_mul_of_pos_left h' (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
        have hgoal : ((n : ℝ) * (3 * tParam L / 8)) ≤
            ∑ i : Fin n, (-(Tsum S (r i) - meanT (L := L) S)) := by
          rw [show (∑ i : Fin n, (-(Tsum S (r i) - meanT (L := L) S))) =
              -((n : ℝ) * (Tbar S r - meanT (L := L) S)) by
            rw [Finset.sum_neg_distrib, hT]]
          nlinarith [hmul]
        exact hgoal)
    exact h1
  have hexp2 : Real.exp (-(n : ℝ) * (3 * tParam L / 8) ^ 2 /
      (2 * ((L : ℝ) ^ 3 / 4) + 2 * ((L : ℝ) ^ 2) * (3 * tParam L / 8) / 3)) ≤
      (1 / 2 : ℝ) ^ (u + 3) := by
    have hA0 : (0 : ℝ) ≤ 2401 / (5760000 * (1 / 2 + 49 / 3600)) := by norm_num
    have hA : (2 : ℝ) ≤ (2 : ℝ) ^ 29 * (2401 / (5760000 * (1 / 2 + 49 / 3600))) := by norm_num
    have heq : -(n : ℝ) * (3 * tParam L / 8) ^ 2 /
        (2 * ((L : ℝ) ^ 3 / 4) + 2 * ((L : ℝ) ^ 2) * (3 * tParam L / 8) / 3) =
        -(n : ℝ) * (2401 / (5760000 * (1 / 2 + 49 / 3600))) / (L : ℝ) := by
      unfold tParam
      field_simp
      ring
    rw [heq]
    exact exp_neg_le_half_pow hL hA0 hA hu hnth
  have hE2 : eventProb (noisy5Law S L) n
      (fun r => 3 * tParam L / 4 <
        -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) ≤
      (1 / 2 : ℝ) ^ (u + 3) :=
    le_trans hmono2 (le_trans hbern2 hexp2)
  calc eventProb (noisy5Law S L) n (fun r => Theta L < Ustat r)
      ≤ eventProb (noisy5Law S L) n (fun r =>
          (3 * tParam L / 4 < Vstat r - meanZ (L := L) S) ∨
          (3 * tParam L / 4 <
            -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S))) := hmono
    _ ≤ eventProb (noisy5Law S L) n
          (fun r => 3 * tParam L / 4 < Vstat r - meanZ (L := L) S) +
        eventProb (noisy5Law S L) n
          (fun r => 3 * tParam L / 4 <
            -(2 / (n : ℝ)) * ∑ i : Fin n, (Tsum S (r i) - meanT (L := L) S)) := hunion
    _ ≤ (1 / 2 : ℝ) ^ (u + 3) + (1 / 2 : ℝ) ^ (u + 3) := add_le_add hE1 hE2
    _ = (1 / 2 : ℝ) ^ (u + 2) := by
        rw [show u + 3 = (u + 2) + 1 by omega, pow_succ]
        ring

/-- The accept side of the variance-excess decision at `h = L`: the `U'`
conjunct accepts with probability at least `1 - 2^{-u}`. -/
theorem U_accept_correct {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    1 - (1 / 2 : ℝ) ^ u ≤ eventProb (noisy5Law S L) n (fun r => Ustat r ≤ Theta L) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have htail := U_tail S hSL hL hn hu hnth
  have hcompl := eventProb_compl (noisy5Law S L) hp n (fun r => Theta L < Ustat r)
  simp only [not_lt] at hcompl
  have hle : (1 / 2 : ℝ) ^ (u + 2) ≤ (1 / 2 : ℝ) ^ u := by
    rw [show u + 2 = u + 2 by omega, pow_add]
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ u := by positivity
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ 1 := by norm_num
    nlinarith
  linarith

/-- The cyclic shift of a start by `d`. -/
def cshift {h : ℕ} (hh : 0 < h) (t : Fin h) (d : ℕ) : Fin h :=
  ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩

theorem cshift_zero {h : ℕ} (hh : 0 < h) (t : Fin h) : cshift hh t 0 = t := by
  ext
  simp [cshift, Nat.mod_eq_of_lt t.isLt]

theorem cshift_add {h : ℕ} (hh : 0 < h) (t : Fin h) (d e : ℕ) :
    cshift hh (cshift hh t d) e = cshift hh t (d + e) := by
  ext
  simp only [cshift, Fin.val_mk]
  rw [Nat.mod_add_mod (t.val + d) h e, Nat.add_assoc]

theorem cshift_val_mod {h : ℕ} (hh : 0 < h) (t : Fin h) (d : ℕ) :
    (cshift hh t d).val = (t.val + d) % h := rfl

/-- Summing over a cyclic shift of `Fin h` does not change a real-valued sum. -/
theorem sum_cshift {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (d : ℕ) :
    (∑ t : Fin h, f (cshift hh t d)) = ∑ t : Fin h, f t := by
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
  calc (∑ t : Fin h, f (cshift hh t d))
      = ∑ t : Fin h,
          f ((@ZMod.finEquiv h hne).symm ((@ZMod.finEquiv h hne t) + (d : ZMod h))) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← hshift]
        simp [cshift]
    _ = ∑ z : ZMod h, f ((@ZMod.finEquiv h hne).symm (z + (d : ZMod h))) := by
        exact Equiv.sum_comp (@ZMod.finEquiv h hne).toEquiv
          (fun z => f ((@ZMod.finEquiv h hne).symm (z + (d : ZMod h))))
    _ = ∑ z : ZMod h, f ((@ZMod.finEquiv h hne).symm z) := by
        exact Equiv.sum_comp (Equiv.addRight (d : ZMod h))
          (fun z => f ((@ZMod.finEquiv h hne).symm z))
    _ = ∑ t : Fin h, f t := by
        exact (Equiv.sum_comp (@ZMod.finEquiv h hne).toEquiv
          (fun z => f ((@ZMod.finEquiv h hne).symm z))).symm.trans (by simp)

/-- The lag sum `∑_t f(t+d) f(t)` on the cycle. -/
noncomputable def lagSum {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (d : ℕ) : ℝ :=
  ∑ t : Fin h, f t * f (cshift hh t d)

theorem lagSum_eq_shift_mul {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (d : ℕ) :
    lagSum hh f d = ∑ t : Fin h, f (cshift hh t d) * f t := by
  unfold lagSum
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

/-- Arithmetic step for the sliding-window identity. -/
theorem arith_Ico (g : ℕ → ℝ) (L : ℕ) :
    (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * g d) +
        (∑ d ∈ Finset.Ico 1 (L + 1), g d) =
      ∑ d ∈ Finset.Ico 1 (L + 1), (((L + 1) - d : ℕ) : ℝ) * g d := by
  cases L with
  | zero => simp
  | succ M =>
    rw [Finset.sum_Ico_succ_top (show 1 ≤ M + 1 by omega) (fun d => g d),
      Finset.sum_Ico_succ_top (show 1 ≤ M + 1 by omega)
        (fun d => ((((M + 1) + 1) - d : ℕ) : ℝ) * g d)]
    have hC : (∑ d ∈ Finset.Ico 1 (M + 1), ((((M + 1) + 1) - d : ℕ) : ℝ) * g d) =
        (∑ d ∈ Finset.Ico 1 (M + 1), (((M + 1) - d : ℕ) : ℝ) * g d) +
          ∑ d ∈ Finset.Ico 1 (M + 1), g d := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : d ≤ M := by
        simp only [Finset.mem_Ico] at hd
        omega
      have hcast : ((((M + 1) + 1) - d : ℕ) : ℝ) = (((M + 1) - d : ℕ) : ℝ) + 1 := by
        have : (M + 1) + 1 - d = (M + 1 - d) + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hcast, add_mul, one_mul]
    rw [hC]
    have hlast : ((((M + 1) + 1) - (M + 1) : ℕ) : ℝ) = 1 := by norm_num
    rw [hlast]
    ring

/-- Sliding-window second moment identity: for a function on the cycle,
`∑_t (∑_{i<L} f(t+i))^2 = L ∑ f^2 + 2 ∑_{d=1}^{L-1} (L-d) ∑_t f(t+d) f(t)`. -/
theorem sum_sliding_sq {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (L : ℕ) :
    (∑ t : Fin h, (∑ i : Fin L, f (cshift hh t i)) ^ 2) =
      (L : ℝ) * (∑ t : Fin h, f t ^ 2) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSum hh f d := by
  induction L with
  | zero => simp [lagSum]
  | succ L ih =>
    have hstep : ∀ t : Fin h, (∑ i : Fin (L + 1), f (cshift hh t i)) =
        (∑ i : Fin L, f (cshift hh t i)) + f (cshift hh t L) := by
      intro t
      rw [Fin.sum_univ_castSucc]
      rfl
    have hcross : (∑ t : Fin h,
        (∑ i : Fin L, f (cshift hh t i)) * f (cshift hh t L)) =
        ∑ d ∈ Finset.Ico 1 (L + 1), lagSum hh f d := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin L,
          (∑ t : Fin h, f (cshift hh t i) * f (cshift hh t L)) =
            lagSum hh f (L - i.val) := by
        intro i
        have hi : i.val ≤ L := Nat.le_of_lt i.isLt
        have hshift : ∀ t : Fin h, f (cshift hh t i) * f (cshift hh t L) =
            (fun s : Fin h => f s * f (cshift hh s (L - i.val))) (cshift hh t i) := by
          intro t
          simp only
          rw [cshift_add hh t i (L - i.val)]
          have hsub : i.val + (L - i.val) = L := by omega
          rw [hsub]
        simp_rw [hshift]
        rw [sum_cshift hh (fun s => f s * f (cshift hh s (L - i.val))) i.val]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => hinner i)]
      rw [Fin.sum_univ_eq_sum_range (fun i => lagSum hh f (L - i)) L]
      have hrefl := Finset.sum_range_reflect (fun j => lagSum hh f (j + 1)) L
      have hleft : (∑ j ∈ Finset.range L, lagSum hh f (L - j)) =
          ∑ j ∈ Finset.range L, lagSum hh f ((L - 1 - j) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have : L - 1 - j + 1 = L - j := by
          simp only [Finset.mem_range] at hj
          omega
        rw [this]
      rw [hleft, hrefl]
      rw [Finset.sum_Ico_eq_sum_range (fun d => lagSum hh f d) 1 (L + 1)]
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.add_comm]
    have hsq : (∑ t : Fin h, f (cshift hh t L) ^ 2) = ∑ t : Fin h, f t ^ 2 :=
      sum_cshift hh (fun t => f t ^ 2) L
    simp_rw [hstep, add_sq, Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    rw [ih, hcross, hsq]
    push_cast
    have harith := arith_Ico (fun d => lagSum hh f d) L
    nlinarith [harith]

/-! ## The structural form of `D` (Proposition 1.3) -/

/-- The lag-`d` self-correlation of letter `a`: `r_d(a)`. -/
noncomputable def lagSelf (S : DNAGenome) (d : ℕ) (a : DNA) : ℝ :=
  lagGenome S d a a - genomeFreq S a ^ 2

/-- A Boolean sum as a real cardinality. -/
theorem sum_boole {h : ℕ} (p : Fin h → Prop) [DecidablePred p] :
    (∑ t : Fin h, (if p t then (1 : ℝ) else 0)) =
      ((Finset.univ.filter p).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The letter count of a window is the sum of the letter indicators. -/
theorem readCount_window_eq_sum (S : DNAGenome) (L : ℕ) (t : Fin S.len) (a : DNA) :
    (readCount (S.window L t) a : ℝ) =
      ∑ i : Fin L, (if S.sym (cshift S.len_pos t i) = a then (1 : ℝ) else 0) := by
  unfold readCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- The total letter indicator sum is `h p_a`. -/
theorem sum_letterInd (S : DNAGenome) (a : DNA) :
    (∑ t : Fin S.len, (if S.sym t = a then (1 : ℝ) else 0)) =
      (S.len : ℝ) * genomeFreq S a := by
  rw [sum_boole]
  have hcard : ((Finset.univ.filter (fun t : Fin S.len => S.sym t = a)).card : ℝ) =
      (genomeCount S a : ℝ) := rfl
  rw [hcard]
  unfold genomeFreq
  have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
  field_simp

/-- The lagged indicator sum is `h` times the genome lag correlation. -/
theorem sum_letterInd_lag (S : DNAGenome) (d : ℕ) (a : DNA) :
    (∑ t : Fin S.len, (if S.sym t = a then (1 : ℝ) else 0) *
        (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0)) =
      (S.len : ℝ) * lagGenome S d a a := by
  have hprod : ∀ t : Fin S.len,
      (if S.sym t = a then (1 : ℝ) else 0) *
          (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) =
        (if S.sym t = a ∧ S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) := by
    intro t
    by_cases h1 : S.sym t = a <;> by_cases h2 : S.sym (cshift S.len_pos t d) = a <;>
      simp [h1, h2]
  simp_rw [hprod]
  rw [sum_boole]
  unfold lagGenome
  have hcard : (Finset.univ.filter (fun t : Fin S.len =>
      S.sym t = a ∧ S.sym (cshift S.len_pos t d) = a)).card =
      (Finset.univ.filter (fun i : Fin S.len =>
        S.sym i = a ∧ S.sym (cycIdx S.len S.len_pos (i.val + d)) = a)).card := rfl
  rw [hcard]
  have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
  field_simp

/-- At lag zero the self-correlation is `p_a (1 - p_a)`. -/
theorem lagSelf_zero (S : DNAGenome) (a : DNA) :
    lagSelf S 0 a = genomeFreq S a * (1 - genomeFreq S a) := by
  unfold lagSelf
  have h0 : lagGenome S 0 a a = genomeFreq S a := by
    unfold lagGenome genomeFreq genomeCount
    have hcyc : ∀ i : Fin S.len, cycIdx S.len S.len_pos (i.val + 0) = i := by
      intro i
      ext
      simp [cycIdx, Nat.mod_eq_of_lt i.isLt]
    rw [show (Finset.univ.filter (fun i : Fin S.len =>
        S.sym i = a ∧ S.sym (cycIdx S.len S.len_pos (i.val + 0)) = a)) =
        (Finset.univ.filter (fun i : Fin S.len => S.sym i = a)) from by
      apply Finset.filter_congr
      intro i _
      rw [hcyc i]
      simp]
  rw [h0]
  ring

/-- The centered form of `r_d(a)`. -/
theorem lagSelf_eq_centered (S : DNAGenome) (d : ℕ) (a : DNA) :
    lagSelf S d a = (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
      ((if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) - genomeFreq S a) *
      ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) := by
  have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
  have hshift : (∑ t : Fin S.len,
      (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0)) =
      ∑ t : Fin S.len, (if S.sym t = a then (1 : ℝ) else 0) :=
    sum_cshift S.len_pos (fun t => if S.sym t = a then (1 : ℝ) else 0) d
  have hexp : (∑ t : Fin S.len,
      ((if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) - genomeFreq S a) *
      ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a)) =
      (∑ t : Fin S.len, (if S.sym t = a then (1 : ℝ) else 0) *
        (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0)) -
      (S.len : ℝ) * genomeFreq S a ^ 2 := by
    have : ∀ t : Fin S.len,
        ((if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) - genomeFreq S a) *
        ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) =
        (if S.sym t = a then (1 : ℝ) else 0) *
          (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) -
        genomeFreq S a * (if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) -
        genomeFreq S a * (if S.sym t = a then (1 : ℝ) else 0) + genomeFreq S a ^ 2 := by
      intro t; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hshift, sum_letterInd]
    ring
  rw [hexp, sum_letterInd_lag]
  unfold lagSelf
  field_simp

/-- **Proposition 1.3**, per letter: the window variance of the `a`-count. -/
theorem varWindow_readCount_eq_lag (S : DNAGenome) (L : ℕ) (a : DNA) :
    varWindow S (fun t => (readCount (S.window L t) a : ℝ)) =
      (L : ℝ) * genomeFreq S a * (1 - genomeFreq S a) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSelf S d a := by
  have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
  have hmean : (1 / (S.len : ℝ)) * ∑ t : Fin S.len, (readCount (S.window L t) a : ℝ) =
      (L : ℝ) * genomeFreq S a := mean_window_readCount S L a
  rw [varWindow_eq_centered, hmean]
  have hsub : ∀ t : Fin S.len, (readCount (S.window L t) a : ℝ) -
      (L : ℝ) * genomeFreq S a =
      ∑ i : Fin L,
        ((if S.sym (cshift S.len_pos t i) = a then (1 : ℝ) else 0) - genomeFreq S a) := by
    intro t
    rw [readCount_window_eq_sum]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsub]
  have hmain := sum_sliding_sq S.len_pos
    (fun t => (if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) L
  have hf2 : (∑ t : Fin S.len,
      ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) ^ 2) =
      (S.len : ℝ) * (genomeFreq S a * (1 - genomeFreq S a)) := by
    have : ∀ t : Fin S.len,
        ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) ^ 2 =
        (if S.sym t = a then (1 : ℝ) else 0) -
        2 * genomeFreq S a * (if S.sym t = a then (1 : ℝ) else 0) +
        genomeFreq S a ^ 2 := by
      intro t
      by_cases h : S.sym t = a
      · simp [h]; ring
      · simp [h]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_letterInd]
    ring
  have hflag : ∀ d : ℕ, lagSum S.len_pos
      (fun t => (if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) d =
      (S.len : ℝ) * lagSelf S d a := by
    intro d
    have hcent := lagSelf_eq_centered S d a
    unfold lagSum
    rw [show (∑ t : Fin S.len,
        ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) *
        ((if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) - genomeFreq S a)) =
        ∑ t : Fin S.len,
        ((if S.sym (cshift S.len_pos t d) = a then (1 : ℝ) else 0) - genomeFreq S a) *
        ((if S.sym t = a then (1 : ℝ) else 0) - genomeFreq S a) from
      Finset.sum_congr rfl (fun t _ => mul_comm _ _)]
    rw [hcent]
    field_simp
  simp_rw [hflag, hf2] at hmain
  rw [hmain]
  field_simp
  rw [mul_add]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- **Proposition 1.3** of the repair note: the structural form of `D`. -/
theorem Wblock_eq_lag (S : DNAGenome) (L : ℕ) :
    Wblock S L = ∑ a : DNA, ((L : ℝ) * genomeFreq S a * (1 - genomeFreq S a) +
      2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * lagSelf S d a) := by
  rw [← sum_varWindow_eq_Wblock]
  simp_rw [varWindow_readCount_eq_lag]

/-! ## The assembled random-half guard decision -/

/-- The `U'` conjunct of `Psi_U'`: accept iff `U' <= Theta`. -/
noncomputable def Udecide {L n : ℕ} (r : Fin n → DNARead L) : Bool :=
  decide (Ustat r ≤ Theta L)

/-- Accept side: at `h = L` the `U'` conjunct accepts with probability
`>= 1 - 2^{-u}`. -/
theorem Udecide_accept {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n (fun r => Udecide r = true) := by
  simpa [Udecide] using U_accept_correct S hSL hL hn hu hnth

/-- Reject side: when `W_block(S) > L/4`, the `U'` conjunct rejects with
probability `>= 1 - 2^{-(u+2)}`. -/
theorem Udecide_reject {L n u : ℕ} (S : DNAGenome) (hL : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ))
    (hD : (L : ℝ) / 4 < Wblock S L) :
    1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Udecide r = false) := by
  have h := U_reject_correct S hL hn hu hnth hD
  simpa [Udecide, decide_eq_false_iff_not, not_le] using h

/-- The two-sided decision content of the `U'` conjunct, in one statement. -/
theorem U_decide_correct {L n u : ℕ} (S : DNAGenome) (hL : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u) :
    (S.len = L →
        (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ) →
        1 - (1 / 2 : ℝ) ^ u ≤
          eventProb (noisy5Law S L) n (fun r => Udecide r = true)) ∧
      ((L : ℝ) / 4 < Wblock S L →
        (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ) →
        1 - (1 / 2 : ℝ) ^ (u + 2) ≤
          eventProb (noisy5Law S L) n (fun r => Udecide r = false)) :=
  ⟨fun hSL hnth => Udecide_accept S hSL hL hn hu hnth,
    fun hD hnth => Udecide_reject S hL hn hu hnth hD⟩

/-- The assembled random-half guard `Psi_U'`, with its non-`U'` conjuncts
represented by `Other`: `Other` is the gate, primitivity, `(V)`, `(S)`,
`(UM)`, `(BND)` and `(Q)` part, which is not formalized here. -/
noncomputable def PsiU {L n : ℕ} (Other : (Fin n → DNARead L) → Prop) [DecidablePred Other]
    (r : Fin n → DNARead L) : Bool :=
  decide (Other r) && Udecide r

theorem PsiU_eq_true {L n : ℕ} (Other : (Fin n → DNARead L) → Prop) [DecidablePred Other]
    (r : Fin n → DNARead L) : PsiU Other r = true ↔ Other r ∧ Udecide r = true := by
  simp [PsiU]

/-- Soundness of the assembled guard in the variance-excess range: the `U'`
conjunct alone rejects every candidate, whatever `Other` is. -/
theorem PsiU_sound {L n u : ℕ} (Other : (Fin n → DNARead L) → Prop) [DecidablePred Other]
    (S : DNAGenome) (hL : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ))
    (hD : (L : ℝ) / 4 < Wblock S L) :
    eventProb (noisy5Law S L) n (fun r => PsiU Other r = true) ≤
      (1 / 2 : ℝ) ^ (u + 2) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hmono := AssemblyP1.DirectSpectrumRecovery.eventProb_mono (noisy5Law S L) hp n
    (fun r => PsiU Other r = true) (fun r => Ustat r ≤ Theta L)
    (fun r h => by
      have hacc : Udecide r = true := (PsiU_eq_true Other r).mp h |>.2
      simpa [Udecide] using of_decide_eq_true hacc)
  have hmain := hmono.trans (U_sound S hL hn hu hnth hD)
  convert hmain using 1
  exact eventProb_congr_dec _ _ _ _ _

/-- Completeness of the assembled guard: if the other conjuncts fail with
probability at most `A`, then the assembled guard accepts with probability at
least `1 - A - 2^{-u}` at `h = L`. -/
theorem PsiU_accept {L n u : ℕ} (Other : (Fin n → DNARead L) → Prop) [DecidablePred Other]
    (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (A : ℝ) (hOther : 1 - A ≤ eventProb (noisy5Law S L) n Other) :
    1 - (A + (1 / 2 : ℝ) ^ u) ≤
      eventProb (noisy5Law S L) n (fun r => PsiU Other r = true) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hacc := Udecide_accept S hSL hL hn hu hnth
  have hc1 := eventProb_compl (noisy5Law S L) hp n Other
  have hc2 := eventProb_compl (noisy5Law S L) hp n (fun r => Udecide r = true)
  have hc3 := eventProb_compl (noisy5Law S L) hp n (fun r => PsiU Other r = true)
  have hor := AssemblyP1.DirectSpectrumRecovery.eventProb_or_le (noisy5Law S L) hp n
    (fun r => ¬ Other r) (fun r => ¬ (Udecide r = true))
  have hmono : eventProb (noisy5Law S L) n (fun r => ¬ PsiU Other r = true) ≤
      eventProb (noisy5Law S L) n (fun r => ¬ Other r ∨ ¬ (Udecide r = true)) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases h : ¬ PsiU Other r = true
    · have h2 : ¬ Other r ∨ ¬ (Udecide r = true) := by
        rw [PsiU_eq_true] at h
        exact not_and_or.mp h
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      by_cases h2 : ¬ Other r ∨ ¬ (Udecide r = true)
      · rw [ite_eq_left h2]
        exact tupleLikelihood_nonneg _ _ _ hp.1
      · rw [ite_eq_right h2]
  have hor' : eventProb (noisy5Law S L) n (fun r => ¬ Other r ∨ ¬ (Udecide r = true)) ≤
      (eventProb (noisy5Law S L) n (fun r => ¬ Other r) +
        eventProb (noisy5Law S L) n (fun r => ¬ (Udecide r = true))) := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases h1 : ¬ Other r <;> by_cases h2 : ¬ (Udecide r = true)
    · simp [h1, h2]
      exact tupleLikelihood_nonneg _ _ _ hp.1
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hfail : eventProb (noisy5Law S L) n (fun r => ¬ PsiU Other r = true) ≤
      A + (1 / 2 : ℝ) ^ u := by
    have hle := le_trans hmono hor'
    linarith
  linarith


end AssemblyP1.Noisy5BLGuardRandomRepair
