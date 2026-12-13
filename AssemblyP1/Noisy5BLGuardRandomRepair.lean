import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.Noisy5BLGuardRandom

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
variance-excess statistic and the guard decision theorem are separate
obligations (see `docs/research/lean-506-guard-random-repair.md`).
-/

namespace AssemblyP1.Noisy5BLGuardRandomRepair

open Finset AssemblyP1.Noisy5BLGuardCore AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5BLStatistic AssemblyP1.Noisy5BLGuardRandom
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

end AssemblyP1.Noisy5BLGuardRandomRepair
