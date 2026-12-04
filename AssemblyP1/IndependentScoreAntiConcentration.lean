import AssemblyP1.PairMaskLaw

/-! Discrete multivariate concentration: reserve one block of independent
draws per independent score difference, decompose each block into marks
and fair coins, and condition on the marks. -/
namespace AssemblyP1.IndependentScoreAntiConcentration

open Finset FiniteProductMass FairCoinAtomBound PairMaskLaw
open scoped BigOperators Classical

variable {J W M : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
variable [AddCommGroup M] [Module ℚ M]

def gridScore (Y : W → M) {n : ℕ} (r : J → Fin n → W) : M :=
  ∑ j, ∑ i, Y (r j i)

def emitGrid (a : J → W) (b : W) {n : ℕ}
    (m : J → Fin n → Option W) (c : J → Fin n → Bool) : J → Fin n → W :=
  fun j i => emit (a j) b (m j i) (c j i)

omit [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem row_score_decomp (Y : W → M) (a b : W) {n : ℕ}
    (m : Fin n → Option W) (c : Fin n → Bool) :
    (∑ i, Y (emit a b (m i) (c i))) =
    (∑ i, Y (emit a b (m i) false)) +
      (maskedCount (active m) c : ℚ) • (Y a-Y b) := by
  have hpoint (i : Fin n) :
      Y (emit a b (m i) (c i)) = Y (emit a b (m i) false) +
        (if m i = none ∧ c i = true then Y a-Y b else 0) := by
    cases hm : m i <;> cases hc : c i <;> simp [emit]
  simp_rw [hpoint,Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter,Finset.sum_const]
  have hfilter : (Finset.univ.filter (fun i : Fin n => m i = none ∧ c i = true)) =
      (active m).filter (fun i => c i = true) := by
    ext i
    simp [active]
  rw [hfilter]
  unfold maskedCount
  exact (Nat.cast_smul_eq_nsmul ℚ _ _).symm

omit [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem grid_score_decomp (Y : W → M) (a : J → W) (b : W) {n : ℕ}
    (m : J → Fin n → Option W) (c : J → Fin n → Bool) :
    gridScore Y (emitGrid a b m c) =
      gridScore Y (emitGrid a b m (fun _ _ => false)) +
        ∑ j, (maskedCount (active (m j)) (c j) : ℚ) • (Y (a j)-Y b) := by
  unfold gridScore emitGrid
  rw [Finset.sum_congr rfl (fun j _ => row_score_decomp Y (a j) b (m j) (c j)),
    Finset.sum_add_distrib]

omit [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem counts_unique (Y : W → M) (a : J → W) (b : W)
    (hLI : LinearIndependent ℚ (fun j => Y (a j)-Y b)) {n : ℕ}
    (m : J → Fin n → Option W) (c d : J → Fin n → Bool)
    (heq : gridScore Y (emitGrid a b m c) = gridScore Y (emitGrid a b m d)) :
    ∀ j, maskedCount (active (m j)) (c j) = maskedCount (active (m j)) (d j) := by
  rw [grid_score_decomp Y a b m c,grid_score_decomp Y a b m d] at heq
  have hsum := add_left_cancel heq
  let coeff : J → ℚ := fun j => (maskedCount (active (m j)) (c j) : ℚ) -
    (maskedCount (active (m j)) (d j) : ℚ)
  have hz : ∑ j, coeff j • (Y (a j)-Y b) = 0 := by
    simp only [coeff,sub_smul,Finset.sum_sub_distrib,hsum,sub_self]
  have hall := Fintype.linearIndependent_iff.mp hLI coeff hz
  intro j
  have h := sub_eq_zero.mp (hall j)
  exact_mod_cast h

noncomputable def coinRow (n : ℕ) (_ : Fin n → Bool) : ℝ := 1 / 2^n

omit [Fintype W] [DecidableEq W] in
/-- For fixed marks, the sum event imposes one count in each independent
direction. Hence the conditional atom is bounded by a product. -/
theorem conditional_coin_bound (Y : W → M) (a : J → W) (b : W)
    (hLI : LinearIndependent ℚ (fun j => Y (a j)-Y b)) (n : ℕ)
    (m : J → Fin n → Option W) (z : M) :
    (∑ c : J → Fin n → Bool, if gridScore Y (emitGrid a b m c) = z
      then weight (fun _ : J => coinRow n) c else 0) ≤
      ∏ j, Real.sqrt (2/(((active (m j)).card:ℝ)+1)) := by
  classical
  by_cases hex : ∃ c : J → Fin n → Bool, gridScore Y (emitGrid a b m c) = z
  · obtain ⟨c0,hc0⟩ := hex
    let q : J → (Fin n → Bool) → ℝ := fun j row =>
      if maskedCount (active (m j)) row = maskedCount (active (m j)) (c0 j)
      then coinRow n row else 0
    have hq : ∀ j row, 0 ≤ q j row := by
      intro j row
      unfold q coinRow
      split_ifs <;> positivity
    calc
      _ ≤ ∑ c : J → Fin n → Bool, weight q c := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : gridScore Y (emitGrid a b m c) = z
        · have hall := counts_unique Y a b hLI m c c0 (hc.trans hc0.symm)
          have hw : weight q c = weight (fun _ : J => coinRow n) c := by
            unfold weight
            apply Finset.prod_congr rfl
            intro j _
            simp [q,hall j]
          simp [hc,hw]
        · simp [hc,weight_nonneg q hq c]
      _ = ∏ j, ∑ row, q j row := sum_weight q
      _ ≤ _ := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact Finset.sum_nonneg (fun row _ => hq j row)
        · intro j _
          have h := maskedCount_mass_le (active (m j)) (maskedCount (active (m j)) (c0 j))
          simpa [q,coinRow,Fintype.card_fin] using h
  · have hz : (∑ c : J → Fin n → Bool, if gridScore Y (emitGrid a b m c) = z
      then weight (fun _ : J => coinRow n) c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      simp [show gridScore Y (emitGrid a b m c) ≠ z from fun h => hex ⟨c,h⟩]
    rw [hz]
    exact Finset.prod_nonneg (fun j _ => Real.sqrt_nonneg _)

/-- Split a tuple of pairs into a pair of tuples. -/
def pairFunEquiv (I X Z : Type*) : ((I → X) × (I → Z)) ≃ (I → X × Z) where
  toFun r := fun i => (r.1 i,r.2 i)
  invFun r := (fun i => (r i).1,fun i => (r i).2)
  left_inv r := by cases r; rfl
  right_inv r := by
    funext i
    change ((r i).1,(r i).2) = r i
    exact Prod.eta _

noncomputable def maskRow (p : W → ℝ) (a b : W) {n : ℕ}
    (m : Fin n → Option W) : ℝ :=
  weight (fun _ : Fin n => maskLaw p a b) m

noncomputable def pairRow (p : W → ℝ) (a b : W) {n : ℕ}
    (r : (Fin n → Option W) × (Fin n → Bool)) : ℝ :=
  maskRow p a b r.1 * coinRow n r.2

def emitRow (a b : W) {n : ℕ}
    (r : (Fin n → Option W) × (Fin n → Bool)) : Fin n → W :=
  fun i => emit a b (r.1 i) (r.2 i)

/-- A row generated by independent marks and fair coins has the original
iid row distribution, including zero-probability categories. -/
theorem row_emit_mass (p : W → ℝ) (a b : W) (hab : a ≠ b) (n : ℕ) (r : Fin n → W) :
    (∑ t : (Fin n → Option W) × (Fin n → Bool),
      if emitRow a b t = r then pairRow p a b t else 0) =
      weight (fun _ : Fin n => p) r := by
  classical
  let q : Fin n → Option W × Bool → ℝ := fun _ x => maskLaw p a b x.1 / 2
  let g : Fin n → Option W × Bool → W := fun _ x => emit a b x.1 x.2
  have hp : push q g = (fun _ : Fin n => p) := by
    funext i w
    exact emit_mass p a b hab w
  have h := weight_push q g r
  rw [hp] at h
  rw [← (pairFunEquiv (Fin n) (Option W) Bool).sum_comp] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  have heq : weight q (pairFunEquiv (Fin n) (Option W) Bool t) = pairRow p a b t := by
    unfold weight pairRow maskRow coinRow
    simp only [q,pairFunEquiv,Equiv.coe_fn_mk,div_eq_mul_inv,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
    rw [inv_pow]
    rfl
  change (if emitRow a b t = r then pairRow p a b t else 0) =
    if emitRow a b t = r then weight q (pairFunEquiv (Fin n) (Option W) Bool t) else 0
  rw [heq]

/-- A rectangular array with one block per independent direction has
maximal atom bounded by a product of square-root terms. -/
theorem rectangle_bound (p : W → ℝ) (Y : W → M) (a : J → W) (b : W)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (ha : ∀ j, 0 < p (a j)) (hb : 0 < p b)
    (hLI : LinearIndependent ℚ (fun j => Y (a j)-Y b)) (n : ℕ) (z : M) :
    (∑ r : J → Fin n → W, if gridScore Y r = z then
      weight (fun _ : J => weight (fun _ : Fin n => p)) r else 0) ≤
      ∏ j, Real.sqrt (2 / (((n:ℝ)+1)*maskLaw p (a j) b none)) := by
  classical
  have hab (j : J) : a j ≠ b := by
    intro he
    have hh := hLI.ne_zero j
    exact hh (by simp [he])
  let q : J → ((Fin n → Option W) × (Fin n → Bool)) → ℝ :=
    fun j => pairRow p (a j) b
  let g : J → ((Fin n → Option W) × (Fin n → Bool)) → (Fin n → W) :=
    fun j => emitRow (a j) b
  let F : (J → Fin n → W) → ℝ := fun r => if gridScore Y r = z then 1 else 0
  have hpush : push q g = (fun _ : J => weight (fun _ : Fin n => p)) := by
    funext j r
    exact row_emit_mass p (a j) b (hab j) n r
  have h := expectation_push q g F
  rw [hpush] at h
  have hleft : (∑ r : J → Fin n → W, if gridScore Y r = z then
      weight (fun _ : J => weight (fun _ : Fin n => p)) r else 0) =
      ∑ r : J → Fin n → W, weight (fun _ : J => weight (fun _ : Fin n => p)) r * F r := by
    apply Finset.sum_congr rfl
    intro r _
    unfold F
    split_ifs <;> simp
  rw [hleft,h]
  rw [← (pairFunEquiv J (Fin n → Option W) (Fin n → Bool)).sum_comp,
    Fintype.sum_prod_type]
  let mw : J → (Fin n → Option W) → ℝ := fun j => maskRow p (a j) b
  let cw : J → (Fin n → Bool) → ℝ := fun _ => coinRow n
  let K : J → (Fin n → Option W) → ℝ :=
    fun _ row => Real.sqrt (2/(((active row).card:ℝ)+1))
  have hm (m : J → Fin n → Option W) : 0 ≤ weight mw m := by
    apply weight_nonneg
    intro j row
    exact weight_nonneg _ (fun _ => maskLaw_nonneg p (a j) b hp) row
  have hfactor (m : J → Fin n → Option W) :
      (∑ c : J → Fin n → Bool,
          weight q (pairFunEquiv J (Fin n → Option W) (Fin n → Bool) (m,c)) *
          F (fun j => g j (pairFunEquiv J (Fin n → Option W) (Fin n → Bool) (m,c) j))) =
      weight mw m * ∑ c : J → Fin n → Bool,
        if gridScore Y (emitGrid a b m c) = z then weight cw c else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hw : weight q (pairFunEquiv J (Fin n → Option W) (Fin n → Bool) (m,c)) =
        weight mw m * weight cw c := by
      unfold weight
      rw [← Finset.prod_mul_distrib]
      rfl
    rw [hw]
    change weight mw m * weight cw c *
      (if gridScore Y (emitGrid a b m c) = z then 1 else 0) =
      weight mw m * (if gridScore Y (emitGrid a b m c) = z then weight cw c else 0)
    split_ifs <;> simp
  calc
    _ = ∑ m : J → Fin n → Option W, weight mw m * ∑ c : J → Fin n → Bool,
        if gridScore Y (emitGrid a b m c) = z then weight cw c else 0 :=
      Finset.sum_congr rfl (fun m _ => hfactor m)
    _ ≤ ∑ m : J → Fin n → Option W, weight mw m * ∏ j, K j (m j) := by
      apply Finset.sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (conditional_coin_bound Y a b hLI n m z) (hm m)
    _ = ∑ m : J → Fin n → Option W, weight (fun j row => mw j row * K j row) m := by
      apply Finset.sum_congr rfl
      intro m _
      unfold weight
      rw [Finset.prod_mul_distrib]
    _ = ∏ j, ∑ row, mw j row * K j row := sum_weight _
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro j _
        apply Finset.sum_nonneg
        intro row _
        exact mul_nonneg (weight_nonneg _ (fun _ => maskLaw_nonneg p (a j) b hp) row)
          (Real.sqrt_nonneg _)
      · intro j _
        exact mean_mask_bound p (a j) b (hab j) hp hp1 (ha j) hb n

#print axioms rectangle_bound
#print axioms conditional_coin_bound
#print axioms row_emit_mass

end AssemblyP1.IndependentScoreAntiConcentration
