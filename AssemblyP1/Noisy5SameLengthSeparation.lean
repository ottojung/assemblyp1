import AssemblyP1.Noisy5ChannelAlgebra
import AssemblyP1.StatisticalFano
import AssemblyP1.Noisy5FullLengthLower
import AssemblyP1.SingletonLengthSeparation

/-! Same-length separation at 5% substitution noise (#506 milestone 3).

This module formalizes the analytic chain of
`docs/research/nstar6-same-length-support-506.md` (audited in
`nstar6-audit-506.md`):

1. the support lemma: a nonzero function on `(Fin q)^m` whose order-`m-1`
   marginals vanish has support of size at least `2^m`;
2. the marginal collapse for the 5% channel
   `K = lambda I + (1-lambda) Pi`, `lambda = 14/15`:
   `K^{tensor m} D_J = lambda^m D_J` on a first nonvanishing marginal;
3. the mass bound `||D_J||_1 >= 2^m / h` for same-length circular window
   laws and the Pinsker/data-processing theorem
   `KL(q_S || q_T) >= (1/2) (4 lambda^2)^m / h^2`.

The theorem is stated for circular words of a common length `h` with
`L <= h <= B`; the #506 singleton-fibre class predicate is used only to
turn two distinct same-length truths into two different window laws.
No 5% algorithm, upper bound, or runtime bound is claimed here. -/

namespace AssemblyP1.Noisy5SameLengthSeparation

open Finset FiniteReadRecovery EmpiricalDivergence NoisyReadModel
open ResearchQuestions ResearchPopulation
open scoped BigOperators Classical

/-! ## 1. The support lemma -/

section Support

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The number of points at which `f` is nonzero. -/
noncomputable def suppCard {m : ℕ} (f : (Fin m → G) → ℝ) : ℕ :=
  Fintype.card {u : Fin m → G // f u ≠ 0}

/-- Every line of `f` (all coordinates but one fixed, the remaining one
summed) has total sum zero. This is the order-`m-1` marginal condition,
written without dependent marginal types. -/
def LineZero {m : ℕ} (f : (Fin m → G) → ℝ) : Prop :=
  ∀ (i : Fin m) (u : Fin m → G), ∑ a : G, f (Function.update u i a) = 0

/-- Slice of `f` at the last coordinate `a`. -/
def slice {m : ℕ} (f : (Fin (m + 1) → G) → ℝ) (a : G) : (Fin m → G) → ℝ :=
  fun u => f (Fin.snoc u a)

omit [DecidableEq G] in
/-- A slice of a line-zero function is line-zero. -/
theorem slice_lineZero {m : ℕ} {f : (Fin (m + 1) → G) → ℝ} (hf : LineZero f)
    (a : G) : LineZero (slice f a) := by
  intro i u
  have h := hf i.castSucc (Fin.snoc u a)
  simpa [slice, Fin.snoc_update] using h

omit [DecidableEq G] in
/-- The slices of a line-zero function sum to zero at every point. -/
theorem sum_slice_eq_zero {m : ℕ} {f : (Fin (m + 1) → G) → ℝ} (hf : LineZero f)
    (u : Fin m → G) : ∑ a : G, slice f a u = 0 := by
  rcases isEmpty_or_nonempty G with hG | hG
  · have := hG
    simp
  · have := hG
    have h := hf (Fin.last m) (Fin.snoc u (Classical.arbitrary G))
    simpa [slice, Fin.update_snoc_last] using h

/-- **Support lemma.** A nonzero function on `G^m` whose order-`m-1`
marginals vanish has at least `2^m` nonzero entries.

This is the repaired one-slice argument of the note: slicing at the last
coordinate makes every slice line-zero, the slice sums are zero, so a single
nonzero slice would have to vanish; two nonzero slices already give `2^m`
points by induction. -/
theorem support_ge_pow {m : ℕ} {f : (Fin m → G) → ℝ} (hf : f ≠ 0)
    (h : LineZero f) : 2 ^ m ≤ suppCard f := by
  induction m with
  | zero =>
      have : Subsingleton (Fin 0 → G) :=
        ⟨fun u v => funext fun i => i.elim0⟩
      have hne : Nonempty {u : Fin 0 → G // f u ≠ 0} := by
        rcases Function.ne_iff.mp hf with ⟨u, hu⟩
        exact ⟨⟨u, hu⟩⟩
      have : Subsingleton {u : Fin 0 → G // f u ≠ 0} :=
        ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      have hle1 : suppCard f ≤ 1 := by
        rw [suppCard]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      have hpos : 0 < suppCard f := by
        rw [suppCard]
        exact Fintype.card_pos_iff.mpr hne
      show 1 ≤ suppCard f
      omega
  | succ m ih =>
      have hslice : ∀ a : G, LineZero (slice f a) := fun a => slice_lineZero h a
      have htail : ∀ u : Fin m → G, ∑ a : G, slice f a u = 0 :=
        fun u => sum_slice_eq_zero h u
      have hinj : Function.Injective
          (fun x : (Σ a : G, {u : Fin m → G // slice f a u ≠ 0}) =>
            (⟨Fin.snoc x.2.1 x.1, by
              have hx := x.2.2
              simpa [slice] using hx⟩ :
              {x : Fin (m + 1) → G // f x ≠ 0})) := by
        intro x y hxy
        rcases x with ⟨a, u⟩
        rcases y with ⟨b, v⟩
        have hlast : a = b := by
          have := congrArg
            (fun z : {x : Fin (m + 1) → G // f x ≠ 0} => z.1 (Fin.last m)) hxy
          simpa [slice] using this
        have hinit : u.1 = v.1 := by
          have := congrArg
            (fun z : {x : Fin (m + 1) → G // f x ≠ 0} => Fin.init z.1) hxy
          simpa using this
        cases hlast
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hinit))
      have hsum_le : (∑ a : G, suppCard (slice f a)) ≤ suppCard f := by
        simp only [suppCard]
        rw [← Fintype.card_sigma]
        exact Fintype.card_le_of_injective _ hinj
      by_cases htwo : ∃ a b : G, a ≠ b ∧ slice f a ≠ 0 ∧ slice f b ≠ 0
      · obtain ⟨a0, a1, hne, ha0, ha1⟩ := htwo
        have h1 : 2 ^ m ≤ suppCard (slice f a0) := ih ha0 (hslice a0)
        have h2 : 2 ^ m ≤ suppCard (slice f a1) := ih ha1 (hslice a1)
        have hpair : suppCard (slice f a0) + suppCard (slice f a1)
            ≤ ∑ a : G, suppCard (slice f a) := by
          have hsubset : ({a0, a1} : Finset G) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun a _ _ => Nat.zero_le (suppCard (slice f a)))
          rwa [Finset.sum_pair hne] at hmono
        show 2 ^ (m + 1) ≤ suppCard f
        rw [pow_succ]
        calc 2 ^ m * 2 = 2 ^ m + 2 ^ m := by ring
          _ ≤ suppCard (slice f a0) + suppCard (slice f a1) := add_le_add h1 h2
          _ ≤ ∑ a : G, suppCard (slice f a) := hpair
          _ ≤ suppCard f := hsum_le
      · push Not at htwo
        have huniq : ∀ a b : G, slice f a ≠ 0 → slice f b ≠ 0 → a = b := by
          intro a b ha hb
          by_contra hne
          exact hb (htwo a b hne ha)
        by_cases hex : ∃ a : G, slice f a ≠ 0
        · obtain ⟨a0, ha0⟩ := hex
          have hzero : slice f a0 = 0 := by
            funext u
            have hsum := htail u
            rw [Finset.sum_eq_single a0] at hsum
            · exact hsum
            · intro b _ hb
              exact congrFun (htwo a0 b (Ne.symm hb) ha0) u
            · intro hnot
              exact absurd (Finset.mem_univ a0) hnot
          exact absurd hzero ha0
        · push Not at hex
          exact absurd (by
            funext x
            have hx : Fin.snoc (Fin.init x) (x (Fin.last m)) = x :=
              Fin.snoc_init_self x
            calc f x = f (Fin.snoc (Fin.init x) (x (Fin.last m))) := by rw [hx]
              _ = slice f (x (Fin.last m)) (Fin.init x) := rfl
              _ = 0 := congrFun (hex _) _) hf

end Support

/-! ## 2. The 5% channel and the marginal collapse -/

section Collapse

/-- The nonconstant eigenvalue of the 5% symmetric channel. -/
noncomputable def lambda5 : ℝ := 14 / 15

/-- The 5% channel as `lambda I + (1 - lambda) Pi` (`Pi` uniform). -/
theorem baseChannel_decomp (a b : DNA) :
    baseChannel (1 / 20) a b =
      lambda5 * (if a = b then 1 else 0) + (1 - lambda5) / 4 := by
  unfold baseChannel lambda5
  split_ifs <;> norm_num

/-- Sum over the last coordinate. -/
theorem sum_snoc {m : ℕ} (F : (Fin (m + 1) → DNA) → ℝ) :
    ∑ u : Fin (m + 1) → DNA, F u =
      ∑ a : DNA, ∑ u' : Fin m → DNA, F (Fin.snoc u' a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => DNA)) F]
  rw [Fintype.sum_prod_type]
  rfl

/-- The 5% channel applied to a signed mass on `m` reads. -/
noncomputable def tensorK {m : ℕ} (f : (Fin m → DNA) → ℝ) : (Fin m → DNA) → ℝ :=
  transform (1 / 20) f

/-- One step of the tensor channel: split off the last coordinate and use
`K = lambda I + (1 - lambda) Pi`. -/
theorem tensorK_snoc {m : ℕ} (g : (Fin (m + 1) → DNA) → ℝ)
    (v' : Fin m → DNA) (b : DNA) :
    tensorK g (Fin.snoc v' b) =
      lambda5 * tensorK (slice g b) v' +
        (1 - lambda5) / 4 * ∑ a : DNA, tensorK (slice g a) v' := by
  unfold tensorK transform
  rw [sum_snoc]
  have hterm : ∀ (a : DNA) (u' : Fin m → DNA),
      g (Fin.snoc u' a) * readChannel (1 / 20) (Fin.snoc u' a) (Fin.snoc v' b) =
        g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) *
          (lambda5 * (if a = b then 1 else 0) + (1 - lambda5) / 4) := by
    intro a u'
    rw [readChannel, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [baseChannel_decomp]
    ring
  simp_rw [hterm]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ a : DNA, ∑ u' : Fin m → DNA,
        g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) *
          (lambda5 * (if a = b then 1 else 0)) =
      lambda5 * ∑ u' : Fin m → DNA,
        g (Fin.snoc u' b) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) := by
    have hstep : ∀ a : DNA, (∑ u' : Fin m → DNA,
          g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) *
            (lambda5 * (if a = b then 1 else 0))) =
        (lambda5 * (if a = b then 1 else 0)) * ∑ u' : Fin m → DNA,
          g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) := by
      intro a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u' _
      ring
    simp_rw [hstep]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [hab]
    · intro hnot
      exact absurd (Finset.mem_univ b) hnot
  have h2 : ∑ a : DNA, ∑ u' : Fin m → DNA,
        g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) *
          ((1 - lambda5) / 4) =
      (1 - lambda5) / 4 * ∑ a : DNA, ∑ u' : Fin m → DNA,
        g (Fin.snoc u' a) * (∏ i : Fin m, baseChannel (1 / 20) (u' i) (v' i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u' _
    ring
  rw [h1, h2]
  simp only [slice]
  rfl

/-- **Marginal collapse.** If every line of `g` sums to zero (equivalently,
all order-`m-1` marginals vanish), then the 5% tensor channel acts on `g` by
the scalar `lambda^m`. -/
theorem tensorK_collapse {m : ℕ} {g : (Fin m → DNA) → ℝ} (h : LineZero g) :
    tensorK g = fun v => lambda5 ^ m * g v := by
  induction m with
  | zero =>
      funext v
      have h0 : tensorK g v = g v := by
        unfold tensorK transform readChannel
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          exact absurd (Subsingleton.elim u v) huv
        · intro hnot
          exact absurd (Finset.mem_univ v) hnot
      rw [h0, pow_zero, one_mul]
  | succ m ih =>
      funext v
      rw [← Fin.snoc_init_self v, tensorK_snoc]
      have hslice : ∀ a : DNA, LineZero (slice g a) := fun a => slice_lineZero h a
      simp_rw [ih (hslice _)]
      have hsum : ∑ a : DNA, slice g a (Fin.init v) = 0 :=
        sum_slice_eq_zero h (Fin.init v)
      rw [← Finset.mul_sum, hsum]
      simp only [mul_zero, add_zero]
      rw [pow_succ]
      simp only [slice]
      ring

end Collapse

/-! ## 3. Marginals along an ordered coordinate embedding -/

section Marginal

/-- Marginal of `f` on the ordered coordinates `e 0, ..., e (m-1)`.  Any
coordinate set `J` is represented by choosing an injective enumeration `e`
of `J`. -/
noncomputable def marginalAlong {L m : ℕ} (e : Fin m → Fin L)
    (f : (Fin L → DNA) → ℝ) : (Fin m → DNA) → ℝ :=
  fun v => ∑ u, if (∀ j, u (e j) = v j) then f u else 0

theorem marginalAlong_id {L : ℕ} (f : (Fin L → DNA) → ℝ) :
    marginalAlong id f = f := by
  funext v
  simp only [marginalAlong, id]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    rw [ite_eq_right]
    intro hall
    exact huv (funext hall)
  · intro hnot
    exact absurd (Finset.mem_univ v) hnot

theorem marginalAlong_sub {L m : ℕ} (e : Fin m → Fin L)
    (f g : (Fin L → DNA) → ℝ) :
    marginalAlong e (fun u => f u - g u) =
      fun v => marginalAlong e f v - marginalAlong e g v := by
  funext v
  simp only [marginalAlong]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp

/-- Deleting one coordinate from a marginal gives the corresponding
order-`m-1` marginal. -/
theorem marginalAlong_line {L n : ℕ} (e : Fin (n + 1) → Fin L)
    (f : (Fin L → DNA) → ℝ) (j : Fin (n + 1)) (v : Fin (n + 1) → DNA) :
    (∑ a : DNA, marginalAlong e f (Function.update v j a)) =
      marginalAlong (e ∘ j.succAbove) f (v ∘ j.succAbove) := by
  classical
  simp only [marginalAlong, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hothers : ∀ k, u (e (j.succAbove k)) = v (j.succAbove k)
  · rw [ite_eq_left hothers]
    rw [Finset.sum_eq_single (u (e j))]
    · rw [ite_eq_left]
      · intro i
        by_cases hij : i = j
        · subst hij
          simp [Function.update_self]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := i) (y := j) hij
          have hupd : Function.update v j (u (e j)) i = v i := by
            simp [Function.update_of_ne hij]
          rw [hupd, ← hk]
          exact hothers k
    · intro a _ ha
      rw [ite_eq_right]
      intro hall
      have hj := hall j
      simp [Function.update_self] at hj
      exact ha hj.symm
    · intro hnot
      exact absurd (Finset.mem_univ (u (e j))) hnot
  · rw [ite_eq_right hothers]
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro hall
    apply hothers
    intro k
    have hk := hall (j.succAbove k)
    rw [Function.update_of_ne (Fin.succAbove_ne j k)] at hk
    exact hk

/-- The fibre sum of a product channel over outputs with a prescribed
marginal is the product channel on that marginal. -/
theorem sum_channel_fiber {L m : ℕ} {e : Fin m → Fin L} (he : Function.Injective e)
    (u : Fin L → DNA) (w : Fin m → DNA) :
    (∑ y : Fin L → DNA,
      (if (∀ j, y (e j) = w j) then (1 : ℝ) else 0) *
        readChannel (1 / 20) u y) =
      ∏ j, baseChannel (1 / 20) (u (e j)) (w j) := by
  classical
  let c : Fin L → DNA → ℝ := fun i a =>
    if (∃ j, e j = i ∧ a ≠ w j) then 0 else baseChannel (1 / 20) (u i) a
  have hterm : ∀ y : Fin L → DNA,
      (if (∀ j, y (e j) = w j) then (1 : ℝ) else 0) * readChannel (1 / 20) u y =
        ∏ i, c i (y i) := by
    intro y
    unfold readChannel
    by_cases hall : ∀ j, y (e j) = w j
    · rw [ite_eq_left hall, one_mul]
      apply Finset.prod_congr rfl
      intro i _
      have hno : ¬ (∃ j, e j = i ∧ y i ≠ w j) := by
        rintro ⟨j, hji, ha⟩
        apply ha
        rw [← hji]
        exact hall j
      simp [c, hno]
    · rw [ite_eq_right hall, zero_mul]
      obtain ⟨j, hj⟩ := not_forall.mp hall
      have hex : ∃ k, e k = e j ∧ y (e j) ≠ w k := ⟨j, rfl, hj⟩
      have hcz : c (e j) (y (e j)) = 0 := by simp [c, hex]
      exact (Finset.prod_eq_zero (Finset.mem_univ (e j)) hcz).symm
  rw [Finset.sum_congr rfl (fun y _ => hterm y), sum_product c]
  have hone : ∀ i : Fin L, i ∉ Finset.univ.image e →
      (∑ a : DNA, c i a) = 1 := by
    intro i hi
    have hc : ∀ a : DNA, c i a = baseChannel (1 / 20) (u i) a := by
      intro a
      have hna : ¬ (∃ j, e j = i ∧ a ≠ w j) := by
        rintro ⟨j, hji, -⟩
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hji⟩)
      simp [c, hna]
    simp_rw [hc]
    exact baseChannel_sum (1 / 20) (u i)
  have hval : ∀ j : Fin m, (∑ a : DNA, c (e j) a) =
      baseChannel (1 / 20) (u (e j)) (w j) := by
    intro j
    rw [Finset.sum_eq_single (w j)]
    · have hno : ¬ (∃ k, e k = e j ∧ w j ≠ w k) := by
        rintro ⟨k, hk, ha⟩
        have hkj : k = j := he hk
        exact ha (by rw [hkj])
      simp [c, hno]
    · intro a _ ha
      have hex : ∃ k, e k = e j ∧ a ≠ w k := ⟨j, rfl, ha⟩
      simp [c, hex]
    · intro hnot
      exact absurd (Finset.mem_univ (w j)) hnot
  calc ∏ i, ∑ a : DNA, c i a
      = ∏ i ∈ Finset.univ.image e, ∑ a : DNA, c i a := by
        exact (Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => hone i hi)).symm
    _ = ∏ j, ∑ a : DNA, c (e j) a := by
        rw [Finset.prod_image (fun x _ y _ h => he h)]
    _ = ∏ j, baseChannel (1 / 20) (u (e j)) (w j) := by
        apply Finset.prod_congr rfl
        intro j _
        exact hval j

/-- Marginalizing commutes with applying the product channel, for an
injective coordinate embedding. -/
theorem marginalAlong_transform {L m : ℕ} {e : Fin m → Fin L}
    (he : Function.Injective e) (f : (Fin L → DNA) → ℝ) :
    marginalAlong e (transform (1 / 20) f) = tensorK (marginalAlong e f) := by
  classical
  funext w
  have hleft : marginalAlong e (transform (1 / 20) f) w =
      ∑ u, f u * ∏ j, baseChannel (1 / 20) (u (e j)) (w j) := by
    simp only [marginalAlong, transform]
    have hterm : ∀ (y : Fin L → DNA),
        (if (∀ j, y (e j) = w j) then ∑ u, f u * readChannel (1 / 20) u y else 0) =
          ∑ u, (if (∀ j, y (e j) = w j) then (1 : ℝ) else 0) *
            (f u * readChannel (1 / 20) u y) := by
      intro y
      by_cases hy : ∀ j, y (e j) = w j <;> simp [hy]
    rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    have hfib := sum_channel_fiber he u w
    have hrewrite : ∀ y : Fin L → DNA,
        (if (∀ j, y (e j) = w j) then (1 : ℝ) else 0) *
          (f u * readChannel (1 / 20) u y) =
        f u * ((if (∀ j, y (e j) = w j) then (1 : ℝ) else 0) *
          readChannel (1 / 20) u y) := fun y => by ring
    simp_rw [hrewrite, ← Finset.mul_sum, hfib]
  have hright : tensorK (marginalAlong e f) w =
      ∑ u, f u * ∏ j, baseChannel (1 / 20) (u (e j)) (w j) := by
    simp only [tensorK, transform, marginalAlong, readChannel]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single (fun j => u (e j))]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      · simp
      · intro hall
        apply hx
        funext j
        exact (hall j).symm
    · intro hnot
      exact absurd (Finset.mem_univ (fun j => u (e j))) hnot
  rw [hleft, hright]

/-- If all lower-order marginals of `f` vanish, the order-`m` marginal along
`e` is line-zero. -/
theorem lineZero_marginalAlong_of_lower {L m : ℕ} {e : Fin m → Fin L}
    (he : Function.Injective e) {f : (Fin L → DNA) → ℝ}
    (hlow : ∀ k : ℕ, k < m → ∀ e' : Fin k → Fin L, Function.Injective e' →
      marginalAlong e' f = 0) : LineZero (marginalAlong e f) := by
  intro j v
  rcases m with _ | n
  · exact j.elim0
  · rw [marginalAlong_line]
    have hinj : Function.Injective (e ∘ j.succAbove) :=
      he.comp (Fin.succAbove_right_injective (p := j))
    have hz := hlow n (Nat.lt_succ_self n) (e ∘ j.succAbove) hinj
    rw [hz]
    rfl

/-- A first nonvanishing marginal exists for every nonzero signed mass.  This
is the order `m` in the note. -/
theorem exists_first_marginal {L : ℕ} {f : (Fin L → DNA) → ℝ} (hf : f ≠ 0) :
    ∃ (m : ℕ) (e : Fin m → Fin L), Function.Injective e ∧
      marginalAlong e f ≠ 0 ∧
      ∀ k : ℕ, k < m → ∀ e' : Fin k → Fin L, Function.Injective e' →
        marginalAlong e' f = 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ e : Fin k → Fin L, Function.Injective e ∧
      marginalAlong e f ≠ 0 := by
    refine ⟨L, id, Function.injective_id, ?_⟩
    rw [marginalAlong_id]
    exact hf
  obtain ⟨e, heinj, hene⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, e, heinj, hene, ?_⟩
  intro k hk e' he'
  by_contra hcon
  have hlt : Nat.find hex ≤ k :=
    Nat.find_min' hex ⟨e', he', hcon⟩
  omega

end Marginal

/-! ## 4. Pinsker's inequality for the finite divergence -/

section Pinsker

/-- Log-sum inequality for one block. -/
theorem scalarKL_sum_ge {W : Type*} [Fintype W] {s : Finset W}
    {p q : W → ℝ} (hp : ∀ w ∈ s, 0 ≤ p w) (hq : ∀ w ∈ s, 0 < q w) :
    scalarKL (∑ w ∈ s, p w) (∑ w ∈ s, q w) ≤ ∑ w ∈ s, scalarKL (p w) (q w) := by
  classical
  set A : ℝ := ∑ w ∈ s, p w with hA
  set B : ℝ := ∑ w ∈ s, q w with hB
  by_cases hA0 : A = 0
  · have hp0 : ∀ w ∈ s, p w = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hA0
      exact fun w hw => h w hw
    have hterm : ∀ w ∈ s, scalarKL (p w) (q w) = q w := by
      intro w hw
      simp [scalarKL, hp0 w hw]
    rw [hA0, Finset.sum_congr rfl hterm]
    simp [scalarKL, hB]
  · have hApos : 0 < A := by
      apply lt_of_le_of_ne _ (Ne.symm hA0)
      exact Finset.sum_nonneg hp
    have hBpos : 0 < B := by
      by_contra hnot
      have hBle : B ≤ 0 := le_of_not_gt hnot
      have hB0 : B = 0 :=
        le_antisymm hBle (Finset.sum_nonneg (fun w hw => (hq w hw).le))
      have hq0 : ∀ w ∈ s, q w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => (hq w hw).le)).mp hB0
      have hpw : ∃ w ∈ s, 0 < p w := by
        by_contra hnone
        push Not at hnone
        exact hA0 (Finset.sum_eq_zero (fun w hw =>
          le_antisymm (hnone w hw) (hp w hw)))
      obtain ⟨w, hw, hpwpos⟩ := hpw
      exact (hq w hw).ne' (hq0 w hw)
    have hterm : ∀ w ∈ s, p w - A * q w / B ≤
        p w * (Real.log (p w) - Real.log (q w)) -
          p w * (Real.log A - Real.log B) := by
      intro w hw
      by_cases hpw : p w = 0
      · rw [hpw]
        have hnn : 0 ≤ A * q w / B :=
          div_nonneg (mul_nonneg hApos.le (hq w hw).le) hBpos.le
        simp
        linarith
      · have hpwpos : 0 < p w := (hp w hw).lt_of_ne' hpw
        have hrpos : 0 < (p w / q w) / (A / B) :=
          div_pos (div_pos hpwpos (hq w hw)) (div_pos hApos hBpos)
        have hlog := Real.one_sub_inv_le_log_of_pos hrpos
        rw [Real.log_div (div_pos hpwpos (hq w hw)).ne' (div_pos hApos hBpos).ne',
          Real.log_div hpwpos.ne' (hq w hw).ne',
          Real.log_div hApos.ne' hBpos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpwpos.le
        have hinv : p w * (1 - ((p w / q w) / (A / B))⁻¹) = p w - A * q w / B := by
          field_simp
        rw [hinv] at hmul
        refine hmul.trans_eq ?_
        ring
    have hsumineq : (0 : ℝ) ≤ ∑ w ∈ s,
        (p w * (Real.log (p w) - Real.log (q w)) -
          p w * (Real.log A - Real.log B)) := by
      have hzero : (∑ w ∈ s, (p w - A * q w / B)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ w ∈ s, A * q w / B = A := by
          rw [← Finset.sum_div, ← Finset.mul_sum, ← hB]
          field_simp
        rw [h1, hA]
        ring
      rw [← hzero]
      exact Finset.sum_le_sum hterm
    have hsumscalar : (∑ w ∈ s, scalarKL (p w) (q w)) =
        (∑ w ∈ s, p w * (Real.log (p w) - Real.log (q w))) - A + B := by
      unfold scalarKL
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hA, ← hB]
    have hgroup : (∑ w ∈ s,
        (p w * (Real.log (p w) - Real.log (q w)) -
          p w * (Real.log A - Real.log B))) =
        (∑ w ∈ s, scalarKL (p w) (q w)) - scalarKL A B := by
      rw [hsumscalar]
      unfold scalarKL
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA]
      ring
    rw [hgroup] at hsumineq
    linarith

/-- Derivative of `t ↦ scalarKL t y`. -/
theorem hasDerivAt_scalarKL {t y : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => scalarKL t y) (Real.log t - Real.log y) t := by
  have h1 : HasDerivAt (fun t => t * (Real.log t - Real.log y))
      (1 * (Real.log t - Real.log y) + t * t⁻¹) t := by
    apply HasDerivAt.mul (hasDerivAt_id t)
    exact (Real.hasDerivAt_log ht.ne').sub_const _
  have h2 := (h1.sub (hasDerivAt_id t)).add_const y
  have hteq : (fun t => scalarKL t y) =
      fun t => t * (Real.log t - Real.log y) - t + y := by
    funext x
    simp [scalarKL]
  rw [hteq]
  convert h2 using 1
  · funext x
    simp
  · rw [mul_inv_cancel₀ ht.ne']
    ring

/-- Derivative of `t ↦ scalarKL (1-t) c`. -/
theorem hasDerivAt_scalarKL_one_sub {t c : ℝ} (_ht : 0 < t) (h1t : t < 1) :
    HasDerivAt (fun t => scalarKL (1 - t) c)
      (-(Real.log (1 - t) - Real.log c)) t := by
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun t => Real.log (1 - t) - Real.log c)
      ((1 - t)⁻¹ * (-1)) t := by
    have h := (Real.hasDerivAt_log (by positivity : (1 - t) ≠ 0)).comp t hsub
    exact h.sub_const _
  have hprod := hsub.mul hlog
  have h2 := (hprod.sub hsub).add_const c
  have hteq : (fun t => scalarKL (1 - t) c) =
      fun t => (1 - t) * (Real.log (1 - t) - Real.log c) - (1 - t) + c := by
    funext x
    simp [scalarKL]
  rw [hteq]
  convert h2 using 1
  have hpos : (1 - t) ≠ 0 := by positivity
  field_simp
  ring

/-- Binary Pinsker inequality. -/
theorem binary_pinsker {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    2 * (x - y) ^ 2 ≤ scalarKL x y + scalarKL (1 - x) (1 - y) := by
  classical
  set f : ℝ → ℝ := fun t =>
    scalarKL t y + scalarKL (1 - t) (1 - y) - 2 * (t - y) ^ 2 with hf
  set f' : ℝ → ℝ := fun t =>
    (Real.log t - Real.log y) - (Real.log (1 - t) - Real.log (1 - y)) -
      4 * (t - y) with hf'
  set f'' : ℝ → ℝ := fun t => t⁻¹ + (1 - t)⁻¹ - 4 with hf''
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    have hc1 : Continuous (fun t => scalarKL t y) := by
      unfold scalarKL
      have h1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
      have h2 : Continuous (fun t : ℝ => t * Real.log y) :=
        continuous_id.mul continuous_const
      have h3 : Continuous (fun t : ℝ => t * (Real.log t - Real.log y)) := by
        have heq : (fun t : ℝ => t * (Real.log t - Real.log y)) =
            fun t => t * Real.log t - t * Real.log y := by
          funext t
          ring
        rw [heq]
        exact h1.sub h2
      exact (h3.sub continuous_id).add continuous_const
    have hc2 : Continuous (fun t => scalarKL (1 - t) (1 - y)) := by
      have hcomp : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      unfold scalarKL
      have heq : (fun t : ℝ =>
          (1 - t) * (Real.log (1 - t) - Real.log (1 - y)) - (1 - t) + (1 - y)) =
          fun t => ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - y)) -
            (1 - t) + (1 - y) := by
        funext t
        ring
      rw [heq]
      exact (((hcomp.sub ((continuous_const.sub continuous_id).mul
        continuous_const)).sub (continuous_const.sub continuous_id)).add
        continuous_const)
    have hc3 : Continuous (fun t : ℝ => 2 * (t - y) ^ 2) := by fun_prop
    exact ((hc1.add hc2).sub hc3).continuousOn
  have hfderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1 := hasDerivAt_scalarKL (y := y) ht0
    have h2 := hasDerivAt_scalarKL_one_sub (c := 1 - y) ht0 ht1
    have h3 : HasDerivAt (fun t : ℝ => 2 * (t - y) ^ 2) (4 * (t - y)) t := by
      have h := ((hasDerivAt_id t).sub_const y).pow 2
      have hmul := h.const_mul (2 : ℝ)
      convert hmul using 1
      · funext x
        simp
      · simp
        ring
    have h := (h1.add h2).sub h3
    convert h using 1
  have hf'deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog1 : HasDerivAt (fun t => Real.log (1 - t) - Real.log (1 - y))
        ((1 - t)⁻¹ * (-1)) t := by
      have h := (Real.hasDerivAt_log (by positivity : (1 - t) ≠ 0)).comp t hsub
      exact h.sub_const _
    have hlogt : HasDerivAt (fun t => Real.log t - Real.log y) t⁻¹ t :=
      (Real.hasDerivAt_log ht0.ne').sub_const _
    have hlin : HasDerivAt (fun t : ℝ => 4 * (t - y)) 4 t := by
      have h := ((hasDerivAt_id t).sub_const y).const_mul (4 : ℝ)
      simpa using h
    have h := (hlogt.sub hlog1).sub hlin
    convert h using 1
    simp [hf'']
  have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f'' t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hprod : t * (1 - t) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hprodpos : 0 < t * (1 - t) := by positivity
    have hsum : t⁻¹ + (1 - t)⁻¹ = 1 / (t * (1 - t)) := by
      field_simp [ht0.ne', (sub_pos.mpr ht1).ne']
      ring
    have hge : (4 : ℝ) ≤ 1 / (t * (1 - t)) := by
      have h := one_div_le_one_div_of_le hprodpos hprod
      norm_num at h
      have heq : (1 - t)⁻¹ * t⁻¹ = 1 / (t * (1 - t)) := by
        field_simp
      rwa [heq] at h
    have heq : f'' t = 1 / (t * (1 - t)) - 4 := by
      simp [hf'', hsum]
    rw [heq]
    linarith
  have hconv : ConvexOn ℝ (Set.Icc 0 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hfderiv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf'deriv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hnonneg t ht
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0.le, hy1.le⟩
  have hyint : y ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact ⟨hy0, hy1⟩
  have hf'y : f' y = 0 := by simp [hf']
  have hder0 : derivWithin f (Set.Ioi y) y = 0 := by
    have h := (hfderiv y ⟨hy0, hy1⟩).hasDerivWithinAt (s := Set.Ioi y)
    rw [hf'y] at h
    exact h.derivWithin (uniqueDiffWithinAt_Ioi y)
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero hyint hder0
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hfx := hmin hxI
  have hfy : f y = 0 := by
    simp [hf, scalarKL]
  rw [hfy] at hfx
  simp only [hf, Set.mem_ofPred_eq] at hfx
  linarith

/-- Nonnegativity of the finite divergence when the second law is positive. -/
theorem divergence_nonneg_of_pos {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : IsPmf p) (hq : IsPmf q) (hqpos : ∀ w, 0 < q w) :
    0 ≤ divergence p q := by
  unfold divergence
  apply Finset.sum_nonneg
  intro w _
  exact (sq_nonneg _).trans
    (scalarKL_ge_sqrt_gap (p w) (q w) (hp.1 w) (hq.1 w) (fun _ => hqpos w))

/-- Pinsker's inequality for finite pmfs:
`(1/2) ||p-q||_1^2 ≤ KL(p||q)`. -/
theorem pinsker {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : IsPmf p) (hq : IsPmf q) (hqpos : ∀ w, 0 < q w) :
    (1 / 2) * (∑ w, |p w - q w|) ^ 2 ≤ divergence p q := by
  classical
  set P : W → Prop := fun w => q w ≤ p w with hP
  set s : Finset W := Finset.univ.filter P with hs
  set a : ℝ := ∑ w ∈ s, p w with ha
  set b : ℝ := ∑ w ∈ s, q w with hb
  have hcomp_p : (∑ w ∈ Finset.univ.filter (fun w => ¬ P w), p w) = 1 - a := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ P p
    rw [hp.2] at h
    linarith
  have hcomp_q : (∑ w ∈ Finset.univ.filter (fun w => ¬ P w), q w) = 1 - b := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ P q
    rw [hq.2] at h
    linarith
  have hL1 : (∑ w, |p w - q w|) = 2 * (a - b) := by
    calc (∑ w, |p w - q w|)
        = (∑ w ∈ s, |p w - q w|) +
            ∑ w ∈ Finset.univ.filter (fun w => ¬ P w), |p w - q w| := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ P
            (fun w => |p w - q w|)).symm
      _ = (∑ w ∈ s, (p w - q w)) +
            ∑ w ∈ Finset.univ.filter (fun w => ¬ P w), (q w - p w) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro w hw
            have hle : q w ≤ p w := by
              have := Finset.mem_filter.mp hw
              exact this.2
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          · apply Finset.sum_congr rfl
            intro w hw
            have hle : p w ≤ q w := by
              have hnot := (Finset.mem_filter.mp hw).2
              exact (lt_of_not_ge hnot).le
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            ring
      _ = (a - b) + ((1 - b) - (1 - a)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcomp_q, hcomp_p,
            ← ha, ← hb]
      _ = 2 * (a - b) := by ring
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun w _ => hp.1 w)
  have ha1 : a ≤ 1 := by
    have h : (∑ w ∈ s, p w) ≤ ∑ w, p w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P Finset.univ)
        (fun w _ _ => hp.1 w)
    rwa [hp.2] at h
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun w _ => hq.1 w)
  have hb1 : b ≤ 1 := by
    have h : (∑ w ∈ s, q w) ≤ ∑ w, q w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P Finset.univ)
        (fun w _ _ => hq.1 w)
    rwa [hq.2] at h
  by_cases hb01 : 0 < b ∧ b < 1
  · have hblock1 : scalarKL a b ≤ ∑ w ∈ s, scalarKL (p w) (q w) :=
      scalarKL_sum_ge (fun w _ => hp.1 w) (fun w _ => hqpos w)
    have hblock2 : scalarKL (1 - a) (1 - b) ≤
        ∑ w ∈ Finset.univ.filter (fun w => ¬ P w), scalarKL (p w) (q w) := by
      have h := scalarKL_sum_ge (s := Finset.univ.filter (fun w => ¬ P w))
        (fun w _ => hp.1 w) (fun w _ => hqpos w)
      rwa [hcomp_p, hcomp_q] at h
    have hdivsplit : divergence p q =
        (∑ w ∈ s, scalarKL (p w) (q w)) +
          ∑ w ∈ Finset.univ.filter (fun w => ¬ P w), scalarKL (p w) (q w) := by
      unfold divergence
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ P
        (fun w => scalarKL (p w) (q w))).symm
    have hbin := binary_pinsker ha0 ha1 hb01.1 hb01.2
    rw [hL1]
    have htarget : (1 / 2 : ℝ) * (2 * (a - b)) ^ 2 = 2 * (a - b) ^ 2 := by ring
    rw [htarget, hdivsplit]
    exact hbin.trans (add_le_add hblock1 hblock2)
  · have hab : a = b := by
      have hb01' : b = 0 ∨ b = 1 := by
        by_contra hne
        push Not at hne
        apply hb01
        exact ⟨hb0.lt_of_ne' hne.1, hb1.lt_of_ne hne.2⟩
      rcases hb01' with hbz | hbo
      · have hsempty : s = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro w hw
          have hle : q w ≤ ∑ x ∈ s, q x :=
            Finset.single_le_sum (fun x _ => hq.1 x) hw
          rw [← hb, hbz] at hle
          exact absurd hle (not_le_of_gt (hqpos w))
        rw [hsempty] at ha
        simp [ha, hbz]
      · have hcompq0 : (∑ w ∈ Finset.univ.filter (fun w => ¬ P w), q w) = 0 := by
          rw [hcomp_q, hbo]
          ring
        have hempty : Finset.univ.filter (fun w => ¬ P w) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro w hw
          have hle : q w ≤
              ∑ x ∈ Finset.univ.filter (fun w => ¬ P w), q x :=
            Finset.single_le_sum (fun x _ => hq.1 x) hw
          rw [hcompq0] at hle
          exact absurd hle (not_le_of_gt (hqpos w))
        have hcomp_p0 : (∑ w ∈ Finset.univ.filter (fun w => ¬ P w), p w) = 0 := by
          rw [hempty]
          simp
        rw [hcomp_p] at hcomp_p0
        have : a = 1 := by linarith
        rw [this, hbo]
    rw [hL1, hab]
    simp
    exact divergence_nonneg_of_pos hp hq hqpos

/-- Marginalizing contracts the `l1` distance, for any coordinate map. -/
theorem l1_marginalAlong_le {L m : ℕ} (e : Fin m → Fin L)
    (p q : (Fin L → DNA) → ℝ) :
    (∑ v, |marginalAlong e p v - marginalAlong e q v|) ≤
      ∑ u, |p u - q u| := by
  classical
  have hdiff : ∀ v : Fin m → DNA,
      marginalAlong e p v - marginalAlong e q v =
        ∑ u ∈ Finset.univ.filter (fun u => (fun j => u (e j)) = v), (p u - q u) := by
    intro v
    simp only [marginalAlong, Finset.sum_filter, funext_iff]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp
  calc (∑ v, |marginalAlong e p v - marginalAlong e q v|)
      = ∑ v, |∑ u ∈ Finset.univ.filter (fun u => (fun j => u (e j)) = v),
          (p u - q u)| := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hdiff v]
    _ ≤ ∑ v, ∑ u ∈ Finset.univ.filter (fun u => (fun j => u (e j)) = v),
          |p u - q u| := by
        apply Finset.sum_le_sum
        intro v _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u, |p u - q u| := by
        exact Finset.sum_fiberwise_of_maps_to
          (fun u _ => Finset.mem_univ (fun j => u (e j))) _

end Pinsker

/-! ## 5. Mass bound and the KL theorem -/

section Main

/-- The channel at 5% noise sends every clean word to a positive-probability
output word. -/
theorem baseChannel_520_pos (a b : DNA) : 0 < baseChannel (1 / 20) a b := by
  unfold baseChannel
  split_ifs <;> norm_num

/-- The noisy law of a pmf is everywhere positive. -/
theorem transform_pos_of_pmf {L : ℕ} {p : (Fin L → DNA) → ℝ} (hp : IsPmf p)
    (y : Fin L → DNA) : 0 < transform (1 / 20) p y := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra hnone
    push Not at hnone
    have hz : ∀ x, p x = 0 := fun x => le_antisymm (hnone x) (hp.1 x)
    have hsum := hp.2
    simp [hz] at hsum
  unfold transform
  apply Finset.sum_pos'
  · intro u _
    exact mul_nonneg (hp.1 u) (Finset.prod_nonneg (fun i _ =>
      (baseChannel_520_pos (u i) (y i)).le))
  · refine ⟨x, Finset.mem_univ x, ?_⟩
    simpa [readChannel] using mul_pos hx
      (Finset.prod_pos (fun i _ => baseChannel_520_pos (x i) (y i)))

/-- Tensor channel on a difference is the difference of tensor channels. -/
theorem tensorK_sub {m : ℕ} (f g : (Fin m → DNA) → ℝ) :
    tensorK (fun u => f u - g u) = fun v => tensorK f v - tensorK g v := by
  funext v
  simp [tensorK, transform, Finset.sum_sub_distrib, sub_mul]

/-- Mass bound: a line-zero function with values in `(1/h)ℤ` and at least
`2^m` support points has `l1` mass at least `2^m / h`. -/
theorem mass_ge_of_integer {m : ℕ} {f : (Fin m → DNA) → ℝ} {h : ℕ}
    (hh : 0 < h) (hf : f ≠ 0) (hl : LineZero f)
    (hgrid : ∀ v, ∃ z : ℤ, f v = (z : ℝ) / (h : ℝ)) :
    (2 ^ m : ℝ) / (h : ℝ) ≤ ∑ v, |f v| := by
  classical
  have hsupp : 2 ^ m ≤ suppCard f := support_ge_pow hf hl
  have hnn : ∀ v ∈ Finset.univ.filter (fun v => f v ≠ 0), (1 : ℝ) / (h : ℝ) ≤ |f v| := by
    intro v hv
    have hfv : f v ≠ 0 := (Finset.mem_filter.mp hv).2
    obtain ⟨z, hz⟩ := hgrid v
    have hzne : z ≠ 0 := by
      intro hz0
      apply hfv
      rw [hz, hz0]
      simp
    have hzabs : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by simp
        _ ≤ (|z| : ℤ) := by exact_mod_cast h1
        _ = |(z : ℝ)| := by simp
    have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    rw [hz, abs_div, abs_of_pos hpos]
    calc (1 : ℝ) / (h : ℝ) = 1 / (h : ℝ) := rfl
      _ ≤ |(z : ℝ)| / (h : ℝ) :=
          div_le_div_of_nonneg_right hzabs hpos.le
  have hcard : (Finset.univ.filter (fun v => f v ≠ 0)).card = suppCard f := by
    rw [suppCard, Fintype.card_subtype]
  calc (2 ^ m : ℝ) / (h : ℝ)
      ≤ (suppCard f : ℝ) / (h : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by exact_mod_cast hh.le)
        exact_mod_cast hsupp
    _ = ∑ _v ∈ Finset.univ.filter (fun v => f v ≠ 0), (1 : ℝ) / (h : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => f v ≠ 0), |f v| :=
        Finset.sum_le_sum hnn
    _ ≤ ∑ v, |f v| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => abs_nonneg _)

/-- The main KL bound at a first nonvanishing marginal. -/
theorem kl_ge_of_first_marginal {L m : ℕ} {p q : (Fin L → DNA) → ℝ}
    (hp : IsPmf p) (hq : IsPmf q) {e : Fin m → Fin L} (he : Function.Injective e)
    (hmarg : marginalAlong e (fun u => p u - q u) ≠ 0)
    (hlow : ∀ k : ℕ, k < m → ∀ e' : Fin k → Fin L, Function.Injective e' →
      marginalAlong e' (fun u => p u - q u) = 0)
    {h : ℕ} (hh : 0 < h)
    (hgrid : ∀ v, ∃ z : ℤ,
      marginalAlong e (fun u => p u - q u) v = (z : ℝ) / (h : ℝ)) :
    (1 / 2) * (4 * lambda5 ^ 2) ^ m / (h : ℝ) ^ 2 ≤
      divergence (transform (1 / 20) p) (transform (1 / 20) q) := by
  classical
  set D : (Fin L → DNA) → ℝ := fun u => p u - q u with hD
  have hline : LineZero (marginalAlong e D) :=
    lineZero_marginalAlong_of_lower he hlow
  have hcollapse : tensorK (marginalAlong e D) =
      fun v => lambda5 ^ m * marginalAlong e D v := tensorK_collapse hline
  have hdiff : ∀ v,
      marginalAlong e (transform (1 / 20) p) v -
          marginalAlong e (transform (1 / 20) q) v =
        lambda5 ^ m * marginalAlong e D v := by
    intro v
    calc marginalAlong e (transform (1 / 20) p) v -
          marginalAlong e (transform (1 / 20) q) v
        = tensorK (marginalAlong e p) v - tensorK (marginalAlong e q) v := by
          rw [marginalAlong_transform he p, marginalAlong_transform he q]
      _ = tensorK (fun x => marginalAlong e p x - marginalAlong e q x) v := by
          rw [tensorK_sub]
      _ = tensorK (marginalAlong e D) v := by
          rw [marginalAlong_sub]
      _ = lambda5 ^ m * marginalAlong e D v := by
          rw [hcollapse]
  have hlam : 0 < lambda5 := by unfold lambda5; norm_num
  have hmassl1 : (2 ^ m : ℝ) / (h : ℝ) ≤ ∑ v, |marginalAlong e D v| :=
    mass_ge_of_integer hh hmarg hline hgrid
  have hmargl1 : (lambda5 ^ m) * ((2 ^ m : ℝ) / (h : ℝ)) ≤
      ∑ v, |marginalAlong e (transform (1 / 20) p) v -
        marginalAlong e (transform (1 / 20) q) v| := by
    have heq : (∑ v, |marginalAlong e (transform (1 / 20) p) v -
          marginalAlong e (transform (1 / 20) q) v|) =
        lambda5 ^ m * ∑ v, |marginalAlong e D v| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hdiff v, abs_mul, abs_of_pos (pow_pos hlam m)]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmassl1 (pow_pos hlam m).le
  have hcontract : (∑ v, |marginalAlong e (transform (1 / 20) p) v -
        marginalAlong e (transform (1 / 20) q) v|) ≤
      ∑ u, |transform (1 / 20) p u - transform (1 / 20) q u| :=
    l1_marginalAlong_le e _ _
  have hpinsker := pinsker
    (transform_isPmf (1 / 20) (by norm_num) (by norm_num) p hp)
    (transform_isPmf (1 / 20) (by norm_num) (by norm_num) q hq)
    (fun y => transform_pos_of_pmf hq y)
  have hsq : (lambda5 ^ m * ((2 ^ m : ℝ) / (h : ℝ))) ^ 2 ≤
      (∑ u, |transform (1 / 20) p u - transform (1 / 20) q u|) ^ 2 := by
    apply pow_le_pow_left₀ _ _ 2
    · positivity
    · exact hmargl1.trans hcontract
  have halg : (1 / 2 : ℝ) * (4 * lambda5 ^ 2) ^ m / (h : ℝ) ^ 2 =
      (1 / 2) * (lambda5 ^ m * ((2 ^ m : ℝ) / (h : ℝ))) ^ 2 := by
    rw [mul_pow]
    field_simp
    ring_nf
    have h42 : (2 : ℝ) ^ (m * 2) = (4 : ℝ) ^ m := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul, mul_comm m 2]
    rw [h42]
  rw [halg]
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans hpinsker

/-- The bound at order at least two. -/
theorem kl_ge_of_first_marginal_sq {L m : ℕ} {p q : (Fin L → DNA) → ℝ}
    (hp : IsPmf p) (hq : IsPmf q) {e : Fin m → Fin L} (he : Function.Injective e)
    (hmarg : marginalAlong e (fun u => p u - q u) ≠ 0)
    (hlow : ∀ k : ℕ, k < m → ∀ e' : Fin k → Fin L, Function.Injective e' →
      marginalAlong e' (fun u => p u - q u) = 0)
    {h : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    (hgrid : ∀ v, ∃ z : ℤ,
      marginalAlong e (fun u => p u - q u) v = (z : ℝ) / (h : ℝ)) :
    8 * lambda5 ^ 4 / (h : ℝ) ^ 2 ≤
      divergence (transform (1 / 20) p) (transform (1 / 20) q) := by
  have hbase : (1 : ℝ) ≤ 4 * lambda5 ^ 2 := by
    unfold lambda5
    norm_num
  have hpow : (4 * lambda5 ^ 2) ^ 2 ≤ (4 * lambda5 ^ 2) ^ m :=
    pow_le_pow_right₀ hbase hm
  have hmain := kl_ge_of_first_marginal hp hq he hmarg hlow hh hgrid
  have hpos : 0 ≤ (8 * lambda5 ^ 4 : ℝ) / (h : ℝ) ^ 2 := by positivity
  have heq : 8 * lambda5 ^ 4 / (h : ℝ) ^ 2 =
      (1 / 2) * (4 * lambda5 ^ 2) ^ 2 / (h : ℝ) ^ 2 := by ring
  rw [heq]
  refine le_trans ?_ hmain
  gcongr

/-- The same-length `L/B^4` form. -/
theorem kl_ge_LB {L m : ℕ} {p q : (Fin L → DNA) → ℝ}
    (hp : IsPmf p) (hq : IsPmf q) {e : Fin m → Fin L} (he : Function.Injective e)
    (hmarg : marginalAlong e (fun u => p u - q u) ≠ 0)
    (hlow : ∀ k : ℕ, k < m → ∀ e' : Fin k → Fin L, Function.Injective e' →
      marginalAlong e' (fun u => p u - q u) = 0)
    {h B : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (hL : 2 ≤ L) (hLh : L ≤ h) (hhB : h ≤ B)
    (hgrid : ∀ v, ∃ z : ℤ,
      marginalAlong e (fun u => p u - q u) v = (z : ℝ) / (h : ℝ)) :
    8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 ≤
      divergence (transform (1 / 20) p) (transform (1 / 20) q) := by
  have hmain := kl_ge_of_first_marginal_sq hp hq he hmarg hlow hh hm hgrid
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hL.trans (hLh.trans hhB))
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  have hfrac : (L : ℝ) / (B : ℝ) ^ 4 ≤ 1 / (h : ℝ) ^ 2 := by
    have h1 : (h : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ hhpos.le _ 2
      exact_mod_cast hhB
    have h2 : (L : ℝ) / (B : ℝ) ^ 4 ≤ 1 / (B : ℝ) ^ 2 := by
      have hB4pos : (0 : ℝ) < (B : ℝ) ^ 4 := by positivity
      rw [div_le_iff₀ hB4pos]
      have hLB : (L : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hLh.trans hhB)
      have hBB : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
      have heq : (1 / (B : ℝ) ^ 2) * (B : ℝ) ^ 4 = (B : ℝ) ^ 2 := by
        field_simp
      rw [heq]
      exact hLB.trans hBB
    exact h2.trans (one_div_le_one_div_of_le (by positivity) h1)
  have hcoef : 0 ≤ 8 * lambda5 ^ 4 := by positivity
  have hle : 8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 ≤
      8 * lambda5 ^ 4 / (h : ℝ) ^ 2 := by
    have heq1 : 8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 =
        (8 * lambda5 ^ 4) * ((L : ℝ) / (B : ℝ) ^ 4) := by ring
    have heq2 : 8 * lambda5 ^ 4 / (h : ℝ) ^ 2 =
        (8 * lambda5 ^ 4) * (1 / (h : ℝ) ^ 2) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hfrac hcoef
  exact hle.trans hmain

end Main

/-! ## 6. Same-length circular window laws -/

section Class

open ExactReadLikelihood FiniteReadRecoveryGenome

/-- The uniform-start oriented circular read law as a count over length. -/
theorem readLaw_count (S : DNAGenome) (L : ℕ) (w : Fin L → DNA) :
    readLaw S L w = (readCount S L w : ℝ) / (S.len : ℝ) :=
  circularReadPMF_eq_count S L w

/-- Same-length circular window-law marginals have entries in `(1/h)ℤ`. -/
theorem marginal_readLaw_grid {L m : ℕ} {S T : DNAGenome}
    (hlen : S.len = T.len) (e : Fin m → Fin L) (v : Fin m → DNA) :
    ∃ z : ℤ, marginalAlong e (fun u => readLaw S L u - readLaw T L u) v =
      (z : ℝ) / (S.len : ℝ) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ∑ u ∈ Finset.univ.filter
      (fun u => ∀ j, u (e j) = v j), readCount S L u := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∑ u ∈ Finset.univ.filter
      (fun u => ∀ j, u (e j) = v j), readCount T L u := ⟨_, rfl⟩
  refine ⟨(A : ℤ) - (B : ℤ), ?_⟩
  have hterm : ∀ u ∈ Finset.univ.filter (fun u => ∀ j, u (e j) = v j),
      readLaw S L u - readLaw T L u =
        (((readCount S L u : ℤ) - (readCount T L u : ℤ)) : ℝ) / (S.len : ℝ) := by
    intro u _
    rw [readLaw_count, readLaw_count, ← hlen, div_sub_div_same]
    norm_cast
  calc marginalAlong e (fun u => readLaw S L u - readLaw T L u) v
      = ∑ u ∈ Finset.univ.filter (fun u => ∀ j, u (e j) = v j),
          (readLaw S L u - readLaw T L u) := by
        show (∑ u, if (∀ j, u (e j) = v j) then
          readLaw S L u - readLaw T L u else 0) = _
        rw [← Finset.sum_filter]
    _ = ∑ u ∈ Finset.univ.filter (fun u => ∀ j, u (e j) = v j),
          (((readCount S L u : ℤ) - (readCount T L u : ℤ)) : ℝ) /
            (S.len : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = ((((A : ℤ) - (B : ℤ) : ℤ)) : ℝ) / (S.len : ℝ) := by
        have hS : (∑ u ∈ Finset.univ.filter (fun u => ∀ j, u (e j) = v j),
            ((readCount S L u : ℤ) : ℝ)) = ((A : ℤ) : ℝ) := by
          rw [← Int.cast_sum, ← Nat.cast_sum, ← hA]
        have hT : (∑ u ∈ Finset.univ.filter (fun u => ∀ j, u (e j) = v j),
            ((readCount T L u : ℤ) : ℝ)) = ((B : ℤ) : ℝ) := by
          rw [← Int.cast_sum, ← Nat.cast_sum, ← hB]
        have hbridge : ((((A : ℤ)) : ℝ) - (((B : ℤ)) : ℝ)) =
            ((((A : ℤ) - (B : ℤ) : ℤ)) : ℝ) := (Int.cast_sub _ _).symm
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hS, hT, hbridge]

/-- Same-length #506-class separation.  The order-one hypothesis is the
vanishing of every one-coordinate marginal of the clean window-law
difference (equal one-letter compositions; this is what `k* >= 2` gives). -/
theorem same_length_class_kl_ge {B L : ℕ} (hL : 2 ≤ L) {S T : DNAGenome}
    (hS : CleanBoundaryL.InClass B L S) (hT : CleanBoundaryL.InClass B L T)
    (hlen : S.len = T.len) (hrot : ¬ IsRotation T S)
    (hcomp : ∀ e : Fin 1 → Fin L, Function.Injective e →
      marginalAlong e (fun u => readLaw S L u - readLaw T L u) = 0) :
    8 * lambda5 ^ 4 * (L : ℝ) / (B : ℝ) ^ 4 ≤
      divergence (AssemblyP1.Noisy5AdjacentLower.noisy5Law S L)
        (AssemblyP1.Noisy5AdjacentLower.noisy5Law T L) := by
  classical
  have hpS : IsPmf (readLaw S L) := circularReadPMF_isPmf S L
  have hpT : IsPmf (readLaw T L) := circularReadPMF_isPmf T L
  have hne : readLaw S L ≠ readLaw T L := by
    intro he
    exact hrot (AssemblyP1.SingletonLengthSeparation.equal_law_rotation S T L hL
      hS.1 hS.2.2.2 hT.1 hT.2.2.2 he.symm)
  have hD0 : (fun u => readLaw S L u - readLaw T L u) ≠ 0 := by
    intro hzero
    apply hne
    funext u
    have := congrFun hzero u
    simp at this
    linarith
  obtain ⟨m, e, heinj, hmarg, hlow⟩ := exists_first_marginal hD0
  have htotal0 : ∀ e0 : Fin 0 → Fin L,
      marginalAlong e0 (fun u => readLaw S L u - readLaw T L u) = 0 := by
    intro e0
    funext v
    simp [marginalAlong, Finset.sum_sub_distrib, hpS.2, hpT.2]
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    interval_cases m
    · exact hmarg (htotal0 e)
    · exact hmarg (hcomp e heinj)
  have hmain := kl_ge_LB hpS hpT heinj hmarg hlow S.len_pos hm2 hL hS.2.1 hS.2.2.1
    (fun v => marginal_readLaw_grid hlen e v)
  simpa [AssemblyP1.Noisy5AdjacentLower.noisy5Law, noisyLaw] using hmain

end Class

end AssemblyP1.Noisy5SameLengthSeparation
