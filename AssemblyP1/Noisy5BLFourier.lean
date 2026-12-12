import AssemblyP1.Noisy5BLMoments

/-!
# Fourier products from scalar moments (#506, §4.2 Lemma 4.2)

This module formalizes Lemma 4.2 of `full-read-nstar-sharp-506.md`: for
`a_1,…,a_r ∈ Z_L` with `∑ a_ℓ = 0` and `r ≤ 9`, the zero-sum Fourier product
`∏_ℓ F(a_ℓ)` (with `F(a) = ∑_x g(S_x) ω^{ax}`) is a fixed linear combination of
the scalar moments `D_r^{scal}(0,t_2,…,t_r)`.

The additive character `ω^{a x}` is Mathlib's `ZMod.stdAddChar`, so all
exponent arithmetic is done in `ZMod L` rather than on `Nat` representatives.
-/

namespace AssemblyP1.Noisy5BLFourier

open Finset
open SourceFaithfulIs ResearchQuestions Noisy5BLUniqueness Noisy5BLMoments
open scoped BigOperators Classical

variable {L : ℕ}

/-- The word `w : Fin L → DNA` read as a function on `ZMod L`. -/
noncomputable def zword [NeZero L] (w : Fin L → DNA) : ZMod L → DNA :=
  fun a => w ((ZMod.finEquiv L).symm a)

theorem zword_apply [NeZero L] (w : Fin L → DNA) (a : Fin L) :
    zword w (ZMod.finEquiv L a) = w a := by
  simp [zword]

theorem zword_add [NeZero L] (w : Fin L → DNA) (a b : Fin L) :
    zword w (ZMod.finEquiv L a + ZMod.finEquiv L b) = w (a + b) := by
  rw [← map_add]
  simp [zword]

/-- The Fourier transform `F(a) = ∑_x g(S_x) ω^{ax}`. -/
noncomputable def Four [NeZero L] (w : Fin L → DNA) (a : ZMod L) : ℂ :=
  ∑ x : ZMod L, gDNA (zword w x) * ZMod.stdAddChar (a * x)

/-- The scalar moment on `ZMod L` offsets. -/
noncomputable def DscalZ [NeZero L] (w : Fin L → DNA) {r : ℕ} (t : Fin r → ZMod L) : ℂ :=
  ∑ x : ZMod L, ∏ i : Fin r, gDNA (zword w (x + t i))

/-- An additive character turns a sum into a product. -/
theorem AddChar.map_sum {A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [AddChar.map_zero_eq_one]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Reindexing the `Fin (r+1)` coordinates as a first coordinate plus a
`Fin r` tuple, with the tuple added to the first coordinate. -/
noncomputable def consAddEquiv (L r : ℕ) : (ZMod L × (Fin r → ZMod L)) ≃
    (Fin (r + 1) → ZMod L) where
  toFun p := Fin.cons p.1 (fun j => p.1 + p.2 j)
  invFun x := (x 0, fun j => x j.succ - x 0)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp
  right_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

theorem consAddEquiv_apply (L r : ℕ) (x0 : ZMod L) (t : Fin r → ZMod L) :
    consAddEquiv L r (x0, t) = Fin.cons x0 (fun j => x0 + t j) := rfl

/-- The bridge from `ZMod L` offsets to the original `Fin L` offsets. -/
theorem DscalZ_eq_Dscal [NeZero L] (w : Fin L → DNA) {r : ℕ} (t : Fin r → Fin L) :
    DscalZ w (fun i => ZMod.finEquiv L (t i)) = Dscal w t := by
  classical
  unfold DscalZ Dscal
  rw [← Equiv.sum_comp (ZMod.finEquiv L).toEquiv (fun x : ZMod L =>
    ∏ i : Fin r, gDNA (zword w (x + ZMod.finEquiv L (t i))))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  exact zword_add w x (t i)


theorem cons_add_eq {r : ℕ} (x0 : ZMod L) (t : Fin r → ZMod L) :
    Fin.cons x0 (fun j => x0 + t j) = fun i => x0 + (Fin.cons (0 : ZMod L) t : Fin (r + 1) → ZMod L) i := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Lemma 4.2 of the audited note: a zero-sum Fourier product of order `r+1`
is the scalar-moment sum over the last `r` offsets. -/
theorem prod_Four_eq_sum_DscalZ [NeZero L] (w : Fin L → DNA) {r : ℕ}
    (a : Fin (r + 1) → ZMod L) (ha : ∑ i, a i = 0) :
    ∏ i : Fin (r + 1), Four w (a i) =
      ∑ t : Fin r → ZMod L,
        DscalZ w ((Fin.cons (0 : ZMod L) t) : Fin (r + 1) → ZMod L) * ZMod.stdAddChar (∑ j : Fin r, a j.succ * t j) := by
  classical
  unfold Four
  rw [Fintype.prod_sum]
  rw [← Equiv.sum_comp (consAddEquiv L r) (fun x : Fin (r + 1) → ZMod L =>
    ∏ i : Fin (r + 1), gDNA (zword w (x i)) * ZMod.stdAddChar (a i * x i))]
  have hstep : ∀ (x0 : ZMod L) (t : Fin r → ZMod L),
      (∏ i : Fin (r + 1), gDNA (zword w ((consAddEquiv L r) (x0, t) i)) *
        ZMod.stdAddChar (a i * (consAddEquiv L r) (x0, t) i))
      = (∏ i : Fin (r + 1), gDNA (zword w (x0 + (Fin.cons (0 : ZMod L) t : Fin (r + 1) → ZMod L) i))) *
        ZMod.stdAddChar (∑ j : Fin r, a j.succ * t j) := by
    intro x0 t
    rw [consAddEquiv_apply, cons_add_eq, Finset.prod_mul_distrib]
    have hchar : (∏ i : Fin (r + 1),
          ZMod.stdAddChar (a i * (x0 + (Fin.cons (0 : ZMod L) t : Fin (r + 1) → ZMod L) i)))
        = ZMod.stdAddChar (∑ j : Fin r, a j.succ * t j) := by
      rw [← AddChar.map_sum]
      congr 1
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha, zero_mul, zero_add]
      rw [Fin.sum_univ_succ]
      simp
    rw [hchar]
  simp_rw [hstep]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  rfl


/-- Scalar moments on `ZMod L` offsets agree for profile-equivalent words. -/
theorem profileEq_imp_DscalZ [NeZero L] {w w' : Fin L → DNA} (h : ProfileEq w w')
    {r : ℕ} (hr1 : 1 ≤ r) (hr9 : r ≤ 9) (t : Fin r → ZMod L) :
    DscalZ w t = DscalZ w' t := by
  have h1 : DscalZ w t = Dscal w (fun i => (ZMod.finEquiv L).symm (t i)) := by
    rw [← DscalZ_eq_Dscal w (fun i => (ZMod.finEquiv L).symm (t i))]
    simp
  have h2 : DscalZ w' t = Dscal w' (fun i => (ZMod.finEquiv L).symm (t i)) := by
    rw [← DscalZ_eq_Dscal w' (fun i => (ZMod.finEquiv L).symm (t i))]
    simp
  rw [h1, h2]
  exact profileEq_imp_Dscal h hr1 hr9 _

/-- Every zero-sum Fourier product of order `≤ 9` is determined by the
order-`≤ 9` one-hot profile. -/
theorem prod_Four_eq_of_profileEq [NeZero L] {w w' : Fin L → DNA}
    (h : ProfileEq w w') {r : ℕ} (hr : r + 1 ≤ 9)
    (a : Fin (r + 1) → ZMod L) (ha : ∑ i, a i = 0) :
    ∏ i : Fin (r + 1), Four w (a i) = ∏ i : Fin (r + 1), Four w' (a i) := by
  rw [prod_Four_eq_sum_DscalZ w a ha, prod_Four_eq_sum_DscalZ w' a ha]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [profileEq_imp_DscalZ h (by omega) hr]

end AssemblyP1.Noisy5BLFourier
