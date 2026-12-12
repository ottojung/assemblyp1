import AssemblyP1.Noisy5BLPhase

/-!
# Support invariance under the Galois action (#506, §4.3)

This module formalizes the first step of the audited §4.3 phase reconstruction:
`σ_u(F(a)) = F(ua)` for `u` coprime to `L`, hence `F(a) = 0 ↔ F(ua) = 0`.
The support of `F` is therefore a union of full order classes.

The Fourier value is first written as the evaluation at the primitive root
`ω = stdAddChar 1` of a rational polynomial with nonnegative integer
coefficients. If it vanishes, then the cyclotomic polynomial divides that
polynomial, and every primitive conjugate `ω^u` is also a root.
-/

namespace AssemblyP1.Noisy5BLSupport

open Finset Polynomial
open SourceFaithfulIs ResearchQuestions Noisy5BLUniqueness Noisy5BLMoments Noisy5BLFourier
open scoped BigOperators Classical

variable {L : ℕ}

/-- The primitive `L`-th root `ω = stdAddChar 1`. -/
noncomputable def omega [NeZero L] : ℂ := ZMod.stdAddChar (N := L) (1 : ZMod L)

/-- Every value of the standard character is a power of `ω`. -/
theorem stdAddChar_eq_omega_pow [NeZero L] (y : ZMod L) :
    ZMod.stdAddChar y = omega (L := L) ^ y.val := by
  have h : y = y.val • (1 : ZMod L) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [h]
  rw [AddChar.map_nsmul_eq_pow]
  rfl

/-- `ω` is a primitive `L`-th root of unity. -/
theorem omega_primitive [NeZero L] : IsPrimitiveRoot (omega (L := L)) L := by
  constructor
  · rw [omega, ← AddChar.map_nsmul_eq_pow,
      show (L : ℕ) • (1 : ZMod L) = 0 by rw [nsmul_eq_mul, mul_one, ZMod.natCast_self],
      AddChar.map_zero_eq_one]
  · intro l hl
    rw [omega, ← AddChar.map_nsmul_eq_pow,
      show (l : ℕ) • (1 : ZMod L) = (l : ZMod L) by rw [nsmul_eq_mul, mul_one]] at hl
    exact (ZMod.natCast_eq_zero_iff l L).mp
      ((AddChar.IsPrimitive.zmod_char_eq_one_iff L (ZMod.isPrimitive_stdAddChar L)
        (l : ZMod L)).mp hl)

/-- A vanishing polynomial at a primitive root vanishes at every primitive
conjugate. -/
theorem aeval_pow_of_coprime {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    {P : ℚ[X]} (hP : Polynomial.aeval ζ P = 0) {u : ℕ} (hu : Nat.Coprime u n) :
    Polynomial.aeval (ζ ^ u) P = 0 := by
  have hζu : IsPrimitiveRoot (ζ ^ u) n := hζ.pow_of_coprime u hu
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd_iff.mpr hP
  have hcyc : cyclotomic n ℚ ∣ P := by
    simpa [cyclotomic_eq_minpoly_rat hζ hn] using hdvd
  have hroot : Polynomial.aeval (ζ ^ u) (cyclotomic n ℚ) = 0 := by
    rw [cyclotomic_eq_minpoly_rat hζu hn]
    exact minpoly.aeval ℚ (ζ ^ u)
  obtain ⟨q, hq⟩ := hcyc
  rw [hq, map_mul, hroot, zero_mul]

/-- The rational polynomial whose value at `ω` is `F(a)`. -/
noncomputable def FourPoly [NeZero L] (w : Fin L → DNA) (a : ZMod L) : ℚ[X] :=
  ∑ x : ZMod L, Polynomial.C ((zword w x).val + 1 : ℚ) * Polynomial.X ^ ((a * x).val)

/-- `F(a)` is the evaluation of `FourPoly` at the primitive root `ω`. -/
theorem Four_eq_eval [NeZero L] (w : Fin L → DNA) (a : ZMod L) :
    Four w a = (FourPoly w a).eval₂ (algebraMap ℚ ℂ) (omega (L := L)) := by
  unfold Four FourPoly
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    stdAddChar_eq_omega_pow]
  congr 1
  simp [gDNA]

/-- `ω ^ L = 1`. -/
theorem omega_pow_L [NeZero L] : omega (L := L) ^ L = 1 :=
  (omega_primitive (L := L)).pow_eq_one

/-- Powers of `ω` only depend on the exponent modulo `L`. -/
theorem omega_pow_mod [NeZero L] (k : ℕ) : omega (L := L) ^ (k % L) = omega (L := L) ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k L]
  rw [pow_add, pow_mul, omega_pow_L, one_pow, mul_one]

/-- Multiplying by a unit does not change whether a Fourier value vanishes. -/
theorem Four_eq_zero_iff_unit_mul [NeZero L] (w : Fin L → DNA) (a : ZMod L)
    (U : (ZMod L)ˣ) :
    Four w ((U : ZMod L) * a) = 0 ↔ Four w a = 0 := by
  have hstep : ∀ (b : ZMod L) (V : (ZMod L)ˣ),
      Four w b = 0 → Four w ((V : ZMod L) * b) = 0 := by
    intro b V h
    have hu : Nat.Coprime ((V : ZMod L).val) L := ZMod.val_coe_unit_coprime V
    have hP : Polynomial.aeval (omega (L := L)) (FourPoly w b) = 0 := by
      rw [Polynomial.aeval_def]
      rwa [← Four_eq_eval]
    have hPow := aeval_pow_of_coprime (omega_primitive (L := L)) (NeZero.pos L) hP hu
    have hPow' : (FourPoly w b).eval₂ (algebraMap ℚ ℂ)
        (omega (L := L) ^ (V : ZMod L).val) = 0 := by
      simpa [Polynomial.aeval_def] using hPow
    have hFour : Four w ((V : ZMod L) * b) =
        (FourPoly w b).eval₂ (algebraMap ℚ ℂ) (omega (L := L) ^ (V : ZMod L).val) := by
      rw [Four_eq_eval]
      unfold FourPoly
      simp_rw [Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp_rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      have hExp : omega (L := L) ^ ((V : ZMod L) * b * x).val =
          (omega (L := L) ^ (V : ZMod L).val) ^ (b * x).val := by
        rw [← pow_mul, show (V : ZMod L) * b * x = (V : ZMod L) * (b * x) by ring,
          ZMod.val_mul, omega_pow_mod]
      rw [hExp]
    rw [hFour]
    exact hPow'
  constructor
  · intro h
    have h' := hstep ((U : ZMod L) * a) U⁻¹ h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h'
  · exact hstep a U

end AssemblyP1.Noisy5BLSupport
