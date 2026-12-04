import AssemblyP1.Issue94Complete
import AssemblyP1.ScalarPrimitiveSpellings
import AssemblyP1.FiniteReadRecoveryP2Bridge
import AssemblyP1.PrimitiveP2UniformSeparation

/-! The paper's one-sided length-window identifiability theorem.
Only the truth is primitive P2; competitors need not be primitive or P2. -/
namespace AssemblyP1.OneSidedP2LengthWindow

open AssemblyP1.SourceFaithfulIs AssemblyP1.OrientedRigidity
open AssemblyP1.PopulationReduction AssemblyP1.PopulationUniqueness
open AssemblyP1.PopulationGibbs AssemblyP1.FiniteReadRecoveryGenome
open AssemblyP1.FiniteReadRecoveryP2Bridge

variable {α : Type} [DecidableEq α] [Fintype α]

theorem complete_spectrum_unique {G L : ℕ} (hG : 0 < G) (hL : 2 ≤ L)
    (S D : Fin G → α) (hPrim : PopulationReduction.IsPrimitive S) (hP2 : P2 hG L S)
    (hspec : specCount (L := L) hG S = specCount (L := L) hG D) :
    RotEquiv hG D S :=
  Issue94Interface.long_short_of_long
    (Issue94ConcreteAntiderivative.concrete_p2LongUnique (α := α) hL)
    (Issue94Split.shortRangeUnique (α := α) hL)
    G hG S hP2 hPrim D hspec

/-- The truth's spectrum is gcd-one, including L > G, by the
already kernel-checked complete-spectrum uniqueness theorem. -/
theorem truth_gcd_one {G L : ℕ} (hG : 0 < G) (hL : 2 ≤ L)
    (S : Fin G → α) (hPrim : PopulationReduction.IsPrimitive S) (hP2 : P2 hG L S) :
    IsGcdOne (W := Fin L → α) (specCount (L := L) hG S) := by
  apply gcd_one_of_primitive_P2_words (fun {_H} (_ : Fin _H → α) => True)
    hG S (by omega) hPrim trivial
  intro D _ hspec
  exact complete_spectrum_unique hG hL S D hPrim hP2 hspec

/-- The exact normalized-spectrum version of the length-window theorem. -/
theorem normalized_equal_below_double {G H L : ℕ} (hG : 0 < G) (hH : 0 < H)
    (hL : 2 ≤ L) (S : Fin G → α) (D : Fin H → α)
    (hPrim : PopulationReduction.IsPrimitive S) (hP2 : P2 hG L S)
    (hbound : H < 2 * G)
    (heq : NormalizedEqual (specCount (L := L) hG S)
      (specCount (L := L) hH D) G H) :
    ∃ hGH : G = H, RotEquiv hG (hGH ▸ D) S := by
  obtain ⟨hdiv, _⟩ := ScalarPrimitive.ray_multiple
    (specCount (L := L) hG S) (specCount (L := L) hH D)
    hG (truth_gcd_one hG hL S hPrim hP2) (fun w => (heq w).symm)
  obtain ⟨k, hk⟩ := hdiv
  have hk1 : k = 1 := by
    by_contra hn
    have hk2 : 2 ≤ k := by
      by_cases hz : k = 0
      · simp [hz] at hk; omega
      · omega
    nlinarith
  have hHG : H = G := by simpa [hk1] using hk
  clear hk hk1 k
  subst H
  refine ⟨rfl, complete_spectrum_unique hG hL S D hPrim hP2 ?_⟩
  funext w
  exact Nat.eq_of_mul_eq_mul_right hG (heq w)

/-- Equality of actual uniform-start oriented read laws implies a rotation
for every candidate of positive length below twice the true length. -/
theorem equal_read_laws_below_double (S D : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hPrim : PopulationReduction.IsPrimitive S.sym) (hP2 : P2 S.len_pos L S.sym)
    (hbound : D.len < 2 * S.len)
    (heq : circularReadPMF S L = circularReadPMF D L) :
    ∃ hSD : S.len = D.len, RotEquiv S.len_pos (hSD ▸ D.sym) S.sym := by
  apply normalized_equal_below_double S.len_pos D.len_pos hL S.sym D.sym hPrim hP2 hbound
  intro w
  have hw := congrFun heq w
  rw [circularReadPMF_eq_popSpectrum, circularReadPMF_eq_popSpectrum] at hw
  change ((specCount (L := L) S.len_pos S.sym w : ℕ) : ℝ) / S.len =
    ((specCount (L := L) D.len_pos D.sym w : ℕ) : ℝ) / D.len at hw
  have hmul := (div_eq_div_iff (by exact_mod_cast S.len_pos.ne')
    (by exact_mod_cast D.len_pos.ne')).mp hw
  exact_mod_cast hmul

omit [Fintype α] in
/-- The strict upper endpoint of the length window is necessary:
doubling any nonempty circular spelling preserves its read law. -/
theorem exists_double_twin (S : Genome α) (L : ℕ) :
    ∃ D : Genome α, D.len = 2*S.len ∧ circularReadPMF S L = circularReadPMF D L := by
  let H := 2*S.len
  have hH : 0 < H := by dsimp [H]; have := S.len_pos; omega
  let D := mkGenome hH (repWord S.len_pos S.sym 2 H)
  have hmul : S.len * 2 = H := by dsimp [H]; omega
  refine ⟨D,rfl,?_⟩
  rw [circularReadPMF_eq_popSpectrum,circularReadPMF_eq_popSpectrum]
  funext w
  change (specCount (L:=L) S.len_pos S.sym w:ℝ)/S.len =
    (specCount (L:=L) hH (repWord S.len_pos S.sym 2 H) w:ℝ)/H
  rw [power_spec_rep S.len_pos S.sym 2 hH hmul L]
  push_cast
  have hs : (S.len:ℝ) ≠ 0 := by exact_mod_cast S.len_pos.ne'
  simp only [H,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

#print axioms exists_double_twin

open AssemblyP1.FiniteReadRecovery AssemblyP1.PrimitiveP2UniformSeparation
open scoped Classical

/-- Explicit pairwise affinity gap for unrestricted nonrotation competitors
below twice the true length. -/
theorem length_window_affinity_gap (S D : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hPrim : PopulationReduction.IsPrimitive S.sym)
    (hP2 : P2 S.len_pos L S.sym) (hbound : D.len < 2 * S.len)
    (hne : ¬ ∃ hSD : S.len = D.len, RotEquiv S.len_pos (hSD ▸ D.sym) S.sym) :
    1 / (8 * ((S.len : ℝ) * (D.len : ℝ))^2) ≤
      1 - hellinger (circularReadPMF S L) (circularReadPMF D L) := by
  have hlaw : circularReadPMF S L ≠ circularReadPMF D L :=
    fun h => hne (equal_read_laws_below_double S D L hL hPrim hP2 hbound h)
  obtain ⟨w,hw⟩ := readLaw_separation S D L hlaw
  exact one_sub_hellinger_ge_of_gap _ _
    (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L)
    _ _ (by exact_mod_cast S.len_pos) (by exact_mod_cast D.len_pos) w hw

/-- Finite-family exact ML error bound with the sharper truth-dependent
constant, allowing all nonrotation competitors below twice the true length. -/
theorem length_window_error_bound (S : Genome α) (L n B : ℕ)
    (hL : 2 ≤ L) (hPrim : PopulationReduction.IsPrimitive S.sym)
    (hP2 : P2 S.len_pos L S.sym) (hSB : S.len ≤ B) (hB : B < 2 * S.len)
    (C : Finset (Genome α)) (hDB : ∀ D ∈ C, D.len ≤ B)
    (hne : ∀ D ∈ C, ¬ ∃ hSD : S.len = D.len, RotEquiv S.len_pos (hSD ▸ D.sym) S.sym) :
    eventProb (circularReadPMF S L) n
      (wrongEvent (circularReadPMF S L) (readLawFamily C L) n)
      ≤ (C.card : ℝ) * Real.exp (-(n : ℝ) / (8 * (S.len : ℝ)^2 * (B : ℝ)^2)) := by
  classical
  let t : ℝ := 1 / (8 * (S.len : ℝ)^2 * (B : ℝ)^2)
  have hG1 : (1 : ℝ) ≤ S.len := by exact_mod_cast S.len_pos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (Nat.le_trans S.len_pos hSB)
  have hGsq : (1 : ℝ) ≤ (S.len : ℝ)^2 := one_le_pow₀ hG1
  have hBsq : (1 : ℝ) ≤ (B : ℝ)^2 := one_le_pow₀ hB1
  have ht : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (S.len : ℝ)^2 * (B : ℝ)^2)).mpr
    nlinarith [mul_le_mul hGsq hBsq (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (S.len : ℝ)^2)]
  have hρ : ∀ D ∈ C, hellinger (circularReadPMF S L) (circularReadPMF D L) ≤ 1 - t := by
    intro D hD
    have hgap := length_window_affinity_gap S D L hL hPrim hP2 (lt_of_le_of_lt (hDB D hD) hB) (hne D hD)
    have hlen : (D.len : ℝ) ≤ B := by exact_mod_cast hDB D hD
    have hprod : (S.len : ℝ) * (D.len : ℝ) ≤ (S.len : ℝ) * (B : ℝ) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have hsquare := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (S.len : ℝ) * (D.len : ℝ)) hprod 2
    have hsmall : t ≤ 1 / (8 * ((S.len : ℝ) * (D.len : ℝ))^2) := by
      dsimp [t]
      apply one_div_le_one_div_of_le
      · have hDpos : (0 : ℝ) < D.len := by exact_mod_cast D.len_pos
        have hSpos : (0 : ℝ) < S.len := by exact_mod_cast S.len_pos
        positivity
      · rw [mul_pow] at hsquare
        nlinarith
    linarith
  have hcard := circular_wrong_le_card S C L n (1-t) hρ
  have hpow : (1-t)^n ≤ Real.exp (-(n : ℝ)*t) := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr ht) (Real.one_sub_le_exp_neg t) n
    rw [← Real.exp_nat_mul] at h
    convert h using 2; ring
  have hsize : (readLawFamily C L).card ≤ C.card := Finset.card_image_le
  have hsizeR : ((readLawFamily C L).card : ℝ) ≤ C.card := by exact_mod_cast hsize
  calc
    _ ≤ ((readLawFamily C L).card : ℝ) * (1-t)^n := hcard
    _ ≤ ((readLawFamily C L).card : ℝ) * Real.exp (-(n : ℝ)*t) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ (C.card : ℝ) * Real.exp (-(n : ℝ)*t) :=
      mul_le_mul_of_nonneg_right hsizeR (Real.exp_pos _).le
    _ = _ := by simp [t, div_eq_mul_inv]

#print axioms length_window_error_bound

#print axioms length_window_affinity_gap

#print axioms equal_read_laws_below_double

end AssemblyP1.OneSidedP2LengthWindow
