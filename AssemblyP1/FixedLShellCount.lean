import AssemblyP1.SingletonLengthSeparation

/-!
# Fixed-`L` uniform local-ball shell count

This module isolates the finite packing estimate (5) of
`docs/research/fixed-L-exact-minimax-506.md`: among primitive
singleton-spectrum candidates of length at most `2B`, only polynomially
many can lie within a Hellinger ball of radius `x B^{-a/2}` around a
truth of length at most `B`.

The main abstract statements are stated for a finite set of integer count
vectors over a finite read type.  A candidate is represented by its count
vector, whose length is the sum of its coordinates and whose read law is
the coordinate divided by that sum.  The singleton promise enters through
injectivity of the count-vector representation: on the primitive
singleton class a spectrum determines at most one rotation class.

The two regimes are:

* clean reads, `a = 3`, scale `B^(3/2) = B * sqrt B`;
* informative substitution noise, `a = 4`, scale `B^2`.

In both regimes the elementary length comparisons use
`SingletonLengthSeparation.length_gap_le_sqrt_gap` and the minimum
positive read mass.  The final cardinality is an explicit maximum of a
linear shell term and the coarse bound `(2B+1)^D`, with `D` the number of
read types.  No union bound over all `B`-dependent lengths is used.
-/

namespace AssemblyP1.FixedLShellCount

open Finset BigOperators
open AssemblyP1.FiniteReadRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total length (sum of coordinates) of an integer count vector. -/
def countLen (c : ι → ℕ) : ℕ := ∑ i, c i

/-- The read law of an integer count vector: coordinate divided by total
length.  For a genuine circular genome this is its uniform-start read law. -/
noncomputable def countLaw (c : ι → ℕ) : ι → ℝ :=
  fun i => (c i : ℝ) / (countLen c : ℝ)

omit [DecidableEq ι] in
@[simp] theorem countLen_apply (c : ι → ℕ) : countLen c = ∑ i, c i := rfl

omit [DecidableEq ι] in
theorem countLen_pos {c : ι → ℕ} (h : ∃ i, 0 < c i) : 0 < countLen c := by
  unfold countLen
  exact Finset.sum_pos' (fun i _ => Nat.zero_le _)
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, Finset.mem_univ i, hi⟩)

omit [DecidableEq ι] in
theorem countLen_eq_zero_iff {c : ι → ℕ} : countLen c = 0 ↔ ∀ i, c i = 0 := by
  constructor
  · intro h i
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_univ i)
    have : countLen c = ∑ j, c j := rfl
    rw [this] at h
    omega
  · intro h
    unfold countLen
    simp [h]

omit [DecidableEq ι] in
theorem countLaw_eq_zero_iff {c : ι → ℕ} (hc : 0 < countLen c) (i : ι) :
    countLaw c i = 0 ↔ c i = 0 := by
  constructor
  · intro h
    have hd : ((countLen c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have h' : (c i : ℝ) = 0 := by
      have := h
      unfold countLaw at this
      field_simp [hd] at this
      simpa using this
    exact_mod_cast h'
  · intro h
    unfold countLaw
    rw [h]
    simp

omit [DecidableEq ι] in
theorem countLaw_pos_iff {c : ι → ℕ} (hc : 0 < countLen c) (i : ι) :
    0 < countLaw c i ↔ 0 < c i := by
  unfold countLaw
  rw [div_pos_iff_of_pos_right (by exact_mod_cast hc)]
  exact Nat.cast_pos

omit [DecidableEq ι] in
theorem countLaw_nonneg (c : ι → ℕ) (i : ι) : 0 ≤ countLaw c i := by
  unfold countLaw
  positivity

omit [DecidableEq ι] in
theorem sum_countLaw {c : ι → ℕ} (hc : 0 < countLen c) :
    ∑ i, countLaw c i = 1 := by
  unfold countLaw
  rw [← Finset.sum_div]
  have hsum : ((∑ i, c i : ℕ) : ℝ) = ∑ i, (c i : ℝ) := by push_cast; rfl
  rw [← hsum]
  exact div_self (by exact_mod_cast hc.ne')

omit [DecidableEq ι] in
theorem countLaw_isPmf {c : ι → ℕ} (hc : 0 < countLen c) :
    IsPmf (countLaw c) :=
  ⟨countLaw_nonneg c, sum_countLaw hc⟩

omit [DecidableEq ι] in
theorem countLaw_eq_inv_len {c : ι → ℕ} {j : ι} (hj : c j = 1) :
    countLaw c j = 1 / (countLen c : ℝ) := by
  unfold countLaw
  rw [hj]
  norm_num

omit [DecidableEq ι] in
theorem countLaw_lower {c : ι → ℕ} (hc : 0 < countLen c) {i : ι}
    (hi : 0 < c i) : 1 / (countLen c : ℝ) ≤ countLaw c i := by
  unfold countLaw
  have hci : (1 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hi
  have hd : (0 : ℝ) < (countLen c : ℝ) := by exact_mod_cast hc
  calc
    (1 : ℝ) / (countLen c : ℝ) = (1 : ℝ) / (countLen c : ℝ) := rfl
    _ ≤ (c i : ℝ) / (countLen c : ℝ) := by gcongr

/-! ## Comparing the minimum positive masses -/

/-- On a common support, two count laws with minimum positive masses `1/g`
and `1/h` differ in those masses by at most the sup-norm distance. -/
theorem abs_inv_len_sub_le {W : Type*} [Fintype W]
    {p q : W → ℝ} {g h : ℕ} (_hg : 0 < g) (_hh : 0 < h)
    (hp : IsPmf p) (hq : IsPmf q)
    (hpm : ∃ w, 0 < p w ∧ p w = 1 / (g : ℝ))
    (hpn : ∀ w, 0 < p w → 1 / (g : ℝ) ≤ p w)
    (hqm : ∃ w, 0 < q w ∧ q w = 1 / (h : ℝ))
    (hqn : ∀ w, 0 < q w → 1 / (h : ℝ) ≤ q w)
    (hsupp : ∀ w, p w = 0 ↔ q w = 0)
    {C H : ℝ} (hsup : ∀ w, |p w - q w| ≤ C * H) :
    |1 / (g : ℝ) - 1 / (h : ℝ)| ≤ C * H := by
  obtain ⟨w, hw0, hw⟩ := hpm
  have hqw_ne : q w ≠ 0 := by
    intro hq0
    exact hw0.ne' ((hsupp w).mpr hq0)
  have hqw0 : 0 < q w := lt_of_le_of_ne (hq.1 w) (Ne.symm hqw_ne)
  obtain ⟨v, hv0, hv⟩ := hqm
  have hpv_ne : p v ≠ 0 := by
    intro hp0
    exact hv0.ne' ((hsupp v).mp hp0)
  have hpv0 : 0 < p v := lt_of_le_of_ne (hp.1 v) (Ne.symm hpv_ne)
  have h1 : 1 / (h : ℝ) - 1 / (g : ℝ) ≤ C * H := by
    have hle := hqn w hqw0
    have habs := hsup w
    have hdiff : q w - p w ≤ |p w - q w| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    rw [hw] at hdiff habs
    linarith
  have h2 : 1 / (g : ℝ) - 1 / (h : ℝ) ≤ C * H := by
    have hle := hpn v hpv0
    have habs := hsup v
    have hdiff : p v - q v ≤ |p v - q v| := le_abs_self _
    rw [hv] at hdiff habs
    linarith
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- On a common support, the square-root minimum masses `1/sqrt g` and
`1/sqrt h` differ by at most `sqrt 2` times the Hellinger radius. -/
theorem abs_inv_sqrt_len_sub_le {W : Type*} [Fintype W]
    {p q : W → ℝ} {g h : ℕ} (_hg : 0 < g) (_hh : 0 < h)
    (hp : IsPmf p) (hq : IsPmf q)
    (hpm : ∃ w, 0 < p w ∧ p w = 1 / (g : ℝ))
    (hpn : ∀ w, 0 < p w → 1 / (g : ℝ) ≤ p w)
    (hqm : ∃ w, 0 < q w ∧ q w = 1 / (h : ℝ))
    (hqn : ∀ w, 0 < q w → 1 / (h : ℝ) ≤ q w)
    (hsupp : ∀ w, p w = 0 ↔ q w = 0) :
    |1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ)| ≤
      Real.sqrt 2 * Real.sqrt (1 - hellinger p q) := by
  let R := Real.sqrt (1 - hellinger p q)
  have hρ1 : hellinger p q ≤ 1 := hellinger_le_one p q hp hq
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 1 - hellinger p q :=
    Real.sq_sqrt (by linarith)
  have hident := hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  have hterm (w : W) : (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2 ≤ 2 * R ^ 2 := by
    have hsingle := Finset.single_le_sum
      (f := fun w => (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2)
      (fun w _ => sq_nonneg _) (Finset.mem_univ w)
    rw [hident] at hsingle
    nlinarith [hRsq]
  have hcoord (w : W) :
      |Real.sqrt (p w) - Real.sqrt (q w)| ≤ Real.sqrt 2 * R := by
    have h2 : 0 ≤ Real.sqrt 2 * R := by positivity
    have hs : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have := hterm w
    rw [← hs] at this
    exact abs_le_of_sq_le_sq this h2
  obtain ⟨w, hw0, hw⟩ := hpm
  have hqw_ne : q w ≠ 0 := by
    intro hq0
    exact hw0.ne' ((hsupp w).mpr hq0)
  have hqw0 : 0 < q w := lt_of_le_of_ne (hq.1 w) (Ne.symm hqw_ne)
  obtain ⟨v, hv0, hv⟩ := hqm
  have hpv_ne : p v ≠ 0 := by
    intro hp0
    exact hv0.ne' ((hsupp v).mp hp0)
  have hpv0 : 0 < p v := lt_of_le_of_ne (hp.1 v) (Ne.symm hpv_ne)
  have h1 : 1 / Real.sqrt (h : ℝ) - 1 / Real.sqrt (g : ℝ) ≤
      Real.sqrt 2 * R := by
    have hle : 1 / Real.sqrt (h : ℝ) ≤ Real.sqrt (q w) := by
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by simpa [one_div] using hqn w hqw0)
    have hw' : Real.sqrt (p w) = 1 / Real.sqrt (g : ℝ) := by
      rw [hw, one_div, Real.sqrt_inv, one_div]
    have hneg : Real.sqrt (q w) - 1 / Real.sqrt (g : ℝ) ≤
        Real.sqrt 2 * R := by
      have hcw := hcoord w
      rw [hw'] at hcw
      calc
        Real.sqrt (q w) - 1 / Real.sqrt (g : ℝ)
            = -(1 / Real.sqrt (g : ℝ) - Real.sqrt (q w)) := by ring
        _ ≤ |1 / Real.sqrt (g : ℝ) - Real.sqrt (q w)| := neg_le_abs _
        _ ≤ Real.sqrt 2 * R := hcw
    linarith
  have h2 : 1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ) ≤
      Real.sqrt 2 * R := by
    have hle : 1 / Real.sqrt (g : ℝ) ≤ Real.sqrt (p v) := by
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by simpa [one_div] using hpn v hpv0)
    have hv' : Real.sqrt (q v) = 1 / Real.sqrt (h : ℝ) := by
      rw [hv, one_div, Real.sqrt_inv, one_div]
    have hneg : Real.sqrt (p v) - 1 / Real.sqrt (h : ℝ) ≤
        Real.sqrt 2 * R := by
      have hcv := hcoord v
      rw [hv'] at hcv
      calc
        Real.sqrt (p v) - 1 / Real.sqrt (h : ℝ)
            = -(1 / Real.sqrt (h : ℝ) - Real.sqrt (p v)) := by ring
        _ ≤ |1 / Real.sqrt (h : ℝ) - Real.sqrt (p v)| := neg_le_abs _
        _ = |Real.sqrt (p v) - 1 / Real.sqrt (h : ℝ)| := by
          rw [abs_sub_comm]
        _ ≤ Real.sqrt 2 * R := hcv
    linarith
  have h1' : -(Real.sqrt 2 * R) ≤
      1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ) := by linarith
  exact abs_le.mpr ⟨h1', h2⟩

/-! ## Length differences in the two regimes -/

/-- In the quartic noisy regime, a linear comparison of the minimum masses
and the ceiling `h <= 2B`, `g <= B` bounds the length difference by the
scaled Hellinger radius. -/
theorem noisy_length_diff {B g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hgB : g ≤ B) (hhB : h ≤ 2 * B)
    {C H : ℝ} (hlin : |1 / (g : ℝ) - 1 / (h : ℝ)| ≤ C * H) :
    |(h : ℝ) - (g : ℝ)| ≤ 2 * C * ((B : ℝ) ^ 2 * H) := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hkey : (h : ℝ) - (g : ℝ) =
      (g : ℝ) * (h : ℝ) * (1 / (g : ℝ) - 1 / (h : ℝ)) := by
    field_simp
  have hCH : 0 ≤ C * H := (abs_nonneg _).trans hlin
  have hgB' : (g : ℝ) ≤ (B : ℝ) := by exact_mod_cast hgB
  have hhB' : (h : ℝ) ≤ (2 * B : ℕ) := by exact_mod_cast hhB
  have hgh : (g : ℝ) * (h : ℝ) ≤ (B : ℝ) * (2 * B : ℕ) := by
    apply mul_le_mul hgB' hhB' (by positivity) (by positivity)
  calc
    |(h : ℝ) - (g : ℝ)|
        = |(g : ℝ) * (h : ℝ) * (1 / (g : ℝ) - 1 / (h : ℝ))| := by rw [hkey]
    _ = (g : ℝ) * (h : ℝ) * |1 / (g : ℝ) - 1 / (h : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hgR.le, abs_of_nonneg hhR.le]
    _ ≤ ((B : ℝ) * (2 * B : ℕ)) * (C * H) := by
      exact mul_le_mul hgh hlin (abs_nonneg _) (by positivity)
    _ = 2 * C * ((B : ℝ) ^ 2 * H) := by
      push_cast
      ring

/-- In the clean regime, the square-root minimum comparison and
`length_gap_le_sqrt_gap` give the cubic length bound for `g <= h`. -/
theorem clean_length_diff_of_le {B g h : ℕ} (hB : 0 < B) (hg : 0 < g)
    (hgh : g ≤ h) (hhB : h ≤ 2 * B) {H : ℝ}
    (hsqrt : 1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ) ≤
      Real.sqrt 2 * H) :
    (h : ℝ) - (g : ℝ) ≤ 8 * ((B : ℝ) * Real.sqrt (B : ℝ)) * H := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hghR : (g : ℝ) ≤ (h : ℝ) := by exact_mod_cast hgh
  have hgap :=
    AssemblyP1.SingletonLengthSeparation.length_gap_le_sqrt_gap hgR hghR
  have hleft : 0 ≤ 1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ) := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hgR)
      (Real.sqrt_le_sqrt hghR)
  have hsq_le : (1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ)) ^ 2 ≤
      (Real.sqrt 2 * H) ^ 2 :=
    pow_le_pow_left₀ hleft hsqrt 2
  have hsqrt2sq : (Real.sqrt 2 * H) ^ 2 = 2 * H ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt2sq] at hsq_le
  have hhalf : (1 / 2 : ℝ) *
      (1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ)) ^ 2 ≤ H ^ 2 := by
    nlinarith
  have hmain : ((h : ℝ) - (g : ℝ)) ^ 2 / (8 * (h : ℝ) ^ 3) ≤ H ^ 2 :=
    hgap.trans hhalf
  have hhpos : (0 : ℝ) < (h : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hg hgh
  have hmul := mul_le_mul_of_nonneg_right hmain
    (by positivity : (0 : ℝ) ≤ 8 * (h : ℝ) ^ 3)
  rw [div_mul_cancel₀ _ (by positivity : 8 * (h : ℝ) ^ 3 ≠ 0)] at hmul
  have hhle : (h : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hhB
  have hh3 : (h : ℝ) ^ 3 ≤ (2 * (B : ℝ)) ^ 3 := by gcongr
  have hsq2 : ((h : ℝ) - (g : ℝ)) ^ 2 ≤
      64 * (B : ℝ) ^ 3 * H ^ 2 := by
    nlinarith [hmul, hh3, sq_nonneg H]
  have hH0 : 0 ≤ H := by
    have h2 : 0 ≤ Real.sqrt 2 * H := hleft.trans hsqrt
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have htargetsq : (8 * ((B : ℝ) * Real.sqrt (B : ℝ)) * H) ^ 2 =
      64 * (B : ℝ) ^ 3 * H ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (B : ℝ))]
    ring
  have hleft' : 0 ≤ (h : ℝ) - (g : ℝ) := by linarith
  have hright' : 0 ≤ 8 * ((B : ℝ) * Real.sqrt (B : ℝ)) * H := by positivity
  exact (sq_le_sq₀ hleft' hright').mp (by rw [htargetsq]; exact hsq2)

/-- Symmetric clean length difference, without assuming an order. -/
theorem clean_length_diff {B g h : ℕ} (hB : 0 < B) (hg : 0 < g) (hh : 0 < h)
    (hhB : h ≤ 2 * B) (hgB : g ≤ 2 * B) {H : ℝ}
    (hsqrt : |1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ)| ≤
      Real.sqrt 2 * H) :
    |(h : ℝ) - (g : ℝ)| ≤ 8 * ((B : ℝ) * Real.sqrt (B : ℝ)) * H := by
  rcases le_total g h with hle | hle
  · rw [abs_of_nonneg (by
      have : (g : ℝ) ≤ (h : ℝ) := by exact_mod_cast hle
      linarith)]
    apply clean_length_diff_of_le hB hg hle hhB
    exact (le_abs_self _).trans hsqrt
  · rw [abs_of_nonpos (by
      have : (h : ℝ) ≤ (g : ℝ) := by exact_mod_cast hle
      linarith)]
    rw [neg_sub]
    have hswap : 1 / Real.sqrt (h : ℝ) - 1 / Real.sqrt (g : ℝ) ≤
        Real.sqrt 2 * H := by
      have := neg_le_abs (1 / Real.sqrt (g : ℝ) - 1 / Real.sqrt (h : ℝ))
      rw [neg_sub] at this
      exact this.trans hsqrt
    exact clean_length_diff_of_le hB hh hle hgB hswap

/-! ## Uniqueness at a fixed length and support equality -/

/-- Elementary scaling: below the threshold `scale/(2 C B)`, the scaled
sup-norm error `C x / scale` is below one lattice spacing `1/(2B)`. -/
private theorem C_mul_x_div_scale_lt {C B x scale : ℝ} (hC : 0 < C)
    (hB : 0 < B) (hscale : 0 < scale) (hx : x < scale / (2 * C * B)) :
    C * x / scale < 1 / (2 * B) := by
  have hden : 0 < 2 * C * B := by positivity
  have hx' : x * (2 * C * B) < scale := by
    have := mul_lt_mul_of_pos_right hx hden
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  rw [div_lt_iff₀ hscale]
  have hB2 : (0 : ℝ) < 2 * B := by positivity
  have hstep : C * x = x * (2 * C * B) / (2 * B) := by
    field_simp
  rw [hstep]
  calc
    x * (2 * C * B) / (2 * B) < scale / (2 * B) := by gcongr
    _ = 1 / (2 * B) * scale := by ring

omit [DecidableEq ι] in
/-- Two candidates of the same length whose count laws are both within the
same scaled sup-norm band have the same count vector, provided the band is
narrower than one lattice spacing. -/
theorem count_eq_of_same_length {B : ℕ} (hB : 0 < B)
    {c d S : ι → ℕ} (hc : 0 < countLen c) (_hd : 0 < countLen d)
    (hcB : countLen c ≤ 2 * B) (_hdB : countLen d ≤ 2 * B)
    (hlen : countLen c = countLen d)
    {C Hc Hd x scale : ℝ} (hC : 0 < C) (hscale : 0 < scale)
    (hsupc : ∀ i, |countLaw c i - countLaw S i| ≤ C * Hc)
    (hsupd : ∀ i, |countLaw d i - countLaw S i| ≤ C * Hd)
    (hHc : scale * Hc ≤ x) (hHd : scale * Hd ≤ x)
    (hx : x < scale / (4 * C * (B : ℝ))) :
    c = d := by
  by_contra hne
  have hex : ∃ i, c i ≠ d i := by
    by_contra h
    exact hne (funext (by simpa using h))
  obtain ⟨i, hi⟩ := hex
  have hone : (1 : ℝ) ≤ |(c i : ℝ) - (d i : ℝ)| := by
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have hcast : (c i : ℝ) + 1 ≤ (d i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hcast : (d i : ℝ) + 1 ≤ (c i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hlenR : (0 : ℝ) < (countLen c : ℝ) := by exact_mod_cast hc
  have hlow : 1 / (2 * (B : ℝ)) ≤
      |countLaw c i - countLaw d i| := by
    have hdiff : |countLaw c i - countLaw d i| =
        |(c i : ℝ) - (d i : ℝ)| / (countLen c : ℝ) := by
      unfold countLaw
      rw [← hlen]
      rw [← sub_div]
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (countLen c : ℝ))]
    rw [hdiff]
    have hc2 : (countLen c : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hcB
    calc
      1 / (2 * (B : ℝ)) ≤ 1 / (countLen c : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact hc2
      _ ≤ |(c i : ℝ) - (d i : ℝ)| / (countLen c : ℝ) := by
        exact div_le_div_of_nonneg_right hone hlenR.le
  have hhigh : |countLaw c i - countLaw d i| ≤ 2 * C * x / scale := by
    have htri : |countLaw c i - countLaw d i| ≤
        |countLaw c i - countLaw S i| + |countLaw d i - countLaw S i| := by
      calc
        |countLaw c i - countLaw d i|
            = |(countLaw c i - countLaw S i) +
                (countLaw S i - countLaw d i)| := by ring_nf
        _ ≤ |countLaw c i - countLaw S i| + |countLaw S i - countLaw d i| :=
          abs_add_le _ _
        _ = |countLaw c i - countLaw S i| + |countLaw d i - countLaw S i| := by
          rw [abs_sub_comm (countLaw S i) (countLaw d i)]
    have hHc' : Hc ≤ x / scale := by
      rw [le_div_iff₀ hscale]
      rw [mul_comm]
      exact hHc
    have hHd' : Hd ≤ x / scale := by
      rw [le_div_iff₀ hscale]
      rw [mul_comm]
      exact hHd
    have h1 : C * Hc ≤ C * (x / scale) := mul_le_mul_of_nonneg_left hHc' hC.le
    have h2 : C * Hd ≤ C * (x / scale) := mul_le_mul_of_nonneg_left hHd' hC.le
    have hsum : C * Hc + C * Hd ≤ 2 * C * x / scale := by
      calc
        C * Hc + C * Hd ≤ C * (x / scale) + C * (x / scale) := add_le_add h1 h2
        _ = 2 * C * x / scale := by ring
    have htri' : |countLaw c i - countLaw d i| ≤ C * Hc + C * Hd :=
      htri.trans (add_le_add (hsupc i) (hsupd i))
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hx' : 2 * C * x / scale < 1 / (2 * (B : ℝ)) := by
    have h2C : (0 : ℝ) < 2 * C := by positivity
    have hx2 : x < scale / (2 * (2 * C) * (B : ℝ)) := by
      convert hx using 3
      ring
    have := C_mul_x_div_scale_lt h2C hBpos hscale hx2
    simpa [mul_assoc] using this
  linarith

omit [DecidableEq ι] in
/-- Small radius forces the supports of the truth and a candidate count law
to coincide. -/
theorem support_eq_of_small {B : ℕ} (hB : 0 < B) {c S : ι → ℕ}
    (hc : 0 < countLen c) (hS : 0 < countLen S)
    (hcB : countLen c ≤ 2 * B) (hSB : countLen S ≤ B)
    {C H x scale : ℝ} (hC : 0 < C) (hscale : 0 < scale)
    (hsup : ∀ i, |countLaw c i - countLaw S i| ≤ C * H)
    (hH : scale * H ≤ x)
    (hx : x < scale / (2 * C * (B : ℝ))) :
    ∀ i, c i = 0 ↔ S i = 0 := by
  intro i
  constructor
  · intro hci
    by_contra hSi
    have hSipos : 0 < S i := Nat.pos_of_ne_zero hSi
    have hlow : 1 / (B : ℝ) ≤ |countLaw c i - countLaw S i| := by
      have hSle : (countLen S : ℝ) ≤ (B : ℝ) := by exact_mod_cast hSB
      have hmin : 1 / (B : ℝ) ≤ countLaw S i := by
        calc
          1 / (B : ℝ) ≤ 1 / (countLen S : ℝ) := by
            apply one_div_le_one_div_of_le
            · exact_mod_cast hS
            · exact hSle
          _ ≤ countLaw S i := countLaw_lower hS hSipos
      have hzero : countLaw c i = 0 := (countLaw_eq_zero_iff hc i).mpr hci
      rw [hzero, zero_sub, abs_neg]
      exact hmin.trans (le_abs_self _)
    have hhigh : |countLaw c i - countLaw S i| ≤ C * x / scale := by
      have hH' : H ≤ x / scale := by
        rw [le_div_iff₀ hscale]
        rw [mul_comm]
        exact hH
      calc
        |countLaw c i - countLaw S i| ≤ C * H := hsup i
        _ ≤ C * (x / scale) := mul_le_mul_of_nonneg_left hH' hC.le
        _ = C * x / scale := by ring
    have hthis : C * x / scale < 1 / (2 * (B : ℝ)) :=
      C_mul_x_div_scale_lt hC (by exact_mod_cast hB) hscale hx
    have hhalf : 1 / (2 * (B : ℝ)) ≤ 1 / (B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B : ℝ))
        (by exact_mod_cast hB)]
      nlinarith
    linarith
  · intro hSi
    by_contra hci
    have hcipos : 0 < c i := Nat.pos_of_ne_zero hci
    have hlow : 1 / (2 * (B : ℝ)) ≤ |countLaw c i - countLaw S i| := by
      have hmin : 1 / (2 * (B : ℝ)) ≤ countLaw c i := by
        calc
          1 / (2 * (B : ℝ)) ≤ 1 / (countLen c : ℝ) := by
            apply one_div_le_one_div_of_le
            · exact_mod_cast hc
            · exact_mod_cast hcB
          _ ≤ countLaw c i := countLaw_lower hc hcipos
      have hzero : countLaw S i = 0 := (countLaw_eq_zero_iff hS i).mpr hSi
      rw [hzero, sub_zero]
      exact hmin.trans (le_abs_self _)
    have hhigh : |countLaw c i - countLaw S i| ≤ C * x / scale := by
      have hH' : H ≤ x / scale := by
        rw [le_div_iff₀ hscale]
        rw [mul_comm]
        exact hH
      calc
        |countLaw c i - countLaw S i| ≤ C * H := hsup i
        _ ≤ C * (x / scale) := mul_le_mul_of_nonneg_left hH' hC.le
        _ = C * x / scale := by ring
    have hthis : C * x / scale < 1 / (2 * (B : ℝ)) :=
      C_mul_x_div_scale_lt hC (by exact_mod_cast hB) hscale hx
    linarith

/-! ## Counting the ball: fine shells and the coarse ceiling -/

omit [DecidableEq ι] in
/-- In the fine radius regime, a length bound and uniqueness at each length
leave at most `2 * ceil (K x) + 1` candidates. -/
theorem fine_card_le {C : Finset (ι → ℕ)} {S : ι → ℕ}
    {H : (ι → ℕ) → ℝ} {scale K x : ℝ} (_hK : 0 ≤ K) (_hx : 0 ≤ x)
    (hlen_diff : ∀ c ∈ C, scale * H c ≤ x →
      |(countLen c : ℝ) - (countLen S : ℝ)| ≤ K * x)
    (hsame : ∀ c ∈ C, ∀ d ∈ C, scale * H c ≤ x → scale * H d ≤ x →
      countLen c = countLen d → c = d) :
    (C.filter (fun c => scale * H c ≤ x)).card ≤ 2 * ⌈K * x⌉₊ + 1 := by
  classical
  let r : ℕ := ⌈K * x⌉₊
  let m : ℕ := countLen S
  have hr : K * x ≤ (r : ℝ) := Nat.le_ceil _
  have hmem : ∀ c ∈ C.filter (fun c => scale * H c ≤ x),
      countLen c + r - m ≤ 2 * r := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcC, hball⟩ := hc
    have hlen := hlen_diff c hcC hball
    have hup : (countLen c : ℝ) ≤ (m : ℝ) + (r : ℝ) := by
      have := abs_le.mp hlen
      linarith
    have hupN : countLen c ≤ m + r := by exact_mod_cast hup
    omega
  have hmaps : Set.MapsTo (fun c : ι → ℕ => countLen c + r - m)
      ↑(C.filter (fun c => scale * H c ≤ x)) ↑(Finset.range (2 * r + 1)) := by
    intro c hc
    rw [Finset.mem_coe] at hc
    rw [Finset.mem_coe, Finset.mem_range]
    have := hmem c hc
    show countLen c + r - m < 2 * r + 1
    omega
  have hinj : (↑(C.filter (fun c => scale * H c ≤ x)) : Set (ι → ℕ)).InjOn
      (fun c => countLen c + r - m) := by
    intro c hc d hd hcd
    rw [Finset.mem_coe, Finset.mem_filter] at hc hd
    obtain ⟨hcC, hballc⟩ := hc
    obtain ⟨hdC, hballd⟩ := hd
    have hcm : m ≤ countLen c + r := by
      have hlen := abs_le.mp (hlen_diff c hcC hballc)
      have : (m : ℝ) ≤ (countLen c : ℝ) + (r : ℝ) := by linarith [hlen.1, hr]
      exact_mod_cast this
    have hdm : m ≤ countLen d + r := by
      have hlen := abs_le.mp (hlen_diff d hdC hballd)
      have : (m : ℝ) ≤ (countLen d : ℝ) + (r : ℝ) := by linarith [hlen.1, hr]
      exact_mod_cast this
    have hsums : countLen c + r = countLen d + r :=
      (tsub_left_inj hcm hdm).mp hcd
    have hlen : countLen c = countLen d := by omega
    exact hsame c hcC d hdC hballc hballd hlen
  calc
    (C.filter (fun c => scale * H c ≤ x)).card
        ≤ (Finset.range (2 * r + 1)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 * ⌈K * x⌉₊ + 1 := by simp [r]

/-- The coarse ceiling: length at most `2B` and at most `D` read types give
at most `(2B+1)^D` count vectors. -/
theorem coarse_card_le {C : Finset (ι → ℕ)} {B D : ℕ}
    (hD : Fintype.card ι = D)
    (hC : ∀ c ∈ C, countLen c ≤ 2 * B) :
    C.card ≤ (2 * B + 1) ^ D := by
  classical
  let f : {c // c ∈ C} → (ι → Fin (2 * B + 1)) :=
    fun c i => ⟨c.1 i, by
      have hle : c.1 i ≤ countLen c.1 := by
        unfold countLen
        exact Finset.single_le_sum (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have := hC c.1 c.2
      omega⟩
  have hmaps : Set.MapsTo f ↑C.attach
      ↑(Finset.univ : Finset (ι → Fin (2 * B + 1))) := by
    intro c hc
    simp
  have hinj : (↑C.attach : Set {c // c ∈ C}).InjOn f := by
    intro a ha b hb h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_attach] at hcard
  calc
    C.card ≤ (Finset.univ : Finset (ι → Fin (2 * B + 1))).card := hcard
    _ = (2 * B + 1) ^ D := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hD]

/-- Explicit shell count: either the fine length argument applies below the
threshold `T`, or the coarse count does. -/
theorem ball_card_le_max {C : Finset (ι → ℕ)} {S : ι → ℕ}
    {H : (ι → ℕ) → ℝ} {scale K x T : ℝ} {B D : ℕ}
    (hD : Fintype.card ι = D) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hlen_diff : ∀ c ∈ C, scale * H c ≤ x → x < T →
      |(countLen c : ℝ) - (countLen S : ℝ)| ≤ K * x)
    (hsame : ∀ c ∈ C, ∀ d ∈ C, scale * H c ≤ x → scale * H d ≤ x →
      x < T → countLen c = countLen d → c = d)
    (hC : ∀ c ∈ C, countLen c ≤ 2 * B) :
    (C.filter (fun c => scale * H c ≤ x)).card ≤
      max (2 * ⌈K * x⌉₊ + 1) ((2 * B + 1) ^ D) := by
  by_cases hxT : x < T
  · have hfine := fine_card_le (C := C) (S := S) (H := H) (scale := scale)
      hK hx
      (fun c hc hball => hlen_diff c hc hball hxT)
      (fun c hc d hd hcball hdball hlen => hsame c hc d hd hcball hdball hxT hlen)
    exact hfine.trans (le_max_left _ _)
  · have hcoarse : (C.filter (fun c => scale * H c ≤ x)).card ≤
        (2 * B + 1) ^ D :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (coarse_card_le hD hC)
    exact hcoarse.trans (le_max_right _ _)

/-- The explicit maximum is dominated by a single polynomial
`A * (1+x)^(2D)` when the coarse threshold is `x0 * beta` and
`B ≤ beta^2`. -/
theorem card_le_poly_of_split {N B D : ℕ} {K x x0 beta : ℝ}
    (hDpos : 0 < D) (hB : 0 < B) (hx0 : 0 < x0) (hbeta : 0 < beta)
    (hbetaB : (B : ℝ) ≤ beta ^ 2) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hfine : x < x0 * beta → (N : ℝ) ≤ 2 * ⌈K * x⌉₊ + 1)
    (hcoarse : x0 * beta ≤ x → (N : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) ^ D) :
    (N : ℝ) ≤ max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) *
      (1 + x) ^ (2 * D) := by
  have hbase : (1 : ℝ) ≤ 1 + x := by linarith
  have hpow : (1 + x) ^ 1 ≤ (1 + x) ^ (2 * D) :=
    pow_le_pow_right₀ hbase (by omega)
  have hpow' : (1 + x) ≤ (1 + x) ^ (2 * D) := by simpa using hpow
  have hpow0 : 0 ≤ (1 + x) ^ (2 * D) := by positivity
  have hmax0 : 0 ≤ max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) := by positivity
  by_cases hxT : x < x0 * beta
  · have hr : (⌈K * x⌉₊ : ℝ) < K * x + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hK hx)
    have hlin : (2 * ⌈K * x⌉₊ + 1 : ℝ) ≤ (2 * K + 3) * (1 + x) := by
      have : (2 * (⌈K * x⌉₊ : ℝ) + 1) ≤ 2 * (K * x + 1) + 1 := by linarith
      nlinarith
    have hstep : (2 * K + 3) * (1 + x) ≤
        max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) * (1 + x) ^ (2 * D) := by
      have hcoef : 2 * K + 3 ≤ max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) :=
        le_max_left _ _
      calc
        (2 * K + 3) * (1 + x) ≤
            max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) * (1 + x) :=
          mul_le_mul_of_nonneg_right hcoef (by linarith)
        _ ≤ max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) *
            (1 + x) ^ (2 * D) :=
          mul_le_mul_of_nonneg_left hpow' hmax0
    linarith [hfine hxT]
  · have hxT' : x0 * beta ≤ x := le_of_not_gt hxT
    have hbeta_le : beta ≤ x / x0 := by
      rw [le_div_iff₀ hx0]
      linarith
    have hB_le : (B : ℝ) ≤ x ^ 2 / x0 ^ 2 := by
      have hsq : beta ^ 2 ≤ (x / x0) ^ 2 := by
        exact pow_le_pow_left₀ hbeta.le hbeta_le 2
      have hsq' : (x / x0) ^ 2 = x ^ 2 / x0 ^ 2 := by ring
      linarith
    have htwo : (2 * (B : ℝ) + 1) ≤ (2 / x0 ^ 2 + 1) * (1 + x) ^ 2 := by
      have hx0sq : (0 : ℝ) < x0 ^ 2 := by positivity
      have h2 : 2 * (x ^ 2 / x0 ^ 2) + 1 ≤ (2 / x0 ^ 2 + 1) * (1 + x) ^ 2 := by
        have hnon : (1 : ℝ) ≤
            2 / x0 ^ 2 * (1 + 2 * x) + (1 + 2 * x + x ^ 2) := by
          have h1 : 0 ≤ 2 / x0 ^ 2 * (1 + 2 * x) := by positivity
          have h2 : (1 : ℝ) ≤ 1 + 2 * x + x ^ 2 := by nlinarith [hx, sq_nonneg x]
          linarith
        have hkey : (2 / x0 ^ 2 + 1) * (1 + x) ^ 2 - 2 * (x ^ 2 / x0 ^ 2) =
            2 / x0 ^ 2 * (1 + 2 * x) + (1 + 2 * x + x ^ 2) := by
          field_simp
          ring
        linarith
      linarith
    have hpowB : ((2 * B + 1 : ℕ) : ℝ) ^ D ≤
        ((2 / x0 ^ 2 + 1) ^ D) * (1 + x) ^ (2 * D) := by
      have hcast : ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hstep : (2 * (B : ℝ) + 1) ^ D ≤
          ((2 / x0 ^ 2 + 1) * (1 + x) ^ 2) ^ D :=
        pow_le_pow_left₀ (by positivity) htwo D
      rwa [mul_pow, ← pow_mul] at hstep
    have hcoef : (2 / x0 ^ 2 + 1) ^ D ≤
        max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) := le_max_right _ _
    calc
      (N : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) ^ D := hcoarse hxT'
      _ ≤ ((2 / x0 ^ 2 + 1) ^ D) * (1 + x) ^ (2 * D) := hpowB
      _ ≤ max (2 * K + 3) ((2 / x0 ^ 2 + 1) ^ D) *
          (1 + x) ^ (2 * D) :=
        mul_le_mul_of_nonneg_right hcoef hpow0

/-! ## Hellinger-to-count-law bridges for the two channels -/

section ChannelBridge

open AssemblyP1.NoisyReadModel AssemblyP1.SourceFaithfulIs AssemblyP1.ResearchQuestions

/-- Hellinger radius of the noisy laws attached to two count vectors. -/
noncomputable def noisyRadius (ε : ℝ) {L : ℕ} (S c : DNARead L → ℕ) : ℝ :=
  Real.sqrt (1 - hellinger (transform ε (countLaw S)) (transform ε (countLaw c)))

/-- Hellinger radius of the clean laws attached to two count vectors. -/
noncomputable def cleanRadius {L : ℕ} (S c : DNARead L → ℕ) : ℝ :=
  Real.sqrt (1 - hellinger (countLaw S) (countLaw c))

/-- A coordinate of two count laws is controlled by the noisy Hellinger
radius, with constant `sqrt 2 / |signal ε|^L`. -/
theorem abs_countLaw_sub_le_noisyRadius (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3 / 4) {L : ℕ} (hL : 0 < L)
    {S c : DNARead L → ℕ} (hS : 0 < countLen S) (hc : 0 < countLen c) (i : DNARead L) :
    |countLaw S i - countLaw c i| ≤
      (Real.sqrt 2 / |AssemblyP1.NoisyRecovery.signal ε| ^ L) * noisyRadius ε S c := by
  have hgap := AssemblyP1.NoisyRecovery.coordinate_gap_bound ε h0 h1 hne hL
    (countLaw S) (countLaw c) (countLaw_isPmf hS) (countLaw_isPmf hc) i
  have hρ : hellinger (transform ε (countLaw S)) (transform ε (countLaw c)) ≤ 1 :=
    hellinger_le_one _ _ (transform_isPmf ε h0 h1 _ (countLaw_isPmf hS))
      (transform_isPmf ε h0 h1 _ (countLaw_isPmf hc))
  have hR2 : noisyRadius ε S c ^ 2 =
      1 - hellinger (transform ε (countLaw S)) (transform ε (countLaw c)) :=
    Real.sq_sqrt (by linarith)
  have hsq : (AssemblyP1.NoisyRecovery.signal ε ^ L *
        (countLaw S i - countLaw c i)) ^ 2 ≤
      (Real.sqrt 2 * noisyRadius ε S c) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hR2]
    have := hgap
    rw [mul_pow] at this
    exact this
  have hR0 : 0 ≤ noisyRadius ε S c := Real.sqrt_nonneg _
  have habs : |AssemblyP1.NoisyRecovery.signal ε ^ L *
        (countLaw S i - countLaw c i)| ≤ Real.sqrt 2 * noisyRadius ε S c :=
    abs_le_of_sq_le_sq hsq (by positivity)
  have hsig : 0 < |AssemblyP1.NoisyRecovery.signal ε| := by
    apply abs_pos.mpr
    unfold AssemblyP1.NoisyRecovery.signal
    intro hzero
    apply hne
    linarith
  have hsigL : 0 < |AssemblyP1.NoisyRecovery.signal ε| ^ L := pow_pos hsig L
  rw [abs_mul, abs_pow] at habs
  have hdiv : |countLaw S i - countLaw c i| ≤
      (Real.sqrt 2 * noisyRadius ε S c) / |AssemblyP1.NoisyRecovery.signal ε| ^ L := by
    rw [le_div_iff₀ hsigL]
    linarith
  convert hdiv using 2
  ring

/-- A coordinate of two count laws is controlled by the clean Hellinger
radius, with constant `sqrt 2`. -/
theorem abs_countLaw_sub_le_cleanRadius {L : ℕ} (hL : 0 < L)
    {S c : DNARead L → ℕ} (hS : 0 < countLen S) (hc : 0 < countLen c) (i : DNARead L) :
    |countLaw S i - countLaw c i| ≤ Real.sqrt 2 * cleanRadius S c := by
  have hgap := AssemblyP1.NoisyRecovery.coordinate_gap_bound 0 (by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) ≠ 3 / 4) hL
    (countLaw S) (countLaw c) (countLaw_isPmf hS) (countLaw_isPmf hc) i
  have hρ : hellinger (countLaw S) (countLaw c) ≤ 1 :=
    hellinger_le_one _ _ (countLaw_isPmf hS) (countLaw_isPmf hc)
  have hR2 : cleanRadius S c ^ 2 = 1 - hellinger (countLaw S) (countLaw c) :=
    Real.sq_sqrt (by linarith)
  have hsq : ((countLaw S i - countLaw c i)) ^ 2 ≤
      (Real.sqrt 2 * cleanRadius S c) ^ 2 := by
    simpa [AssemblyP1.NoisyRecovery.signal, transform_zero, hR2, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hgap
  have hR0 : 0 ≤ cleanRadius S c := Real.sqrt_nonneg _
  exact abs_le_of_sq_le_sq hsq (by positivity)

end ChannelBridge

/-! ## Bridge to the actual DNA read model -/

section GenomeBridge

open AssemblyP1.SourceFaithfulIs AssemblyP1.ResearchQuestions
open AssemblyP1.ResearchPopulation AssemblyP1.GenomeSpectrumFibre
open AssemblyP1.KnownLengthIdentifiability

/-- The count vector of a genuine genome has total length equal to the
genome length. -/
theorem countLen_readCount (S : DNAGenome) (L : ℕ) :
    countLen (AssemblyP1.ExactReadLikelihood.readCount S L) = S.len := by
  unfold countLen
  rw [AssemblyP1.GenomeSpectrumFibre.readCount_eq_spec]
  exact AssemblyP1.PopulationReduction.spec_sum_total S.len_pos S.sym

/-- The count-vector law is exactly the uniform-start circular read law. -/
theorem countLaw_readCount (S : DNAGenome) (L : ℕ) :
    countLaw (AssemblyP1.ExactReadLikelihood.readCount S L) = readLaw S L := by
  funext w
  unfold countLaw readLaw
  rw [countLen_readCount]
  exact (AssemblyP1.FiniteReadRecoveryGenome.circularReadPMF_eq_count S L w).symm

/-- The checked minimum-positive-mass theorem, restated for the count-vector
normalization used by the shell count. -/
theorem minimum_positive_mass_countLaw (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L = 1) :
    (∃ i, 0 < countLaw (AssemblyP1.ExactReadLikelihood.readCount S L) i ∧
        countLaw (AssemblyP1.ExactReadLikelihood.readCount S L) i =
          1 / (countLen (AssemblyP1.ExactReadLikelihood.readCount S L) : ℝ)) ∧
      ∀ i, 0 < countLaw (AssemblyP1.ExactReadLikelihood.readCount S L) i →
        1 / (countLen (AssemblyP1.ExactReadLikelihood.readCount S L) : ℝ) ≤
          countLaw (AssemblyP1.ExactReadLikelihood.readCount S L) i := by
  rw [countLen_readCount]
  have h := AssemblyP1.SingletonLengthSeparation.minimum_positive_mass S L hL hp hf
  simpa [← countLaw_readCount] using h

/-- On a primitive singleton genome, equal read spectra force rotation.
This is the injectivity input used to identify count vectors with candidate
rotation classes. -/
theorem isRotation_of_readCount_eq {S D : DNAGenome} {L : ℕ}
    (hS : spectrumFibreCard S L = 1)
    (hc : AssemblyP1.ExactReadLikelihood.readCount S L =
      AssemblyP1.ExactReadLikelihood.readCount D L) :
    IsRotation D S := by
  have hlen : D.len = S.len := by
    have h := congrArg countLen hc
    rw [countLen_readCount, countLen_readCount] at h
    omega
  exact (fibre_one_iff S L).mp hS D hlen hc.symm

end GenomeBridge

#print axioms abs_inv_len_sub_le
#print axioms abs_inv_sqrt_len_sub_le
#print axioms noisy_length_diff
#print axioms clean_length_diff
#print axioms count_eq_of_same_length
#print axioms support_eq_of_small
#print axioms fine_card_le
#print axioms coarse_card_le
#print axioms ball_card_le_max
#print axioms card_le_poly_of_split
#print axioms abs_countLaw_sub_le_noisyRadius
#print axioms abs_countLaw_sub_le_cleanRadius
#print axioms countLaw_readCount
#print axioms minimum_positive_mass_countLaw
#print axioms isRotation_of_readCount_eq

end AssemblyP1.FixedLShellCount
