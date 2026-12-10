import AssemblyP1.CleanFrequencyFilter
import AssemblyP1.FiniteReadRecovery

/-!
# Count comparison for the clean length-blind filter

These are the arithmetic facts needed to turn the coordinate filter into
a nonnegative integer circulation on the heavy part of the true spectrum.
No singleton-fibre or graph hypothesis is implicit in these statements.
-/
namespace AssemblyP1.CleanCountComparison
open Finset FiniteReadRecovery
open scoped Classical BigOperators

/-- If the smaller length has a larger integer count, its normalized
count exceeds the larger length's by at least one over the larger length. -/
theorem count_decrease_gap (a b : ℕ) (g h : ℝ)
    (hg : 0 < g) (hgh : g ≤ h) (hab : b < a) :
    1/h ≤ (a:ℝ)/g-(b:ℝ)/h := by
  have hh := hg.trans_le hgh
  have habR : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast hab
  have hdiv : (a:ℝ)/h ≤ (a:ℝ)/g :=
    div_le_div_of_nonneg_left (by positivity) hg hgh
  have hsub : (1:ℝ)/h ≤ (a:ℝ)/h-(b:ℝ)/h := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  linarith

/-- A passing distinct-length candidate never decreases a count when
ordered by length. -/
theorem count_mono (a b : ℕ) (G g h : ℝ)
    (hG : 0 < G) (hg : 0 < g) (hgh : g ≤ h)
    (hh : h ≤ (1.12:ℝ)*G)
    (hclose : |(a:ℝ)/g-(b:ℝ)/h| ≤ (0.061:ℝ)/G) :
    a ≤ b := by
  by_contra! hab
  have hgap := count_decrease_gap a b g h hg hgh hab
  have habs := le_abs_self ((a:ℝ)/g-(b:ℝ)/h)
  have hpos := hg.trans_le hgh
  have hlow : 1/((1.12:ℝ)*G) ≤ 1/h :=
    one_div_le_one_div_of_le hpos hh
  have hstrict : (0.061:ℝ)/G < 1/((1.12:ℝ)*G) := by
    apply (div_lt_div_iff₀ hG (by positivity)).mpr
    nlinarith
  linarith

/-- If both positive counts pass the same-support proximity test, a
count-one edge in either law has count one in both. -/
theorem unit_count_stable (a b : ℕ) (G g h : ℝ)
    (hG : 0 < G) (hglo : (0.89:ℝ)*G ≤ g)
    (hgh : g ≤ h) (hhhi : h ≤ (1.12:ℝ)*G)
    (ha : 0 < a) (_hb : 0 < b)
    (hclose : |(a:ℝ)/g-(b:ℝ)/h| ≤ (0.061:ℝ)/G) :
    a=1 ↔ b=1 := by
  have hg : 0<g := lt_of_lt_of_le (by positivity) hglo
  have hh := hg.trans_le hgh
  have hab := count_mono a b G g h hG hg hgh hhhi hclose
  constructor
  · intro ha1
    by_contra hne
    have hb2 : (2:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show 2≤b by omega)
    have hlow : (2:ℝ)/((1.12:ℝ)*G) ≤ (b:ℝ)/h := by
      calc
        _ ≤ (2:ℝ)/h := div_le_div_of_nonneg_left (by norm_num) hh hhhi
        _ ≤ _ := div_le_div_of_nonneg_right hb2 hh.le
    have hhigh : (a:ℝ)/g ≤ 1/((0.89:ℝ)*G) := by
      rw [ha1,Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity) hglo
    have hstrict : (0.061:ℝ)/G <
        (2:ℝ)/((1.12:ℝ)*G)-1/((0.89:ℝ)*G) := by
      field_simp
      nlinarith
    have hn := neg_le_abs ((a:ℝ)/g-(b:ℝ)/h)
    linarith
  · intro hb1
    omega

/-- Positive count support of a finite spectrum. -/
def positiveSupport {W : Type*} [Fintype W] (c : W → ℕ) : Finset W :=
  Finset.univ.filter (fun w => 0 < c w)

/-- Positive counts at least two have total mass at most twice the
excess count beyond one per support type. -/
theorem heavy_mass_le_excess {W : Type*} [Fintype W] (c : W → ℕ) :
    (∑ w ∈ (positiveSupport c).filter (fun w => 2 ≤ c w), c w)
      ≤ 2 * ∑ w ∈ positiveSupport c, (c w-1) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ w ∈ (positiveSupport c).filter (fun w => 2 ≤ c w),
        2*(c w-1) := by
          apply Finset.sum_le_sum
          intro w hw
          have hc := (Finset.mem_filter.mp hw).2
          omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

/-- Every changed count is heavy in both laws. The larger law minus
the smaller law is pointwise nonnegative and is zero off the heavy set. -/
theorem changed_heavy {W : Type*} [Fintype W] (a b : W → ℕ) (G g h : ℝ)
    (hG : 0 < G) (hglo : (0.89:ℝ)*G ≤ g) (hgh : g ≤ h)
    (hhhi : h ≤ (1.12:ℝ)*G)
    (hsupp : ∀ w, 0 < a w ↔ 0 < b w)
    (hclose : ∀ w, |(a w:ℝ)/g-(b w:ℝ)/h| ≤ (0.061:ℝ)/G) :
    (∀ w, a w ≤ b w) ∧ (∀ w, a w ≠ b w → 2 ≤ a w ∧ 2 ≤ b w) := by
  have hg : 0<g := lt_of_lt_of_le (by positivity) hglo
  have hm : ∀ w, a w ≤ b w :=
    fun w => count_mono _ _ G g h hG hg hgh hhhi (hclose w)
  refine ⟨hm,?_⟩
  intro w hw
  have hb : 0 < b w := by have := hm w; omega
  have ha := (hsupp w).mpr hb
  have hu := unit_count_stable (a w) (b w) G g h hG hglo hgh hhhi ha hb (hclose w)
  have hna : a w ≠ 1 := fun h => hw (h.trans (hu.mp h).symm)
  have hnb : b w ≠ 1 := fun h => hw ((hu.mpr h).trans h.symm)
  omega

#print axioms count_mono
#print axioms unit_count_stable
#print axioms heavy_mass_le_excess
#print axioms changed_heavy
end AssemblyP1.CleanCountComparison
