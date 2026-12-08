import AssemblyP1.CleanLinearLog

/-! Integer implementation of the fixed-point atanh loop and its numerical invariant. -/
namespace AssemblyP1.CleanLogLoop
open Finset CleanLinearLog
open scoped BigOperators

def seriesPair (D z q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (z,0)
  | k+1 =>
    let p := seriesPair D z q k
    (p.1*q/D,p.2+2*p.1/(2*k+1))

theorem seriesPair_spec (D z q M : ℕ) :
    seriesPair D z q M = (termsFixed D z q M,logSeriesFixed D z q M) := by
  induction M with
  | zero => simp [seriesPair,termsFixed,logSeriesFixed]
  | succ k ih =>
    simp only [seriesPair,ih,termsFixed,logSeriesFixed,Finset.sum_range_succ]

theorem scaled_floor (x d D : ℕ) (hd : 0<d) (hD : 0<D) :
    |((x/d:ℕ):ℝ)/D - (x:ℝ)/d/D| ≤ 1/(D:ℝ) := by
  obtain ⟨h1,h2⟩ := nat_div_floor_error x d hd
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  rw [abs_le]
  constructor
  · have hh := div_le_div_of_nonneg_right h2.le hD'.le
    rw [add_div] at hh
    linarith
  · have hh := div_le_div_of_nonneg_right h1 hD'.le
    have : 0≤1/(D:ℝ) := by positivity
    linarith

def ratioFixed (D M a b : ℕ) : ℕ :=
  (seriesPair D (D*a/(a+2*b)) (D*a^2/(a+2*b)^2) M).2

theorem ratioFixed_error (D M a b p : ℕ) (hb : 0<b) (ha : a≤b)
    (hD : 8≤D) (hp : p≤M) :
    |(ratioFixed D M a b:ℝ)/D - Real.log (1+(a:ℝ)/b)| ≤
      8*(1/(D:ℝ))*M + M*(1/(D:ℝ))+(1/2:ℝ)^p := by
  have hd : 0<D := by omega
  have hdR : (0:ℝ)<D := by exact_mod_cast hd
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hab : (a:ℝ)≤b := by exact_mod_cast ha
  have hu : 1/(D:ℝ)≤1/8 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact_mod_cast hD
  let z := D*a/(a+2*b)
  let q := D*a^2/(a+2*b)^2
  let t := fun k => (termsFixed D z q k:ℝ)/D
  have hz : |(z:ℝ)/D - atanhZ ((a:ℝ)/b)| ≤ 1/(D:ℝ) := by
    have h := scaled_floor (D*a) (a+2*b) D (by omega) hd
    push_cast at h
    have he : (D:ℝ)*a/(a+2*b)/D = atanhZ ((a:ℝ)/b) := by
      unfold atanhZ
      field_simp
    simpa [z,he] using h
  have hq : |(q:ℝ)/D - (atanhZ ((a:ℝ)/b))^2| ≤ 1/(D:ℝ) := by
    have h := scaled_floor (D*a^2) ((a+2*b)^2) D (by positivity) hd
    push_cast at h
    have he : (D:ℝ)*a^2/(a+2*b)^2/D = (atanhZ ((a:ℝ)/b))^2 := by
      unfold atanhZ
      field_simp
    simpa [q,he] using h
  have hstep : ∀ k, |t (k+1)-t k*((q:ℝ)/D)|≤1/(D:ℝ) := by
    intro k
    have h := scaled_floor (termsFixed D z q k*q) D D hd hd
    push_cast at h
    have he : (termsFixed D z q k:ℝ)*q/D/D = t k*((q:ℝ)/D) := by
      unfold t
      ring
    simpa [t,termsFixed,he] using h
  have hsum : |(logSeriesFixed D z q M:ℝ)/D -
      ∑ k ∈ range M, 2/(2*(k:ℝ)+1)*t k|≤M*(1/(D:ℝ)) := by
    unfold logSeriesFixed
    rw [Nat.cast_sum,Finset.sum_div,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ range M, |((2*termsFixed D z q k/(2*k+1):ℕ):ℝ)/D -
          2/(2*(k:ℝ)+1)*t k| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _k ∈ range M, 1/(D:ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        have h := scaled_floor (2*termsFixed D z q k) (2*k+1) D (by omega) hd
        push_cast at h
        have he : 2*(termsFixed D z q k:ℝ)/(2*k+1)/D =
            2/(2*(k:ℝ)+1)*t k := by unfold t; ring
        simpa [he] using h
      _ = _ := by simp
  have h := fixed_point_total_error (a := (a:ℝ)/b) (b := p)
    (by positivity) ((div_le_one hbR).2 hab) hp (by positivity) hu
    (show 0≤(q:ℝ)/D by positivity) hz hq t rfl hstep hsum
  simpa [ratioFixed,seriesPair_spec,z,q] using h

#print axioms ratioFixed_error
#print axioms seriesPair_spec
end AssemblyP1.CleanLogLoop
