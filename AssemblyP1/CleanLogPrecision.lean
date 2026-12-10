import AssemblyP1.CleanIntegerLog

/-! Uniform bit budget for the integer log table. -/
namespace AssemblyP1.CleanLogPrecision
set_option maxHeartbeats 1200000
open CleanIntegerLog

def bits (H : ℕ) := Nat.log2 (max 2 H)+8
def scaleInt (H : ℕ) := 2^(4*bits H)
def logTable (H j : ℕ) := logInt (scaleInt H) (4*bits H) j

theorem polynomial_le_pow (b : ℕ) (hb : 8≤b) :
    b*(36*b+1)≤2^(3*b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h : (8+(d+1))*(36*(8+(d+1))+1)≤8*((8+d)*(36*(8+d)+1)) := by nlinarith
    calc
      _ ≤ _ := h
      _ ≤ 8*2^(3*(8+d)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [show 3*(8+(d+1))=3*(8+d)+3 by omega,pow_add]; ring

theorem precision_budget (H : ℕ) : 64*H≤2^bits H := by
  have h := Nat.lt_log2_self (n := max 2 H)
  have hH : H≤max 2 H := le_max_right _ _
  unfold bits
  rw [pow_add]
  norm_num
  omega

theorem logTable_error (H j : ℕ) (hj : 0<j) (hjH : j≤max 2 H) :
    |(logTable H j:ℝ)/scaleInt H-Real.log j|≤(1/2:ℝ)^bits H := by
  let b := bits H
  have hb : 8≤b := by unfold b bits; omega
  have hD : 8≤scaleInt H := by
    unfold scaleInt
    have h : 3≤4*bits H := by omega
    exact (show 8≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by omega) h)
  have hk : Nat.log2 j+1≤b := by
    have hm : Nat.log2 j ≤ Nat.log2 (max 2 H) := (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hj.ne').trans hjH)
    unfold b bits
    omega
  have h := logInt_error (scaleInt H) (4*b) j (4*b) hj hD le_rfl
  have hDreal : (scaleInt H:ℝ)=(2:ℝ)^(4*b) := by unfold scaleInt; push_cast; rfl
  have hhalf : (1/2:ℝ)^(4*b)=1/(2:ℝ)^(4*b) := by rw [div_pow,one_pow]
  have hhalf' : (1/2:ℝ)^b=1/(2:ℝ)^b := by rw [div_pow,one_pow]
  have hkR : (Nat.log2 j+1:ℕ) ≤ b := hk
  have hpoly := polynomial_le_pow b hb
  have hpolyR : (b:ℝ)*(36*b+1)≤(2:ℝ)^(3*b) := by exact_mod_cast hpoly
  have hcoeff : ((Nat.log2 j:ℝ)+1)*(36*b+1)≤(2:ℝ)^(3*b) := by
    apply le_trans _ hpolyR
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hk
  unfold logTable
  change |(logInt (scaleInt H) (4*b) j:ℝ)/scaleInt H-Real.log j|≤(1/2:ℝ)^b
  apply h.trans
  rw [hDreal,hhalf,hhalf']
  push_cast
  have he : (2:ℝ)^(4*b)=(2:ℝ)^(3*b)*(2:ℝ)^b := by rw [←pow_add]; congr 1; omega
  rw [show 8*(1/(2:ℝ)^(4*b))*(4*(b:ℝ))+4*(b:ℝ)*(1/(2:ℝ)^(4*b))+1/(2:ℝ)^(4*b)=(36*b+1)/(2:ℝ)^(4*b) by ring]
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul,he]
  exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

#print axioms logTable_error
#print axioms precision_budget
end AssemblyP1.CleanLogPrecision
