import AssemblyP1.CleanLogLoop

/-! Normalize positive integer arguments before the certified atanh loop. -/
namespace AssemblyP1.CleanIntegerLog
open CleanLogLoop

def logInt (D M j : ℕ) : ℕ :=
  let k := Nat.log2 j
  let p := 2^k
  k*ratioFixed D M 1 1+ratioFixed D M (j-p) p

theorem logInt_error (D M j b : ℕ) (hj : 0<j) (hD : 8≤D) (hb : b≤M) :
    |(logInt D M j:ℝ)/D-Real.log j|≤
      (Nat.log2 j+1:ℕ)*(8*(1/(D:ℝ))*M+M*(1/(D:ℝ))+(1/2:ℝ)^b) := by
  let k := Nat.log2 j
  let p : ℕ := 2^k
  have hp : 0<p := by dsimp [p]; positivity
  have hpj : p≤j := Nat.log2_self_le hj.ne'
  have hjp : j<2*p := by
    have h := Nat.lt_log2_self (n := j)
    simpa [p,k,pow_succ,Nat.mul_comm] using h
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hlog : Real.log (j:ℝ)=k*Real.log 2+Real.log (1+((j-p:ℕ):ℝ)/p) := by
    have he : (j:ℝ)=(2:ℝ)^k*(1+((j-p:ℕ):ℝ)/p) := by
      have hcast : (p:ℝ)=(2:ℝ)^k := by simp [p]
      rw [←hcast,Nat.cast_sub hpj]
      field_simp
      ring
    conv_lhs => rw [he]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have h1 := ratioFixed_error D M 1 1 b (by omega) (by omega) hD hb
  norm_num at h1
  have h2 := ratioFixed_error D M (j-p) p b hp (by omega) hD hb
  have he : (logInt D M j:ℝ)/D-Real.log j =
      (k:ℝ)*((ratioFixed D M 1 1:ℝ)/D-Real.log 2)+
      ((ratioFixed D M (j-p) p:ℝ)/D-Real.log (1+((j-p:ℕ):ℝ)/p)) := by
    rw [hlog]
    unfold logInt
    push_cast
    dsimp [k,p]
    ring
  rw [he]
  calc
    _ ≤ |(k:ℝ)*((ratioFixed D M 1 1:ℝ)/D-Real.log 2)|+
        |(ratioFixed D M (j-p) p:ℝ)/D-Real.log (1+((j-p:ℕ):ℝ)/p)| := abs_add_le ..
    _ ≤ (k:ℝ)*(8*(1/(D:ℝ))*M+M*(1/(D:ℝ))+(1/2:ℝ)^b)+
        (8*(1/(D:ℝ))*M+M*(1/(D:ℝ))+(1/2:ℝ)^b) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using h1) (by positivity)) h2
    _ = _ := by push_cast; dsimp [k]; ring

#print axioms logInt_error
end AssemblyP1.CleanIntegerLog
