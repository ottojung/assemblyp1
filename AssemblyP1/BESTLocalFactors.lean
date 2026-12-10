import Mathlib

/-! Factorial inequalities used to obtain a local degree restriction
directly from the existing BEST fibre formula. No enumeration of
distinguishable edge copies is needed here. -/
namespace AssemblyP1.BESTLocalFactors

open Finset
open scoped BigOperators Classical

theorem factorial_mul_le_add_factorial (a b : ℕ) :
    a.factorial*b.factorial ≤ (a+b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem prod_factorial_le_sum_factorial {E : Type*} (s : Finset E) (c : E → ℕ) :
    (∏ e ∈ s, (c e).factorial) ≤ (∑ e ∈ s, c e).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

/-- Two heavy edge types make the root factor strictly bigger than one. -/
theorem two_heavy_factorial (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a.factorial*b.factorial < (a+b-1).factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction k with
  | zero =>
    rw [show 2+0+b-1=b+1 by omega, Nat.factorial_succ]
    norm_num
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos b)
  | succ k ih =>
    have ha' : 2+(k+1)= (2+k)+1 := by omega
    have hs : 2+(k+1)+b-1=(2+k+b-1)+1 := by omega
    rw [ha',Nat.factorial_succ]
    -- Rewrite the total length directly; it has the same successor.
    rw [show (2+k+1)+b-1=(2+k+b-1)+1 by omega,Nat.factorial_succ]
    calc
      _ = (2+k+1)*((2+k).factorial*b.factorial) := by ring
      _ < (2+k+1)*(2+k+b-1).factorial :=
        Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
      _ ≤ ((2+k+b-1)+1)*(2+k+b-1).factorial :=
        Nat.mul_le_mul_right _ (by omega)

/-- The same strict inequality holds with additional edge types. -/
theorem root_factor_two_heavy {E : Type*} [DecidableEq E]
    (s : Finset E) (c : E → ℕ) {a b : E} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hca : 2 ≤ c a) (hcb : 2 ≤ c b) :
    (∏ e ∈ s, (c e).factorial) < ((∑ e ∈ s, c e)-1).factorial := by
  let t := (s.erase a).erase b
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hprod : (∏ e ∈ s, (c e).factorial) =
      (c a).factorial*(c b).factorial*(∏ e ∈ t, (c e).factorial) := by
    rw [← mul_prod_erase s (fun e => (c e).factorial) ha,
      ← mul_prod_erase (s.erase a) (fun e => (c e).factorial) hb']
    dsimp [t]
    ring
  have hsum : (∑ e ∈ s, c e)-1 =
      (c a+c b-1)+(∑ e ∈ t, c e) := by
    have h1 := sum_erase_add s c ha
    have h2 := sum_erase_add (s.erase a) c hb'
    dsimp [t]
    omega
  rw [hprod,hsum]
  calc
    _ < (c a+c b-1).factorial*(∏ e ∈ t, (c e).factorial) :=
      Nat.mul_lt_mul_of_pos_right (two_heavy_factorial _ _ hca hcb)
        (Nat.prod_factorial_pos _ _)
    _ ≤ (c a+c b-1).factorial*(∑ e ∈ t, c e).factorial :=
      Nat.mul_le_mul_left _ (prod_factorial_le_sum_factorial _ _)
    _ ≤ _ := factorial_mul_le_add_factorial _ _

/-- At a nonroot vertex, multiplying the local factor by its chosen
last-exit capacity makes it at least one. This is just the integer
multinomial coefficient after decrementing that capacity. -/
theorem chosen_factor_le {E : Type*} [DecidableEq E]
    (s : Finset E) (c : E → ℕ) {e : E} (he : e ∈ s) (hc : 0 < c e) :
    (∏ a ∈ s, (c a).factorial) ≤
      c e*((∑ a ∈ s, c a)-1).factorial := by
  have hprod := mul_prod_erase s (fun a => (c a).factorial) he
  have hsum := sum_erase_add s c he
  have heq : c e = (c e-1)+1 := by omega
  have hfac : (c e).factorial = c e*(c e-1).factorial := by
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  rw [← hprod,hfac, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (c e-1).factorial*(∑ a ∈ s.erase e, c a).factorial :=
      Nat.mul_le_mul_left _ (prod_factorial_le_sum_factorial _ _)
    _ ≤ ((c e-1)+(∑ a ∈ s.erase e, c a)).factorial :=
      factorial_mul_le_add_factorial _ _
    _ = _ := by congr 1; omega

#print axioms root_factor_two_heavy
#print axioms chosen_factor_le


/-- Two positive groups contribute at least one root factor. -/
theorem two_positive_factorial (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.factorial*b.factorial ≤ (a+b-1).factorial := by
  by_cases ha1 : a = 1
  · subst a
    rw [show 1+b-1=b by omega]
    simp
  by_cases hb1 : b = 1
  · subst b
    simp
  exact (two_heavy_factorial a b (by omega) (by omega)).le

theorem two_positive_factorial_strict (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.factorial*b.factorial < (a+b).factorial := by
  have h := two_positive_factorial a b ha hb
  apply lt_of_le_of_lt h
  conv_rhs => rw [show a+b=(a+b-1)+1 by omega, Nat.factorial_succ]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
    (show 1 < a+b-1+1 by omega) (Nat.factorial_pos (a+b-1))

/-- Three positive edge types also force a root factor above one. -/
theorem root_factor_three_positive {E : Type*} [DecidableEq E]
    (s : Finset E) (c : E → ℕ) {a b d : E}
    (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hca : 0 < c a) (hcb : 0 < c b) (hcd : 0 < c d) :
    (∏ e ∈ s, (c e).factorial) < ((∑ e ∈ s, c e)-1).factorial := by
  let t := (s.erase a).erase b
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hd' : d ∈ t := mem_erase.mpr
    ⟨Ne.symm hbd,mem_erase.mpr ⟨Ne.symm had,hd⟩⟩
  have hpos : 0 < ∑ e ∈ t, c e :=
    hcd.trans_le (single_le_sum (fun e _ => Nat.zero_le (c e)) hd')
  have hprod : (∏ e ∈ s, (c e).factorial) =
      (c a).factorial*(c b).factorial*(∏ e ∈ t, (c e).factorial) := by
    rw [← mul_prod_erase s (fun e => (c e).factorial) ha,
      ← mul_prod_erase (s.erase a) (fun e => (c e).factorial) hb']
    dsimp [t]
    ring
  have hsum : (∑ e ∈ s, c e)-1 =
      (c a+c b-1)+(∑ e ∈ t, c e) := by
    have h1 := sum_erase_add s c ha
    have h2 := sum_erase_add (s.erase a) c hb'
    dsimp [t]
    omega
  rw [hprod,hsum]
  calc
    _ ≤ (c a+c b-1).factorial*(∏ e ∈ t, (c e).factorial) :=
      Nat.mul_le_mul_right _ (two_positive_factorial _ _ hca hcb)
    _ ≤ (c a+c b-1).factorial*(∑ e ∈ t, c e).factorial :=
      Nat.mul_le_mul_left _ (prod_factorial_le_sum_factorial _ _)
    _ < _ := two_positive_factorial_strict _ _ (by omega) hpos

section Graph

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def degree (tail : E → V) (c : E → ℕ) (v : V) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => tail e = v), c e

/-- Strict root inequality times the compensating nonroot factors.
The selected weight is one at root and inactive vertices, and the
positive capacity of any selected outgoing edge elsewhere. -/
theorem graph_factor_strict (tail : E → V) (c : E → ℕ) (r : V)
    (s : V → ℕ) (hr : s r = 1)
    (hz : ∀ v, degree tail c v = 0 → s v = 1)
    (hs : ∀ v, v ≠ r → 0 < degree tail c v →
      ∃ e, tail e = v ∧ 0 < c e ∧ s v = c e)
    (hroot : (∏ e ∈ Finset.univ.filter (fun e => tail e=r), (c e).factorial)
      < (degree tail c r-1).factorial) :
    (∏ e, (c e).factorial) <
      (∏ v, s v)*(∏ v, (degree tail c v-1).factorial) := by
  rw [← Finset.prod_fiberwise Finset.univ tail (fun e => (c e).factorial),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_lt_prod₀
  · intro v _
    exact Nat.prod_factorial_pos _ _
  · intro v _
    by_cases hvr : v = r
    · subst v
      simpa [hr] using hroot.le
    by_cases hdeg : degree tail c v = 0
    · have h := prod_factorial_le_sum_factorial
        (Finset.univ.filter (fun e => tail e=v)) c
      change _ ≤ (degree tail c v).factorial at h
      simpa [hdeg, hz v hdeg] using h
    obtain ⟨e,het,hec,hes⟩ := hs v hvr (Nat.pos_of_ne_zero hdeg)
    rw [hes]
    exact chosen_factor_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e,het⟩) hec
  · refine ⟨r,Finset.mem_univ r,?_⟩
    simpa [hr] using hroot

end Graph

#print axioms root_factor_three_positive
#print axioms graph_factor_strict

end AssemblyP1.BESTLocalFactors
