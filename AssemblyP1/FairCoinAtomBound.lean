import Mathlib

/-! Elementary local bound for a fair coin. The central binomial
recurrence gives the square-root decay without using Stirling. -/
namespace AssemblyP1.FairCoinAtomBound

open Finset
open scoped BigOperators Classical

noncomputable def centralMass (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4^m

theorem centralMass_nonneg (m : ℕ) : 0 ≤ centralMass m := by
  unfold centralMass
  positivity

theorem centralMass_succ (m : ℕ) :
    centralMass (m+1) = ((2*(m:ℝ)+1)/(2*((m:ℝ)+1))) * centralMass m := by
  have h := Nat.succ_mul_centralBinom_succ m
  have hc : ((m:ℝ)+1) * (Nat.centralBinom (m+1):ℝ) =
      2 * (2*(m:ℝ)+1) * (Nat.centralBinom m:ℝ) := by exact_mod_cast h
  unfold centralMass
  rw [pow_succ]
  have hm : 0 < (m:ℝ)+1 := by positivity
  have h4 : 0 < (4:ℝ)^m := by positivity
  field_simp
  nlinarith [hc]

/-- A simple uniform upper bound on the central binomial mass. -/
theorem centralMass_sq_bound (m : ℕ) :
    (centralMass m)^2 * ((m:ℝ)+1) ≤ 1 := by
  induction m with
  | zero => norm_num [centralMass]
  | succ m ih =>
    rw [centralMass_succ, Nat.cast_succ, mul_pow]
    have hm : 0 < (m:ℝ)+1 := by positivity
    have hden : 0 < (2*((m:ℝ)+1))^2 := by positivity
    have hratio : ((2*(m:ℝ)+1)/(2*((m:ℝ)+1)))^2 * ((m:ℝ)+1+1) ≤ (m:ℝ)+1 := by
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ = centralMass m ^ 2 *
          (((2*(m:ℝ)+1)/(2*((m:ℝ)+1)))^2 * ((m:ℝ)+1+1)) := by ring
      _ ≤ centralMass m ^ 2 * ((m:ℝ)+1) :=
        mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ ≤ 1 := ih

noncomputable def binomialMass (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2^n

theorem binomialMass_nonneg (n k : ℕ) : 0 ≤ binomialMass n k := by
  unfold binomialMass
  positivity

theorem binomialMass_even_le (m k : ℕ) :
    binomialMass (2*m) k ≤ centralMass m := by
  unfold binomialMass centralMass
  rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  -- n = 2*m, so the middle coefficient is maximal.
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_centralBinom k m

theorem binomialMass_odd_le (m k : ℕ) :
    binomialMass (2*m+1) k ≤ centralMass m := by
  cases k with
  | zero =>
    unfold binomialMass
    rw [Nat.choose_zero_right, Nat.cast_one, pow_succ]
    have h := binomialMass_even_le m 0
    unfold binomialMass at h
    rw [Nat.choose_zero_right, Nat.cast_one] at h
    calc
      _ ≤ 1 / (2:ℝ)^(2*m) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hh : 0 ≤ (2:ℝ)^(2*m) := by positivity
        linarith
      _ ≤ _ := h
  | succ k =>
    unfold binomialMass
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    have h1 := binomialMass_even_le m k
    have h2 := binomialMass_even_le m (k+1)
    unfold binomialMass at h1 h2
    have hd : 0 < (2:ℝ)^(2*m) := by positivity
    rw [div_le_iff₀ hd] at h1 h2
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

/-- For every k, the fair binomial mass is at most
sqrt(2/(n+1)). The bound includes n=0. -/
theorem binomialMass_sq_bound (n k : ℕ) :
    binomialMass n k ^ 2 ≤ 2 / ((n:ℝ)+1) := by
  let m := n/2
  have hcases : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hle : binomialMass n k ≤ centralMass m := by
    rcases hcases with h | h
    · rw [h]; exact binomialMass_even_le m k
    · rw [h]; exact binomialMass_odd_le m k
  have hsq := pow_le_pow_left₀ (binomialMass_nonneg n k) hle 2
  have hbound := centralMass_sq_bound m
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hc : centralMass m ^ 2 ≤ 1 / ((m:ℝ)+1) :=
    (le_div_iff₀ hm).mpr hbound
  have hn : (n:ℝ)+1 ≤ 2*((m:ℝ)+1) := by
    have hn' : n+1 ≤ 2*(m+1) := by omega
    exact_mod_cast hn'
  refine hsq.trans (hc.trans ?_)
  apply (div_le_div_iff₀ hm (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith

theorem binomialMass_le_sqrt (n k : ℕ) :
    binomialMass n k ≤ Real.sqrt (2 / ((n:ℝ)+1)) := by
  have h := binomialMass_sq_bound n k
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 / ((n:ℝ)+1))
  nlinarith [Real.sqrt_nonneg (2/((n:ℝ)+1)), binomialMass_nonneg n k]

section Mask
variable {T : Type*} [Fintype T] [DecidableEq T]

def maskedCount (A : Finset T) (c : T → Bool) : ℕ :=
  (A.filter (fun i => c i = true)).card

/-- The number of Boolean words with a specified count on an arbitrary
fixed subset. Bits outside the subset remain unconstrained. -/
theorem card_maskedCount (A : Finset T) (k : ℕ) :
    (Finset.univ.filter (fun c : T → Bool => maskedCount A c = k)).card =
      A.card.choose k * 2^(Fintype.card T - A.card) := by
  classical
  let B := Finset.univ \ A
  let X := A.powersetCard k
  let Y := B.powerset
  have h : (Finset.univ.filter (fun c : T → Bool => maskedCount A c = k)).card =
      (X ×ˢ Y).card := by
    apply Finset.card_bij (fun c _ => (A.filter (fun i => c i = true), B.filter (fun i => c i = true)))
    · intro c hc
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hc).2⟩,
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    · intro c hc d hd he
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      funext i
      by_cases hi : i ∈ A
      · have hh := Finset.ext_iff.mp ha i
        have hcd : (c i = true) ↔ (d i = true) := by simpa [hi] using hh
        cases hci : c i <;> cases hdi : d i <;> simp_all
      · have hiB : i ∈ B := by simp [B,hi]
        have hh := Finset.ext_iff.mp hb i
        have hcd : (c i = true) ↔ (d i = true) := by simpa [hiB] using hh
        cases hci : c i <;> cases hdi : d i <;> simp_all
    · intro z hz
      obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hz
      obtain ⟨hz1sub,hz1card⟩ := Finset.mem_powersetCard.mp hz1
      have hz2sub := Finset.mem_powerset.mp hz2
      let c : T → Bool := fun i => decide (i ∈ z.1 ∨ i ∈ z.2)
      have ha : A.filter (fun i => c i = true) = z.1 := by
        ext i
        simp only [Finset.mem_filter, c, decide_eq_true_eq]
        constructor
        · rintro ⟨hi, h | h⟩
          · exact h
          · exact False.elim ((Finset.mem_sdiff.mp (hz2sub h)).2 hi)
        · intro hi
          exact ⟨hz1sub hi,Or.inl hi⟩
      have hb : B.filter (fun i => c i = true) = z.2 := by
        ext i
        simp only [Finset.mem_filter, c, decide_eq_true_eq]
        constructor
        · rintro ⟨hi, h | h⟩
          · exact False.elim ((Finset.mem_sdiff.mp hi).2 (hz1sub h))
          · exact h
        · intro hi
          exact ⟨hz2sub hi,Or.inr hi⟩
      refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · unfold maskedCount
        rw [ha,hz1card]
      · exact Prod.ext ha hb
  rw [h,Finset.card_product,Finset.card_powersetCard,Finset.card_powerset]
  dsimp [B,X,Y]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]

/-- Under a uniform Boolean word, the marginal masked count is exactly the
fair binomial law, even with bits outside the mask present. -/
theorem maskedCount_mass (A : Finset T) (k : ℕ) :
    (∑ c : T → Bool, if maskedCount A c = k then (1:ℝ)/2^(Fintype.card T) else 0) =
      binomialMass A.card k := by
  classical
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card_maskedCount]
  unfold binomialMass
  push_cast
  have hle : A.card ≤ Fintype.card T := by
    simpa using Finset.card_le_card (Finset.subset_univ A)
  rw [← show A.card + (Fintype.card T-A.card) = Fintype.card T by omega, pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

theorem maskedCount_mass_le (A : Finset T) (k : ℕ) :
    (∑ c : T → Bool, if maskedCount A c = k then (1:ℝ)/2^(Fintype.card T) else 0) ≤
      Real.sqrt (2 / ((A.card:ℝ)+1)) := by
  rw [maskedCount_mass]
  exact binomialMass_le_sqrt _ _

end Mask

#print axioms card_maskedCount
#print axioms maskedCount_mass_le
#print axioms binomialMass_le_sqrt

end AssemblyP1.FairCoinAtomBound
