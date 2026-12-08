import AssemblyP1.CleanPenaltyScore

/-!
# Summing the clean held-out error bounds

The length penalty and common anchor remove the number-of-genomes factor.
The same-support count is at most two laws at each positive length
distance, while different-support candidate classes at excess length j
are bounded by 4^j. This file proves the corresponding geometric sums
for any finite generated list, using the exact weighted iid bound.
-/
namespace AssemblyP1.CleanSelectionSummation
open Finset FiniteReadRecovery CleanWeightedSelection CleanPenaltyScore
open scoped Classical BigOperators
variable {W I : Type*} [Fintype W]

theorem geom_sum_bound (a : ℝ) (ha : 0≤a) (ha1 : a<1) (K : ℕ) :
    (∑ j ∈ Finset.range K, a^j) ≤ 1/(1-a) := by
  have hi : (1-a)*(∑ j ∈ Finset.range K, a^j)=1-a^K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  apply (le_div_iff₀ (by linarith : 0<1-a)).mpr
  rw [mul_comm, hi]
  linarith [pow_nonneg ha K]

theorem positive_geom_sum_bound (a : ℝ) (ha : 0≤a) (ha1 : a<1) (K : ℕ) :
    (∑ j ∈ Finset.range K, a^(j+1)) ≤ a/(1-a) := by
  have he : (∑ j ∈ Finset.range K, a^(j+1)) =
      a*(∑ j ∈ Finset.range K, a^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ,mul_comm]
  rw [he]
  calc
    _ ≤ a*(1/(1-a)) := mul_le_mul_of_nonneg_left (geom_sum_bound a ha ha1 K) ha
    _ = _ := by ring

/-- Bound a weighted sum by a finite collection of cardinality budgets. -/
theorem fibre_sum_bound (C : Finset I) (K : ℕ) (g : I → ℕ)
    (f : I → ℝ) (b : ℕ → ℝ) (M : ℕ → ℕ)
    (hg : ∀ i ∈ C, g i<K)
    (hf : ∀ i ∈ C, f i≤b (g i))
    (hb : ∀ j<K, 0≤b j)
    (hcount : ∀ j<K, (C.filter (fun i => g i=j)).card≤M j) :
    (∑ i ∈ C, f i) ≤ ∑ j ∈ Finset.range K, (M j:ℝ)*b j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (t:=Finset.range K) (g:=g) (fun i hi => Finset.mem_range.mpr (hg i hi)) f]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  calc
    _ ≤ ∑ i ∈ C.filter (fun i => g i=j), b j := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
      simpa [hij] using hf i hi
    _ = ((C.filter (fun i => g i=j)).card:ℝ)*b j := by
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount j hj') (hb j hj')

theorem anchor_weight (G L j : ℕ) (hGL : L≤G) :
    (4:ℝ)^j * penaltyRoot G (L+j) =
      Real.exp (1/8)*(8:ℝ)^(G-L)*(1/2:ℝ)^j := by
  have hG : G=L+(G-L) := by omega
  have hp : (8:ℝ)^G=(8:ℝ)^L*(8:ℝ)^(G-L) := by
    conv_lhs => rw [hG,pow_add]
  have hj : (1/2:ℝ)^j=(4:ℝ)^j/(8:ℝ)^j := by
    rw [← div_pow]
    norm_num
  unfold penaltyRoot
  rw [hp,pow_add,hj]
  field_simp

theorem penaltyRoot_le_dist (G h : ℕ) :
    penaltyRoot G h ≤ Real.exp (1/8)*(8:ℝ)^(Nat.dist G h) := by
  by_cases hle : h≤G
  · have hG : G=h+(G-h) := by omega
    have hp : (8:ℝ)^G=(8:ℝ)^h*(8:ℝ)^(G-h) := by
      conv_lhs => rw [hG,pow_add]
    have hd : Nat.dist G h=G-h := by simp [Nat.dist,Nat.sub_eq_zero_of_le hle]
    rw [hd]
    unfold penaltyRoot
    rw [hp]
    apply le_of_eq
    field_simp
  · have hle' : G≤h := by omega
    have hp : (8:ℝ)^G≤(8:ℝ)^h := pow_le_pow_right₀ (by norm_num) hle'
    have hd : (8:ℝ)^G/(8:ℝ)^h≤1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hp)
    have hpos : 1≤(8:ℝ)^(Nat.dist G h) := one_le_pow₀ (by norm_num)
    unfold penaltyRoot
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hd.trans hpos) (Real.exp_nonneg _)

/-- For a fixed candidate family, an affinity gap bounded below by d(i)
gives the exact finite iid exponential weighted union bound. -/
theorem weighted_family_exp (p : W → ℝ) (n : ℕ) (hp : IsPmf p)
    (C : Finset I) (q : I → W → ℝ) (c d : I → ℝ)
    (hq : ∀ i ∈ C, IsPmf (q i)) (hc : ∀ i ∈ C, 0≤c i)
    (hd : ∀ i ∈ C, d i≤1-hellinger p (q i)) :
    eventProb p n (fun r => ∃ i ∈ C,
      tupleLikelihood p n r≤(c i)^2*tupleLikelihood (q i) n r)
    ≤ ∑ i ∈ C, c i*Real.exp (-(n:ℝ)*d i) := by
  apply (weighted_family p n hp C q c hq hc).trans
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hc i hi)
  have hh : hellinger p (q i)≤Real.exp (-d i) := by
    linarith [hd i hi,Real.add_one_le_exp (-d i)]
  calc
    _ ≤ Real.exp (-d i)^n := pow_le_pow_left₀ (hellinger_nonneg p (q i)) hh n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Different-support selection: given the anchor cardinality at each
excess length, the union bound costs 2 exp(1/8) 8^(G-L), not the number
of all genomes or placements. The actual genome affinity gap is proved
in CleanPenaltyScore.different_support_gap. -/
theorem different_support_selection_bound (p : W → ℝ) (n G L K : ℕ) (hp : IsPmf p)
    (hGL : L≤G) (C : Finset I) (q : I → W → ℝ) (h : I → ℕ) (d : ℝ)
    (hq : ∀ i ∈ C, IsPmf (q i))
    (hgap : ∀ i ∈ C, d≤1-hellinger p (q i))
    (hlen : ∀ i ∈ C, L≤h i ∧ h i-L<K)
    (hcount : ∀ j<K, (C.filter (fun i => h i-L=j)).card≤4^j) :
    eventProb p n (fun r => ∃ i ∈ C,
      tupleLikelihood p n r≤(penaltyRoot G (h i))^2*tupleLikelihood (q i) n r)
    ≤ 2*Real.exp (1/8)*(8:ℝ)^(G-L)*Real.exp (-(n:ℝ)*d) := by
  have hw := weighted_family_exp p n hp C q (fun i => penaltyRoot G (h i))
    (fun _ => d) hq (fun i _ => penaltyRoot_nonneg G (h i)) hgap
  apply hw.trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hf := fibre_sum_bound C K (fun i => h i-L)
    (fun i => penaltyRoot G (h i)) (fun j => penaltyRoot G (L+j)) (fun j => 4^j)
    (fun i hi => (hlen i hi).2) (fun i hi => by
      have he : L+(h i-L)=h i := by have := (hlen i hi).1;omega
      rw [he]) (fun j _ => penaltyRoot_nonneg G (L+j)) hcount
  apply hf.trans
  have hs : (∑ j ∈ Finset.range K, ((4^j:ℕ):ℝ)*penaltyRoot G (L+j)) =
      Real.exp (1/8)*(8:ℝ)^(G-L)*(∑ j ∈ Finset.range K, (1/2:ℝ)^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    exact anchor_weight G L j hGL
  rw [hs]
  have hgeom := geom_sum_bound (1/2) (by norm_num) (by norm_num) K
  have hh : (∑ j ∈ Finset.range K, (1/2:ℝ)^j) ≤ 2 := by
    convert hgeom using 1; norm_num
  calc
    _ ≤ Real.exp (1/8)*(8:ℝ)^(G-L)*2 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Same-support selection: at most two distinct passing laws per positive
length distance. Here c is the coefficient in H²≥c*distance (e.g. a
constant divided by F(G,L)). -/
theorem same_support_selection_bound (p : W → ℝ) (n G K : ℕ) (hp : IsPmf p)
    (C : Finset I) (q : I → W → ℝ) (h : I → ℕ) (c : ℝ)
    (hq : ∀ i ∈ C, IsPmf (q i))
    (hgap : ∀ i ∈ C, c*(Nat.dist G (h i):ℝ)≤1-hellinger p (q i))
    (hlen : ∀ i ∈ C, 0<Nat.dist G (h i) ∧ Nat.dist G (h i)-1<K)
    (hcount : ∀ j<K, (C.filter (fun i => Nat.dist G (h i)-1=j)).card≤2)
    (ha : 8*Real.exp (-(n:ℝ)*c)<1) :
    eventProb p n (fun r => ∃ i ∈ C,
      tupleLikelihood p n r≤(penaltyRoot G (h i))^2*tupleLikelihood (q i) n r)
    ≤ 2*Real.exp (1/8)*(8*Real.exp (-(n:ℝ)*c))/(1-8*Real.exp (-(n:ℝ)*c)) := by
  let a := 8*Real.exp (-(n:ℝ)*c)
  have ha0 : 0≤a := by dsimp [a];positivity
  have ha1 : a<1 := ha
  apply (weighted_family_exp p n hp C q (fun i => penaltyRoot G (h i))
    (fun i => c*(Nat.dist G (h i):ℝ)) hq
    (fun i _ => penaltyRoot_nonneg G (h i)) hgap).trans
  have hf := fibre_sum_bound C K (fun i => Nat.dist G (h i)-1)
    (fun i => penaltyRoot G (h i)*Real.exp (-(n:ℝ)*(c*(Nat.dist G (h i):ℝ))))
    (fun j => Real.exp (1/8)*a^(j+1)) (fun _ => 2)
    (fun i hi => (hlen i hi).2) (fun i hi => by
      let d := Nat.dist G (h i)
      have hd : d-1+1=d := by have := (hlen i hi).1; dsimp [d] at *; omega
      change penaltyRoot G (h i)*Real.exp (-(n:ℝ)*(c*(d:ℝ))) ≤ _
      change _ ≤ Real.exp (1/8)*a^(d-1+1)
      rw [hd]
      calc
        _ ≤ Real.exp (1/8)*(8:ℝ)^d*Real.exp (-(n:ℝ)*(c*(d:ℝ))) :=
          mul_le_mul_of_nonneg_right (penaltyRoot_le_dist G (h i)) (Real.exp_nonneg _)
        _ = _ := by
          dsimp [a]
          rw [mul_pow,← Real.exp_nat_mul]
          have he : -(n:ℝ)*(c*(d:ℝ))=(d:ℝ)*(-(n:ℝ)*c) := by ring
          rw [he]
          ring) (fun j _ => by positivity) hcount
  apply hf.trans
  have hs : (∑ j ∈ Finset.range K, ((2:ℕ):ℝ)*(Real.exp (1/8)*a^(j+1))) =
      (2*Real.exp (1/8))*(∑ j ∈ Finset.range K, a^(j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hs]
  calc
    _ ≤ (2*Real.exp (1/8))*(a/(1-a)) :=
      mul_le_mul_of_nonneg_left (positive_geom_sum_bound a ha0 ha1 K) (by positivity)
    _ = _ := by dsimp [a];ring

#print axioms fibre_sum_bound
#print axioms different_support_selection_bound
#print axioms same_support_selection_bound
end AssemblyP1.CleanSelectionSummation
