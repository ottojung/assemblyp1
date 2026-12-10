import AssemblyP1.CleanGuardedComposition

/-! Unconditional candidate and selected-output size bounds, including
arbitrary or adversarial input. These tie the actual statistical
specifications to the bounded-log and runtime accounting domains. -/
namespace AssemblyP1.CleanGuardedBounds
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanCandidateFilter CleanLinearRuntime CleanGuardSuccess
open CleanLargeGenerator CleanLargeGuarded CleanEstimatorComposition
open CleanGuardedComposition CleanArgmax EmpiricalDivergence
open scoped Classical BigOperators

theorem inferredMax_le_input (L n : ℕ) (E : Finset (DNARead L)) (R : RepFamily L)
    (y : Fin (n/3) → DNARead L)
    (hm : 0< minimum (R E) (fun w => freq w (n/3) y)) :
    inferredMax L E R (fun w => freq w (n/3) y)≤ n := by
  classical
  let f := fun w => freq w (n/3) y
  let m := minimum (R E) f
  have hnon : (R E).Nonempty := by
    by_contra h
    have hz : minimum (R E) f=0 := by unfold minimum; rw [dite_eq_right h]
    change 0< m at hm
    change m=0 at hz
    linarith
  obtain ⟨w,hw,he⟩ := (minimum_spec (R E) f hnon).1
  have hN : 0< n/3 := by
    by_contra h
    have hz : n/3=0 := by omega
    have hzR : ((n/3:ℕ):ℝ)=0 := by exact_mod_cast hz
    have hf : f w=0 := by unfold f freq; rw [hzR,div_zero]
    change 0< m at hm
    linarith
  have hnr : (0:ℝ)<(n/3:ℕ) := by exact_mod_cast hN
  have hcount : 0< hits w (n/3) y := by
    by_contra h
    have hz : hits w (n/3) y=0 := by omega
    have hf : f w=0 := by unfold f freq; rw [hz,Nat.cast_zero,zero_div]
    change 0< m at hm
    linarith
  have hf : (1:ℝ)/((n/3:ℕ):ℝ)≤ m := by
    change (1:ℝ)/((n/3:ℕ):ℝ)≤ minimum (R E) f
    rw [←he]
    unfold f freq
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show 1≤ hits w (n/3) y by omega)) hnr.le
  have hmpos : 0< m := hm
  have hmul : (1:ℝ)≤ m*((n/3:ℕ):ℝ) := (div_le_iff₀ hnr).mp hf
  have hh : (1.1:ℝ)/m≤(1.1:ℝ)*((n/3:ℕ):ℝ) := by
    apply (div_le_iff₀ hmpos).mpr
    nlinarith
  have hfloor := Nat.floor_le (show 0≤(1.1:ℝ)/m from div_nonneg (by norm_num) hmpos.le)
  have hsize : 3*(n/3)≤ n := by omega
  have hsizeR : (3:ℝ)*((n/3:ℕ):ℝ)≤ n := by exact_mod_cast hsize
  have hnat : (inferredMax L E R f:ℝ)≤ n := by
    have h := hfloor.trans hh
    change (inferredMax L E R f:ℝ)≤(1.1:ℝ)*((n/3:ℕ):ℝ) at h
    linarith
  exact_mod_cast hnat

theorem generate_len_cap (L hmax : ℕ) (E : Finset (DNARead L))
    (R : RepFamily L) (rep : RepMap L) (f : DNARead L → ℝ) :
    ∀ D∈generate L hmax E R rep f,D.len≤ hmax := by
  classical
  intro D hD
  obtain ⟨h,hh,hD⟩ := Finset.mem_biUnion.mp hD
  have hl := (atLength_spec L h E R rep f D hD).1
  have hr := Finset.mem_range.mp hh
  omega

theorem large_len_cap (L n t : ℕ) (R : RepFamily L) (rep : RepMap L)
    (x y : Fin (n/3) → DNARead L) :
    ∀ D∈CleanLargeGuarded.guarded L n t R rep x y,D.len≤ n := by
  classical
  intro D hD
  unfold CleanLargeGuarded.guarded at hD
  dsimp only at hD
  split_ifs at hD with hg
  · exact (generate_len_cap _ _ _ _ _ _ D hD).trans
      (inferredMax_le_input L n _ R y hg.2.1)
  · exact False.elim (Finset.notMem_empty _ hD)

theorem near_len_cap (L n t : ℕ) (x : Fin (n/3) → DNARead L) :
    ∀ D∈CleanNearGuarded.guarded L n t x,D.len≤ n+L := by
  classical
  intro D hD
  unfold CleanNearGuarded.guarded at hD
  split_ifs at hD
  · have hc := CleanNearGuarded.candidates_cap _ _ _ _ D hD
    have hr : nearRmax L n t≤ n :=
      (nearRmax_le_div L n t).trans (Nat.div_le_self _ _)
    omega
  · exact False.elim (Finset.notMem_empty _ hD)

theorem retain_len_cap (L n t : ℕ) (ha : 0< n/3)
    (R : RepFamily L) (rep : RepMap L) (x y : Fin (n/3) → DNARead L) :
    ∀ D∈retain L R (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x∪CleanLargeGuarded.guarded L n t R rep x y),
      D.len≤ n+L := by
  classical
  intro D hD
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hD).1 with hd|hd
  · exact near_len_cap L n t x D hd
  · exact (large_len_cap L n t R rep x y D hd).trans (by omega)

theorem best_mem_or_fallback (L n : ℕ) (C : Finset DNAGenome)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ) (fallback : DNAGenome)
    (r : Fin n → DNARead L) :
    best L n C approx fallback r∈C ∨ best L n C approx fallback r=fallback := by
  classical
  unfold best
  split_ifs with h
  · exact Or.inl (Finset.mem_filter.mp (Classical.choose_spec
      (exists_best _ h (fun D => approx D r))).1).1
  · exact Or.inr rfl

theorem guarded_output_len (L n t : ℕ) (ha : 0< n/3)
    (R : RepFamily L) (rep : RepMap L)
    (approx : Score L (n/3) (n/3) (n-2*(n/3))) (fallback : DNAGenome)
    (hfallback : fallback.len≤ n+L)
    (r : Fin (n/3+(n/3+(n-2*(n/3)))) → DNARead L) :
    (guardedEstimator L n t ha R rep approx fallback r).len≤ n+L := by
  classical
  unfold guardedEstimator estimator
  rcases best_mem_or_fallback L _ _ (approx _ _) fallback _ with h|h
  · exact retain_len_cap L n t ha R rep _ _ _ h
  · rw [h]
    exact hfallback

#print axioms inferredMax_le_input
#print axioms generate_len_cap
#print axioms large_len_cap
#print axioms near_len_cap
#print axioms retain_len_cap
#print axioms guarded_output_len
end AssemblyP1.CleanGuardedBounds
