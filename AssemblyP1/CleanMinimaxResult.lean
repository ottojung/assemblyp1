import AssemblyP1.CleanCertifiedScore

/-! Closed finite-output minimax sample-size statement, with the certified
integer-scored length-blind estimator. No runtime assumption. -/
namespace AssemblyP1.CleanMinimaxResult
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanGenomeSelection
open CleanBoundaryL CleanMinimaxBridge CleanMinimaxDefinition CleanGuardSuccess
open CleanCertifiedScore CleanStatisticalTheorem
open scoped Classical BigOperators

theorem feasible_upper (B L n : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hn : 0<n)
    (hb : sampleK*scale B L*((exponent δ+4:ℕ):ℝ)≤n) :
    Feasible B L n δ := by
  apply deterministic_feasible B L n δ (estimator L n (exponent δ))
  intro S hS
  rcases eq_or_lt_of_le hS.2.1 with h|h
  · rw [show eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (estimator L n (exponent δ) r) S)=0 from
        full_error_withScore provider S L n (exponent δ) hL h hn]
    exact hδ0.le
  · have hs := scale_monotone S.len B L hS.2.2.1
    have hb' : sampleK*scale S.len L*((exponent δ+4:ℕ):ℝ)≤n := by
      apply le_trans _ hb
      have hK : 0 ≤ sampleK := by norm_num [sampleK]
      gcongr
    exact (far_error_withScore provider provider_certified S L n (exponent δ) hL h
      hS.1 hS.2.2.2 hb').trans (exponent_bounds δ hδ0 hδ).2.1

theorem feasible_exists (B L : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) : ∃ n, Feasible B L n δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (sampleK*scale B L*((exponent δ+4:ℕ):ℝ))
  refine ⟨n+1,feasible_upper B L (n+1) δ hL hδ0 hδ (by omega) ?_⟩
  push_cast at hn ⊢
  linarith

theorem boundary_one (L : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n, Feasible L L n δ) :
    Nstar L L δ he=1 := by
  have h1 : Feasible L L 1 δ := by
    apply feasible_upper L L 1 δ hL hδ0 hδ (by omega)
    simp [scale]
  have hu := Nstar_le L L δ he 1 h1
  have hp : 0<Nstar L L δ he := by
    by_contra! hz
    have h := Nstar_feasible L L δ he
    rw [Nat.eq_zero_of_le_zero hz] at h
    exact feasible_zero_impossible L L δ hL le_rfl hδ h
  omega

theorem minimax_lower (B L : ℕ) (δ : ℝ) (hL : 2≤L) (hBL : L<B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n, Feasible B L n δ) :
    scale B L*Real.log (1/δ)/24≤Nstar B L δ he := by
  obtain ⟨C,A,hA,hsup⟩ := Nstar_feasible B L δ he
  have hg : L≤B-1 := by omega
  have heq : B-1+1=B := by omega
  have hh := clean_randomized_minimax_lower (B-1) L hL hg δ hδ0 hδ
    (Nstar B L δ he) A C hA (by intro S hS; rw [heq] at hS; exact hsup S hS)
  rw [heq] at hh
  exact hh

theorem minimax_upper (B L : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n,Feasible B L n δ) :
    Nstar B L δ he≤⌈360000000*scale B L*Real.log (1/δ)⌉₊+1 := by
  apply Nstar_le
  apply feasible_upper B L _ δ hL hδ0 hδ (by omega)
  have hs := (exponent_bounds δ hδ0 hδ).2.2
  have hscale : 0 ≤ scale B L := by unfold scale; positivity
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ sampleK*scale B L by unfold sampleK; positivity)
  have hc := Nat.le_ceil (360000000*scale B L*Real.log (1/δ))
  unfold sampleK at h ⊢
  push_cast at h ⊢
  nlinarith

theorem competitive_minimum (B L : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n,Feasible B L n δ)
    (n : ℕ) (hn : 10000000000*Nstar B L δ he≤n) :
    ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (estimator L n (exponent δ) r) S)≤δ :=
  integer_competitive B L (Nstar B L δ he) n δ hL hLB hδ0 hδ
    (Nstar_feasible B L δ he) hn

#print axioms feasible_exists
#print axioms boundary_one
#print axioms minimax_lower
#print axioms minimax_upper
#print axioms competitive_minimum
end AssemblyP1.CleanMinimaxResult
