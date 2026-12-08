import AssemblyP1.CleanGenomeSelection

/-! Explicit uniform confidence accounting for the clean estimator.
Constants are conservative and not research optimization targets. -/
namespace AssemblyP1.CleanConfidenceBudget
open CleanGenomeSelection
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeSeparation CleanCandidateKeys CleanPenaltyScore
open scoped Classical BigOperators

theorem scale_ge_gr (G L : ℕ) (hL : 0<L) (hLG : L≤G) :
    (G:ℝ)*((G-L:ℕ):ℝ)≤ scale G L := by
  unfold scale
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hLG' : (L:ℝ)≤G := by exact_mod_cast hLG
  apply (le_div_iff₀ hLr).mpr
  calc (G:ℝ)*((G-L:ℕ):ℝ)*(L:ℝ)
      ≤ (G:ℝ)*((G-L:ℕ):ℝ)*(G:ℝ) :=
        mul_le_mul_of_nonneg_left hLG' (by positivity)
    _ = _ := by ring

theorem scale_far (G L : ℕ) (hL : 0<L) (hfar : 3*L≤2*G) :
    (G:ℝ)^2/2≤ scale G L := by
  unfold scale
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hLG : L≤G := by omega
  have hr : (L:ℝ)≤2*((G-L:ℕ):ℝ) := by
    exact_mod_cast (show L≤2*(G-L) by omega)
  apply (le_div_iff₀ hLr).mpr
  have hh := mul_le_mul_of_nonneg_left hr (show 0≤(G:ℝ)^2/2 by positivity)
  nlinarith

theorem exp_one_ge_two : (2:ℝ)≤Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

theorem exp_nat_ge_pow_two (k : ℕ) : (2:ℝ)^k≤Real.exp (k:ℝ) := by
  calc (2:ℝ)^k ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) exp_one_ge_two k
    _ = Real.exp (k:ℝ) := by rw [← Real.exp_nat_mul]; simp

/-- Pay a two-sided exponential tail at confidence exp(-t). -/
theorem two_exp_budget (t x : ℝ) (ht : 1≤t) (hx : 2*t≤x) :
    2*Real.exp (-x)≤Real.exp (-t) := by
  have he : 2≤Real.exp t := exp_one_ge_two.trans (Real.exp_le_exp.mpr ht)
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-x))
  rw [←Real.exp_add] at hm
  exact hm.trans (Real.exp_le_exp.mpr (by linarith))

/-- Same-support geometric selection term is at most exp(-t) once
the per-block budget is at least 10000 F t. -/
theorem same_selection_budget (G L n : ℕ) (hL : 0<L) (hLG : L<G)
    (t : ℝ) (ht : 1≤t) (hn : 10000*scale G L*t≤n) :
    8*Real.exp (-(n:ℝ)*sep G L)<1 ∧
    2*Real.exp (1/8)*(8*Real.exp (-(n:ℝ)*sep G L))/
      (1-8*Real.exp (-(n:ℝ)*sep G L))≤Real.exp (-t) := by
  have hG : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hr : (0:ℝ)<((G-L:ℕ):ℝ) := by exact_mod_cast (show 0<G-L by omega)
  have hF : 0<scale G L := by unfold scale; positivity
  have hx : 20*t≤(n:ℝ)*sep G L := by
    unfold sep
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hF).mpr
    linarith
  let a := 8*Real.exp (-(n:ℝ)*sep G L)
  have h8 : (64:ℝ)≤Real.exp 6 := by
    convert exp_nat_ge_pow_two 6 using 1 <;> norm_num
  have ha : a≤Real.exp (-t)/8 := by
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : 0<(8:ℝ))).mpr
    have hm := mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg (-(n:ℝ)*sep G L))
    rw [←Real.exp_add] at hm
    calc (8:ℝ)*Real.exp (-(n:ℝ)*sep G L)*8
        = 64*Real.exp (-(n:ℝ)*sep G L) := by ring
      _ ≤ _ := hm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-t)≤1 := by
    simpa using Real.exp_le_exp.mpr (show -t≤0 by linarith)
  have ha8 : a≤1/8 := by linarith
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hlt : a<1 := by linarith
  have hexp : Real.exp (1/8)≤2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/8) (by norm_num : (1/8:ℝ)<1)
    norm_num at h
    linarith
  refine ⟨hlt,?_⟩
  change 2*Real.exp (1/8)*a/(1-a)≤Real.exp (-t)
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
  have hleft := mul_le_mul_of_nonneg_right hexp ha0
  have hright := mul_le_mul_of_nonneg_left (show (7/8:ℝ)≤1-a by linarith)
    (Real.exp_nonneg (-t))
  linarith

/-- Different-support penalty sum at the same sample order. -/
theorem diff_selection_budget (G L n : ℕ) (hL : 0<L) (hLG : L<G)
    (t : ℝ) (ht : 1≤t) (hn : 10000*scale G L*t≤n) :
    2*Real.exp (1/8)*(8:ℝ)^(G-L)*Real.exp (-(n:ℝ)/(4*(G:ℝ)))
      ≤Real.exp (-t) := by
  let r : ℕ := G-L
  have hG : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have hr : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by dsimp [r];omega)
  have hF := scale_ge_gr G L hL hLG.le
  have hn' : 10000*(G:ℝ)*(r:ℝ)*t≤n := by
    have h := mul_le_mul_of_nonneg_right hF (show 0≤10000*t by linarith)
    nlinarith
  have hratio : 2500*(r:ℝ)*t≤(n:ℝ)/(4*(G:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<4*(G:ℝ))).mpr
    nlinarith
  have hpow : (8:ℝ)^r≤Real.exp (3*(r:ℝ)) := by
    have h := exp_nat_ge_pow_two (3*r)
    rw [pow_mul] at h
    push_cast at h
    norm_num at h
    exact h
  have h2 : (2:ℝ)≤Real.exp 1 := exp_one_ge_two
  have hm := mul_le_mul h2 hpow (by positivity) (Real.exp_nonneg _)
  have hstep : 2*Real.exp (1/8)*(8:ℝ)^r≤Real.exp (1+1/8+3*(r:ℝ)) := by
    calc
      _ = (2*(8:ℝ)^r)*Real.exp (1/8) := by ring
      _ ≤ (Real.exp 1*Real.exp (3*(r:ℝ)))*Real.exp (1/8) :=
        mul_le_mul_of_nonneg_right hm (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1;ring
  change 2*Real.exp (1/8)*(8:ℝ)^r*Real.exp (-(n:ℝ)/(4*(G:ℝ)))≤_
  calc
    _ ≤ Real.exp (1+1/8+3*(r:ℝ))*Real.exp (-(n:ℝ)/(4*(G:ℝ))) :=
      mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)
    _ = Real.exp (1+1/8+3*(r:ℝ)-(n:ℝ)/(4*(G:ℝ))) := by rw [←Real.exp_add]; congr 1;ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hm1 := mul_le_mul_of_nonneg_left ht (show 0≤(r:ℝ) by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hr (show 0≤t by linarith)
      nlinarith

theorem selector_confidence_bound (S : DNAGenome) (L n : ℕ) (hL : 2≤L) (hLG : L<S.len)
    (hprim : S.IsPrimitive) (hfibre : GenomeSpectrumFibre.spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (C : Finset DNAGenome) (u : DNARead L) (T : DNAGenome)
    (hT : T∈C) (hTrot : IsRotation T S)
    (hlen : ∀ D∈C,L≤D.len ∧ D.len≤2*S.len)
    (hanchor : ∀ D∈C,0<readCount D L u)
    (hclose : ∀ D∈C,supportEdges S L=supportEdges D L →
      (0.89:ℝ)*S.len≤D.len ∧ (D.len:ℝ)≤(1.12:ℝ)*S.len ∧
      ∀ w, |circularReadPMF S L w-circularReadPMF D L w|≤(0.061:ℝ)/S.len)
    (hcorrect : ∀ D∈C,supportEdges S L=supportEdges D L → D.len=S.len → IsRotation D S)
    (hunique : ∀ D∈C,∀ E∈C,supportEdges S L=supportEdges D L →
      supportEdges S L=supportEdges E L → D.len=E.len →
      circularReadPMF D L=circularReadPMF E L)
    (t : ℝ) (ht : 1≤t) (hn : 10000*scale S.len L*t≤n)
    (A : (Fin n → DNARead L) → DNAGenome)
    (approx : DNAGenome → (Fin n → DNARead L) → ℝ)
    (hvalid : ∀ r, tupleLikelihood (circularReadPMF S L) n r≠0 →
      A r∈C ∧ tupleLikelihood (circularReadPMF (A r) L) n r≠0 ∧
      approx T r≤approx (A r) r)
    (happrox : ∀ D∈C,∀ r, tupleLikelihood (circularReadPMF D L) n r≠0 →
      |approx D r-score (circularReadPMF D L) n r D.len|≤1/8) :
    eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (A r) S) ≤
      2*Real.exp (-t) := by
  have hs := same_selection_budget S.len L n (by omega) hLG t ht hn
  have hd := diff_selection_budget S.len L n (by omega) hLG t ht hn
  have h := selector_error_bound S L n hL hLG hprim hfibre hcard C u T hT hTrot
    hlen hanchor hclose hcorrect hunique hs.1 A approx hvalid happrox
  linarith [hs.2]

#print axioms selector_confidence_bound
#print axioms scale_ge_gr
#print axioms scale_far
#print axioms two_exp_budget
#print axioms same_selection_budget
#print axioms diff_selection_budget
end AssemblyP1.CleanConfidenceBudget
